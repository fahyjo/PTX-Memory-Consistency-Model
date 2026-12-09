# PTX Memory Consistency Model Formalization
This repo formalizes the PTX 6.0 memory consistency model in Lean 4.

## Overview
- [PTX.lean](PTXMemoryConsistencyModel/PTX.lean)
    - Formalizes the static relations, witness relations, and derived relations that define the set of candidate execution graphs for a given PTX program
    - Formalizes the six axioms that determine whether a given candidate execution graph is legal
    - `enumerate Program  : List Execution` generates every well-formed candidate execution graph
    - `consistent Execution : Boolean` determines whether a given candidate execution graph is legal
    - Verifies that forbidden outcomes for standard litmus tests are rejected two ways:
        - Enumerate and check all candidate execution graphs, and ensure that no accepted executions produce the forbidden outcomes
        - Given a program and a forbidden outcome, directly derive the contradiction from the axioms
    - Standard litmus tests include:
        - Message Passing (MP)
        - Store Buffering (SB)
        - No-Thin-Air (NTA)
        - Coherence, Read-Read (CoRR)
        - Coherence, Read-Write (CoRW)
        - Coherence, Write-Read (CoWR)
        - Coherence, Write-Write (CoWW)
- [Event.lean](PTXMemoryConsistencyModel/Event.lean)
    - Defines the PTX instruction set, the memory operations, and the events that serve as the nodes of a candidate execution graph
- [Relation.lean](PTXMemoryConsistencyModel/Relation.lean)
    - Finite binary relations over `Fin n` as boolean matrices: the relational operators, closures and checks that define the edges between the events of a candidate execution graph

## Memory Consistency Model
### Static Relations
Static relations are a function of the PTX program and include the following:
#### po (Program Order):
- Irreflexive, transitive relation that relates operation x from thread t to operation y from thread t if x < y
#### poLoc (Program Order Same Location):
- Subset of po that relates operation x to operation y if x and y access the same memory location
#### rmw (Read-Modify-Write):
- Relates the read half of an atomic read-modify-write operation to the write half of the same atomic read-modify-write operation
- This project splits each atomic read-modify-write operation into a read operation and a write operation
#### dep (Data Dependency through Registers)
- Relates operation x to operation y if:
    - x is a read operation that produces register r AND
    - y is a write operation that consumes register r AND
    - x precedes y in po AND
    - x and y are not related via rmw AND 
    - there is no read operation w that succeeds x in po, precedes y in program order, and produces register r
#### syncBarrier (Barrier Synchronization)
- Relates operation x to operation y if:
    - x is an arrive or wait operation on barrier b AND
    - y is a wait operation on barrier b AND
    - x is issued by thread t, y is issued by thread t', t != t', and t and t' belong to the same CTA
#### ms (Morally Strong):
- Irreflexive relation that relates operation x to operation y if:
    - x and y are related in po OR
    - x and y are both strong operations and both specify a scope that includes the thread executing the other operation AND
    - if they are both memory operations then they must overlap
- AND takes precedence over OR
- An operation is strong if it is a fence operation, or a memory operation (read / write) with a .relaxed, .acquire, .release, or .acq_rel semantics
- Moral strength is the basis of synchronization for a given pair of operations
#### patternRel (Release Pattern)
- Relates operation x to operation y if:
    - x is a release operation on location M (x=y, reflexive edge) OR
    - x is a release operation on M, y is a strong write to M, and x precedes y in poLoc OR
    - x is a release fence, y is a strong write to M, and x precedes y in po
- Intuitively, a release operation flushes all prior generic proxy memory operations either to the L1 chokepoint (if .cta scope) or to the L2 chokepoint (if .gpu scope), and then uses a strong write to communicate that all prior memory operations have been flushed to synchronizing threads.
- A release pattern orders all prior generic proxy memory operations with respect to the strong write.
#### patternAcq (Acquire Pattern)
- Relates operation x to operation y if:
    - x is an acquire operation on location M (x=y, reflexive edge) OR
    - x is a storng read on M, y is an acquire operation on M, and x precedes y in poLoc OR
    - x is a strong read on M, y is an acquire fence, and x precdes y in po
- Intuitively, an acquire pattern issues a strong read, and then an acquire operation. The acquire operation blocks on the completion of the strong read, effectively "sealing" all subsequent memory operations and preventing them from being issued.
- An acquire pattern orders all subsequent generic proxy memory operations with respect to the strong read.
- Once the strong read completes, if it observes the strong write from the corresponding release pattern (returns the value of the strong write), then we know several things:
    - all memory operations prior to the corresponding release have been flushed to some chokepoint and are ordered before the strong write
    - the strong write is ordered before the strong read
    - all subsequent memory operations are ordered after the strong read
- Therefore, we know that all memory operations issued by the release thread prior to the release pattern have been executed and are visible to all memory operations issued by the acquire thread subsequent to the acquire pattern.

### Witness Relations
The product of the witness relations produces the set of candidate execution graphs for a given program.
#### rf (Reads-From)
- Relates write operation w to read operation r if r returns the value written by w
- For a given r, the set of candidate writes consists of all overlapping write operations
- A given r can also have no rf source and therefore returns the initial value of memory (0 in ths project)
- `enumerateRf (E : Vector Event n) : List (Relation n)` computes the product of (w, r) pairs across all reads and candidate writes (including no rf source)
#### co (Coherence Order)
- Partial, transitive order that relates every pair of overlapping write operations if they are morally strong or if they are related via causality.
- `enumerateCo (E : Vector Event n) (ms : Relation n) : List (Relation n)` computes the product of orderings of a pair of morally strong overlapping write operations (w -> w' vs w' -> w) across all pairs of morally strong overlapping write operations.
- Morally weak pairs of overlapping write operations are not required to be related via coherence order if they are not related via causality order. However, causality order is a derived relation that we do not have access to when enumerating all coherence orders.
- Therefore, for a given pair of morally weak overlapping write operations (w, w'), `enumerateCo` produces (w -> w'), (w' -> w), or establishes no ordering between w and w'.
- All pairs of overlapping write operations related via causality are guaranteed to be either morally strong or morally weak. Therefore, by enumerating all orderings across all pairs of overlapping morally strong and morally weak write operations, we ensure that all pairs of overlapping write operations related via causality are also guaranteed to be related via some co $\in$ `enumerateCo`.
#### sc (Fence-Sc Order)
- Acyclic, partial order that relates every pair of morally strong fence.sc operations.
- `enumerateSc (E : Vector Event n) (ms : Relation n) : List (Relation n)` computes the product of orderings of a pair of morally strong fence.sc operations (f -> f' vs f' -> f) across all pairs of morally strong fence.sc operations
### Derived Relations
The derived relations are a function of a program's static relations and a (rf, co, sc) tuple.
#### fr (From-Reads)
- Relates a read operation to every coherence order successor of the read's rf source. If a read operation has no rf source, then it has a fr edge to every overlapping write operation.
#### obs (Observation)
- Relates a write operation w to a read operation r if:
    - there is a morally strong, rf edge from w to r OR
    - for some atomic operation z (split into read z1 and write z2), w precedes z1 in obs order, there is a rmw edge from z1 to z2, and z2 precedes r in obs order
- Intuitively, an obs order edge consists of one morally strong, rf edge, followed by zero or more pairs of (rmw, ms + rf) edges. Observation propogates through atomic operations.
#### sw (Synchronizes With)
- Relates operation x to operation y if:
    - x and y are morally strong AND there is a patternRel, obs, patternAcq chain from x to y OR
    - there is syncBarrier edge from x to y OR
    - there is a sc edge from x to y
- Programmers can explicitly synchronize between threads through use of the release-acquire pattern, CTA barriers, or sc fences.
#### causeBase (Base Causality)
- Transitive relation that relates operation x and operation y are related via base causality if:
    - there is an sw edge from x to y OR
    - there is a po edge from x to z, and a causeBase edge from z to y OR
    - there is a causeBase edge from x to z, and a po edge from z to y OR
    - there is a causeBase edge from x to z and a causeBase edge from z to y
- Base Causlity is built via the composition of sw and po. Base Causality extends the synchronization effects of an sw edge from x to y to operations the precede x in po and to operations that succeed y in po.
#### cause (Causality)
- Relates operation x to operation y if:
    - there is a causeBase edge from x to y OR
    - there is an obs edge from x to z AND
        - there is a causeBase edge from z to y OR
        - there is a poLoc edge from z to y
- Causality order is the most useful realtion to reason about. Given that x precedes y in causality order, we can reasonably consider x to "happen before" y. Therefore, x has been executed and is visible to y.

### Axioms
The PTX memory consistency model has six axioms. The axioms determine whether a given candidate execution graph is legal. If a candidate execution fails any of the axioms, then the memory consistency model declares it to be illegal, and deems that it is microarchitecturally impossible to occur (unless there's a bug in the microarchitecture / deviation from the abstract memory model).

#### Coherence Axiom
The Coherence Axiom states that if a write w precedes an overlapping write w' in causality order, then w must precede w' in coherence order.

```
def Coherence : Prop := ∀ (w w' : Fin n), X.cause.get w w' = true → X.isWrite w = true → X.isWrite w' = true → X.overlap w w' = true → X.co.get w w' = true
```

A cause edge from w to w' effectively means that w "happens before" w'. co is a partial order between overlapping write operations. If causality orders w before w', then co must not contradict that, and must also order w before w'.
#### FenceSC Axiom
The FenceSC Axiom states that sc order cannot contradict causality order. If sc orders f before f', then causality cannot order f' before f.

```
def FenceSc : Prop := ∀ (f f' : Fin n), X.sc.get f f' = true → X.cause.get f' f = false
```
#### Atomicity Axiom
The Atomicity Axiom states that, given an atomic operation a (split into read z1 and write z2) and a write operation w that are morally strong and both access location M, there cannot be a fr edge from z1 to w, and a co edge from w to z2.

```
def Atomicity : Prop := ∀ (z₁ z₂ w : Fin n), X.ms.get z₁ w = true → X.fr.get z₁ w = true → X.ms.get w z₂ = true → X.co.get w z₂ = true → X.rmw.get z₁ z₂ = false
```

A fr edge from z1 to w indicates that there is a rf edge from some w' to z1 and that there is a co edge from w' to w. A co edge from w to z2 indicates that w writes to M before z2 writes to M. As a total order on M, w' writes to M, z1 reads from M, w writes to M, and z2 write to M. The atomic operation has been "split" by w.

Atomicity forbids an atomic operation from being split by a morally strong overlapping write. It does not, however, forbid an atomic operation from being split by a morally weak overlapping write.
#### No-Thin-Air Axiom
The No-Thin-Air Axiom states that "an execution cannot speculatively produce a value in such a way that the speculation becomes selfsatisfying through chains of instruction dependencies and inter-thread communication". — PTX ISA 6.0 §8.9.4, as quoted in Lustig et al. [1]

```
def NoThinAir : Prop := ∀ (x : Fin n), ¬ Relation.TransGen (X.rf.union X.dep).toProp x x
```

Consider the NoThinAir program:

![NTA](docs/NTA.png)
*Figure 8 from Lustig et al., ASPLOS '19 [1].*

Given that the final state of %r1==42, the ld.weak instruction issued by thread 0 must have read [y] and returned 42. Given that there is a dep edge from the ld.weak instruction to the st.weak instruction, when the st.weak instruction consumes %r1 and writes to [x], it will write 42 to [x].

Given that the final state of %r2==42, the ld.weak instruction issued by thread 1 must have read [x] and returned 42. Given that there is a dep edge from the ld.weak instruction to the st.weak instruction, when the st.weak instruction consumes %r2 and writes to [y], it will write 42 to [y].

Despite neither thread having ever intrdocued the value 42, the speculative production of 42 by either ld.weak instruction ends up justifying the speculative production of 42 by the other.

To prevent this, the No-Thin-Air Axiom forbids rf and dep edges from forming a cycle.

#### SC-per-Location Axiom
The SC-per-Location Axiom states that "morally strong [...] communication order cannot contradict program order". — PTX ISA 6.0 §8.9.5, as quoted in Lustig et al. [1]

```
def ScPerLocation : Prop := ∀ (x : Fin n), ¬ Relation.TransGen ((X.ms.intersect ((X.rf.union X.co).union X.fr)).union X.poLoc).toProp x x
```

This is best understood in the context of a single thread. Consider operations x and y where x precedes y in poLoc (both access location M).

If x is a read and y is a write, there cannot be a rf edge from y to x. The rf edge implies that y writes to M before x reads from M. However, given that the thread issues x before y, we would expect the opposite.

This axiom does not only apply to operations issued by a single thread. It forbids communication order forming a cycle with poLoc so long as the communication order edges are morally strong.
#### Causality Axiom
The Causality Axiom states that communication order cannot contradict causality order. In this case, communication order includes rf and fr.

```
def Causality : Prop := ∀ (x y : Fin n), X.rf.get x y = true ∨ X.fr.get x y = true → X.cause.get y x = false
```

Given that read r precedes an overlapping write w in causality order, there can be no rf edge from w to r. The cause edge indicates that r reads from M before w writes to M, the rf edge indicates that w writes to M before r reads from M. The same logic applies for fr.

For lack of a more salient description, rf and fr order reads and writes in terms of "how they ended up happening". If a given program issues some number of reads and some number of writes, then, at runtime, they must fall into some order and be executed in some order relative to each other. From the programmer's perspective, it is somewhat incidental or happenstance.

Causality on the other hand hails from base causality, which hails from synchronizes with. From the programmer's perspective, it is extremely intentional.

The Causality axiom ensures that order the reads and writes fall into does not contradict the intentional synchronization measures put into place by the programmer. Having any kind of memory model would be quite pointless if not for this!

### Proof by Enumeration
In order to validate our formalization of the memory model, we verify that the forbidden outcomes for the standard litmus tests are rejected by our formalization.

Specifically, for each litmus test, we enumerate all candidate execution graphs, check each one of them against the six axioms, and then check that none of the accepted candidate executions produce the forbidden outcomes.

Let's consider the Message Passing (MP) litmus test as an example:

![MP](docs/MP.png)
*Figure 5 from Lustig et al., ASPLOS '19 [1].*


This is how we define the MP program:
```
def mp : WFProgram :=
  ⟨ let x : Addr := 0
    let y : Addr := 1
    let r1 : Reg := 1
    let r2 : Reg := 2
    { threads := [
        { id := ⟨0, 0, 0⟩,
          instr := [
            .st .weak x (.imm 1),
            .st (.release .gpu) y (.imm 1)] },
        { id := ⟨0, 1, 1⟩,
          instr := [
            .ld (.acquire .gpu) r1 y,
            .ld .weak r2 x] }] },
      by decide⟩
```

And this is how we check that none of the candidate execution graphs that are generated by `enumerate Program : (List Execution)` and accepted by `consistent Execution : Boolean` produce the forbidden outcome:
```
example : ∀ X ∈ enumerate mp, X.consistent → ¬ ((X.outcome ⟨0, 1, 1⟩ 1, X.outcome ⟨0, 1, 1⟩ 2) = (some 1, some 0)) := by decide +kernel
```

### Proof by Contradiction
In addition to proof by enumeration, for each litmus test, we directly derive the contradiction from the forbidden outcome and the axioms.

Let's consider the Store Buffering (SB) litmus test as an example:

![SB](docs/SB.png)
*Figure 6 from Lustig et al., ASPLOS '19 [1].*

I will not paste the full proof here, but, the contradiction follows from:
- let the operations issued by thread 0 be known as w0, f0, and r0, and let the operations issued by thread 1 be known as w1, f1, and r1
- given that the f0 and f1 both specify the .gpu scope, they are morally strong with respect to each other
- given that f0 and f1 are morally strong, sc order will either order f0 before f1, or f1 before f0
- let's say sc orders f0 before f1
    - the sc edge from f0 to f1 forms a sw edge from f0 to f1
    - the po edge from w0 to f0 + the sw edge from f0 to f1 + the po edge from f1 to r1 forms a causeBase edge from w0 to r1
    - the causeBase edge from w0 to r1 forms a cause edge from w0 to r1
    - given that the final state of %r2 == 0, r1 reads from [x] and returns 0
    - given that there is no write operation that writes 0 to [x], r1 has no rf source
    - given that r1 has no rf source, it has a fr edge with every write to [x]
    - given that r1 has a fr edge with every write to [x] and w0 is a write to [x], there is a fr edge from r1 to w0
    - therefore there is a cause edge from w0 to r1, and a fr edge from r1 to w0
    - this contradicts the causality axiom, which forbids communication order from contradicting causality order
- the same line of reasoning derives the contradiction when sc orders f1 before f0

## References

[1] Daniel Lustig, Sameer Sahasrabuddhe, and Olivier Giroux. 2019.
    *A Formal Analysis of the NVIDIA PTX Memory Consistency Model.*
    In Proceedings of the 24th International Conference on Architectural Support
    for Programming Languages and Operating Systems (ASPLOS '19), Providence, RI, USA.
    ACM, 257–270. https://doi.org/10.1145/3297858.3304043

```bibtex
@inproceedings{LustigSG19,
  author    = {Daniel Lustig and Sameer Sahasrabuddhe and Olivier Giroux},
  title     = {A Formal Analysis of the {NVIDIA} {PTX} Memory Consistency Model},
  booktitle = {Proceedings of the Twenty-Fourth International Conference on
               Architectural Support for Programming Languages and Operating
               Systems ({ASPLOS} '19)},
  pages     = {257--270},
  publisher = {ACM},
  year      = {2019},
  doi       = {10.1145/3297858.3304043}
}
```
