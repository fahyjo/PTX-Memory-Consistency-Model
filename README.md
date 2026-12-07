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
        - Message Passing
        - Store Buffering
        - No-Thin-Air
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
- `enumerateRf (E : Vector Event n) : List (Relation n)` computes the product of w, r pairs across all reads and candidate writes (including no rf source)
#### co (Coherence Order)
#### sc (Fence-Sc Order)
- Acyclic, partial order that relates every pair of morally strong fence.sc operations.
- `enumerateSc (E : Vector Event n) : List (Relation n)` computes the product of orderings of a pair of morally strong fence.sc operations (f -> f' vs f' -> f) across all pairs of morally strong fence.sc operations
### Derived Relations

### Axioms

### Proof by Enumeration

### Proof by Contradiction

## References