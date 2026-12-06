# PTX Memory Consistency Model Formalization
This repo formalizes the PTX 6.0 memory consistency model in Lean 4.

- [PTX.lean]()
    - formalizes the static relations (po, poLoc, ...), the witness relations (rf, co, sc), the derived relations (fr, ...)
    - formalizes the 6 memory model axioms. these determein whether a given candiate execution of a progarm is legal
- [Event.lean]()
    - instruction, program, operations, events
- [Relation.lean]()
    - relation linrary between events and events