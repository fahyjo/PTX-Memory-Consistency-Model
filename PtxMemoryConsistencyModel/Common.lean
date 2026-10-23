namespace PTX

abbrev Addr := Nat
abbrev Val := Nat
abbrev Reg := Nat

structure ThreadId where
  gpu : Nat
  cta : Nat
  thread: Nat
  deriving DecidableEq, Repr, Inhabited

inductive Operand
  | imm (v : Val)
  | reg (r : Reg)
  deriving DecidableEq, Repr

end PTX
