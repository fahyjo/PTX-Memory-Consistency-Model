import PtxMemoryConsistencyModel.Common
import PtxMemoryConsistencyModel.Event
import PtxMemoryConsistencyModel.Relation

namespace PTX

inductive Instr
  | ld (sem : ReadSem) (reg : Reg) (addr : Addr)
  | st (sem : WriteSem) (addr : Addr) (val : Operand)
  | atom (sem : AtomSem) (s : Scope) (reg : Reg) (addr : Addr) (val : Operand)
  | fence (sem : FenceSem) (s : Scope)
  | barSync (id : Nat)
  | barArrive (id : Nat)
  deriving DecidableEq, Repr

def Instr.ops : Instr → List Operation
  | .ld sem reg addr => [.read sem reg addr]
  | .st sem addr val => [.write sem addr val]
  | .atom sem s reg addr val =>
    let (rsem, wsem) := sem.split s;
    [.read rsem reg addr, .write wsem addr val]
  | .fence sem s => [.fence sem s]
  | .barSync id => [.barArrive id, .barWait id]
  | .barArrive id => [.barArrive id]

def Instr.isAtom : Instr → Bool
  | .atom .. => true
  | _ => false

structure Thread where
  id   : ThreadId
  instr : List Instr
  deriving DecidableEq, Repr

def Thread.events (t : Thread) : List (Event × Bool) :=
  t.instr.flatMap fun i =>
    i.ops.zipIdx.map fun (o, k) => (⟨t.id, o⟩, i.isAtom && k == 0 )

structure Program where
  threads : List Thread
  deriving DecidableEq, Repr

namespace Program

def events (P : Program) : List (Event × Bool) :=
  P.threads.flatMap (·.events)

def wellFormed (P : Program) : Bool :=
  let tids := P.threads.map (·.id)
  let c₁ := tids.eraseDups.length == tids.length
  let c₂ := P.threads.all fun t =>
    let events := t.instr.flatMap Instr.ops
    let barArrives := events.filterMap fun | .barArrive id => some id | _ => none
    let barWaits := events.filterMap fun | .barWait id => some id | _ => none
    barArrives.eraseDups.length == barArrives.length && barWaits.eraseDups.length == barWaits.length
  c₁ && c₂

abbrev WFProgram := { P : Program // P.wellFormed = true }

structure StaticAnalysis where
  n : Nat
  events : Vector Event n
  po : Relation n
  poLoc : Relation n
  rmw : Relation n
  dep : Relation n
  syncBarrier : Relation n
  morallyStrong : Relation n
  patternRel : Relation n
  patternAcq : Relation n

def toStaticAnalysis (P : WFProgram) : StaticAnalysis :=
  let e := P.val.events.toArray.toVector
  let n := e.size
  let events := e.map (·.1)
  let isRMWRead : Fin n → Bool := fun i => e[i].2
  let po := Relation.po events
  let poLoc := Relation.poLoc events po
  let rmw := Relation.rmw isRMWRead
  let dep := Relation.dep events po rmw
  let syncBarrier := Relation.syncBarrier events
  let morallyStrong := Relation.morallyStrong events po
  let patternRel := Relation.patternRel events po poLoc
  let patternAcq := Relation.patternAcq events po poLoc
  {n, events, po, poLoc, rmw, dep, syncBarrier, morallyStrong, patternRel, patternAcq}



end Program

end PTX
