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

inductive Scope
  | cta
  | gpu
  | sys
  deriving DecidableEq, Repr, Inhabited

def Scope.includes : Scope → ThreadId → ThreadId → Bool
  | .cta, t₁, t₂ => t₁.gpu == t₂.gpu && t₁.cta == t₂.cta
  | .gpu, t₁, t₂ => t₁.gpu == t₂.gpu
  | .sys, _, _ => true

inductive ReadSem
  | weak
  | relaxed (s : Scope)
  | acquire (s : Scope)
  deriving DecidableEq, Repr

inductive WriteSem
  | weak
  | relaxed (s : Scope)
  | release (s : Scope)
  deriving DecidableEq, Repr

inductive FenceSem
  | acqRel
  | sc
  deriving DecidableEq, Repr

inductive AtomSem
  | relaxed
  | acquire
  | release
  | acqRel
  deriving DecidableEq, Repr

def AtomSem.split : AtomSem → Scope → ReadSem × WriteSem
  | .relaxed, s => (.relaxed s, .relaxed s)
  | .acquire, s => (.acquire s, .relaxed s)
  | .release, s => (.relaxed s, .release s)
  | .acqRel, s => (.acquire s, .release s)

inductive Operation
  | read (sem : ReadSem) (reg : Reg) (addr: Addr)
  | write (sem: WriteSem) (addr: Addr) (val: Operand)
  | fence (sem : FenceSem) (s : Scope)
  | barArrive (id : Nat)
  | barWait (id : Nat)
  deriving DecidableEq, Repr

structure Event where
  tid : ThreadId
  op: Operation
  deriving DecidableEq, Repr

namespace Event

def scope? : Event → Option Scope
  | ⟨_, .read (.relaxed s) ..⟩ => some s
  | ⟨_, .read (.acquire s) ..⟩ => some s
  | ⟨_, .write (.relaxed s) ..⟩ => some s
  | ⟨_, .write (.release s) ..⟩ => some s
  | ⟨_, .fence _ s⟩ => some s
  | ⟨_, .barArrive _⟩ => some .cta
  | ⟨_, .barWait _⟩ => some .cta
  | _ => none

def addr? : Event → Option Addr
  | ⟨_, .read _ _ a⟩ => some a
  | ⟨_, .write _ a _⟩ => some a
  | _ => none

def readSrc? : Event → Option Addr
  | ⟨_, .read _ _ a⟩ => some a
  | _ => none

def readDst? : Event → Option Reg
  | ⟨_, .read _ r _⟩ => some r
  | _ => none

def barId? : Event → Option Nat
  | ⟨_, .barArrive id⟩ => some id
  | ⟨_, .barWait id⟩ => some id
  | _ => none

def isRead : Event → Bool
  | ⟨_, .read ..⟩ => true
  | _ => false

def isWrite : Event → Bool
  | ⟨_, .write ..⟩ => true
  | _ => false

def isMemory (e : Event) : Bool := e.isRead || e.isWrite

def isStrong : Event → Bool
  | ⟨_, .read (.relaxed _) ..⟩ => true
  | ⟨_, .read (.acquire _) ..⟩ => true
  | ⟨_, .write (.relaxed _) ..⟩ => true
  | ⟨_, .write (.release _) ..⟩ => true
  | ⟨_, .fence ..⟩ => true
  | ⟨_, .barArrive ..⟩ => true
  | ⟨_, .barWait ..⟩ => true
  | _ => false

def isAcquireRead : Event → Bool
  | ⟨_, .read (.acquire _) ..⟩ => true
  | _ => false

def isReleaseWrite : Event → Bool
  | ⟨_, .write (.release _) ..⟩ => true
  | _ => false

def isAcquireFence : Event → Bool
  | ⟨_, .fence .acqRel _⟩ => true
  | ⟨_, .fence .sc _⟩ => true
  | _ => false

def isReleaseFence : Event → Bool
  | ⟨_, .fence .acqRel _⟩ => true
  | ⟨_, .fence .sc _⟩ => true
  | _ => false

def isFence : Event → Bool
  | ⟨_, .fence _ _⟩ => true
  | _ => false

def isFenceSc : Event → Bool
  | ⟨_, .fence .sc _⟩ => true
  | _ => false

def isBarArrive : Event → Bool
  | ⟨_, .barArrive _⟩ => true
  | _ => false

def isBarWait : Event → Bool
  | ⟨_, .barWait _⟩ => true
  | _ => false

def overlap (e₁ e₂ : Event) : Bool :=
  match e₁.addr?, e₂.addr? with
  | some a₁, some a₂ => a₁ == a₂
  | _, _ => false

theorem overlap_symm {e₁ e₂ : Event} (h : e₁.overlap e₂ = true) : e₂.overlap e₁ = true := by
  unfold overlap at *
  revert h
  cases e₁.addr? <;> cases e₂.addr? <;> intro h <;> simp_all

def mutuallyScoped (e₁ e₂ : Event) : Bool :=
  match e₁.scope?, e₂.scope? with
  | some s₁, some s₂ => s₁.includes e₁.tid e₂.tid && s₂.includes e₂.tid e₁.tid
  | _, _ => false

theorem mutuallyScoped_symm {e₁ e₂ : Event} (h : e₁.mutuallyScoped e₂ = true) : e₂.mutuallyScoped e₁ = true := by
  unfold mutuallyScoped at *
  revert h
  cases e₁.scope? <;> cases e₂.scope? <;> simp [Bool.and_comm]

def conflict (e₁ e₂ : Event) : Bool :=
  e₁.overlap e₂ && (e₁.isWrite || e₂.isWrite)

end Event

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

def Thread.events (t : Thread) : List Event :=
  t.instr.flatMap fun i => i.ops.map fun o => ⟨t.id, o⟩

def Thread.isRMWRead (t : Thread) : List Bool :=
  t.instr.flatMap fun i => i.ops.zipIdx.map fun (_, k) => i.isAtom && k == 0

structure Program where
  threads : List Thread
  deriving DecidableEq, Repr

def Program.events (P : Program) : List Event :=
  P.threads.flatMap (·.events)

def Program.isRMWRead (P : Program) : List Bool :=
  P.threads.flatMap (·.isRMWRead)

def Program.size (P : Program) : Nat := P.events.length

def Program.wellFormed (P : Program) : Bool :=
  let tids := P.threads.map (·.id)
  let tidsUnique := tids.eraseDups.length == tids.length
  let bidsUnique := P.threads.all fun t =>
    let ops := t.events.map (·.op)
    let barArrives := ops.filterMap fun | .barArrive id => some id | _ => none
    let barWaits := ops.filterMap fun | .barWait id => some id | _ => none
    barArrives.eraseDups.length == barArrives.length && barWaits.eraseDups.length == barWaits.length
  tidsUnique && bidsUnique

abbrev WFProgram := { P : Program // P.wellFormed = true }

abbrev WFProgram.events (P : WFProgram) : List Event := P.val.events

abbrev WFProgram.isRMWRead (P : WFProgram) : List Bool := P.val.isRMWRead

abbrev WFProgram.size (P : WFProgram) : Nat := P.val.size

theorem Thread.isRMWRead_length (t : Thread) : t.isRMWRead.length = t.events.length := by
  simp [Thread.isRMWRead, Thread.events, List.length_flatMap]

theorem Program.isRMWRead_length (P : Program) : P.isRMWRead.length = P.events.length := by
  simp [Program.isRMWRead, Program.events, List.length_flatMap, Thread.isRMWRead_length]
