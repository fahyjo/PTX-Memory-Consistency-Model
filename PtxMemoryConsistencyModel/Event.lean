import PtxMemoryConsistencyModel.Common

namespace PTX

inductive Scope
  | cta
  | gpu
  | sys
  deriving DecidableEq, Repr, Inhabited

def Scope.includes : Scope → ThreadId → ThreadId → Bool
  | .cta, t, u => t.gpu == u.gpu && t.cta == u.cta
  | .gpu, t, u => t.gpu == u.gpu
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
  | acquire
  | release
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
  | ⟨_, .fence .acquire _⟩ => true
  | ⟨_, .fence .acqRel _⟩ => true
  | ⟨_, .fence .sc _⟩ => true
  | _ => false

def isReleaseFence : Event → Bool
  | ⟨_, .fence .release _⟩ => true
  | ⟨_, .fence .acqRel _⟩ => true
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

def mutuallyScoped (e₁ e₂ : Event) : Bool :=
  match e₁.scope?, e₂.scope? with
  | some s₁, some s₂ => s₁.includes e₁.tid e₂.tid && s₂.includes e₂.tid e₁.tid
  | _, _ => false

theorem isStrong_iff_scope (e : Event) : e.isStrong = e.scope?.isSome := by
  rcases e with ⟨t, op⟩
  cases op with
  | read sem _ _ => cases sem <;> rfl
  | write sem _ _ => cases sem <;> rfl
  | _ => rfl

end Event

end PTX
