import PtxMemoryConsistencyModel.Event

namespace PTX

structure Relation (n : Nat) where
  matrix : Vector (Vector Bool n) n
  deriving DecidableEq

namespace Relation

variable {n : Nat}

def get (r : Relation n) (i j : Fin n) : Bool := r.matrix[i][j]

def ofFn (f : Fin n → Fin n → Bool) : Relation n :=
  ⟨Vector.ofFn fun i => Vector.ofFn fun j => f i j⟩

@[simp] theorem get_ofFn (f : Fin n → Fin n → Bool) (i j : Fin n) :
    (ofFn f).get i j = f i j := by
  simp [get, ofFn]

@[ext] theorem ext {r s : Relation n} (h : ∀ i j, r.get i j = s.get i j) : r = s := by
  rcases r with ⟨r⟩; rcases s with ⟨s⟩
  congr 1
  apply Vector.ext; intro i hi
  apply Vector.ext; intro j hj
  exact h ⟨i, hi⟩ ⟨j, hj⟩

/-- Operations -/
def iden : Relation n :=
  ofFn fun i j => i == j

def union (r s : Relation n) : Relation n :=
  ofFn fun i j => r.get i j || s.get i j

def filter (r : Relation n) (p : Fin n → Fin n → Bool) : Relation n :=
  ofFn fun i j => r.get i j && p i j

def domRestrict (s : Fin n → Bool) (r : Relation n) : Relation n :=
  ofFn fun i j => s i && r.get i j

def rngRestrict (r : Relation n) (s : Fin n → Bool) : Relation n :=
  ofFn fun i j => r.get i j && s j

/-! Operation Correctness Proofs -/
@[simp] theorem get_iden (i j : Fin n) :
    (iden).get i j = (i == j) := by
  simp [iden]

@[simp] theorem get_union (r s : Relation n) (i j : Fin n) :
    (union r s).get i j = (r.get i j || s.get i j) := by
  simp [union]

@[simp] theorem get_filter (r : Relation n) (p : Fin n → Fin n → Bool) (i j : Fin n) :
    (filter r p).get i j = (r.get i j && p i j) := by
  simp [filter]

@[simp] theorem get_domRestrict (s : Fin n → Bool) (r : Relation n) (i j : Fin n) :
    (domRestrict s r).get i j = (s i && r.get i j) := by
  simp [domRestrict]

@[simp] theorem get_rngRestrict (r : Relation n) (s : Fin n → Bool) (i j : Fin n) :
    (rngRestrict r s).get i j = (r.get i j && s j) := by
  simp [rngRestrict]

/-! PTX Memory Model Static Relations -/
def po (events : Vector Event n) : Relation n :=
  let e : Fin n → Event := fun i => events[i]
  ofFn fun i j => (e i).tid == (e j).tid && i.val < j.val

def poLoc (events : Vector Event n) (po : Relation n) : Relation n :=
  let e : Fin n → Event := fun i => events[i]
  po.filter fun i j => (e i).overlap (e j)

def rmw (isRMWRead : Fin n → Bool) : Relation n :=
  ofFn fun i j => isRMWRead i && i.val + 1 == j.val

def dep (events : Vector Event n) (po rmw : Relation n) : Relation n :=
  let e : Fin n → Event := fun i => events[i]
  ofFn fun i j =>
    match (e i), (e j) with
    | ⟨_, .read _ r₁ _⟩, ⟨_, .write _ _ (.reg r₂)⟩ =>
      let c₁ := po.get i j
      let c₂ := r₁ == r₂
      let c₃ := !rmw.get i j
      let c₄ := (List.finRange n).all fun k =>
        let c₁ := po.get i k && po.get k j
        let c₂ := !rmw.get k j
        let c₃ := match (e k) with
          | ⟨_, .read _ r₃ _⟩ => r₁ == r₃
          | _ => false
        !(c₁ && c₂ && c₃)
      c₁ && c₂ && c₃ && c₄
    | _, _ => false

def syncBarrier (events : Vector Event n) : Relation n :=
  let e : Fin n → Event := fun i => events[i]
  ofFn fun i j =>
    let c₁ := (e i).isBarArrive && (e j).isBarWait
    let c₂ := (e i).barId? == (e j).barId?
    let c₃ := (e i).tid != (e j).tid
    let c₄ := Scope.includes .cta (e i).tid (e j).tid
    c₁ && c₂ && c₃ && c₄

def morallyStrong (events : Vector Event n) (po : Relation n) : Relation n :=
  let e : Fin n → Event := fun i => events[i]
  ofFn fun i j =>
    let c₁ := i != j
    let c₂ := po.get i j || po.get j i
    let c₃ := (e i).isStrong && (e j).isStrong && (e i).mutuallyScoped (e j)
    let c₄ := !((e i).isMemory && (e j).isMemory) || (e i).overlap (e j)
    c₁ && ((c₂ || c₃) && c₄)

def patternRel (events : Vector Event n) (po : Relation n) (poLoc : Relation n) : Relation n :=
  let e : Fin n → Event := fun i => events[i]
  let r₁ := domRestrict (fun i => (e i).isReleaseWrite) iden
  let r₂ := rngRestrict (domRestrict (fun i => (e i).isReleaseWrite) poLoc) (fun j => (e j).isWrite && (e j).isStrong)
  let r₃ := rngRestrict (domRestrict (fun i => (e i).isReleaseFence) po) (fun j => (e j).isWrite && (e j).isStrong)
  union (union r₁ r₂) r₃

def patternAcq (events : Vector Event n) (po : Relation n) (poLoc : Relation n) : Relation n :=
  let e : Fin n → Event := fun i => events[i]
  let r₁ := domRestrict (fun i => (e i).isAcquireRead) iden
  let r₂ := rngRestrict (domRestrict (fun i => (e i).isRead && (e i).isStrong) poLoc) (fun j => (e j).isAcquireRead)
  let r₃ := rngRestrict (domRestrict (fun i => (e i).isRead && (e i).isStrong) po) (fun j => (e j).isAcquireFence)
  union (union r₁ r₂) r₃

end Relation

end PTX
