structure Relation (n : Nat) where
  matrix : Vector (Vector Bool n) n
  deriving DecidableEq

namespace Relation

variable {n : Nat}

def get (r : Relation n) (i j : Fin n) : Bool := r.matrix[i][j]

@[ext] theorem ext {r s : Relation n} (h : ∀ i j, r.get i j = s.get i j) : r = s := by
  rcases r with ⟨r⟩; rcases s with ⟨s⟩
  congr 1
  apply Vector.ext; intro i hi
  apply Vector.ext; intro j hj
  exact h ⟨i, hi⟩ ⟨j, hj⟩

def ofFn (f : Fin n → Fin n → Bool) : Relation n :=
  ⟨Vector.ofFn fun i => Vector.ofFn fun j => f i j⟩

@[simp] theorem get_ofFn (f : Fin n → Fin n → Bool) (i j : Fin n) :
    (ofFn f).get i j = f i j := by
  simp [get, ofFn]

def toProp (r : Relation n) : Fin n → Fin n → Prop := fun i j => r.get i j = true

@[simp] theorem get_toProp (r : Relation n) (i j : Fin n) :
    r.toProp i j = r.get i j := by
  simp [toProp]

/-! Constructors -/
def new_iden : Relation n :=
  ofFn fun i j => i == j

@[simp] theorem get_new_iden (i j : Fin n):
    new_iden.get i j = (i == j) := by simp [new_iden]

def new_empty (n : Nat) : Relation n :=
  ofFn fun _ _ => false

def plusStep (r : Relation n) (k : Fin n) : Relation n :=
  ofFn fun i j => r.get i j || (r.get i k && r.get k j)

@[simp] theorem get_plusStep (r : Relation n) (k i j : Fin n) :
    (plusStep r k).get i j = (r.get i j || (r.get i k && r.get k j)) := by simp [plusStep]

def plus (r : Relation n) : Relation n :=
  (List.finRange n).foldl plusStep r

/-! Predicates -/
def empty (r : Relation n) : Bool :=
  (List.finRange n).all fun i =>
    (List.finRange n).all fun j =>
      !r.get i j

@[simp] theorem empty_eq_true (r : Relation n) :
    r.empty = true ↔ ∀ i j, r.get i j = false := by
  simp only [empty, List.all_eq_true, List.mem_finRange, true_implies]
  apply forall_congr'; intro i; apply forall_congr'; intro j
  cases r.get i j <;> simp

def transitive (r : Relation n) : Bool :=
  (List.finRange n).all fun i =>
    (List.finRange n).all fun j =>
      (List.finRange n).all fun k =>
        !(r.get i k && r.get k j) || r.get i j

@[simp] theorem transitive_eq_true (r : Relation n) :
    r.transitive = true ↔ ∀ i j k, r.get i k = true → r.get k j = true → r.get i j = true := by
  simp only [transitive, List.all_eq_true, List.mem_finRange, true_implies]
  apply forall_congr'; intro i; apply forall_congr'; intro j; apply forall_congr'; intro k
  cases r.get i j <;> simp
  cases r.get i k <;> simp

def allEdges (r : Relation n) (p : Fin n → Fin n → Bool) : Bool :=
  (List.finRange n).all fun i =>
    (List.finRange n).all fun j =>
      !(r.get i j) || p i j

@[simp] theorem allEdges_eq_true (r : Relation n) (p : Fin n → Fin n → Bool) :
    r.allEdges p = true ↔ ∀ i j, r.get i j = true → p i j = true := by
  simp only [allEdges, List.all_eq_true, List.mem_finRange, true_implies]
  apply forall_congr'; intro i; apply forall_congr'; intro j
  cases r.get i j <;> simp

def Irreflexive {α : Type} (r : α → α → Prop) : Prop :=
  ∀ a, ¬ r a a

def irreflexive (r : Relation n) : Bool :=
  (List.finRange n).all fun i => !r.get i i

@[simp] theorem irreflexive_eq_true (r : Relation n) :
    r.irreflexive = true ↔ ∀ i, r.get i i = false := by
  simp [irreflexive, List.all_eq_true]

def Acyclic {α : Type} (r : α → α → Prop) : Prop :=
  Irreflexive (TransGen r)

def acyclic (r : Relation n) : Bool :=
  irreflexive (plus r)

@[simp] theorem acyclic_eq_true (r : Relation n) :
    r.acyclic = true ↔ ∀ i, ¬ Relation.TransGen r.toProp i i := by sorry

def subset (r s : Relation n) : Bool :=
  r.allEdges fun i j => s.get i j

@[simp] theorem subset_eq_true (r s : Relation n) :
    r.subset s = true ↔ ∀ i j, r.get i j = true → s.get i j = true := by
  simp [subset]

/-! Operations -/
def Union {α : Type} (r s : α → α → Prop) : α → α → Prop :=
  fun a b => r a b ∨ s a b

def union (r s : Relation n) : Relation n :=
  ofFn fun i j => r.get i j || s.get i j

@[simp] theorem get_union (r s : Relation n) (i j : Fin n) :
    (union r s).get i j = (r.get i j || s.get i j) := by
  simp [union]

theorem union_iff_eq_Union (r s : Relation n) (i j : Fin n) :
    (r.union s).get i j = true ↔ Union r.toProp s.toProp i j := by
  constructor
  · intro h
    simp [union] at h
    exact h
  · intro h
    simp [union]
    exact h

theorem union_toProp_eq_Union (r s : Relation n) :
    (r.union s).toProp = Union r.toProp s.toProp := by
  funext i j; exact propext (union_iff_eq_Union r s i j)

def Intersect {α : Type} (r s : α → α → Prop) : α → α → Prop :=
  fun a b => r a b ∧ s a b

def intersect (r s : Relation n) : Relation n :=
  ofFn fun i j => r.get i j && s.get i j

@[simp] theorem get_intersect (r s : Relation n) (i j : Fin n) :
    (r.intersect s).get i j = (r.get i j && s.get i j) := by
  simp [intersect]

theorem intersect_iff_eq_Intersect (r s : Relation n) (i j : Fin n) :
    (r.intersect s).get i j = true ↔ Intersect r.toProp s.toProp i j := by
  constructor
  · intro h
    simp [intersect] at h
    exact h
  · intro h
    simp [intersect]
    exact h

theorem intersect_toProp_eq_Intersect (r s : Relation n) :
    (r.intersect s).toProp = Intersect r.toProp s.toProp := by
  funext i j; exact propext (intersect_iff_eq_Intersect r s i j)

def Comp {α : Type} (r s : α → α → Prop) : α → α → Prop :=
  fun a c => ∃ b, r a b ∧ s b c

def comp (r s : Relation n) : Relation n :=
  ofFn fun i j =>
    (List.finRange n).any fun k =>
      r.get i k && s.get k j

@[simp] theorem comp_eq_true (r s : Relation n) (i j : Fin n) :
    (r.comp s).get i j = true ↔ ∃ k, r.get i k = true ∧ s.get k j = true := by
  simp [comp, List.any_eq_true]

@[simp] theorem comp_eq_false (r s : Relation n) (i j : Fin n) :
    (r.comp s).get i j = false ↔ ∀ k, r.get i k = true → s.get k j = false := by
  rw [← Bool.not_eq_true, comp_eq_true]
  simp

theorem comp_iff_eq_Comp (r s : Relation n) (i j : Fin n) :
    (comp r s).get i j = true ↔ Comp r.toProp s.toProp i j := by
  constructor
  · intro h
    simp [comp] at h
    exact h
  · intro h
    simp [comp]
    exact h

theorem comp_toProp_eq_Comp (r s : Relation n) :
    (r.comp s).toProp = Comp r.toProp s.toProp := by
  funext i j; exact propext (comp_iff_eq_Comp r s i j)

def domRestrict (r : Relation n) (p : Fin n → Bool) : Relation n :=
  ofFn fun i j => r.get i j && p i

@[simp] theorem get_domRestrict (r : Relation n) (p : Fin n → Bool) (i j : Fin n) :
    (r.domRestrict p).get i j = (r.get i j && p i) := by
  simp [domRestrict]

def rngRestrict (r : Relation n) (p : Fin n → Bool) : Relation n :=
  ofFn fun i j => r.get i j && p j

@[simp] theorem get_rngRestrict (r : Relation n) (p : Fin n → Bool) (i j : Fin n) :
    (r.rngRestrict p).get i j = (r.get i j && p j) := by
  simp [rngRestrict]

def filter (r : Relation n) (p : Fin n → Fin n → Bool) : Relation n :=
  ofFn fun i j => r.get i j && p i j

@[simp] theorem get_filter (r : Relation n) (p : Fin n → Fin n → Bool) (i j : Fin n) :
    (filter r p).get i j = (r.get i j && p i j) := by
  simp [filter]

def Opt {α : Type} (r : α → α → Prop) : α → α → Prop :=
  fun a b => a = b ∨ r a b

def opt (r : Relation n) :=
  ofFn fun i j => i == j || r.get i j

@[simp] theorem get_opt (r : Relation n) (i j : Fin n) :
    (r.opt).get i j = (i == j || r.get i j) := by
  simp [opt]

theorem opt_iff_eq_Opt (r : Relation n) (i j : Fin n) :
    (opt r).get i j = true ↔ Opt r.toProp i j := by
  constructor
  · intro h
    simp [opt] at h
    exact h
  · intro h
    simp [opt]
    exact h

theorem opt_to_Prop_eq_Opt (r : Relation n) :
    (r.opt).toProp = Opt r.toProp := by
  funext i j; exact propext (opt_iff_eq_Opt r i j)

/-! Utilities -/
def addEdge (r : Relation n) (i j : Fin n) : Relation n :=
  r.union (ofFn fun i₁ j₁ => i₁ == i && j₁ == j)

/-! Transitive Closure -/
theorem foldl_plusStep_sound (r : Relation n) :
    ∀ (l : List (Fin n)) (acc : Relation n),
      (∀ i j, acc.get i j = true → TransGen r.toProp i j) →
      ∀ i j, (l.foldl plusStep acc).get i j = true → TransGen r.toProp i j := by
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons k l ih =>
    intro acc h
    apply ih
    intro i j hij
    simp only [get_plusStep, Bool.or_eq_true, Bool.and_eq_true] at hij
    rcases hij with hij | ⟨hik, hkj⟩
    · exact h i j hij
    · exact TransGen.trans (h i k hik) (h k j hkj)

theorem plus_sound (r : Relation n) (i j : Fin n) (h : (plus r).get i j = true) :
    TransGen r.toProp i j :=
  foldl_plusStep_sound r _ r (fun _ _ hij => .single hij) i j h

inductive PathVia (r : α → α → Prop) (P : α → Prop) (a : α) : α → Prop
  | single {b : α} : r a b → PathVia r P a b
  | tail {b c : α} : PathVia r P a b → P b → r b c → PathVia r P a c

namespace PathVia

variable {α : Type} {r : α → α → Prop} {P Q : α → Prop} {a c : α}

theorem mono (h : PathVia r P a c) (hPQ : ∀ x, P x → Q x) : PathVia r Q a c := by
  induction h with
  | single hab => exact .single hab
  | tail _ hb hbc ih => exact .tail ih (hPQ _ hb) hbc

theorem no_intermediates (h : PathVia r (fun _ => False) a c) : r a c := by
  cases h with
  | single hac => exact hac
  | tail _ hb _ => exact hb.elim

theorem of_transGen (h : TransGen r a c) (hQ : ∀ x, Q x) : PathVia r Q a c := by
  induction h with
  | single hab => exact .single hab
  | tail _ hbc ih => exact .tail ih (hQ _) hbc

theorem split {k : α} (h : PathVia r (fun x => P x ∨ x = k) a c) :
    PathVia r P a c ∨ (PathVia r P a k ∧ PathVia r P k c) := by
  induction h with
  | single hab => exact .inl (.single hab)
  | tail _ hb hbc ih =>
    rcases hb with hb | rfl
    · rcases ih with hab | ⟨h₁, h₂⟩
      · exact .inl (.tail hab hb hbc)
      · exact .inr ⟨h₁, .tail h₂ hb hbc⟩
    · rcases ih with hab | ⟨h₁, _⟩
      · exact .inr ⟨hab, .single hbc⟩
      · exact .inr ⟨h₁, .single hbc⟩

end PathVia

theorem plusStep_complete (r acc : Relation n) (P : Fin n → Prop) (k : Fin n)
    (h : ∀ i j, PathVia r.toProp P i j → acc.get i j = true) :
    ∀ i j, PathVia r.toProp (fun x => P x ∨ x = k) i j → (plusStep acc k).get i j = true := by
  intro i j hp
  simp only [get_plusStep, Bool.or_eq_true, Bool.and_eq_true]
  rcases hp.split with h' | ⟨h₁, h₂⟩
  · exact .inl (h i j h')
  · exact .inr ⟨h i k h₁, h k j h₂⟩

theorem foldl_plusStep_complete (r : Relation n) :
    ∀ (l : List (Fin n)) (acc : Relation n) (P : Fin n → Prop),
      (∀ i j, PathVia r.toProp P i j → acc.get i j = true) →
      ∀ i j, PathVia r.toProp (fun x => P x ∨ x ∈ l) i j → (l.foldl plusStep acc).get i j = true := by
  intro l
  induction l with
  | nil =>
    intro acc P h i j hp
    apply h i j
    apply hp.mono
    intro x hx
    rcases hx with hx | hx
    · exact hx
    · simp at hx
  | cons k l ih =>
    intro acc P h i j hp
    simp only [List.foldl_cons]
    apply ih (plusStep acc k) (fun x => P x ∨ x = k) (plusStep_complete r acc P k h)
    apply hp.mono
    intro x hx
    rcases hx with hx | hx
    · exact .inl (.inl hx)
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact .inl (.inr rfl)
      · exact .inr hx

theorem mem_finRange (i : Fin n) : i ∈ List.finRange n := by
  simp [List.finRange, List.mem_ofFn]

theorem plus_complete (r : Relation n) (i j : Fin n) (h : TransGen r.toProp i j) :
    (plus r).get i j = true := by
  apply foldl_plusStep_complete r (List.finRange n) r (fun _ => False)
  · intro i j hp
    exact hp.no_intermediates
  · exact PathVia.of_transGen h (fun x => .inr (mem_finRange x))

theorem plus_iff_eq_TransGen (r : Relation n) (i j : Fin n) :
    (plus r).get i j = true ↔ TransGen r.toProp i j := by
  constructor
  · intro h
    exact plus_sound r i j h
  · intro h
    exact plus_complete r i j h

inductive Star {α : Type} (r : α → α → Prop) (a : α) : α → Prop
  | refl : Star r a a
  | tail {b c : α} : Star r a b → r b c → Star r a c

namespace Star

variable {α : Type} {r : α → α → Prop} {a b c : α}

theorem single (h : r a b) : Star r a b := .tail .refl h

theorem trans (h₁ : Star r a b) (h₂ : Star r b c) : Star r a c := by
  induction h₂ with
  | refl => exact h₁
  | tail _ hbc ih => exact .tail ih hbc

theorem head (h₁ : r a b) (h₂ : Star r b c) : Star r a c := (single h₁).trans h₂

theorem iff_eq_Opt_Plus : Star r a b ↔ Opt (TransGen r) a b := by
  constructor
  · intro h
    induction h with
    | refl => simp [Opt]
    | tail _ hbc ih =>
      simp [Opt]
      simp [Opt] at ih
      rcases ih with rfl | hab
      · exact .inr (.single hbc)
      · exact .inr (.tail hab hbc)
  · intro h
    simp [Opt] at h
    rcases h with rfl | h
    · exact .refl
    · induction h with
      | single hab => exact single hab
      | tail _ hbc ih => exact .tail ih hbc

end Star

def star (r : Relation n) : Relation n :=
  opt (plus r)

theorem star_iff_eq_Star (r : Relation n) (i j : Fin n) :
    (star r).get i j = true ↔ Star r.toProp i j := by
  rw [star, opt_iff_eq_Opt, Star.iff_eq_Opt_Plus]
  simp only [Opt, toProp, plus_iff_eq_TransGen]

theorem star_toProp_eq_Star (r : Relation n) :
    (star r).toProp = Star r.toProp := by
  funext i j; exact propext (star_iff_eq_Star r i j)

end Relation
