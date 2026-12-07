import PTXMemoryConsistencyModel.Event
import PTXMemoryConsistencyModel.Relation

namespace PTX

variable {n : Nat}

structure Execution n where
  events : Vector Event n
  po : Relation n
  poLoc : Relation n
  rmw : Relation n
  dep : Relation n
  syncBarrier : Relation n
  ms : Relation n
  patternRel : Relation n
  patternAcq : Relation n
  rf : Relation n
  co : Relation n
  sc : Relation n
  fr : Relation n
  obs : Relation n
  sw : Relation n
  causeBase : Relation n
  cause : Relation n

/-! Static Relations -/
def po (E : Vector Event n) : Relation n :=
  let e : Fin n → Event := fun i => E[i]
  Relation.ofFn fun x y => (e x).tid == (e y).tid && x.val < y.val

def WellFormedPo (po : Relation n) : Prop :=
    ∀ x y z, po.get x z = true → po.get z y = true → po.get x y = true

theorem po_sound {E : Vector Event n} {po : Relation n} (hpo : po = PTX.po E) : WellFormedPo po := by
  unfold WellFormedPo
  intro x y z hxz hzy
  rw [hpo] at hxz hzy
  unfold PTX.po at hxz hzy
  simp at hxz hzy
  obtain ⟨heq, hlt⟩ := hxz
  obtain ⟨heq', hlt'⟩ := hzy
  rw [heq'] at heq
  have hlt'' : x < y := Fin.lt_trans hlt hlt'
  rw [hpo]
  unfold PTX.po
  simp
  exact ⟨heq, hlt''⟩

def poLoc (E : Vector Event n) (po : Relation n) : Relation n :=
  let e : Fin n → Event := fun i => E[i]
  po.filter fun x y => (e x).overlap (e y)

def rmw (isRMWRead : Fin n → Bool) : Relation n :=
  Relation.ofFn fun r w => isRMWRead r && r.val + 1 == w.val

def dep (E : Vector Event n) (po rmw : Relation n) : Relation n :=
  let e : Fin n → Event := fun i => E[i]
  Relation.ofFn fun r w =>
    match (e r), (e w) with
    | ⟨_, .read _ r₁ _⟩, ⟨_, .write _ _ (.reg r₂)⟩ =>
      let anyIntermediate := (List.finRange n).any fun k =>
        (po.get r k && po.get k w) && (!rmw.get k w) && (e k).readDst? == some r₂
      (po.get r w) && (r₁ == r₂) && (!rmw.get r w) && !anyIntermediate
    | _, _ => false

def syncBarrier (E : Vector Event n) : Relation n :=
  let e : Fin n → Event := fun i => E[i]
  Relation.ofFn fun b₁ b₂ =>
    ((e b₁).isBarArrive) && (e b₂).isBarWait
      && ((e b₁).barId? == (e b₂).barId?)
      && ((e b₁).tid != (e b₂).tid)
      && (Scope.includes .cta (e b₁).tid (e b₂).tid)

def ms (E : Vector Event n) (po : Relation n) : Relation n :=
  let e : Fin n → Event := fun i => E[i]
  Relation.ofFn fun x y =>
    let poRelated := po.get x y || po.get y x
    let scope := (e x).isStrong && (e y).isStrong && (e x).mutuallyScoped (e y)
    let overlap := !((e x).isMemory && (e y).isMemory) || (e x).overlap (e y)
    (x != y) && ((poRelated || scope) && overlap)

def WellFormedMs (ms : Relation n) : Prop :=
    ∀ x y, ms.get x y → x ≠ y ∧ ms.get y x

theorem ms_sound {E : Vector Event n} {po ms : Relation n} (hms : ms = PTX.ms E po) : WellFormedMs ms := by
  unfold WellFormedMs
  intro x y hxy
  rw [hms] at hxy
  unfold PTX.ms at hxy
  simp at hxy
  obtain ⟨hirr, ⟨h1, h2⟩⟩ := hxy
  constructor
  · exact hirr
  · rw [hms]
    unfold PTX.ms
    simp
    constructor
    · exact Ne.symm hirr
    · constructor
      · rcases h1 with (hxy | hyx) | h3
        · exact .inl (.inr hxy)
        · exact .inl (.inl hyx)
        · obtain ⟨⟨hx, hy⟩ , hscope⟩ := h3
          right
          exact ⟨⟨hy, hx⟩, Event.mutuallyScoped_symm hscope⟩
      · rcases h2 with ⟨hx | hy⟩ | ho
        · exact .inl (.inr hx)
        · exact .inl (.inl hy)
        · exact .inr (Event.overlap_symm ho)

inductive PatternRel (po poLoc : Fin n → Fin n → Prop) (isReleaseWrite isReleaseFence isStrongWrite : Fin n → Prop) : Fin n → Fin n → Prop
  | merge {x : Fin n} : isReleaseWrite x → PatternRel po poLoc isReleaseWrite isReleaseFence isStrongWrite x x
  | split {x y : Fin n} : isReleaseWrite x → poLoc x y → isStrongWrite y → PatternRel po poLoc isReleaseWrite isReleaseFence isStrongWrite x y
  | fence {x y : Fin n} : isReleaseFence x → po x y → isStrongWrite y → PatternRel po poLoc isReleaseWrite isReleaseFence isStrongWrite x y

def patternRel (E : Vector Event n) (po poLoc : Relation n) : Relation n :=
  let e : Fin n → Event := fun i => E[i]
  let merge := (Relation.iden).domRestrict (fun x => (e x).isReleaseWrite)
  let split := (poLoc.domRestrict (fun x => (e x).isReleaseWrite)).rngRestrict (fun y => (e y).isWrite && (e y).isStrong)
  let fence := (po.domRestrict (fun x => (e x).isReleaseFence)).rngRestrict (fun y => (e y).isWrite && (e y).isStrong)
  (merge.union split).union fence

theorem patternRel_iff_eq_PatternRel (E : Vector Event n) (po poLoc : Relation n) (x y : Fin n) :
    (patternRel E po poLoc).get x y = true ↔ PatternRel po.toProp poLoc.toProp
        (fun w => E[w].isReleaseWrite = true) (fun f => E[f].isReleaseFence = true)
            (fun w => E[w].isWrite = true ∧ E[w].isStrong = true) x y := by
  constructor
  · intro h
    unfold patternRel at h
    simp at h
    rw [← Fin.getElem_fin, ← Fin.getElem_fin] at h
    simp only [or_assoc] at h
    rcases h with h1 | h2 | h3
    · obtain ⟨rfl, hRWx⟩ := h1
      exact .merge hRWx
    · simp only [and_assoc] at h2
      obtain ⟨hpoLoc, hRWx, hWy, hSy⟩ := h2
      exact .split hRWx hpoLoc ⟨hWy, hSy⟩
    · simp only [and_assoc] at h3
      obtain ⟨hpo, hRFx, hWy, hSy⟩ := h3
      exact .fence hRFx hpo ⟨hWy, hSy⟩
  · intro h
    unfold patternRel
    simp
    induction h with
    | merge hRWx =>
      left
      left
      exact ⟨rfl, hRWx⟩
    | split hRWx hpoLoc hWSy =>
      left
      right
      exact ⟨⟨hpoLoc, hRWx⟩, hWSy⟩
    | fence hRFx hpo hWSy =>
      right
      exact ⟨⟨hpo, hRFx⟩, hWSy⟩

inductive PatternAcq (po poLoc : Fin n → Fin n → Prop) (isAcquireRead isAcquireFence isStrongRead : Fin n → Prop) : Fin n → Fin n → Prop
  | merge {x : Fin n} : isAcquireRead x → PatternAcq po poLoc isAcquireRead isAcquireFence isStrongRead x x
  | split {x y : Fin n} : isStrongRead x → poLoc x y → isAcquireRead y → PatternAcq po poLoc isAcquireRead isAcquireFence isStrongRead x y
  | fence {x y : Fin n} : isStrongRead x → po x y → isAcquireFence y → PatternAcq po poLoc isAcquireRead isAcquireFence isStrongRead x y

def patternAcq (E : Vector Event n) (po poLoc : Relation n) : Relation n :=
  let e : Fin n → Event := fun i => E[i]
  let merge := (Relation.iden).domRestrict (fun x => (e x).isAcquireRead)
  let split := (poLoc.domRestrict (fun x => (e x).isRead && (e x).isStrong)).rngRestrict (fun y => (e y).isAcquireRead)
  let fence := (po.domRestrict (fun x => (e x).isRead && (e x).isStrong)).rngRestrict (fun y => (e y).isAcquireFence)
  (merge.union split).union fence

theorem patternAcq_iff_eq_PatternAcq (E : Vector Event n) (po poLoc : Relation n) (x y : Fin n) :
    (patternAcq E po poLoc).get x y = true ↔ PatternAcq po.toProp poLoc.toProp
      (fun r => E[r].isAcquireRead = true) (fun f => E[f].isAcquireFence = true)
        (fun r => E[r].isRead = true ∧ E[r].isStrong = true) x y := by
  constructor
  · intro h
    unfold patternAcq at h
    simp at h
    rw [← Fin.getElem_fin, ← Fin.getElem_fin] at h
    simp only [or_assoc] at h
    rcases h with h1 | h2 | h3
    · obtain ⟨rfl, hARx⟩ := h1
      exact .merge hARx
    · simp only [and_assoc] at h2
      obtain ⟨hpoLoc, hRx, hSx, hARy⟩ := h2
      exact .split ⟨hRx, hSx⟩ hpoLoc hARy
    · simp only [and_assoc] at h3
      obtain ⟨hpoLoc, hRx, hSx, hAFy⟩ := h3
      exact .fence ⟨hRx, hSx⟩ hpoLoc hAFy
  · intro h
    unfold patternAcq
    simp
    rw [← Fin.getElem_fin, ← Fin.getElem_fin]
    induction h with
    | merge hARx =>
      left
      left
      exact ⟨rfl, hARx⟩
    | split hRSx hpo hARy =>
      left
      right
      exact ⟨⟨hpo, hRSx⟩, hARy⟩
    | fence hRSx hpo hAFy =>
      right
      exact ⟨⟨hpo, hRSx⟩, hAFy⟩

/-! Witness Relations -/
def enumerateRf (E : Vector Event n) : List (Relation n) :=
  let e : Fin n → Event := fun i => E[i]
  let reads : List (Fin n) :=
    (List.finRange n).filterMap fun r =>
      if (e r).isRead then some r else none
  let rfSources : List (Fin n × (List (Option (Fin n)))) :=
    reads.map fun r =>
      let candidateWrites : List (Fin n) :=
        (List.finRange n).filter fun w =>
          (e w).isWrite && (e w).overlap (e r)
      (r, none :: candidateWrites.map Option.some)
  rfSources.foldl (init := [Relation.empty n]) fun acc (r, ws) =>
    acc.flatMap fun rel =>
      ws.map fun w =>
        match w with
        | none => rel
        | some w' => rel.addEdge w' r

def WellFormedRf (E : Vector Event n) (rf : Relation n) : Prop :=
  ∀ (w r), rf.get w r = true →
    E[w].isWrite = true ∧ E[r].isRead = true ∧ E[w].overlap E[r] = true ∧ ∀ w', w' ≠ w → rf.get w' r = false

def wellFormedRf (E : Vector Event n) (rf : Relation n) : Bool :=
  let e : Fin n → Event := fun i => E[i]
  rf.allEdges fun w r =>
    (e w).isWrite && (e r).isRead && (e w).overlap (e r) &&
      (List.finRange n).all fun w' =>
        w' == w || !rf.get w' r

theorem wellFormedRf_iff_eq_WellFormedRf {E : Vector Event n} {rf : Relation n} :
    wellFormedRf E rf = true ↔ WellFormedRf E rf := by
  constructor
  · intro h
    unfold wellFormedRf at h
    simp at h
    unfold WellFormedRf
    intro w r hrf
    specialize h w r hrf
    rw [← Fin.getElem_fin, ← Fin.getElem_fin] at h
    simp only [and_assoc, Decidable.or_iff_not_imp_left] at h
    obtain ⟨hWw, hRr, hOwr, hUniq⟩ := h
    exact ⟨hWw, hRr, hOwr, hUniq⟩
  · intro h
    unfold WellFormedRf at h
    unfold wellFormedRf
    simp
    intro w r hrf
    rw [← Fin.getElem_fin, ← Fin.getElem_fin]
    simp only [and_assoc, Decidable.or_iff_not_imp_left]
    obtain ⟨hWw, hRr, hOwr, hUniq⟩ := h w r hrf
    exact ⟨hWw, hRr, hOwr, hUniq⟩

theorem enumerateRf_sound {E: Vector Event n} {rf : Relation n} (hrf : rf ∈ enumerateRf E) :
    WellFormedRf E rf := by sorry

def enumerateCo (E : Vector Event n) (ms : Relation n) : List (Relation n) :=
  let e : Fin n → Event := fun i => E[i]
  let addrs : List Addr :=
    ((List.finRange n).filterMap fun i =>
      if (e i).isWrite then (e i).addr? else none).eraseDups
  let overlappingWrites : List (List (Fin n)) :=
    addrs.map fun a =>
      (List.finRange n).filterMap fun i =>
        if (e i).isWrite && (e i).addr? == some a then some i else none
  let pairs : List (List (Fin n × Fin n)) :=
    overlappingWrites.map fun ws =>
      ws.zipIdx.flatMap fun (w, idx) =>
      (ws.drop (idx + 1)).map fun w' =>
        (w, w')
  let msMw : List ((List (Fin n × Fin n)) × (List (Fin n × Fin n))) :=
    pairs.map fun ws =>
      ws.partition fun (w₁, w₂) =>
        ms.get w₁ w₂
  let relations : List (List (Relation n)) :=
    msMw.map fun (ms, mw) =>
      let rs := ms.foldl (init := [Relation.empty n]) fun acc (w₁, w₂) =>
        acc.flatMap fun r =>
          [r.addEdge w₁ w₂, r.addEdge w₂ w₁]
      let rs := mw.foldl (init := rs) fun acc (w₁, w₂) =>
        acc.flatMap fun r =>
          [r, r.addEdge w₁ w₂, r.addEdge w₂ w₁]
      rs.filter fun r => r.irreflexive && r.transitive
  relations.foldl (init := [Relation.empty n]) fun acc rs =>
    acc.flatMap fun rel =>
      rs.map fun r => rel.union r

def WellFormedCo (E : Vector Event n) (co ms : Relation n) : Prop :=
  (∀ w₁ w₂, co.get w₁ w₂ = true →
      E[w₁].isWrite = true ∧ E[w₂].isWrite = true ∧ E[w₁].overlap E[w₂] = true) ∧
  co.irreflexive = true ∧ co.transitive = true ∧
  (∀ w₁ w₂, w₁ ≠ w₂ → E[w₁].isWrite = true → E[w₂].isWrite = true → E[w₁].overlap E[w₂] = true → ms.get w₁ w₂ = true →
      co.get w₁ w₂ = true ∨ co.get w₂ w₁ = true)

def wellFormedCo (E : Vector Event n) (co ms : Relation n) : Bool :=
  let e : Fin n → Event := fun i => E[i]
  let writeToWriteOverlap := Relation.allEdges co
    fun i j => (e i).isWrite && (e j).isWrite && (e i).overlap (e j)
  let everyMorallyStrongPair :=
    (List.finRange n).all fun i =>
      (List.finRange n).all fun j =>
        !((e i).isWrite && (e j).isWrite && (e i).overlap (e j) && ms.get i j) || co.get i j || co.get j i
  writeToWriteOverlap && co.irreflexive && co.transitive && everyMorallyStrongPair

theorem wellFormedCo_iff_eq_WellFormedCo {E : Vector Event n} {co ms : Relation n} :
    wellFormedCo E co ms = true ↔ WellFormedCo E co ms := by sorry

theorem enumerateCo_sound {E : Vector Event n} {co ms : Relation n} (hco : co ∈ enumerateCo E ms) :
    WellFormedCo E co ms := by sorry

def enumerateSc (E : Vector Event n) (ms : Relation n) : List (Relation n) :=
  let e : Fin n → Event := fun i => E[i]
  let fences : List (Fin n) :=
    (List.finRange n).filterMap fun f =>
      if (e f).isFenceSc then some f else none
  let msFences : List (Fin n × Fin n) :=
    fences.zipIdx.flatMap fun (f, idx) =>
      (fences.drop (idx + 1)).filterMap fun f' =>
        if ms.get f f' then some (f, f') else none
  msFences.foldl (init := [Relation.empty n]) fun acc (f, f') =>
    let acc' := acc.flatMap fun rel =>
      [rel.addEdge f f', rel.addEdge f' f]
    acc'.filter fun rel => rel.acyclic

def WellFormedSc (E : Vector Event n) (sc ms : Relation n) : Prop :=
  (∀ f f', sc.get f f' = true →
      E[f].isFenceSc = true ∧ E[f'].isFenceSc = true ∧ ms.get f f' = true) ∧
  (∀ f f', f ≠ f' → E[f].isFenceSc = true → E[f'].isFenceSc = true → ms.get f f' = true →
      sc.get f f' = true ∨ sc.get f' f = true) ∧
  sc.acyclic = true

def wellFormedSc (E : Vector Event n) (sc ms : Relation n) : Bool :=
  let e : Fin n → Event := fun i => E[i]
  let msFenceToFence :=
    sc.allEdges fun f f' =>
      (e f).isFenceSc && (e f').isFenceSc && ms.get f f'
  let everyMsPair :=
    (List.finRange n).all fun f =>
      (List.finRange n).all fun f' =>
        !((f != f') && (e f).isFenceSc && (e f').isFenceSc && ms.get f f') || sc.get f f' || sc.get f' f
  msFenceToFence && everyMsPair && sc.acyclic

theorem wellFormedSc_iff_eq_WellFormedSc {E: Vector Event n} {sc ms : Relation n} :
    wellFormedSc E sc ms = true ↔ WellFormedSc E sc ms := by
  constructor
  · intro h
    unfold wellFormedSc at h
    simp at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    unfold WellFormedSc
    constructor
    · intro f f' hsc
      specialize h1 f f' hsc
      rw [← Fin.getElem_fin, ← Fin.getElem_fin, and_assoc] at h1
      exact h1
    · constructor
      · intro f f' hneq hFf hFf' hms
        specialize h2 f f'
        rw [← Fin.getElem_fin, ← Fin.getElem_fin, or_assoc, or_assoc, or_assoc, or_assoc,
            ← Bool.not_eq_true, ← Bool.not_eq_true, ← Bool.not_eq_true,
            ← Decidable.imp_iff_not_or, ← Decidable.imp_iff_not_or, ← Decidable.imp_iff_not_or,
            Decidable.or_iff_not_imp_left] at h2
        exact h2 hneq hFf hFf' hms
      · simp
        exact h3
  · intro h
    unfold WellFormedSc at h
    unfold wellFormedSc
    simp [and_assoc]
    obtain ⟨h1, ⟨h2, h3⟩⟩ := h
    constructor
    · intro f f' hsc
      rw [← Fin.getElem_fin, ← Fin.getElem_fin]
      exact h1 f f' hsc
    · constructor
      · intro f f'
        rw [← Fin.getElem_fin, ← Fin.getElem_fin, or_assoc, or_assoc, or_assoc, or_assoc,
            ← Bool.not_eq_true, ← Bool.not_eq_true, ← Bool.not_eq_true,
            ← Decidable.imp_iff_not_or, ← Decidable.imp_iff_not_or, ←
            Decidable.imp_iff_not_or, Decidable.or_iff_not_imp_left]
        exact h2 f f'
      · intro f
        simp at h3
        exact h3 f

theorem enumerateSc_sound {E: Vector Event n} {sc ms : Relation n} (hsc : sc ∈ enumerateSc E ms) (hWfMs : WellFormedMs ms) :
    WellFormedSc E sc ms := by sorry

/-! Derived Relations -/
inductive Fr (rf co doOverlap : Fin n → Fin n → Prop) (isRead isWrite : Fin n → Prop) : Fin n → Fin n → Prop
  | init {r w : Fin n} : (∀ w', ¬ rf w' r) → isRead r → isWrite w → doOverlap r w → Fr rf co doOverlap isRead isWrite r w
  | source {r w w' : Fin n} : rf w' r → isWrite w → doOverlap r w → co w' w → Fr rf co doOverlap isRead isWrite r w

def fr (E : Vector Event n) (rf co : Relation n) : Relation n :=
  let e : Fin n → Event := fun i => E[i]
  let source (r : Fin n) : Option (Fin n) :=
    (List.finRange n).find? fun w => rf.get w r
  Relation.ofFn fun r w =>
    (e r).isRead && (e w).isWrite && (e r).overlap (e w) &&
    match source r with
    | some w' => co.get w' w
    | none => true

theorem fr_iff_eq_Fr (E : Vector Event n) (rf co : Relation n) (hWf : WellFormedRf E rf) (r w : Fin n) :
    (fr E rf co).get r w = true ↔ Fr rf.toProp co.toProp (fun r w => E[r].overlap E[w] = true)
      (fun r => E[r].isRead = true) (fun w => E[w].isWrite = true) r w := by
  constructor
  · intro h
    unfold fr at h
    simp at h
    cases h1 : (List.finRange n).find? (fun w => rf.get w r) with
    | none =>
      rw [h1] at h
      simp at h
      rw [← Fin.getElem_fin, ← Fin.getElem_fin, and_assoc] at h
      obtain ⟨hRr, hWw, hOrw⟩ := h
      simp at h1
      exact .init (by simpa using h1) hRr hWw hOrw
    | some w' =>
      rw [h1] at h
      simp at h
      rw [← Fin.getElem_fin, ← Fin.getElem_fin, and_assoc, and_assoc] at h
      obtain ⟨hRr, hWw, hOrw, hco⟩ := h
      simp [List.find?_eq_some_iff_getElem] at h1
      obtain ⟨hrf, -⟩ := h1
      exact .source hrf hWw hOrw hco
  · intro h
    induction h with
    | init hnrf hRr hWw hOrw =>
      unfold fr
      simp
      have hnone : List.find? (fun w => rf.get w r) (List.finRange n) = none := by
        rw [List.find?_eq_none]
        intro x _
        exact hnrf x
      rw [hnone]
      simp
      rw [← Fin.getElem_fin, ← Fin.getElem_fin, and_assoc]
      exact ⟨hRr, hWw, hOrw⟩
    | @source w' hrf hWw hOrw hco =>
      obtain ⟨-, hRr, -, hUniq⟩ := hWf w' r hrf
      have hsome : List.find? (fun w => rf.get w r) (List.finRange n) = some w' := by
        cases h : List.find? (fun w => rf.get w r) (List.finRange n) with
        | none =>
          rw [List.find?_eq_none] at h
          exact absurd hrf (h w' (List.mem_finRange w'))
        | some w'' =>
          have hw'' := List.find?_some h
          by_cases heq : w'' = w'
          · rw [heq]
          · simp [hUniq w'' heq] at hw''
      unfold fr
      simp
      rw [hsome]
      simp
      rw [← Fin.getElem_fin, ← Fin.getElem_fin, and_assoc, and_assoc]
      exact ⟨hRr, hWw, hOrw, hco⟩

inductive Obs (ms rf rmw : Fin n → Fin n → Prop) : Fin n → Fin n → Prop
  | base {w r : Fin n} : ms w r ∧ rf w r → Obs ms rf rmw w r
  | step {w z₁ z₂ r : Fin n} : Obs ms rf rmw w z₁ → rmw z₁ z₂ → Obs ms rf rmw z₂ r → Obs ms rf rmw w r

def obs (ms rf rmw : Relation n) : Relation n :=
  let base := ms.intersect rf
  base.comp (rmw.comp base).star

theorem obs_iff_eq_Obs (ms rf rmw : Relation n) (w r : Fin n) :
    (obs ms rf rmw).get w r = true ↔ Obs ms.toProp rf.toProp rmw.toProp w r := by
  constructor
  · intro h
    unfold obs at h
    simp at h
    obtain ⟨z₁, h1, h2⟩ := h
    rw [Relation.star_iff_eq_Star, Relation.Star.iff_eq_Opt_Plus] at h2
    rcases h2 with h3 | h4
    · rw [h3] at h1
      exact .base h1
    · induction h4 with
      | @single r hsingle =>
        simp at hsingle
        obtain ⟨z₂, hrmw, hmsrf⟩ := hsingle
        exact .step (.base h1) hrmw (.base hmsrf)
      | @tail z₁' r _ h6 ih =>
        simp at h6
        obtain ⟨z₂, hrmw, hmsfr⟩ := h6
        exact .step ih hrmw (.base hmsfr)
  · intro h
    induction h with
    | @base w r hmsrf =>
      unfold obs
      simp
      exists r
      unfold Relation.star Relation.opt
      simp
      exact hmsrf
    | @step w z₁ z₂ r _ hrmw _ ih ih' =>
      unfold obs at ih ih'
      simp only [Relation.comp_eq_true, Relation.get_intersect, Bool.and_eq_true] at ih ih'
      obtain ⟨k, hk, hstar⟩ := ih
      obtain ⟨k', hk', hstar'⟩ := ih'
      rw [Relation.star_iff_eq_Star] at hstar hstar'
      have hstep : (rmw.comp (ms.intersect rf)).toProp z₁ k' := by
        simp only [Relation.toProp, Relation.comp_eq_true, Relation.get_intersect, Bool.and_eq_true]
        exact ⟨z₂, hrmw, hk'⟩
      unfold obs
      simp
      refine ⟨k, hk, ?_⟩
      rw [Relation.star_iff_eq_Star]
      exact (hstar.tail hstep).trans hstar'

inductive Sw (ms patternRel patternAcq obs syncBarrier sc : Fin n → Fin n → Prop) : Fin n → Fin n → Prop
  | releaseAcquire {x y w r : Fin n} : ms x y → patternRel x w → obs w r → patternAcq r y → Sw ms patternRel patternAcq obs syncBarrier sc x y
  | syncBarrier {x y : Fin n} : syncBarrier x y → Sw ms patternRel patternAcq obs syncBarrier sc x y
  | sc {x y : Fin n} : sc x y → Sw ms patternRel patternAcq obs syncBarrier sc x y

theorem Sw.iff_eq_Union_Intersect_Comp_Comp {x y : Fin n} {ms patternRel patternAcq obs syncBarrier sc : Fin n → Fin n → Prop} :
    Sw ms patternRel patternAcq obs syncBarrier sc x y ↔ Relation.Union (Relation.Union (Relation.Intersect ms (Relation.Comp (Relation.Comp patternRel obs) patternAcq)) syncBarrier) sc x y := by
  constructor
  · intro h
    cases h with
    | releaseAcquire hms hrel hobs hacq =>
      simp only [Relation.Union, Relation.Intersect, Relation.Comp]
      exact Or.inl (Or.inl ⟨hms, _, ⟨_, hrel, hobs⟩, hacq⟩)
    | syncBarrier h => exact Or.inl (Or.inr h)
    | sc h => exact Or.inr h
  · rintro ((⟨hms, _, ⟨_, hrel, hobs⟩, hacq⟩ | h ) | h)
    · exact .releaseAcquire hms hrel hobs hacq
    · exact .syncBarrier h
    · exact .sc h

def sw (ms patternRel obs patternAcq syncBarrier sc : Relation n) : Relation n :=
  let releaseAcquire := ms.intersect ((patternRel.comp obs).comp patternAcq)
  (releaseAcquire.union syncBarrier).union sc

theorem sw_iff_eq_Sw (ms patternRel obs patternAcq syncBarrier sc : Relation n) (x y : Fin n) :
    (sw ms patternRel obs patternAcq syncBarrier sc).get x y = true ↔
      Sw ms.toProp patternRel.toProp patternAcq.toProp obs.toProp syncBarrier.toProp sc.toProp x y := by
  constructor
  · intro h
    unfold sw at h
    simp at h
    rw [or_assoc] at h
    rcases h with hra | hsb | hsc
    · obtain ⟨hms, ⟨r, ⟨w, hrel, hobs⟩, hacq⟩⟩ := hra
      exact .releaseAcquire hms hrel hobs hacq
    · exact .syncBarrier hsb
    · exact .sc hsc
  · intro h
    induction h with
    | @releaseAcquire w r hms hrel hobs hacq =>
      unfold sw
      simp
      left
      left
      exact ⟨hms, ⟨r, ⟨w, hrel, hobs⟩, hacq⟩⟩
    | syncBarrier hsb =>
      unfold sw
      simp
      left
      right
      exact hsb
    | sc hsc =>
      unfold sw
      simp
      right
      exact hsc

inductive CauseBase (po sw : Fin n → Fin n → Prop) : Fin n → Fin n → Prop
  | sync {x y : Fin n} : sw x y → CauseBase po sw x y
  | head {x y z : Fin n} : po x z → CauseBase po sw z y → CauseBase po sw x y
  | tail {x y z : Fin n} : CauseBase po sw x z → po z y → CauseBase po sw x y
  | trans {x y z : Fin n} : CauseBase po sw x z → CauseBase po sw z y → CauseBase po sw x y

def causeBase (po sw : Relation n) : Relation n :=
  ((po.opt.comp sw).comp po.opt).plus

theorem causeBase_iff_eq_CauseBase (po sw : Relation n) (hWfPo : WellFormedPo po)
    (x y : Fin n) : (causeBase po sw).get x y = true ↔ CauseBase po.toProp sw.toProp x y := by
  constructor
  · intro h
    unfold causeBase at h
    rw [Relation.plus_iff_eq_TransGen] at h
    induction h with
    | @single y hcb =>
      simp at hcb
      obtain ⟨z, h1, h2⟩ := hcb
      rcases h1 with hsw | hHead
      · rcases h2 with rfl | hpo
        · exact .sync hsw
        · exact .tail (.sync hsw) hpo
      · obtain ⟨a, hpo, hsw⟩ := hHead
        rcases h2 with rfl | hpo'
        · exact .head hpo (.sync hsw)
        · exact .head hpo (.tail (.sync hsw) hpo')
    | @tail z y _ hcb ih =>
      simp at hcb
      obtain ⟨w, h1, h2⟩ := hcb
      rcases h1 with hsw | hHead
      · rcases h2 with rfl | hpo
        · exact .trans ih (.sync hsw)
        · exact .trans ih (.tail (.sync hsw) hpo)
      · obtain ⟨a, hpo, hsw⟩ := hHead
        rcases h2 with rfl | hpo'
        · exact .trans ih (.head hpo (.sync hsw))
        · exact .trans ih (.head hpo (.tail (.sync hsw) hpo'))
  · intro h
    induction h with
    | @sync x y hsw =>
      unfold causeBase
      rw [Relation.plus_iff_eq_TransGen]
      have hcb : ((po.opt.comp sw).comp po.opt).get x y = true := by
        simp
        exists y
        simp
        exact .inl hsw
      exact .single hcb
    | @head x y z hpoxz hcb ih =>
      unfold causeBase
      rw [Relation.plus_iff_eq_TransGen]
      unfold causeBase at ih
      rw [Relation.plus_iff_eq_TransGen] at ih
      clear hcb
      induction ih with
      | @single y hcb =>
        simp only [Relation.get_toProp, Relation.comp_eq_true] at hcb
        obtain ⟨k, ⟨k', hpozk', hsw⟩, hpoky⟩ := hcb
        have hpoxk' : po.opt.get x k' = true := by
          simp at hpozk'
          rcases hpozk' with rfl | hpozk'
          · simp
            exact .inr hpoxz
          · simp
            right
            simp only [Relation.get_toProp] at hpoxz
            exact hWfPo x k' z hpoxz hpozk'
        have hcbxy : ((po.opt.comp sw).comp po.opt).get x y = true := by
          simp only [Relation.comp_eq_true]
          exact ⟨k, ⟨k', hpoxk', hsw⟩, hpoky⟩
        exact .single hcbxy
      | @tail w y _ hwy ih =>
        exact .tail ih hwy
    | @tail x y z hcb hpozy ih =>
      unfold causeBase
      rw [Relation.plus_iff_eq_TransGen]
      unfold causeBase at ih
      rw [Relation.plus_iff_eq_TransGen] at ih
      clear hcb
      cases ih with
      | single hcb =>
        simp only [Relation.get_toProp, Relation.comp_eq_true] at hcb
        obtain ⟨k, ⟨k', hpoxk', hsw⟩, hpokz⟩ := hcb
        have hpoky : po.opt.get k y = true := by
          simp at hpokz
          rcases hpokz with rfl | hpokz
          · simp
            exact .inr hpozy
          · simp
            right
            simp only [Relation.get_toProp] at hpozy
            exact hWfPo k y z hpokz hpozy
        have hcb : ((po.opt.comp sw).comp po.opt).get x y = true := by
          simp only [Relation.comp_eq_true]
          exact ⟨k, ⟨k', hpoxk', hsw⟩, hpoky⟩
        exact .single hcb
      | @tail w _ hxw hwz =>
        simp only [Relation.get_toProp, Relation.comp_eq_true] at hwz
        obtain ⟨k, ⟨k', hpowk', hsw⟩, hpokz⟩ := hwz
        have hpoky : po.opt.get k y = true := by
          simp at hpokz
          rcases hpokz with rfl | hpokz
          · simp
            exact .inr hpozy
          · simp
            right
            simp only [Relation.get_toProp] at hpozy
            exact hWfPo k y z hpokz hpozy
        have hwy : ((po.opt.comp sw).comp po.opt).get w y = true := by
          simp only [Relation.comp_eq_true]
          exact ⟨k, ⟨k', hpowk', hsw⟩, hpoky⟩
        exact .tail hxw hwy
    | @trans x y z _ _ ih ih' =>
      unfold causeBase at ih ih'
      rw [Relation.plus_iff_eq_TransGen] at ih ih'
      unfold causeBase
      rw [Relation.plus_iff_eq_TransGen]
      exact .trans ih ih'

inductive Cause (causeBase obs poLoc : Fin n → Fin n → Prop) : Fin n → Fin n → Prop
  | base {x y : Fin n} : causeBase x y → Cause causeBase obs poLoc x y
  | obsBase {x y z : Fin n} : obs x z → causeBase z y → Cause causeBase obs poLoc x y
  | obsPoLoc {x y z : Fin n} : obs x z → poLoc z y → Cause causeBase obs poLoc x y

def cause (causeBase obs poLoc : Relation n) : Relation n :=
  causeBase.union (obs.comp (causeBase.union poLoc))

theorem cause_iff_eq_Cause (causeBase obs poLoc : Relation n) (x y : Fin n) :
    (cause causeBase obs poLoc).get x y = true ↔ Cause causeBase.toProp obs.toProp poLoc.toProp x y := by
  constructor
  · intro h
    unfold cause at h
    simp at h
    rcases h with h1 | h2
    · exact .base h1
    · obtain ⟨z, hobs, h3⟩ := h2
      rcases h3 with hcb | hpoLoc
      · exact .obsBase hobs hcb
      · exact .obsPoLoc hobs hpoLoc
  · intro h
    induction h with
    | base hcb =>
      unfold cause
      simp
      left
      exact hcb
    | @obsBase z hobs hcb =>
      unfold cause
      simp
      right
      exact ⟨z, hobs, (.inl hcb)⟩
    | @obsPoLoc z hobs hpoLoc =>
      unfold cause
      simp
      right
      exact ⟨z, hobs, (.inr hpoLoc)⟩

def enumerate (P : WFProgram) : List (Execution P.size) :=
  let events : Vector Event P.size := ⟨P.events.toArray, by simp [Program.size]⟩
  let isRMWRead : Vector Bool P.size := ⟨P.isRMWRead.toArray, by simp [Program.size, Program.isRMWRead_length]⟩
  let po := po events
  let poLoc := poLoc events po
  let rmw := rmw (fun i => isRMWRead[i])
  let dep := dep events po rmw
  let syncBarrier := syncBarrier events
  let ms := ms events po
  let patternRel := patternRel events po poLoc
  let patternAcq := patternAcq events po poLoc
  let rfs := enumerateRf events
  let cos := enumerateCo events ms
  let scs := enumerateSc events ms
  rfs.flatMap fun rf =>
    let obs := obs ms rf rmw
    scs.flatMap fun sc =>
      let sw := sw ms patternRel obs patternAcq syncBarrier sc
      let causeBase := causeBase po sw
      let cause := cause causeBase obs poLoc
      cos.map fun co =>
        let fr := fr events rf co
        {events, po, poLoc, rmw, dep, syncBarrier, ms, patternRel, patternAcq, rf, co, sc, fr, obs, sw, causeBase, cause}

namespace Execution

variable (X: Execution n)

def isWrite : Fin n → Bool := fun w => X.events[w].isWrite
def overlap : Fin n → Fin n → Bool := fun x y => X.events[x].overlap X.events[y]

def coherence : Bool := (((X.cause.domRestrict X.isWrite).rngRestrict X.isWrite).filter X.overlap).subset X.co

def fenceSc : Bool := (X.sc.comp X.cause).irreflexive

def atomicity : Bool := (((X.ms.intersect X.fr).comp (X.ms.intersect X.co)).intersect X.rmw).isEmpty

def noThinAir : Bool := (X.rf.union X.dep).acyclic

def scPerLocation : Bool := ((X.ms.intersect ((X.rf.union X.co).union X.fr)).union X.poLoc).acyclic

def causality : Bool := ((X.rf.union X.fr).comp X.cause).irreflexive

def consistent : Bool := X.coherence && X.fenceSc && X.atomicity && X.noThinAir && X.scPerLocation && X.causality

def Coherence : Prop := ∀ (w w' : Fin n), X.cause.get w w' = true → X.isWrite w = true → X.isWrite w' = true → X.overlap w w' = true → X.co.get w w' = true

def FenceSc : Prop := ∀ (f f' : Fin n), X.sc.get f f' = true → X.cause.get f' f = false

def Atomicity : Prop := ∀ (z₁ z₂ w : Fin n), X.ms.get z₁ w = true → X.fr.get z₁ w = true → X.ms.get w z₂ → X.co.get w z₂ = true → X.rmw.get z₁ z₂ = false

def NoThinAir : Prop := ∀ (x : Fin n), ¬ Relation.TransGen (X.rf.union X.dep).toProp x x

def ScPerLocation : Prop := ∀ (x : Fin n), ¬ Relation.TransGen ((X.ms.intersect ((X.rf.union X.co).union X.fr)).union X.poLoc).toProp x x

def Causality : Prop := ∀ (x y : Fin n), X.rf.get x y = true ∨ X.fr.get x y = true → X.cause.get y x = false

@[simp] theorem consistent_eq_true :
    X.consistent = true ↔ X.coherence = true ∧ X.fenceSc = true ∧ X.atomicity = true ∧
      X.noThinAir = true ∧ X.scPerLocation = true ∧ X.causality = true := by
  simp [consistent, and_assoc]

theorem coherence_iff_eq_Coherence : X.coherence = true ↔ X.Coherence := by
  constructor
  · intro h
    unfold coherence at h
    unfold Coherence
    intro w w' hc hWw hWw' hOww'
    simp at h
    exact h w w' hc hWw hWw' hOww'
  · intro h
    unfold Coherence at h
    unfold coherence
    simp
    intro w w' hc hWw hWw' hOww'
    exact h w w' hc hWw hWw' hOww'

theorem fenceSc_iff_eq_FenceSc : X.fenceSc = true ↔ X.FenceSc := by
  constructor
  · intro hfenceSc
    unfold fenceSc at hfenceSc
    unfold FenceSc
    intro f f' hsc
    simp at hfenceSc
    exact hfenceSc f f' hsc
  · intro hfenceSc
    unfold FenceSc at hfenceSc
    unfold fenceSc
    simp
    intro f f' hsc
    exact hfenceSc f f' hsc

theorem atomicity_iff_eq_Atomicity : X.atomicity = true ↔ X.Atomicity := by
  constructor
  · intro h
    unfold atomicity at h
    unfold Atomicity
    intro z₁ z₂ w hms₁ hfr hms₂ hco
    simp at h
    exact h z₁ z₂ w hms₁ hfr hms₂ hco
  · intro h
    unfold Atomicity at h
    unfold atomicity
    simp
    intro z₁ z₂ w hms₁ hfr hms₂ hco
    exact h z₁ z₂ w hms₁ hfr hms₂ hco

theorem noThinAir_iff_eq_NoThinAir : X.noThinAir = true ↔ X.NoThinAir := by
  unfold noThinAir
  simp
  rfl

theorem scPerLocation_iff_eq_ScPerLocation : X.scPerLocation = true ↔ X.ScPerLocation := by
  unfold scPerLocation
  simp
  rfl

theorem causality_iff_eq_Causality : X.causality = true ↔ X.Causality := by
  constructor
  · intro hcausality
    unfold causality at hcausality
    unfold Causality
    simp at hcausality
    intro x y h
    exact hcausality x y h
  · intro hcausality
    unfold Causality at hcausality
    unfold causality
    simp
    intro x y h
    exact hcausality x y h

theorem coherence_false_from_cause_no_co {w w' : Fin n} (hcause : X.cause.get w w' = true) (hnco : X.co.get w w' = false)
    (hWw : X.events[w].isWrite = true) (hWw' : X.events[w'].isWrite = true) (hOww' : X.events[w].overlap X.events[w'] = true)
      (hc : X.consistent = true) : False := by
  simp at hc
  obtain ⟨hco, -⟩ := hc
  unfold coherence at hco
  simp at hco
  rw [hco w w' hcause hWw hWw' hOww'] at hnco
  cases hnco

theorem nta_false_from_cycle {x : Fin n} (hcycle : Relation.TransGen (X.rf.union X.dep).toProp x x)
    (hc : X.consistent = true) : False := by
  simp at hc
  obtain ⟨-, -, -, hnta, -⟩ := hc
  unfold noThinAir at hnta
  simp at hnta
  exact absurd hcycle (hnta x)

theorem sc_per_location_false_from_cycle {x : Fin n}
    (hcycle : Relation.TransGen ((X.ms.intersect ((X.rf.union X.co).union X.fr)).union X.poLoc).toProp x x)
      (hc : X.consistent = true) : False := by
  simp at hc
  obtain ⟨-, -, -, -, hsc, -⟩ := hc
  unfold scPerLocation at hsc
  simp at hsc
  exact absurd hcycle (hsc x)

theorem causality_false_from_irr {x y : Fin n}
    (hcomm : (X.rf.union X.fr).get x y = true) (hcause : X.cause.get y x = true)
      (hc : X.consistent = true): False := by
  simp at hc
  obtain ⟨-, -, -, -, -, hcausality⟩ := hc
  unfold causality at hcausality
  simp at hcausality
  simp at hcomm
  rw [hcausality x y hcomm] at hcause
  cases hcause

theorem co_false_from_irr {w : Fin n} (hco : X.co.get w w = true)
    (hwf : WellFormedCo X.events X.co X.ms) : False := by
  obtain ⟨-, hirr, -, -⟩ := hwf
  simp at hirr
  rw [hirr w] at hco
  cases hco

theorem co_false_from_asym {w w' : Fin n} (hco : X.co.get w w' = true) (hco' : X.co.get w' w)
    (hwf : WellFormedCo X.events X.co X.ms) : False := by
  obtain ⟨-, -, htrans, -⟩ := id hwf
  simp at htrans
  exact X.co_false_from_irr (htrans w w w' hco hco') hwf

structure IsWf : Prop where
  wf_po : WellFormedPo X.po
  wf_ms : WellFormedMs X.ms
  wf_rf : WellFormedRf X.events X.rf
  wf_sc : WellFormedSc X.events X.sc X.ms
  wf_co : WellFormedCo X.events X.co X.ms

theorem isWf_of_mem_enumerate {P : WFProgram} {X : Execution P.size}
    (hX : X ∈ enumerate P) : IsWf X := by
  simp only [enumerate, List.mem_flatMap, List.mem_map] at hX
  obtain ⟨_, hrf, _, hsc, _, hco, rfl⟩ := hX
  exact ⟨po_sound rfl, ms_sound rfl, enumerateRf_sound hrf, enumerateSc_sound hsc (ms_sound rfl), enumerateCo_sound hco⟩

structure IsDerived : Prop where
  obs_eq : X.obs = PTX.obs X.ms X.rf X.rmw
  sw_eq : X.sw = PTX.sw X.ms X.patternRel X.obs X.patternAcq X.syncBarrier X.sc
  causeBase_eq : X.causeBase = PTX.causeBase X.po X.sw
  cause_eq : X.cause = PTX.cause X.causeBase X.obs X.poLoc
  fr_eq : X.fr = PTX.fr X.events X.rf X.co

theorem isDerived_of_mem_enumerate {P : WFProgram} {X : Execution P.size}
    (hX : X ∈ enumerate P) : IsDerived X := by
  simp [enumerate] at hX
  obtain ⟨_, -, _, -, _, -, rfl⟩ := hX
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem fr_from_Fr_init {r w : Fin n} (hnrf : ∀ w' : Fin n, X.rf.get w' r = false)
    (hR : X.events[r].isRead = true) (hW : X.events[w].isWrite = true) (hO : X.events[r].overlap X.events[w] = true)
      (hD : IsDerived X) (hwf : IsWf X) : X.fr.get r w = true := by
  have hFr : Fr X.rf.toProp X.co.toProp
    (fun x y => X.events[x].overlap X.events[y] = true) (fun r => X.events[r].isRead = true)
      (fun w => X.events[w].isWrite = true) r w := .init (by simpa using hnrf) hR hW hO
  rw [hD.fr_eq]; exact (fr_iff_eq_Fr X.events X.rf X.co hwf.wf_rf r w).mpr hFr

theorem fr_from_Fr_source {r w w' : Fin n} (hrf : X.rf.get w' r = true) (hco : X.co.get w' w = true)
    (hW : X.events[w].isWrite = true) (hO : X.events[r].overlap X.events[w] = true)
      (hD : IsDerived X) (hwf : IsWf X) : X.fr.get r w = true := by
  have hFr : Fr X.rf.toProp X.co.toProp
    (fun x y => X.events[x].overlap X.events[y] = true) (fun r => X.events[r].isRead = true)
      (fun w => X.events[w].isWrite = true) r w := .source hrf hW hO hco
  rw [hD.fr_eq]; exact (fr_iff_eq_Fr X.events X.rf X.co hwf.wf_rf r w).mpr hFr

theorem obs_from_Obs_base {w r : Fin n} (hms : X.ms.get w r = true) (hrf : X.rf.get w r = true)
    (hD : IsDerived X) : X.obs.get w r = true := by
  have hObs : Obs X.ms.toProp X.rf.toProp X.rmw.toProp w r := .base ⟨hms, hrf⟩
  rw [hD.obs_eq]; exact (obs_iff_eq_Obs X.ms X.rf X.rmw w r).mpr hObs

theorem sw_from_Sw_sc {f1 f2 : Fin n} (hsc : X.sc.get f1 f2 = true)
    (hD : IsDerived X) : X.sw.get f1 f2 = true := by
  have hSw : Sw X.ms.toProp X.patternRel.toProp X.patternAcq.toProp X.obs.toProp
    X.syncBarrier.toProp X.sc.toProp f1 f2 := .sc hsc
  rw [hD.sw_eq]; exact (sw_iff_eq_Sw X.ms X.patternRel X.obs X.patternAcq X.syncBarrier X.sc f1 f2).mpr hSw

theorem sw_from_Sw_rel_acq {x y w z : Fin n} (hms : X.ms.get x z = true) (hobs : X.obs.get y w = true)
    (hrel : X.patternRel.get x y = true) (hacq : X.patternAcq.get w z = true)
      (hD : IsDerived X) : X.sw.get x z = true := by
  have hSw : Sw X.ms.toProp X.patternRel.toProp X.patternAcq.toProp X.obs.toProp
    X.syncBarrier.toProp X.sc.toProp x z := .releaseAcquire hms hrel hobs hacq
  rw [hD.sw_eq]; exact (sw_iff_eq_Sw X.ms X.patternRel X.obs X.patternAcq X.syncBarrier X.sc x z).mpr hSw

theorem causeBase_from_CauseBase_sync {x y : Fin n} (hsw : X.sw.get x y = true)
    (hD : IsDerived X) (hWf : IsWf X) : X.causeBase.get x y = true := by
  have hCauseBase : CauseBase X.po.toProp X.sw.toProp x y := .sync hsw
  rw [hD.causeBase_eq]; exact (causeBase_iff_eq_CauseBase X.po X.sw hWf.wf_po x y).mpr hCauseBase

theorem causeBase_from_CauseBase_head {x y z : Fin n} (hcb : X.causeBase.get y z = true) (hpo : X.po.get x y = true)
    (hD : IsDerived X) (hWf : IsWf X) : X.causeBase.get x z = true := by
  have hCauseBase1 : CauseBase X.po.toProp X.sw.toProp y z := by
    rw [hD.causeBase_eq] at hcb; exact (causeBase_iff_eq_CauseBase X.po X.sw hWf.wf_po y z).mp hcb
  have hCauseBase2 : CauseBase X.po.toProp X.sw.toProp x z := .head hpo hCauseBase1
  rw [hD.causeBase_eq]; exact (causeBase_iff_eq_CauseBase X.po X.sw hWf.wf_po x z).mpr hCauseBase2

theorem causeBase_from_CauseBase_tail {x y z : Fin n} (hcb : X.causeBase.get x y = true) (hpo : X.po.get y z = true)
    (hD : IsDerived X) (hWf : IsWf X) : X.causeBase.get x z = true := by
  have hCauseBase1 : CauseBase X.po.toProp X.sw.toProp x y := by
    rw [hD.causeBase_eq] at hcb; exact (causeBase_iff_eq_CauseBase X.po X.sw hWf.wf_po x y).mp hcb
  have hCauseBase2 : CauseBase X.po.toProp X.sw.toProp x z := .tail hCauseBase1 hpo
  rw [hD.causeBase_eq]; exact (causeBase_iff_eq_CauseBase X.po X.sw hWf.wf_po x z).mpr hCauseBase2

theorem cause_from_Cause_causeBase {x y : Fin n} (hcb : X.causeBase.get x y = true)
    (hD : IsDerived X) : X.cause.get x y = true := by
  have hCause : Cause X.causeBase.toProp X.obs.toProp X.poLoc.toProp x y := .base hcb
  rw [hD.cause_eq]; exact (cause_iff_eq_Cause X.causeBase X.obs X.poLoc x y).mpr hCause

theorem cause_from_Cause_obsPoLoc {w r x : Fin n} (hobs : X.obs.get w r = true) (hpoLoc : X.poLoc.get r x = true)
    (hD : IsDerived X) : X.cause.get w x = true := by
  have hcause : Cause X.causeBase.toProp X.obs.toProp X.poLoc.toProp w x := .obsPoLoc hobs hpoLoc
  rw [hD.cause_eq]; exact (cause_iff_eq_Cause X.causeBase X.obs X.poLoc w x).mpr hcause

def rfSource (r : Fin n) : Option (Fin n) :=
  (List.finRange n).find? fun w => X.rf.get w r

def depSource (w : Fin n) : Option (Fin n) :=
  (List.finRange n).find? fun r => X.dep.get r w

def valueAux : Nat → Fin n → Option Val
  | 0, _ => none
  | fuel + 1, i =>
    match X.events[i].op with
    | .read .. =>
      match X.rfSource i with
      | some w => valueAux fuel w
      | none => some 0
    | .write _ _ (.imm v) => some v
    | .write _ _ (.reg _) =>
      match X.depSource i with
      | some r => valueAux fuel r
      | none => some 0
    | _ => none

def value (i : Fin n) : Option Val := X.valueAux (n + 1) i

theorem rfSource_from_rf {w r : Fin n} (hrf : X.rf.get w r = true)
    (hwf : WellFormedRf X.events X.rf) : X.rfSource r = some w := by
  obtain ⟨-, -, -, hUniq⟩ := hwf w r hrf
  unfold rfSource
  cases h : (List.finRange n).find? (fun w' => X.rf.get w' r) with
  | none =>
    rw [List.find?_eq_none] at h
    exact absurd hrf (h w (List.mem_finRange w))
  | some w' =>
    have hw' := List.find?_some h
    have hUniq' : ∀ x : Fin n, X.rf.get x r = true → x = w := by
      intro x
      refine Decidable.not_imp_not.mp ?_
      intro hne
      simpa using hUniq x hne
    rw [hUniq' w' hw']

theorem value_from_rf_source {w r : Fin n} {v : Val} (hrf : X.rf.get w r = true) (hv : X.value r = some v)
    (hwf : WellFormedRf X.events X.rf) : X.value w = some v := by sorry

theorem value_of_write_imm {w : Fin n} {sem : WriteSem} {a : Addr} {v : Val} (hop : X.events[w].op = .write sem a (.imm v)) : X.value w = some v := by sorry

theorem value_neq_from_eq {x : Fin n} {p v : Val} (hv : X.value x = some p) (hneq : p ≠ v) : X.value x ≠ v := by
  intro hvneq
  rw [hvneq] at hv
  exact hneq (Option.some.inj hv).symm

def outcome (tid : ThreadId) (r : Reg) : Option Val :=
  let lastRead :=
    (List.finRange n).foldl (init := none) fun acc i =>
      match X.events[i] with
      | ⟨tid', .read _ r' _⟩ => if tid' == tid && r' == r then some i else acc
      | _ => acc
  match lastRead with
  | some i => X.value i
  | none => some 0

def isLastRead (r : Fin n) (tid : ThreadId) (reg : Reg) : Prop :=
  X.events[r].isRead = true ∧ X.events[r].readDst? = some reg ∧ X.events[r].tid = tid ∧
    ∀ r' : Fin n, r' ≠ r → X.events[r'].isRead = true → X.events[r'].readDst? = some reg ∧ X.events[r'].tid = tid →
      r' < r

theorem value_of_last_read {r : Fin n} {tid : ThreadId} {reg : Reg} {v : Val}
    (hr : X.isLastRead r tid reg) (ho : X.outcome tid reg = some v) :
      X.value r = some v := by sorry

theorem value_of_source_some {i w : Fin n} {sem : ReadSem} {r : Reg} {a : Addr}
    (hop : X.events[i].op = .read sem r a) (hs : X.rfSource i = some w) :
  X.value i = X.valueAux n w := by
  rw [Fin.getElem_fin] at hop
  simp [value, valueAux, hop, hs]

theorem valueAux_write_imm {fuel : Nat} {i : Fin n} {sem : WriteSem} {a : Addr} {v : Val}
    (hf : fuel ≠ 0) (hop : X.events[i].op = .write sem a (.imm v)) :
    X.valueAux fuel i = some v := by
  cases fuel with
  | zero => exact absurd rfl hf
  | succ fuel =>
    rw [Fin.getElem_fin] at hop
    simp [valueAux, hop]

theorem value_of_source_none {i : Fin n} {sem : ReadSem} {r : Reg} {a : Addr}
    (hop : X.events[i].op = .read sem r a) (hs : X.rfSource i = none) :
      X.value i = some 0 := by
  rw [Fin.getElem_fin] at hop
  simp [value, valueAux, hop, hs]

theorem rf_source_of_value_ne_zero {r : Fin n} {sem : ReadSem} {reg : Reg} {a : Addr} {v : Val}
    (hop : X.events[r].op = .read sem reg a) (hv : X.value r = some v) (hv : v ≠ 0) :
      ∃ w, X.rf.get w r = true ∧ X.valueAux n w = some v := by sorry

def isMaximalWrite (a : Addr) (w : Fin n) : Prop :=
  X.events[w].isWrite = true ∧ X.events[w].addr? = some a ∧
    ∀ w' : Fin n, X.events[w'].isWrite = true → X.events[w'].addr? = some a →
      X.co.get w w' = false

theorem co_succ_of_non_maximal_write {a : Addr} {w : Fin n} (hm : ¬ X.isMaximalWrite a w)
    (hw : X.events[w].isWrite = true) (ha : X.events[w].addr? = some a) :
      ∃ w' : Fin n, X.events[w'].isWrite = true ∧ X.events[w'].addr? = some a ∧ X.co.get w w' = true := by
  simp only [isMaximalWrite, hw, ha, true_and, Classical.not_forall, exists_prop, Bool.not_eq_false] at hm
  exact hm

def state (a : Addr) : Option Val :=
  let writes := (List.finRange n).filter fun w => X.events[w].isWrite && X.events[w].addr? = some a
  let maximal := writes.filter fun w => writes.all fun w' => !X.co.get w w'
  match writes, maximal with
  | [], _ => some 0
  | _, [w] => X.value w
  | _, _ => none

/-- `ExistsUnique p`: exactly one `x` satisfies `p`. -/
def ExistsUnique.{u} {α : Sort u} (p : α → Prop) : Prop :=
  ∃ x, p x ∧ ∀ y, p y → y = x

/-- `∃! x : α, p x` is notation for `ExistsUnique fun (x : α) => p x`. -/
macro "∃! " x:ident " : " t:term ", " b:term : term => `(ExistsUnique fun ($x : $t) => $b)

theorem state_maximal_write {a : Addr} {v : Val} (hs : X.state a = some v) (hv : v ≠ 0) :
    (∃! w : Fin n, X.isMaximalWrite a w) ∧ ∀ w, X.isMaximalWrite a w → X.value w = some v := by sorry

end Execution

namespace Litmus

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

example : ∀ X ∈ enumerate mp, X.consistent → ¬ ((X.outcome ⟨0, 1, 1⟩ 1, X.outcome ⟨0, 1, 1⟩ 2) = (some 1, some 0)) := by decide +kernel

theorem mp_forbidden (X : Execution mp.size) (hX : X ∈ enumerate mp) (hc : X.consistent = true)
    (h1 : X.outcome ⟨0, 1, 1⟩ 1 = some 1) (h2 : X.outcome ⟨0, 1, 1⟩ 2 = some 0) : False := by
  let w0 : Fin mp.size := ⟨0, by decide⟩
  let w1 : Fin mp.size := ⟨1, by decide⟩
  let r0 : Fin mp.size := ⟨2, by decide⟩
  let r1 : Fin mp.size := ⟨3, by decide⟩
  have hD := X.isDerived_of_mem_enumerate hX
  have hWf := X.isWf_of_mem_enumerate hX
  simp only [enumerate, List.mem_flatMap, List.mem_map] at hX
  obtain ⟨_, _, _, _, _, _, hXeq⟩ := hX
  have hWw0 : X.events[w0].isWrite = true := by
    subst hXeq; dsimp only; decide +kernel
  have hOpw0 : X.events[w0].op = .write .weak 0 (.imm 1) := by
    subst hXeq; dsimp only; decide +kernel
  have hVw0 : X.value w0 = some 1 := X.value_of_write_imm hOpw0
  have hOpr0 : X.events[r0].op = .read (.acquire .gpu) 1 1 := by
    subst hXeq; dsimp only; decide +kernel
  have hLRr0 : X.isLastRead r0 ⟨0, 1, 1⟩ 1 := by
    subst hXeq; dsimp only [Execution.isLastRead]; decide +kernel
  have hVr0 : X.value r0 = some 1 := X.value_of_last_read hLRr0 h1
  have hOpr1 : X.events[r1].op = .read .weak 2 0 := by
    subst hXeq; dsimp only; decide +kernel
  have hRr1 : X.events[r1].isRead = true := by
    subst hXeq; dsimp only; decide +kernel
  have hLRr1 : X.isLastRead r1 ⟨0, 1, 1⟩ 2 := by
    subst hXeq; dsimp only [Execution.isLastRead]; decide +kernel
  have hVr1 : X.value r1 = some 0 := X.value_of_last_read hLRr1 h2
  have hOr1w0 : X.events[r1].overlap X.events[w0] = true := by
    subst hXeq; dsimp only; decide +kernel
  have hUniq1 : ∀ w : Fin mp.size, X.events[w].isWrite = true → X.events[w].overlap X.events[r0] = true → w = w1 := by
    subst hXeq; dsimp only; decide +kernel
  have hUniq2 : ∀ w : Fin mp.size, X.events[w].isWrite = true → X.events[w].overlap X.events[r1] = true → w = w0 := by
    subst hXeq; dsimp only; decide +kernel
  have hrf : X.rf.get w1 r0 = true := by
    obtain ⟨w, hrfw, -⟩ := X.rf_source_of_value_ne_zero hOpr0 hVr0 (by decide)
    obtain ⟨hWw, -, hOwr0, -⟩ := hWf.wf_rf w r0 hrfw
    obtain rfl := hUniq1 w hWw hOwr0
    exact hrfw
  have hms : X.ms.get w1 r0 = true := by
    subst hXeq; dsimp only; decide +kernel
  have hobs : X.obs.get w1 r0 = true := X.obs_from_Obs_base hms hrf hD
  have hrel : X.patternRel.get w1 w1 = true := by
    subst hXeq; dsimp only; decide +kernel
  have hacq : X.patternAcq.get r0 r0 = true := by
    subst hXeq; dsimp only; decide +kernel
  have hsw : X.sw.get w1 r0 = true := X.sw_from_Sw_rel_acq hms hobs hrel hacq hD
  have hpo1 : X.po.get w0 w1 = true := by
    subst hXeq; dsimp only; decide +kernel
  have hpo2 : X.po.get r0 r1 = true := by
    subst hXeq; dsimp only; decide +kernel
  have hcb : X.causeBase.get w0 r1 = true :=
    X.causeBase_from_CauseBase_tail (X.causeBase_from_CauseBase_head (X.causeBase_from_CauseBase_sync hsw hD hWf) hpo1 hD hWf) hpo2 hD hWf
  have hcause : X.cause.get w0 r1 = true :=
    X.cause_from_Cause_causeBase hcb hD
  have hfr : X.fr.get r1 w0 = true := by
    have hnorf : ∀ w : Fin mp.size, X.rf.get w r1 = false := by
      intro w
      apply Classical.byContradiction
      intro hrf
      simp at hrf
      obtain ⟨hWw, - , hOwr1, -⟩ := hWf.wf_rf w r1 hrf
      obtain rfl := hUniq2 w hWw hOwr1
      have hVwr1 := X.value_from_rf_source hrf hVr1 hWf.wf_rf
      rw [hVw0] at hVwr1
      cases hVwr1
    exact X.fr_from_Fr_init hnorf hRr1 hWw0 hOr1w0 hD hWf
  exact X.causality_false_from_irr (by simp; exact .inr hfr) hcause hc

def allowedOutcomesMP (mp : WFProgram) : List (Option Val × Option Val) :=
  let outcomes :=
    (enumerate mp).filterMap fun X =>
      if X.consistent then some (X.outcome ⟨0, 1, 1⟩ 1, X.outcome ⟨0, 1, 1⟩ 2) else none
  outcomes.eraseDups

example : allowedOutcomesMP ⟨mp, by decide⟩ = [(some 0, some 0), (some 0, some 1), (some 1, some 1)] := by decide +kernel

def sb : WFProgram :=
  ⟨ let x : Addr := 0
    let y : Addr := 1
    let r1 : Reg := 1
    let r2 : Reg := 2
    { threads := [
        { id := ⟨0, 0, 0⟩,
          instr := [
            .st .weak x (.imm 1),
            .fence .sc .gpu,
            .ld .weak r1 y]},
        { id := ⟨0, 1, 1⟩,
          instr := [
            .st .weak y (.imm 1),
            .fence .sc .gpu,
            .ld .weak r2 x] }] },
      by decide⟩

example : ∀ X ∈ enumerate sb, X.consistent → ¬ ((X.outcome ⟨0, 0, 0⟩ 1, X.outcome ⟨0, 1, 1⟩ 2) = (some 0, some 0)) := by decide +kernel

theorem sb_forbidden (X : Execution sb.size) (hX : X ∈ enumerate sb) (hc : X.consistent = true)
    (h1 : X.outcome ⟨0, 0, 0⟩ 1 = some 0) (h2 : X.outcome ⟨0, 1, 1⟩ 2 = some 0) : False := by
  let w0 : Fin sb.size := ⟨0, by decide⟩
  let f0 : Fin sb.size := ⟨1, by decide⟩
  let r0 : Fin sb.size := ⟨2, by decide⟩
  let w1 : Fin sb.size := ⟨3, by decide⟩
  let f1 : Fin sb.size := ⟨4, by decide⟩
  let r1 : Fin sb.size := ⟨5, by decide⟩
  have hD := X.isDerived_of_mem_enumerate hX
  have hWf := X.isWf_of_mem_enumerate hX
  simp only [enumerate, List.mem_flatMap, List.mem_map] at hX
  obtain ⟨_, _, _, _, _, _, hXeq⟩ := hX
  have hWw0 : X.events[w0].isWrite = true := by
    subst hXeq; dsimp only; decide +kernel
  have hOpw0 : X.events[w0].op = .write .weak 0 (.imm 1) := by
    subst hXeq; dsimp only; decide +kernel
  have hVw0 : X.value w0 = some 1 := X.value_of_write_imm hOpw0
  have hFf0 : X.events[f0].isFenceSc = true := by
    subst hXeq; dsimp only; decide +kernel
  have hLRr0 : X.isLastRead r0 ⟨0, 0, 0⟩ 1 := by
    subst hXeq; dsimp only [Execution.isLastRead]; decide +kernel
  have hVr0 : X.value r0 = some 0 := X.value_of_last_read hLRr0 h1
  have hRr0 : X.events[r0].isRead = true := by
    subst hXeq; dsimp only; decide +kernel
  have hFf1 : X.events[f1].isFenceSc = true := by
    subst hXeq; dsimp only; decide +kernel
  have hRr1 : X.events[r1].isRead = true := by
    subst hXeq; dsimp only; decide +kernel
  have hLRr1 : X.isLastRead r1 ⟨0, 1, 1⟩ 2 := by
    subst hXeq; dsimp only [Execution.isLastRead]; decide +kernel
  have hVr1 : X.value r1 = some 0 := X.value_of_last_read hLRr1 h2
  have hWw1 : X.events[w1].isWrite = true := by
    subst hXeq; dsimp only; decide +kernel
  have hOpw1 : X.events[w1].op = .write .weak 1 (.imm 1) := by
    subst hXeq; dsimp only; decide +kernel
  have hVw1 : X.value w1 = some 1 := X.value_of_write_imm hOpw1
  have hmsf0f1 : X.ms.get f0 f1 = true := by
    subst hXeq; dsimp only; decide +kernel
  have hOr1w0 : X.events[r1].overlap X.events[w0] = true := by
    subst hXeq; dsimp only; decide +kernel
  have hOr0w1 : X.events[r0].overlap X.events[w1] = true := by
    subst hXeq; dsimp only; decide +kernel
  have hUniq1 : ∀ w : Fin sb.size, X.events[w].isWrite = true → X.events[w].overlap X.events[r1] → w = w0 := by
    subst hXeq; dsimp only; decide +kernel
  have hUniq2 : ∀ w : Fin sb.size, X.events[w].isWrite = true → X.events[w].overlap X.events[r0] → w = w1 := by
    subst hXeq; dsimp only; decide +kernel
  rcases hWf.wf_sc.2.1 f0 f1 (by decide) hFf0 hFf1 hmsf0f1 with hsc1 | hsc2
  · have hsw : X.sw.get f0 f1 = true := X.sw_from_Sw_sc hsc1 hD
    have hpo1 : X.po.get w0 f0 = true := by
      subst hXeq; dsimp only; decide +kernel
    have hpo2 : X.po.get f1 r1 = true := by
      subst hXeq; dsimp only; decide +kernel
    have hcb : X.causeBase.get w0 r1 = true :=
      X.causeBase_from_CauseBase_tail (X.causeBase_from_CauseBase_head (X.causeBase_from_CauseBase_sync hsw hD hWf) hpo1 hD hWf) hpo2 hD hWf
    have hcause : X.cause.get w0 r1 = true :=
      X.cause_from_Cause_causeBase hcb hD
    have hfr : X.fr.get r1 w0 = true := by
      have hnrf : ∀ w : Fin sb.size, X.rf.get w r1 = false := by
        intro w
        apply Classical.byContradiction
        intro hrf
        simp at hrf
        obtain ⟨hWw, -, hOwr1, -⟩ := hWf.wf_rf w r1 hrf
        obtain rfl := hUniq1 w hWw hOwr1
        have hVwr1 := X.value_from_rf_source hrf hVr1 hWf.wf_rf
        rw [hVw0] at hVwr1
        cases hVwr1
      exact X.fr_from_Fr_init hnrf hRr1 hWw0 hOr1w0 hD hWf
    exact X.causality_false_from_irr (by simp; exact .inr hfr) hcause hc
  · have hsw : X.sw.get f1 f0 := X.sw_from_Sw_sc hsc2 hD
    have hpo1 : X.po.get w1 f1 = true := by
      subst hXeq; dsimp only; decide +kernel
    have hpo2 : X.po.get f0 r0 = true := by
      subst hXeq; dsimp only; decide +kernel
    have hcb : X.causeBase.get w1 r0 = true :=
      X.causeBase_from_CauseBase_tail (X.causeBase_from_CauseBase_head (X.causeBase_from_CauseBase_sync hsw hD hWf) hpo1 hD hWf) hpo2 hD hWf
    have hcause : X.cause.get w1 r0 = true :=
      X.cause_from_Cause_causeBase hcb hD
    have hfr : X.fr.get r0 w1 = true := by
      have hnrf : ∀ w : Fin sb.size, X.rf.get w r0 = false := by
        intro w
        apply Classical.byContradiction
        intro hrf
        simp at hrf
        obtain ⟨hWw, -, hOwr0, -⟩ := hWf.wf_rf w r0 hrf
        obtain rfl := hUniq2 w hWw hOwr0
        have hVwr0 := X.value_from_rf_source hrf hVr0 hWf.wf_rf
        rw [hVw1] at hVwr0
        cases hVwr0
      exact X.fr_from_Fr_init hnrf hRr0 hWw1 hOr0w1 hD hWf
    exact X.causality_false_from_irr (by simp; exact .inr hfr) hcause hc

def nta : WFProgram :=
  ⟨ let x : Addr := 0
    let y : Addr := 1
    let r1 : Reg := 1
    let r2 : Reg := 2
    { threads := [
        { id := ⟨0, 0, 0⟩,
          instr := [
            .ld .weak r1 y,
            .st .weak x (.reg r1)] },
        { id := ⟨0, 1, 1⟩,
          instr := [
            .ld .weak r2 x,
            .st .weak y (.reg r2)] }] },
      by decide⟩

example : ∀ X ∈ enumerate nta, X.consistent → ¬ ((X.outcome ⟨0, 0, 0⟩ 1, X.outcome ⟨0, 1, 1⟩ 2) = (some 42, some 42)) := by decide +kernel

theorem nta_forbidden (X: Execution nta.size) (hX : X ∈ enumerate nta) (hc : X.consistent = true)
    (h1 : X.outcome ⟨0, 0, 0⟩ 1 = some 42) (h2 : X.outcome ⟨0, 1, 1⟩ 2 = some 42) : False := by
  let r0 : Fin nta.size := ⟨0, by decide⟩
  let w0 : Fin nta.size := ⟨1, by decide⟩
  let r1 : Fin nta.size := ⟨2, by decide⟩
  let w1 : Fin nta.size := ⟨3, by decide⟩
  have hD := X.isDerived_of_mem_enumerate hX
  have hWf := X.isWf_of_mem_enumerate hX
  simp only [enumerate, List.mem_flatMap, List.mem_map] at hX
  obtain ⟨_, _, _, _, _, _, hXeq⟩ := hX
  have hOpr0 : X.events[r0].op = .read .weak 1 1 := by
    subst hXeq; dsimp only; decide +kernel
  have hLRr0 : X.isLastRead r0 ⟨0, 0, 0⟩ 1 := by
    subst hXeq; dsimp only [Execution.isLastRead]; decide +kernel
  have hVr0 : X.value r0 = some 42 := X.value_of_last_read hLRr0 h1
  have hOpr1 : X.events[r1].op = .read .weak 2 0 := by
    subst hXeq; dsimp only; decide +kernel
  have hLRr1 : X.isLastRead r1 ⟨0, 1, 1⟩ 2 := by
    subst hXeq; dsimp only [Execution.isLastRead]; decide +kernel
  have hVr1 : X.value r1 = some 42 := X.value_of_last_read hLRr1 h2
  have hUniq1 : ∀ w : Fin nta.size,
      X.events[w].isWrite = true → X.events[w].overlap X.events[r0] = true → w = w1 := by
    subst hXeq; dsimp only; decide +kernel
  have hUniq2 : ∀ w : Fin nta.size,
      X.events[w].isWrite = true → X.events[w].overlap X.events[r1] = true → w = w0 := by
    subst hXeq; dsimp only; decide +kernel
  have hrf1 : X.rf.get w1 r0 = true := by
    obtain ⟨w, hrfw, -⟩ := X.rf_source_of_value_ne_zero hOpr0 hVr0 (by decide)
    obtain ⟨hWw, -, hOwr0, -⟩ := hWf.wf_rf w r0 hrfw
    obtain rfl := hUniq1 w hWw hOwr0
    exact hrfw
  have hrf2 : X.rf.get w0 r1 = true := by
    obtain ⟨w, hrfw, -⟩ := X.rf_source_of_value_ne_zero hOpr1 hVr1 (by decide)
    obtain ⟨hWw, -, hOwr1, -⟩ := hWf.wf_rf w r1 hrfw
    obtain rfl := hUniq2 w hWw hOwr1
    exact hrfw
  have hdep1 : X.dep.get r0 w0 = true := by
    subst hXeq; dsimp only; decide +kernel
  have hdep2 : X.dep.get r1 w1 = true := by
    subst hXeq; dsimp only; decide +kernel
  have hcycle : Relation.TransGen (X.rf.union X.dep).toProp r0 r0 := by
    have hsingle : (X.rf.union X.dep).get r0 w0 := by
      simp; exact .inr hdep1
    have htail1 : (X.rf.union X.dep).get w0 r1 := by
      simp; exact .inl hrf2
    have htail2 : (X.rf.union X.dep).get r1 w1 := by
      simp; exact .inr hdep2
    have htail3 : (X.rf.union X.dep).get w1 r0 := by
      simp; exact .inl hrf1
    exact .tail (.tail (.tail (.single hsingle) htail1) htail2) htail3
  exact X.nta_false_from_cycle hcycle hc

def corr : WFProgram :=
  ⟨ let x : Addr := 0
    let r1 : Reg := 1
    let r2 : Reg := 2
    { threads := [
        { id := ⟨0, 0, 0⟩,
          instr := [.st (.relaxed .gpu) x (.imm 1)] },
        { id := ⟨0, 1, 1⟩,
          instr := [
            .ld (.relaxed .gpu) r1 x,
            .ld .weak r2 x] }] },
      by decide⟩

example : ∀ X ∈ enumerate corr, X.consistent → ¬ ((X.outcome ⟨0, 1, 1⟩ 1, X.outcome ⟨0, 1, 1⟩ 2) = (some 1, some 0)) := by decide +kernel

theorem corr_forbidden (X : Execution corr.size) (hX : X ∈ enumerate corr) (hc : X.consistent = true)
    (h1 : X.outcome ⟨0, 1, 1⟩ 1 = some 1) (h2 : X.outcome ⟨0, 1, 1⟩ 2 = some 0) : False := by
  let w0 : Fin corr.size := ⟨0, by decide⟩
  let r0 : Fin corr.size := ⟨1, by decide⟩
  let r1 : Fin corr.size := ⟨2, by decide⟩
  have hD := X.isDerived_of_mem_enumerate hX
  have hWf := X.isWf_of_mem_enumerate hX
  simp only [enumerate, List.mem_flatMap, List.mem_map] at hX
  obtain ⟨_, _, _, _, _, _, hXeq⟩ := hX
  have hWw0 : X.events[w0].isWrite = true := by
    subst hXeq; dsimp only; decide +kernel
  have hOpw0 : X.events[w0].op = .write (.relaxed .gpu) 0 (.imm 1) := by
    subst hXeq; dsimp only; decide +kernel
  have hVw0 : X.value w0 = some 1 := X.value_of_write_imm hOpw0
  have hOpr0 : X.events[r0].op = .read (.relaxed .gpu) 1 0 := by
    subst hXeq; dsimp only; decide +kernel
  have hLRr0 : X.isLastRead r0 ⟨0, 1, 1⟩ 1 := by
    subst hXeq; dsimp only [Execution.isLastRead]; decide +kernel
  have hVr0 : X.value r0 = some 1 := X.value_of_last_read hLRr0 h1
  have hRr1 : X.events[r1].isRead = true := by
    subst hXeq; dsimp only; decide +kernel
  have hLRr1 : X.isLastRead r1 ⟨0, 1, 1⟩ 2 := by
    subst hXeq; dsimp only [Execution.isLastRead]; decide +kernel
  have hVr1 : X.value r1 = some 0 := X.value_of_last_read hLRr1 h2
  have hOr1w0 : X.events[r1].overlap X.events[w0] = true := by
    subst hXeq; dsimp only; decide +kernel
  have hUniq0 : ∀ w : Fin corr.size, X.events[w].isWrite = true → X.events[w].overlap X.events[r1] = true → w = w0 := by
    subst hXeq; dsimp only; decide +kernel
  have hUniq1 : ∀ w : Fin corr.size, X.events[w].isWrite = true → X.events[w].overlap X.events[r0] = true → w = w0 := by
    subst hXeq; dsimp only; decide +kernel
  have hfr : X.fr.get r1 w0 = true := by
    have hnrf : ∀ w : Fin corr.size, X.rf.get w r1 = false := by
      apply Classical.byContradiction
      intro hrf
      simp at hrf
      obtain ⟨w, hrf⟩ := hrf
      obtain ⟨hWw, -, hOwr1, -⟩ := hWf.wf_rf w r1 hrf
      obtain rfl := hUniq0 w hWw hOwr1
      have hVwr1 := X.value_from_rf_source hrf hVr1 hWf.wf_rf
      rw [hVw0] at hVwr1
      cases hVwr1
    exact X.fr_from_Fr_init hnrf hRr1 hWw0 hOr1w0 hD hWf
  have hrf : X.rf.get w0 r0 = true := by
    obtain ⟨w, hrfw, hVw⟩ := X.rf_source_of_value_ne_zero hOpr0 hVr0 (by decide)
    obtain ⟨hWw, - , hOwr0, -⟩ := hWf.wf_rf w r0 hrfw
    obtain rfl := hUniq1 w hWw hOwr0
    exact hrfw
  have hms : X.ms.get w0 r0 = true := by
    subst hXeq; dsimp only; decide +kernel
  have hobs : X.obs.get w0 r0 = true := X.obs_from_Obs_base hms hrf hD
  have hpoLoc : X.poLoc.get r0 r1 = true := by
    subst hXeq; dsimp only; decide +kernel
  have hcause : X.cause.get w0 r1 = true := X.cause_from_Cause_obsPoLoc hobs hpoLoc hD
  exact X.causality_false_from_irr (by simp; exact .inr hfr) hcause hc

def corw : WFProgram :=
  ⟨ let x : Addr := 0
    let r1 : Reg := 1
    { threads := [
        { id := ⟨0, 0, 0⟩,
          instr := [.st (.relaxed .gpu) x (.imm 1)] },
        { id := ⟨0, 1, 1⟩,
          instr := [
            .ld (.relaxed .gpu) r1 x,
            .st .weak x (.imm 2)] }] },
      by decide⟩

example : ∀ X ∈ enumerate corw, X.consistent → ¬ ((X.outcome ⟨0, 1, 1⟩ 1, X.state 0) = (some 1, some 1)) := by decide +kernel

theorem corw_forbidden (X : Execution corw.size) (hX : X ∈ enumerate corw) (hc : X.consistent = true)
    (h1 : X.state 0 = some 1) (h2 : X.outcome ⟨0, 1, 1⟩ 1 = some 1) : False := by
  let w0 : Fin corw.size := ⟨0, by decide⟩
  let r0 : Fin corw.size := ⟨1, by decide⟩
  let w1 : Fin corw.size := ⟨2, by decide⟩
  have hD := X.isDerived_of_mem_enumerate hX
  have hWf := X.isWf_of_mem_enumerate hX
  simp only [enumerate, List.mem_flatMap, List.mem_map] at hX
  obtain ⟨_, _, _, _, _, _, hXeq⟩ := hX
  have hWw0 : X.events[w0].isWrite = true := by
    subst hXeq; dsimp only; decide +kernel
  have hOpr0 : X.events[r0].op = .read (.relaxed .gpu) 1 0 := by
    subst hXeq; dsimp only; decide +kernel
  have hVr0 : X.value r0 = some 1 := by
    subst hXeq; rw [← h2]; simp [Execution.outcome]; rfl
  have hWw1 : X.events[w1].isWrite = true := by
    subst hXeq; dsimp only; decide +kernel
  have hAw1 : X.events[w1].addr? = some 0 := by
    subst hXeq; dsimp only; decide +kernel
  have hOpw1 : X.events[w1].op = .write .weak 0 (.imm 2) := by
    subst hXeq; dsimp only; decide +kernel
  have hOw0w1 : X.events[w0].overlap X.events[w1] := by
    subst hXeq; dsimp only; decide +kernel
  have hVw1 : X.value w1 = some 2 := X.valueAux_write_imm (by decide) hOpw1
  have hUniq0 : ∀ w : Fin corw.size, X.events[w].isWrite = true → X.events[w].addr? = some 0 → w = w0 ∨ w = w1 := by
    subst hXeq; dsimp only; decide +kernel
  have hUniq1 : ∀ w : Fin corw.size, X.events[w].isWrite = true → X.events[w].overlap X.events[r0] → w = w0 ∨ w = w1 := by
    subst hXeq; dsimp only; decide +kernel
  have hco : X.co.get w1 w0 = true := by
    have hmax := X.state_maximal_write h1 (by decide)
    have hnmaxw1 : ¬ X.isMaximalWrite 0 w1 := mt (hmax.2 w1) (X.value_neq_from_eq hVw1 (by decide))
    have hco_succ := X.co_succ_of_non_maximal_write hnmaxw1 hWw1 hAw1
    obtain ⟨w', hWw', hAw', hcow'⟩ := hco_succ
    rcases hUniq0 w' hWw' hAw' with rfl | rfl
    · exact hcow'
    · exfalso
      exact X.co_false_from_irr hcow' hWf.wf_co
  have hnco : X.co.get w0 w1 = false := by
    apply Classical.byContradiction
    intro hco'
    simp at hco'
    exact X.co_false_from_asym hco hco' hWf.wf_co
  have hrf : X.rf.get w0 r0 = true := by
    obtain ⟨w, hrfw, hVw⟩ := X.rf_source_of_value_ne_zero hOpr0 hVr0 (by decide)
    obtain ⟨hWw, - , hOwr0, -⟩ := hWf.wf_rf w r0 hrfw
    rcases hUniq1 w hWw hOwr0 with rfl | rfl
    · exact hrfw
    · rw [X.valueAux_write_imm (by decide) hOpw1] at hVw
      cases hVw
  have hms : X.ms.get w0 r0 = true := by
    subst hXeq; dsimp only; decide +kernel
  have hobs : X.obs.get w0 r0 := X.obs_from_Obs_base hms hrf hD
  have hpoLoc : X.poLoc.get r0 w1 = true := by
    subst hXeq; dsimp only; decide +kernel
  have hcause : X.cause.get w0 w1 = true := X.cause_from_Cause_obsPoLoc hobs hpoLoc hD
  exact X.coherence_false_from_cause_no_co hcause hnco hWw0 hWw1 hOw0w1 hc

def cowr : WFProgram :=
  ⟨ let x : Addr := 0
    let r1 : Reg := 1
    { threads := [
        { id := ⟨0, 0, 0⟩,
          instr := [.st (.relaxed .gpu) x (.imm 1)] },
        { id := ⟨0, 1, 1⟩,
          instr := [
            .st (.relaxed .gpu) x (.imm 2),
            .ld (.weak) r1 x] }] },
      by decide⟩

example : ∀ X ∈ enumerate cowr, X.consistent → ¬ ((X.state 0, X.outcome ⟨0, 1, 1⟩ 1) = (some 2, some 1)) := by decide +kernel

theorem cowr_forbidden (X : Execution cowr.size) (hX : X ∈ enumerate cowr) (hc : X.consistent = true)
    (h1 : X.state 0 = some 2) (h2 : X.outcome ⟨0, 1, 1⟩ 1 = some 1) : False := by
  let w0 : Fin cowr.size := ⟨0, by decide⟩
  let w1 : Fin cowr.size := ⟨1, by decide⟩
  let r0 : Fin cowr.size := ⟨2, by decide⟩
  have hD := X.isDerived_of_mem_enumerate hX
  have hWf := X.isWf_of_mem_enumerate hX
  simp only [enumerate, List.mem_flatMap, List.mem_map] at hX
  obtain ⟨_, _, _, _, _, _, hXeq⟩ := hX
  have hWw0 : X.events[w0].isWrite = true := by
    subst hXeq; dsimp only; decide +kernel
  have hAw0 : X.events[w0].addr? = some 0 := by
    subst hXeq; dsimp only; decide +kernel
  have hOpw0 : X.events[w0].op = .write (.relaxed .gpu) 0 (.imm 1) := by
    subst hXeq; dsimp only; decide +kernel
  have hVw0 : X.value w0 = some 1 := X.valueAux_write_imm (by decide) hOpw0
  have hWw1 : X.events[w1].isWrite = true := by
    subst hXeq; dsimp only; decide +kernel
  have hOpw1 : X.events[w1].op = .write (.relaxed .gpu) 0 (.imm 2) := by
    subst hXeq; dsimp only; decide +kernel
  have hOpr0 : X.events[r0].op = .read .weak 1 0 := by
    subst hXeq; dsimp only; decide +kernel
  have hVr0 : X.value r0 = some 1 := by
    subst hXeq; rw [← h2]; simp [Execution.outcome]; rfl
  have hOr0w1 : X.events[r0].overlap X.events[w1] := by
    subst hXeq; dsimp only; decide +kernel
  have hUniq0 : ∀ w : Fin cowr.size, X.events[w].isWrite = true → X.events[w].addr? = some 0 → w = w0 ∨ w = w1 := by
    subst hXeq; dsimp only; decide +kernel
  have hUniq1 : ∀ w : Fin cowr.size, X.events[w].isWrite = true → X.events[w].overlap X.events[r0] → w = w0 ∨ w = w1 := by
    subst hXeq; dsimp only; decide +kernel
  have hco : X.co.get w0 w1 = true := by
    have hmax := X.state_maximal_write h1 (by decide)
    have hnmaxw0 : ¬ X.isMaximalWrite 0 w0 := mt (hmax.2 w0) (X.value_neq_from_eq hVw0 (by decide))
    have hco_succ := X.co_succ_of_non_maximal_write hnmaxw0 hWw0 hAw0
    obtain ⟨w', hWw', hAw', hcow'⟩ := hco_succ
    have hw' : w' = w0 ∨ w' = w1 := hUniq0 w' hWw' hAw'
    rcases hw' with rfl | rfl
    · exfalso
      exact X.co_false_from_irr hcow' hWf.wf_co
    · exact hcow'
  have hrf : X.rf.get w0 r0 = true := by
    obtain ⟨w, hrfw, hVw⟩ := X.rf_source_of_value_ne_zero hOpr0 hVr0 (by decide)
    obtain ⟨hWw, -, hOwr0, -⟩ := hWf.wf_rf w r0 hrfw
    rcases hUniq1 w hWw hOwr0 with rfl | rfl
    · exact hrfw
    · rw [X.valueAux_write_imm (by decide) hOpw1] at hVw
      cases hVw
  have hfr : X.fr.get r0 w1 = true := X.fr_from_Fr_source hrf hco hWw1 hOr0w1 hD hWf
  have hms : X.ms.get r0 w1 = true := by
    subst hXeq; dsimp only; decide +kernel
  have hpoLoc : X.poLoc.get w1 r0 = true := by
    subst hXeq; dsimp only; decide +kernel
  have hcycle : Relation.TransGen (((X.ms.intersect ((X.rf.union X.co).union X.fr)).union X.poLoc)).toProp w1 w1 := by
    have hsingle : (((X.ms.intersect ((X.rf.union X.co).union X.fr)).union X.poLoc)).get w1 r0 = true := by
      simp
      exact .inr hpoLoc
    have htail : (((X.ms.intersect ((X.rf.union X.co).union X.fr)).union X.poLoc)).get r0 w1 = true := by
      simp
      exact .inl ⟨hms, .inr hfr⟩
    exact .tail (.single hsingle) htail
  exact X.sc_per_location_false_from_cycle hcycle hc

def coww : WFProgram :=
  ⟨ let x : Addr := 0
    { threads := [
        { id := ⟨0, 0, 0⟩,
          instr := [
            .st .weak x (.imm 1),
            .st .weak x (.imm 2)] }] },
      by decide⟩

example : ∀ X ∈ enumerate coww, X.consistent → ¬ (X.state 0 = some 1) := by decide +kernel

theorem coww_forbidden (X : Execution coww.size) (hX : X ∈ enumerate coww) (hc : X.consistent = true)
    (h1 : X.state 0 = some 1) : False := by
  let w0 : Fin coww.size := ⟨0, by decide⟩
  let w1 : Fin coww.size := ⟨1, by decide⟩
  have hWf := X.isWf_of_mem_enumerate hX
  simp only [enumerate, List.mem_flatMap, List.mem_map] at hX
  obtain ⟨_, _, _, _, _, _, hXeq⟩ := hX
  have hWw1 : X.events[w1].isWrite = true := by
    subst hXeq; dsimp only; decide +kernel
  have hAw1 : X.events[w1].addr? = some 0 := by
    subst hXeq; dsimp only; decide +kernel
  have hOpw1 : X.events[w1].op = .write .weak 0 (.imm 2) := by
    subst hXeq; dsimp only; decide +kernel
  have hVw1 : X.value w1 = some 2 := X.valueAux_write_imm (by decide) hOpw1
  have hUniq : ∀ w : Fin coww.size, X.events[w].isWrite = true → X.events[w].addr? = some 0 → w = w0 ∨ w = w1 := by
    subst hXeq; dsimp only; decide +kernel
  have hco : X.co.get w1 w0 = true := by
    have hmax := X.state_maximal_write h1 (by decide)
    have hnmaxw1 : ¬ X.isMaximalWrite 0 w1 := mt (hmax.2 w1) (X.value_neq_from_eq hVw1 (by decide))
    have hco_succ := X.co_succ_of_non_maximal_write hnmaxw1 hWw1 hAw1
    obtain ⟨w', hWw', hAw', hcow'⟩ := hco_succ
    have hw' : w' = w0 ∨ w' = w1 := hUniq w' hWw' hAw'
    rcases hw' with rfl | rfl
    · exact hcow'
    · exfalso
      exact X.co_false_from_irr hcow' hWf.wf_co
  have hms : X.ms.get w1 w0 = true := by
    subst hXeq; dsimp only; decide +kernel
  have hpoLoc : X.poLoc.get w0 w1 = true := by
    subst hXeq; dsimp only; decide +kernel
  have hcycle : Relation.TransGen (((X.ms.intersect ((X.rf.union X.co).union X.fr)).union X.poLoc)).toProp w1 w1 := by
    have hsingle : ((X.ms.intersect ((X.rf.union X.co).union X.fr)).union X.poLoc).get w1 w0 = true := by
      simp
      exact .inl ⟨hms, .inl (.inr hco)⟩
    have htail : ((X.ms.intersect ((X.rf.union X.co).union X.fr)).union X.poLoc).get w0 w1 = true := by
      simp
      exact .inr hpoLoc
    exact .tail (.single hsingle) htail
  exact X.sc_per_location_false_from_cycle hcycle hc

end Litmus

end PTX
