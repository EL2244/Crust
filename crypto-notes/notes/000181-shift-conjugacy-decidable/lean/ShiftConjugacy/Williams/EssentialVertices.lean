import ShiftConjugacy.Williams.Rays
/-!
# Essential vertices

A vertex is essential if it lies on a bi-infinite path. The others can be deleted one source or sink at a time. Rays
end only at essential vertices, but their classes still determine an isomorphism (`Induces.unique`).
-/
namespace ShiftConjugacy
open Finset
variable {ι κ : Type} {A : Matrix ι ι ℕ}

/-- In a subgraph with no source or sink, every edge lies on a point. -/
theorem exists_point_through {P : ι → Prop} (succ : ∀ v, P v → ∃ w, A v w ≠ 0 ∧ P w)
    (pred : ∀ v, P v → ∃ u, A u v ≠ 0 ∧ P u) (e : Arc A) (src : P e.1) (tgt : P e.2.1) (s : ℤ) :
    ∃ x : edgeShift A, arcAt x s = e := by
  obtain ⟨q, first, hq⟩ := exists_walk (P := fun e : Arc A => P e.1) (r := fun e e' => e'.2.1 = e.1)
    (fun e he => let ⟨u, edge, hu⟩ := pred _ he; ⟨⟨u, _, 0, Nat.pos_of_ne_zero edge⟩, rfl, hu⟩) src
  have last : q (s - s).toNat = e := by rwa [sub_self]
  obtain ⟨x, hx⟩ := exists_extension succ (fun i => q (s - i).toNat) s
    (fun i hi => by rw [show (s - i).toNat = (s - (i + 1)).toNat + 1 by omega]; exact hq _) (by rwa [last])
  exact ⟨x, (hx s le_rfl).trans last⟩

/-- Some point passes through the vertex. -/
def Essential (A : Matrix ι ι ℕ) (v : ι) : Prop := ∃ (x : edgeShift A) (i : ℤ), (x.1 i).src = v

theorem Essential.succ (v : ι) : Essential A v → ∃ w, A v w ≠ 0 ∧ Essential A w := by
  rintro ⟨x, i, rfl⟩
  exact ⟨_, Nat.ne_zero_of_lt (x.2 i).1, x, _, (x.2 i).2.symm⟩

theorem Essential.pred (v : ι) : Essential A v → ∃ u, A u v ≠ 0 ∧ Essential A u := by
  rintro ⟨x, i, rfl⟩
  exact ⟨_, src_eq_tgt x i ▸ Nat.ne_zero_of_lt (x.2 (i - 1)).1, x, _, rfl⟩

theorem essential_of_closed {P : ι → Prop} (succ : ∀ v, P v → ∃ w, A v w ≠ 0 ∧ P w)
    (pred : ∀ v, P v → ∃ u, A u v ≠ 0 ∧ P u) {v : ι} (hv : P v) : Essential A v := by
  obtain ⟨w, edge, hw⟩ := succ v hv
  obtain ⟨x, hx⟩ := exists_point_through succ pred ⟨v, w, 0, Nat.pos_of_ne_zero edge⟩ hv hw 0
  exact ⟨x, 0, congrArg Sigma.fst hx⟩

variable [Fintype ι] [DecidableEq ι]

/-- What is kept when a source or a sink is deleted passes from the whole graph to its essential part. -/
theorem essential_induction {P : Finset ι → Prop} (whole : P univ)
    (delete : ∀ U v, ¬ Essential A v → (∀ w ∈ U, A v w = 0) ∨ (∀ u ∈ U, A u v = 0) → P U → P (U.erase v)) :
    ∃ U, (∀ v, v ∈ U ↔ Essential A v) ∧ P U := by
  suffices ∀ U, (∀ v, Essential A v → v ∈ U) → P U → ∃ U, (∀ v, v ∈ U ↔ Essential A v) ∧ P U from
    this univ (by simp) whole
  intro U
  induction U using Finset.strongInduction with | _ U ih => ?_
  intro sub hU
  by_cases h : ∃ v ∈ U, (∀ w ∈ U, A v w = 0) ∨ (∀ u ∈ U, A u v = 0)
  · obtain ⟨v, hv, dead⟩ := h
    have inessential : ¬ Essential A v := fun h => by
      obtain ⟨w, out, hw⟩ := h.succ
      obtain ⟨u, into, hu⟩ := h.pred
      exact dead.elim (fun h => out (h w (sub w hw))) fun h => into (h u (sub u hu))
    exact ih _ (erase_ssubset hv) (fun w hw => mem_erase.2 ⟨fun e => inessential (e ▸ hw), sub w hw⟩)
      (delete U v inessential dead hU)
  · exact ⟨U, fun v => ⟨essential_of_closed (P := (· ∈ U)) (by grind) (by grind), sub v⟩, hU⟩

/-- A walk that never ends meets an essential vertex, because deleting a source or a sink leaves such a walk. -/
theorem exists_essential {P : ι → Prop} (succ : ∀ v, P v → ∃ w, A v w ≠ 0 ∧ P w) (some : ∃ v, P v) :
    ∃ v, P v ∧ Essential A v := by
  let Endless (U : Finset ι) := (∃ v, P v ∧ v ∈ U) ∧ ∀ v, P v → v ∈ U → ∃ w, A v w ≠ 0 ∧ P w ∧ w ∈ U
  have delete (U z) (dead : (∀ w ∈ U, A z w = 0) ∨ (∀ u ∈ U, A u z = 0)) : Endless U → Endless (U.erase z) := by
    rintro ⟨⟨v, hv, mem⟩, succ⟩
    have next (v) (hv : P v) (mem : v ∈ U) : ∃ w, A v w ≠ 0 ∧ P w ∧ w ∈ U.erase z := by
      obtain ⟨w, into, hw, mem'⟩ := succ v hv mem
      obtain ⟨w', out, -, mem''⟩ := succ w hw mem'
      refine ⟨w, into, hw, mem_erase.2 ⟨?_, mem'⟩⟩
      rintro rfl
      exact dead.elim (fun h => out (h w' mem'')) fun h => into (h v mem)
    exact ⟨(next v hv mem).imp fun _ => And.right, fun v hv mem => next v hv (mem_of_mem_erase mem)⟩
  have whole : Endless univ := by simpa [Endless] using ⟨some, succ⟩
  obtain ⟨U, essential, ⟨v, hv, mem⟩, -⟩ := essential_induction whole fun U z _ => delete U z
  exact ⟨v, hv, (essential v).1 mem⟩

/-- **A map induces at most one isomorphism.** If two differ at a generator, then they differ at a successor, and so at
the class of a ray. -/
theorem Induces.unique [Fintype κ] [DecidableEq κ] {B : Matrix κ κ ℕ} {h : edgeShift A → edgeShift B}
    {φ ψ : ModuleIso A B} (hφ : Induces h φ) (hψ : Induces h ψ) : φ = ψ := by
  let Differ (v : ι) := ∃ s, φ (generator A s v) ≠ ψ (generator A s v)
  have successor (v : ι) : Differ v → ∃ w, A v w ≠ 0 ∧ Differ w := fun ⟨s, ne⟩ => by
    by_contra none
    refine ne ?_
    simp only [generator_succ A s v, map_sum, map_nsmul]
    refine sum_congr rfl fun w _ => by_contra fun ne => none ⟨w, fun e => ?_, s + 1, fun e => ?_⟩ <;> simp [e] at ne
  have generators (v s) : φ (generator A s v) = ψ (generator A s v) := by_contra fun ne => by
    obtain ⟨_, ⟨s, ne⟩, x, i, rfl⟩ := exists_essential successor ⟨v, s, ne⟩
    have same := (induces_iff.1 hφ (shiftBy A (i - s) x) s).unique (induces_iff.1 hψ _ s)
    exact ne (by simpa [rayClass] using same)
  refine LinearEquiv.ext fun d => ?_
  obtain ⟨s, v, rfl⟩ := exists_atLevel d
  simp only [atLevel_eq_sum, map_sum, map_zsmul, generators]

end ShiftConjugacy
