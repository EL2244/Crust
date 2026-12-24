import MinRankToLPN.Merging.Expanding
import MinRankToLPN.Definitions.Merger

/-!
# From one run on formal factors to an identity

We merge pads whose entries are indeterminates. A multilinear form in them is the table of its coefficients, and the product of linear
forms in different factors is the pointwise product of such tables. The outcome is an identity of forms, which holds in every ring.
-/

noncomputable section
namespace MinRankToLPN.Merging
open Finset Complexity

variable {B S : Type} {g r pads : ℕ}

open Classical in
variable (B S g r pads) in
/-- The pads whose entries are indeterminates. -/
def formalPads : Pads ((Fin g → Entry pads r B S) → F2) g r B S where
  entry s u i a ℓ w := (w u).elim 0 fun e => if e.1.val = s ∧ e.2 = (i, a, ℓ) then 1 else 0
  const u w := (w u).elim 1 fun _ => 0
  factors s u :=
    { carrier := {f | ∃ m : Fin pads × Fin r × B × S → F2, (∀ e, s ≤ e.1.val → m e = 0) ∧ ∀ w, f w = (w u).elim 0 m}
      zero_mem' := ⟨0, fun _ _ => rfl, fun w => by cases w u <;> rfl⟩
      add_mem' := fun ⟨m, late, eq⟩ ⟨m', late', eq'⟩ =>
        ⟨m + m', fun e h => by simp [late e h, late' e h], fun w => by rw [Pi.add_apply, eq, eq']; cases w u <;> simp⟩
      neg_mem' := fun ⟨m, late, eq⟩ => ⟨-m, fun e h => by simp [late e h], fun w => by rw [Pi.neg_apply, eq]; cases w u <;> simp⟩ }
  forms s :=
    { carrier := {f | ∀ w u e, w u = some e → s ≤ e.1.val → f w = 0}
      zero_mem' := fun _ _ _ _ _ => rfl
      add_mem' := fun h h' w u e eq late => by simp [h w u e eq late, h' w u e eq late]
      neg_mem' := fun h w u e eq late => by simp [h w u e eq late] }
  factors_mono le := fun _ ⟨m, late, eq⟩ => ⟨m, fun e h => late e (le.trans h), eq⟩
  entry_mem {s _ i a ℓ} := ⟨fun e => if e.1.val = s ∧ e.2 = (i, a, ℓ) then 1 else 0, fun e h => ite_eq_right (by omega), fun _ => rfl⟩
  prod_mem h w u e eq late := by
    rw [Finset.prod_apply]
    refine prod_eq_zero (mem_univ u) ?_
    rcases h u with const | ⟨m, zero, linear⟩
    · simp only [const, eq, Option.elim]
    · rw [linear, eq]
      exact zero e late

variable [Fintype B] [Fintype S] {R : Type} [CommRing R] [Algebra F2 R] (α : Fin g → Entry pads r B S → R)

/-- The value of a multilinear form. -/
def evaluate : ((Fin g → Entry pads r B S) → F2) →+ R :=
  .mk' (fun f => ∑ w, f w • ∏ u, α u (w u)) fun f f' => by simp only [Pi.add_apply, add_smul, sum_add_distrib]

theorem evaluate_prod {x : Fin g → (Fin g → Entry pads r B S) → F2} (c : F2) (m : Fin g → Fin pads × Fin r × B × S → F2)
    (linear : ∀ u w, x u w = (w u).elim c (m u)) : evaluate α (∏ u, x u) = ∏ u, (c • α u none + ∑ e, m u e • α u (some e)) := by
  have split (u : Fin g) : c • α u none + ∑ e, m u e • α u (some e) = ∑ e : Entry pads r B S, e.elim c (m u) • α u e :=
    (Fintype.sum_option fun e : Entry pads r B S => e.elim c (m u) • α u e).symm
  rw [prod_congr rfl fun u _ => split u, Fintype.prod_sum]
  exact sum_congr rfl fun w _ => by simp only [Finset.prod_smul, Finset.prod_apply, linear]

theorem evaluate_noise (j : Fin pads) (c : (Fin g → B) × Option S) :
    evaluate α ((formalPads B S g r pads).noise j c) = padNoise α j c := by
  classical
  obtain ⟨a, _ | ℓ⟩ := c
  · exact map_zero _
  refine (map_sum (evaluate α) (fun i => ∏ u, (formalPads B S g r pads).entry j u i (a u) ℓ) univ).trans (sum_congr rfl fun i _ => ?_)
  refine (evaluate_prod α 0 (fun u e => if e = (j, i, a u, ℓ) then 1 else 0) fun u w => ?_).trans (by simp [ite_smul])
  exact congrArg (Option.elim (w u) 0) (funext fun e => by simp [Prod.ext_iff, Fin.ext_iff])

/-- The pads of a run, after a given first one, written as a list. -/
theorem Pads.Adds.exists_list {A Pos : Type} [CommRing A] {p : Pads A g r B S} {t : ℕ} {v : Pos → A} (adds : p.Adds 1 t v)
    (first : Pos → (Fin g → B) × Option S → ℕ) :
    ∃ (spread : ℕ → Pos → (Fin g → B) × Option S → ℕ) (x : ℕ → (Fin g → B) × Option S → A),
      spread 0 = first ∧ (∀ j c, x j c ∈ p.forms j) ∧
      ∀ ω, ∑ j ∈ range t, ∑ c, spread j ω c • (p.noise j c + x j c) = ∑ c, first ω c • p.noise 0 c + v ω := by
  induction adds with
  | zero => exact ⟨fun _ => first, fun _ _ => 0, rfl, fun _ _ => zero_mem _, fun ω => by simp⟩
  | @step t v new y before hy ih =>
    obtain ⟨spread, x, start, hx, eq⟩ := ih
    have ne : 0 ≠ t := Nat.ne_of_lt before.le
    refine ⟨fun j => if j = t then new else spread j, fun j => if j = t then y else x j, (ite_eq_right ne).trans start,
      fun j c => ?_, fun ω => ?_⟩
    · by_cases h : j = t
      · simpa [h] using hy c
      · simpa [h] using hx j c
    · rw [sum_range_succ, ← add_assoc, ← eq]
      exact congrArg₂ (· + ·) (sum_congr rfl fun j hj => by simp only [ite_eq_right (mem_range.1 hj).ne]) (by simp)

/-- The first pad has a slice for each position, so it covers everything. The others merge its noise. -/
theorem nonempty_merger [Nonempty B] {Pos : Type} {D H : ℕ} (merges : (formalPads B S g r pads).Merges Pos pads H)
    (place : Fin D ↪ Pos) (slice : Pos ↪ S) : Nonempty (Merger g r B S D pads H) := by
  classical
  obtain ⟨a⟩ := ‹Nonempty B›
  let root (ω : Pos) : (Fin g → B) × Option S := (fun _ => a, some (slice ω))
  have start (p : Pads ((Fin g → Entry pads r B S) → F2) g r B S) (ω : Pos) : ∑ i, ∏ u, p.entry 0 u i a (slice ω) ∈ p.forms (0 + 1) :=
    sum_mem fun i _ => p.prod_mem fun u => .inr p.entry_mem
  obtain ⟨ψ, mem, adds⟩ := merges (fun ω => (formalPads B S g r pads).noise 0 (root ω)) (start (formalPads B S g r pads))
  obtain ⟨spread, x, first, early, eq⟩ := adds.exists_list fun ω c => if root ω = c then 1 else 0
  choose m _late linear using mem
  have covers : ∃ t : Fin pads → Matrix ((Fin g → B) × Option S) (Fin D) F2,
      ∑ j : Fin pads, (Matrix.of fun ω c => (spread j (place ω) c : F2)) * t j = 1 := by
    refine ⟨fun j => if j = ⟨0, adds.le⟩ then .of fun c ω => if root (place ω) = c then 1 else 0 else 0, ?_⟩
    rw [Fintype.sum_eq_single (⟨0, adds.le⟩ : Fin pads) fun j ne => by simp only [ite_eq_right ne, Matrix.mul_zero]]
    ext ω ω'
    have same (ω ω' : Fin D) : root (place ω) = root (place ω') ↔ ω = ω' := by simp [root]
    by_cases h : ω = ω' <;> simp [Matrix.mul_apply, Matrix.one_apply, first, same, h, Ne.symm]
  refine ⟨⟨_, fun j => x j, fun h u ω => m h u (place ω), covers,
    fun j c w ne u e h => Nat.lt_of_not_le fun late => ne (early j c w u e h late), fun R _ _ α ω => ?_⟩⟩
  have formal := eq (place ω)
  rw [Fintype.sum_eq_single (root (place ω)) fun c ne => by rw [ite_eq_right ne.symm, zero_smul], ite_eq_left rfl, one_smul,
    add_sub_cancel, sum_range] at formal
  have formal := congrArg (evaluate α) formal
  rw [map_sum, map_sum] at formal
  refine Eq.trans (sum_congr rfl fun j _ => ?_) (formal.trans (sum_congr rfl fun h _ => ?_))
  · rw [map_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [map_nsmul, map_add, evaluate_noise]
    exact Nat.cast_smul_eq_nsmul F2 (spread j (place ω) c) _
  · refine (evaluate_prod α 1 (fun u => m h u (place ω)) fun u w => ?_).trans (by simp only [one_smul])
    rw [Pi.add_apply, linear]
    show (w u).elim 1 (fun _ => 0) + _ = _
    cases w u <;> simp

end MinRankToLPN.Merging
