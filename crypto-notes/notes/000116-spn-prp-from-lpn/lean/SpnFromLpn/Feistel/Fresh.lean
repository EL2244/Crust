import SpnFromLpn.Feistel.Images
import SpnFromLpn.Keyed.Wires
import Shared.Probability.Birthday
import Shared.Probability.Triangular

/-!
# Spreading a difference, and refreshing a register

We follow some fixed queries through a random permutation, and watch for two things. A difference between two queries
*spreads* from one set of wires to another. And if all the queries differ on some wires, other wires may be *refreshed*:
they end up as good as uniform and independent of everything else.
-/

noncomputable section
namespace SpnFromLpn.Feistel
open Complexity Equiv Set

variable {V W ι : Type} {C C' K T U : Set W} {μ ν : Law (Perm (W → F2))} {f : Perm (W → F2)} {p p' δ δ' : ℝ}

/-- `f` merely permutes the values of the wires `K`, whatever the other wires hold. -/
def Permutes (K : Set W) (f : Perm (W → F2)) : Prop := ∀ ⦃x y⦄, EqOn x y K → EqOn (f x) (f y) K

/-- Two states that differ on `C` come to agree on `T` with probability at most `p`. -/
structure Spreads (C T : Set W) (p : ℝ) (μ : Law (Perm (W → F2))) : Prop where
  nonneg : 0 ≤ p
  le : ∀ x y, ¬EqOn x y C → (μ.pr fun f => EqOn (f x) (f y) T) ≤ p

theorem Spreads.mono (h : Spreads C T p μ) (le : p ≤ p') : Spreads C T p' μ :=
  ⟨h.nonneg.trans le, fun x y differ => (h.le x y differ).trans le⟩

theorem Spreads.one : Spreads C C 0 1 := ⟨le_rfl, fun _ _ differ => (ite_eq_right differ).le⟩

theorem Spreads.mul (hν : Spreads C' T p' ν) (hμ : Spreads C C' p μ) : Spreads C T (p' + p) (ν * μ) := by
  refine ⟨add_nonneg hν.nonneg hμ.nonneg, fun x y differ => ?_⟩
  rw [pr_mul']
  refine (μ.ex_le_add_pr hν.nonneg (fun _ => ν.pr_le_one _) fun f => hν.le (f x) (f y)).trans ?_
  linarith [hμ.le x y differ]

variable [Finite W]

/-- A permutation keeps different values different. -/
theorem Permutes.eqOn_of_apply (h : Permutes K f) {x y : W → F2} (same : EqOn (f x) (f y) K) : EqOn x y K := by
  have later (n : ℕ) : EqOn ((f ^ (n + 1)) x) ((f ^ (n + 1)) y) K := by
    induction n with
    | zero => rwa [zero_add, pow_one]
    | succ n ih => rw [pow_succ']; exact h ih
  have period := later (orderOf f - 1)
  rwa [Nat.sub_add_cancel (orderOf_pos f), pow_orderOf_eq_one] at period

theorem spreads_of_permutes (h : ∀ f ∈ μ.support, Permutes K f) : Spreads K K 0 μ :=
  ⟨le_rfl, fun _ _ differ => (Law.pr_eq_zero_iff.2 fun f hf same => differ ((h f hf).eqOn_of_apply same)).le⟩

/-! ## Drawing some wires afresh -/

section
open scoped Classical
variable [Finite ι]

/-- Give the wires `U` independent uniform values in every query. -/
def refresh (U : Set W) (x : ι → W → F2) : Law (ι → W → F2) := law fun (z : ι → W → F2) i => U.piecewise (z i) (x i)

theorem refresh_empty (x : ι → W → F2) : refresh ∅ x = Law.pure x := (law_congr fun z => by simp).trans (law_const x)

theorem refresh_univ (x : ι → W → F2) : refresh univ x = unif _ := (law_congr fun z => by simp).trans law_id

theorem refresh_range [Finite V] (e : V ↪ W) (x : ι → W → F2) :
    refresh (range e) x = law fun (y : ι → V → F2) i => Function.extend e (y i) (x i) := by
  rw [← law_comp (law_restrict₂ (Ω := F2) (M := ι) Function.injective_id e.injective)]
  exact law_congr fun z => funext fun i => funext_inside_outside e (by simp [e.injective]) fun w h => by simp [h]

theorem bind_refresh_refresh (m : Law (ι → W → F2)) : (m.bind (refresh U)).bind (refresh T) = m.bind (refresh (U ∪ T)) := by
  have swap : Function.Involutive fun z : (ι → W → F2) × (ι → W → F2) =>
      (fun i => T.piecewise (z.2 i) (z.1 i), fun i => T.piecewise (z.1 i) (z.2 i)) := fun z => by
    ext i w <;> by_cases h : w ∈ T <;> simp [h]
  refine (Law.bind_bind ..).trans (m.bind_congr fun x => ?_)
  refine (law_prod fun (z : (ι → W → F2) × (ι → W → F2)) i =>
    T.piecewise (z.2 i) (U.piecewise (z.1 i) (x i))).symm.trans ?_
  refine .trans (law_congr fun z => ?_) (law_comp (law_fst_of_bijective swap.bijective) _)
  funext i w
  by_cases hT : w ∈ T <;> by_cases hU : w ∈ U <;> simp [hT, hU]

/-- If `f` permutes the values of the other wires, then fresh wires stay fresh. -/
theorem Permutes.refresh_map (h : Permutes Uᶜ f) (x : ι → W → F2) :
    ((refresh U x).map fun y i => f (y i)) = refresh U fun i => f (x i) := by
  let move (z : ι → W → F2) (i : ι) := U.piecewise (f (U.piecewise (z i) (x i))) (z i)
  have moved (z i) : f (U.piecewise (z i) (x i)) = U.piecewise (move z i) (f (x i)) := funext fun w => by
    by_cases hw : w ∈ U
    · simp [move, hw]
    · exact (h (U.piecewise_eqOn_compl ..) hw).trans (U.piecewise_eqOn_compl _ _ hw).symm
  have injective : Function.Injective move := fun z z' same => funext fun i => funext fun w => by
    by_cases hw : w ∈ U
    · have inputs : U.piecewise (z i) (x i) = U.piecewise (z' i) (x i) := f.injective (by rw [moved, moved, same])
      simpa [hw] using congrFun inputs w
    · simpa [move, hw] using congrFun₂ same i w
  exact (law_congr fun z => funext (moved z)).trans
    (law_comp (law_bijective injective.bijective_of_finite) fun z i => U.piecewise (z i) (f (x i)))

theorem bind_refresh_images (h : ∀ f ∈ ν.support, Permutes Uᶜ f) (m : Law (ι → W → F2)) :
    (m.bind (refresh U)).bind (images ν) = (m.bind (images ν)).bind (refresh U) := by
  rw [Law.bind_bind, Law.bind_bind]
  exact m.bind_congr fun x => (Law.bind_comm (refresh U x) ν _).trans
    (ν.bind_congr_support fun f hf => (h f hf).refresh_map x)

end

/-- If `q` queries all differ on `C`, then drawing the wires `T` afresh after `μ` changes their law by at most `q² δ`. -/
structure Refreshes (C T : Set W) (δ : ℝ) (μ : Law (Perm (W → F2))) : Prop where
  nonneg : 0 ≤ δ
  close : ∀ (ι : Type) [Fintype ι] (x : ι → W → F2), (∀ i j, EqOn (x i) (x j) C → i = j) →
    Close (Fintype.card ι ^ 2 * δ) (images μ x) ((images μ x).bind (refresh T))

theorem Refreshes.mono (h : Refreshes C T δ μ) (le : δ ≤ δ') : Refreshes C T δ' μ :=
  ⟨h.nonneg.trans le, fun ι _ x distinct => (h.close ι x distinct).mono (by gcongr)⟩

theorem refreshes_empty : Refreshes C ∅ 0 μ :=
  ⟨le_rfl, fun ι _ x _ => .of_eq (by rw [Law.bind_congr _ refresh_empty]; rfl) (by simp)⟩

/-- The queries may be made to differ first. -/
theorem Refreshes.mul_spreads (hν : Refreshes C' T δ ν) (hμ : Spreads C C' p μ) : Refreshes C T (δ + p) (ν * μ) := by
  refine ⟨add_nonneg hν.nonneg hμ.nonneg, fun ι _ x distinct => ?_⟩
  have rare : ((images μ x).pr fun y => ∃ i : ι × ι, i.1 ≠ i.2 ∧ EqOn (y i.1) (y i.2) C') ≤ Fintype.card (ι × ι) * p :=
    Law.pr_exists_le_card_mul_const _ fun i => by
      by_cases same : i.1 = i.2
      · exact (Law.pr_eq_zero _ fun _ h => h.1 same).trans_le hμ.nonneg
      · exact (μ.pr_mono fun _ => And.right).trans (hμ.le (x i.1) (x i.2) (mt (distinct _ _) same))
  rw [images_mul, Law.bind_bind]
  refine (Close.bind_of_bad _ (bad := fun y => ∃ i : ι × ι, i.1 ≠ i.2 ∧ EqOn (y i.1) (y i.2) C')
    (mul_nonneg (sq_nonneg _) hν.nonneg) fun y good =>
      hν.close ι y fun i j same => Classical.byContradiction fun ne => good ⟨(i, j), ne, same⟩).mono ?_
  rw [Fintype.card_prod, Nat.cast_mul] at rare
  linarith

/-- Wires stay fresh as long as no others are computed from them. -/
theorem Refreshes.stays (h : Refreshes C T δ μ) (hν : ∀ f ∈ ν.support, Permutes Tᶜ f) : Refreshes C T δ (ν * μ) := by
  refine ⟨h.nonneg, fun ι _ x distinct => ?_⟩
  rw [images_mul, ← bind_refresh_images hν]
  exact (h.close ι x distinct).bind_left _

/-- They also stay fresh if the wires `T` that are computed from them become fresh in turn. -/
theorem Refreshes.union (old : Refreshes C U δ μ) (new : Refreshes C T δ' (ν * μ))
    (hT : ∀ f ∈ ν.support, Permutes Tᶜ f) (hU : ∀ f ∈ ν.support, Permutes (U ∪ T)ᶜ f) :
    Refreshes C (U ∪ T) (δ' + δ) (ν * μ) := by
  refine ⟨add_nonneg new.nonneg old.nonneg, fun ι _ x distinct => ?_⟩
  have both := ((old.close ι x distinct).bind_left (refresh T)).bind_left (images ν)
  rw [bind_refresh_refresh, bind_refresh_images hT, bind_refresh_images hU, ← images_mul] at both
  exact ((new.close ι x distinct).trans both).mono (mul_add ..).ge

/-- Fresh values are different, if they are long enough. -/
theorem Refreshes.spreads [Fintype V] {e : V ↪ W} (h : Refreshes C (range e) δ μ) (long : 1 / 2 ^ Fintype.card V ≤ δ) :
    Spreads C (range e) (8 * δ) μ := by
  classical
  refine ⟨by linarith [h.nonneg], fun x y differ => ?_⟩
  have close := h.close Bool (cond · x y) fun i j same => by
    cases i <;> cases j
    exacts [rfl, (differ same.symm).elim, (differ same).elim, rfl]
  have birthday := pr_not_injective (ι := Bool) (α := V → F2)
  rw [Fintype.card_fun, ZMod.card, ← mul_one_div] at birthday
  simp only [Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat] at birthday close
  have fresh (z : Bool → W → F2) : ((refresh (range e) z).pr fun u => EqOn (u true) (u false) (range e)) ≤ 4 * δ := by
    rw [refresh_range, pr_law]
    refine (Law.pr_mono _ fun u same injective => ?_).trans (birthday.trans (by linarith))
    exact injective.ne Bool.false_ne_true (funext fun v => by simpa [e.injective] using (same (mem_range_self v)).symm)
  refine (close.pr_le fun u => EqOn (u true) (u false) (range e)).trans ?_
  rw [Law.pr_bind]
  linarith [(images μ (cond · x y)).ex_le_const fresh]

theorem Refreshes.randomizes (h : Refreshes univ univ δ μ) : Randomizes δ μ := fun ι _ x distinct => by
  have close := h.close ι x fun i j same => distinct ((eqOn_univ _ _).1 same)
  rwa [Law.bind_congr _ refresh_univ, Law.bind_const] at close

end SpnFromLpn.Feistel
