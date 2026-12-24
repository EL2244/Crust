import RefutingSat.Dense.Walks.LongWalks

/-!
# Leaving only one solution (Lemma 10.9)

We add equations to the system. Long equations leave only a linear space of solutions. We then guess its dimension, and
prescribe random values for two more random variables than that. With noticeable probability exactly one solution is
left.
-/

noncomputable section
namespace RefutingSat.Dense.Walks
open Complexity Finset

variable {V I : Type} [Fintype V] [Nonempty V] [Fintype I] {H : System V I} {Λ : ℕ}

/-- A uniform choice among the equations `U j` and the equations `x (p i) = c i`. -/
def oneOf {r k : ℕ} (U : Fin r → Equation V) (p : Fin (k + 2) → V) (c : Fin (k + 2) → F2) : Law (Equation V) :=
  law (Sum.elim U fun i => ([p i], c i))

/-- The random family of added equations. We keep a family in the form in which it is used, as a uniform member. -/
def added (H : System V I) (Λ : ℕ) : Law (Law (Equation V)) :=
  ((longEquation H Λ).iid (Fin (Λ ^ 2))).bind fun U => (unif (Fin (2 * Λ + 1))).bind fun k =>
    (unif (Fin (k + 2) → V)).bind fun p => (unif (Fin (k + 2) → F2)).map (oneOf U p)

/-- The paper's (Solution), (Special) and (Unique): `x` solves the added equations `R`, their letters can be absorbed
safely, and a difference of solutions that seems to satisfy them is nearly zero. -/
structure Isolates (H : System V I) (Λ : ℕ) (R : Law (Equation V)) (x : V → F2) : Prop where
  error : H.error x ≤ tiny Λ 27
  solves : wrong x R = 0
  special : load (H.stepError x) R ≤ tiny Λ 22
  unique (z : V → F2) : Near H Λ z → 1 - tiny Λ 3 ≤ R.ex (reading H z ·.1) → weight z ≤ 18 * tiny Λ 3

theorem mul_le_ex {α : Type} (μ : Law α) {φ : α → ℝ} {bad : α → Prop} {c p : ℝ} (nonneg : ∀ a, 0 ≤ φ a) (pos : 0 ≤ c)
    (rare : μ.pr bad ≤ 1 - p) (le : ∀ a, ¬bad a → c ≤ φ a) : p * c ≤ μ.ex φ := by
  classical
  refine le_trans ?_ (μ.ex_mono (φ := fun a => if bad a then 0 else c) fun a => ?_)
  · rw [Law.ex_ite]
    linarith [mul_le_mul_of_nonneg_right rare pos]
  · split_ifs with h
    exacts [nonneg a, le a h]

/-- **Prescribing values,** after Valiant and Vazirani. Let `Y` be a space of dimension `k`. Often `k + 2` random variables
avoid a small set and tell the members of `Y` apart, and random values for them are those of a member of `x + Y`. -/
theorem prescribed_values (large : Large Λ) {Y : Submodule F2 (V → F2)} {k : ℕ} (dimension : Module.finrank F2 Y = k)
    (few : k ≤ 2 * Λ) (balanced : ∀ z ∈ Y, z ≠ 0 → 1 / 2 - 4 * tiny Λ 3 ≤ weight z)
    {Costly : V → Prop} (rare : (unif V).pr Costly ≤ tiny Λ 3) (x : V → F2) :
    1 / 4 * (1 / 4) ≤ (unif (Fin (k + 2) → V)).ex fun p => (unif (Fin (k + 2) → F2)).pr fun c =>
      (∀ i, ¬Costly (p i)) ∧ (∀ z ∈ Y, (∀ i, z (p i) = 0) → z = 0) ∧ ∃ z ∈ Y, (fun i => (x + z) (p i)) = c := by
  classical
  have size : Fintype.card Y = 2 ^ k := by rw [Module.card_eq_pow_finrank (K := F2), ZMod.card, dimension]
  have short : ((k + 2 : ℕ) : ℝ) * tiny Λ 3 ≤ 1 / 100 := by
    have : ((k + 2 : ℕ) : ℝ) ≤ 3 * Λ := by
      have : 100000000 ≤ Λ := large
      exact_mod_cast (by omega : k + 2 ≤ 3 * Λ)
    linarith [mul_le_mul_of_nonneg_right this (large.tiny_pos 3).le, large.pow_mul_tiny 1 2 3, large.small 2]
  refine mul_le_ex _ (bad := fun p => (∃ i, Costly (p i)) ∨ ∃ z ∈ univ.erase (0 : Y), ∀ i, z.1 (p i) = 0)
    (fun _ => Law.pr_nonneg _ _) (by norm_num) ((Law.pr_or_le _ _ _).trans ?_) fun p good => ?_
  · have costly := Law.pr_exists_le_card_mul_const (unif (Fin (k + 2) → V)) (E := fun i p => Costly (p i))
      (p := tiny Λ 3) fun i => (pr_unif_comp (law_apply (K := fun _ => V) i) Costly).trans_le rare
    have missed := Law.pr_exists_mem_le_card_mul (unif (Fin (k + 2) → V)) (univ.erase (0 : Y))
      (E := fun z p => ∀ i, z.1 (p i) = 0) (p := (1 / 2) ^ (k + 2) * 2) fun ⟨z, mem⟩ ne => by
        have near : (unif V).pr (z · = 0) ≤ 1 / 2 * (1 + 8 * tiny Λ 3) := by
          have := balanced z mem (by simpa using ne)
          rw [weight, Law.pr_not] at this
          linarith
        have power : (1 + 8 * tiny Λ 3) ^ (k + 2) ≤ 2 :=
          (Real.one_add_pow_le_exp_mul (by linarith [large.tiny_pos 3]) _).trans
            ((Real.exp_le_exp.2 (show _ ≤ 1 / 2 by linarith)).trans
              ((Real.exp_le_one_add_add_sq (by norm_num)).trans (by norm_num)))
        rw [pr_unif_forall (z · = 0), Fintype.card_fin]
        exact ((pow_le_pow_left₀ (Law.pr_nonneg _ _) near _).trans (mul_pow _ _ _).le).trans
          (mul_le_mul_of_nonneg_left power (by positivity))
    have card : ((univ.erase (0 : Y)).card : ℝ) ≤ 2 ^ k := by exact_mod_cast card_erase_le.trans size.le
    replace missed := missed.trans (mul_le_mul_of_nonneg_right card (by positivity))
    have one : (2 : ℝ) ^ k * (1 / 2) ^ k = 1 := by rw [← mul_pow]; norm_num
    rw [pow_add, ← mul_assoc, ← mul_assoc, one] at missed
    rw [Fintype.card_fin] at costly
    linarith
  · have apart (z) (mem : z ∈ Y) (vanishes : ∀ i, z (p i) = 0) : z = 0 :=
      by_contra fun ne => good (.inr ⟨⟨z, mem⟩, by simpa using ne, vanishes⟩)
    have different : Function.Injective fun (z : Y) i => (x + z.1) (p i) := fun z z' same =>
      Subtype.ext <| sub_eq_zero.1 <| apart _ (z - z').2 fun i => sub_eq_zero.2 (add_left_cancel (congrFun same i))
    refine le_trans ?_ (Law.pr_mono _ (E := (· ∈ univ.map ⟨_, different⟩)) fun c mem =>
      have ⟨z, _, values⟩ := mem_map.1 mem
      ⟨fun i costly => good (.inl ⟨i, costly⟩), apart, z, z.2, values⟩)
    rw [pr_unif_mem, card_map, card_univ, size, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact le_of_eq (by push_cast; field_simp; ring)

variable (quasi : H.Quasirandom Λ) (large : Large Λ)
include quasi large

/-- If the added equations are few, and read the members of the solution space correctly, then it is enough to exclude
these. -/
theorem IsSolutionSpace.unique {Z : Submodule F2 (V → F2)} {cost : V → ℝ} (space : IsSolutionSpace H Λ Z cost)
    {ι : Type} [Fintype ι] [Nonempty ι] (F : ι → Equation V) (few : Fintype.card ι ≤ 2 * Λ ^ 2)
    (safe : ∀ i, total cost (F i).1 ≤ tiny Λ 22) (excluded : ∀ z ∈ Z, (∀ i, total z (F i).1 = 0) → z = 0) {τ : V → F2}
    (better : (∀ i, 1 / 2 ≤ reading H τ (F i).1) →
      ∃ z, H.homogeneous.error z ≤ tiny Λ 29 ∧ weight (τ + z) ≤ 12 * tiny Λ 3)
    (passes : 1 - tiny Λ 3 ≤ (law F).ex (reading H τ ·.1)) : weight τ ≤ 18 * tiny Λ 3 := by
  have h : Reversible H := quasi.reversible
  have all (i) : 1 / 2 ≤ reading H τ (F i).1 := by
    have one := single_le_sum (fun i _ => sub_nonneg.2 (h.reading_le_one τ (F i).1)) (mem_univ i)
    rw [sum_eq_card_mul_ex_unif, Law.ex_sub, Law.ex_const] at one
    replace one := one.trans (mul_le_mul_of_nonneg_left (sub_le_comm.1 passes) (Nat.cast_nonneg _))
    have card : (Fintype.card ι : ℝ) ≤ 2 * Λ ^ 2 := by exact_mod_cast few
    linarith [mul_le_mul_of_nonneg_right card (large.tiny_pos 3).le, large.pow_mul_tiny 2 1 3, large.small 1]
  obtain ⟨z, good, close⟩ := better all
  obtain ⟨z', mem, close'⟩ := space.covers z good
  replace close' := Near.close quasi large (good.trans (by linarith [large.gap 3 29, large.tiny_pos 29]))
    ((space.error z' mem).trans (by linarith [large.gap 3 28, large.tiny_pos 28])) close'
  replace close : weight (τ + z') ≤ 18 * tiny Λ 3 := by linarith [weight_triangle τ z z']
  suffices z' = 0 by rwa [this, add_zero] at close
  refine excluded z' mem fun i => by_contra fun odd => ?_
  have correct := (abs_le.1 (h.reading_true z' (F i).1)).2
  rw [F2.eq_one_of_ne_zero odd, bitSign_one] at correct
  linarith [all i, reading_close quasi τ z' (F i).1, large.mul_le 2 close, large.small 2, large.small 22,
    (total_mono (space.steps z' mem) (F i).1).trans (safe i)]

/-- **Lemma 10.9.** With noticeable probability, the added equations isolate a solution. -/
theorem added_isolates {x : V → F2} (solves : H.error x ≤ tiny Λ 40) :
    tiny Λ 2 ≤ (added H Λ).pr fun R => ∃ x, Isolates H Λ R x := by
  classical
  have h : Reversible H := quasi.reversible
  obtain ⟨Z, cost, space⟩ := exists_solutionSpace quasi large
  have steps : (unif V).ex (H.stepError x) ≤ 2 * tiny Λ 39 :=
    (quasi.absorbs x).trans (large.mul_le 39 (k := 40) (by linarith [tolerance_eq Λ]))
  -- The harm that any of the solutions `x + z` does to a step.
  obtain ⟨harm, harm_eq⟩ : ∃ harm, harm = fun a => H.stepError x a + cost a := ⟨_, rfl⟩
  have bound (z) (mem : z ∈ Z) (a) : H.stepError (x + z) a ≤ harm a :=
    harm_eq ▸ (stepError_add H x z a).trans (add_le_add le_rfl (space.steps z mem a))
  have nonneg (a) : 0 ≤ harm a := (stepError_nonneg H _ a).trans (bound 0 Z.zero_mem a)
  have mean : (unif V).ex harm ≤ 1 * tiny Λ 26 := by
    rw [harm_eq, Law.ex_add]
    linarith [space.cheap, large.gap 26 27, large.gap 26 39, large.tiny_pos 26]
  have correct : wrong x (longEquation H Λ) ≤ tiny Λ 3 := by
    have letters : load (H.stepError x) (given H) ≤ 7 * tiny Λ 39 := by
      linarith [load_given quasi large (stepError_nonneg H x) (stepError_le_one H x), large.gap 39 40,
        large.tiny_pos 40]
    have := (h.wrong_shorten x _).trans
      (add_le_add (wrong_upTo (given H) x (Λ ^ 30)) (load_upTo (given H) (stepError_nonneg H x) (Λ ^ 30)))
    rw [wrong_given, Nat.cast_pow, ← longEquation] at this
    linarith [large.pow_mul_le 30 9 letters, large.pow_mul_le 30 10 (solves.trans (one_mul _).ge), large.gap 3 9,
      large.gap 3 10, large.tiny_pos 3]
  have safe := large.markov (longEquation H Λ) (fun e => total_nonneg nonneg e.1) 22 3
    ((load_shorten_le quasi nonneg _).trans (large.mul_le 25 mean))
  have faulty := Law.pr_exists_le_card_mul_const ((longEquation H Λ).iid (Fin (Λ ^ 2))) fun j =>
    (Law.pr_pi_apply (fun _ => longEquation H Λ) j fun e => residue x e ≠ 0 ∨ tiny Λ 22 < total harm e.1).le.trans
      ((Law.pr_or_le _ _ _).trans (add_le_add correct safe))
  rw [added, Law.pr_bind]
  refine le_trans ?_ (mul_le_ex _ (p := 1 / 2) (c := 1 / (2 * Λ + 1 : ℕ) * (1 / 4 * (1 / 4)))
    (fun _ => Law.pr_nonneg _ _) (by positivity)
    (((Law.pr_or_le _ _ _).trans (add_le_add faulty (longEquations_exclude quasi large))).trans ?_)
    fun U good => ?_)
  · have : 32 * tiny Λ 2 ≤ 1 / (2 * Λ + 1 : ℕ) := by
      rw [le_div_iff₀ (by positivity)]
      push_cast
      linarith [large.pow_mul_tiny 1 1 2, large.small 1, large.small 2]
    linarith
  · rw [Fintype.card_fin, Nat.cast_pow]
    linarith [large.pow_mul_tiny 2 1 3, large.small 1]
  -- The long equations are good. Prescribe values to single out one of the solutions that they leave.
  obtain ⟨Y, left⟩ : ∃ Y : Submodule F2 (V → F2), ∀ {z}, z ∈ Y ↔ z ∈ Z ∧ ∀ j, total z (U j).1 = 0 :=
    ⟨Z ⊓ ⨅ j, LinearMap.ker (F2.linearMap (.mk' (total (M := F2) · (U j).1) (total_add · · _))), by simp⟩
  obtain ⟨k, dimension, le⟩ : ∃ k, Module.finrank F2 Y = k ∧ k ≤ 2 * Λ :=
    ⟨_, rfl, (Submodule.finrank_mono fun _ mem => (left.1 mem).1).trans space.few⟩
  have often := prescribed_values large dimension le
    (fun z mem ne => Near.balanced quasi large ((space.error z (left.1 mem).1).trans
      (by linarith [large.gap 3 28, large.tiny_pos 28])) (space.far z (left.1 mem).1 ne))
    ((large.markov (unif V) nonneg 22 4 mean).trans (by linarith [large.gap 3 4, large.tiny_pos 4])) x
  rw [Law.pr_bind]
  refine le_trans ?_ (Law.mass_mul_le_ex _ (fun _ => Law.pr_nonneg _ _) (⟨k, Nat.lt_succ_of_le le⟩ : Fin (2 * Λ + 1)))
  rw [mass_unif, Fintype.card_fin, Law.pr_bind]
  refine mul_le_mul_of_nonneg_left (often.trans (Law.ex_mono _ fun p => ?_)) (by positivity)
  rw [Law.pr_map]
  refine Law.pr_mono _ fun c ⟨cheap, apart, z, mem, values⟩ => ?_
  rw [left] at mem
  have harmless : ∀ i, total harm (Sum.elim U (fun i => ([p i], c i)) i).1 ≤ tiny Λ 22
    | .inl j => not_lt.1 fun costly => good (.inl ⟨j, .inr costly⟩)
    | .inr i => by simpa using cheap i
  refine ⟨x + z, ?_, (pr_law _ _).trans (Law.pr_eq_zero _ ?_), ?_, fun τ near => ?_⟩
  · linarith [error_add H x z, space.error z mem.1, large.gap 27 28, large.gap 27 40, large.tiny_pos 27]
  · rintro (j | i) violated
    · rw [Sum.elim_inl, residue, total_add, mem.2, add_zero] at violated
      exact good (.inl ⟨j, .inl violated⟩)
    · simp [residue, ← values, F2.module_add_self] at violated
  · exact (unif _).ex_le_const fun i => (total_mono (bound z mem.1) _).trans (harmless i)
  · have big : 100000000 ≤ Λ := large
    exact space.unique quasi large _ (by simp; nlinarith)
      (fun i => (total_mono (fun a => harm_eq ▸ le_add_of_nonneg_left (stepError_nonneg H x a)) _).trans (harmless i))
      (fun z mem all => apart z (left.2 ⟨mem, fun j => all (.inl j)⟩) fun i => by simpa using all (.inr i))
      fun all => by_contra fun none => good (.inr ⟨τ, near, fun j => all (.inl j), none⟩)

end RefutingSat.Dense.Walks
