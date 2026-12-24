import OneHardCode.Hinting.Tables

/-!
# A parity that is hard to compute

An output of the generator has a key, and a uniform string has none. A few random linear equations, as in Valiant and Vazirani's
reduction, turn this into a difference between an odd and an even number of solutions.

This is the paper's (13.5). We use the generator where the paper uses one syndrome, and fix the equations by averaging.
-/

noncomputable section
namespace OneHardCode.Hinting
open Complexity Fintype

variable {𝒦 Ω A : Type} [Fintype 𝒦] [AddCommGroup A] [Module F2 A] [Fintype A] {size leaves degree : ℕ} {ε : ℝ}

/-- If a random affine map is expected to vanish at about one third of a point of `S`, it often vanishes at exactly one. -/
theorem pr_isolates (V : Type) [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] (S : Finset A)
    (lower : card V ≤ 4 * S.card) (upper : 2 * S.card ≤ card V) :
    1 / 8 ≤ (unif (AffineTable A V)).pr fun h => (S.filter fun x => valueAt h x = 0).card = 1 := by
  classical
  let hit (x : A) (h : AffineTable A V) : ℝ := if valueAt h x = 0 then 1 else 0
  -- The values at different points are uniform and pairwise independent.
  have one (x) : (unif _).ex (hit x) = 1 / card V :=
    (Law.pr_eq _ _).symm.trans (pr_eq_of_unif (law_onto (fun v => ⟨(v, 0), by simp⟩) (by unfold valueAt; affine)) 0)
  have two (x y) : ((unif _).ex fun h => hit x h * hit y h) ≤ (if x = y then 1 / (card V : ℝ) else 0) + (1 / card V) ^ 2 := by
    split_ifs with same
    · refine le_add_of_le_of_nonneg (le_of_eq_of_le (Law.ex_congr _ fun h => ?_) (one y).le) (by positivity)
      simp +contextual [hit, same]
    have onto : Function.Surjective fun h : AffineTable A V => (valueAt h x, valueAt h y) := fun p =>
      let ⟨t, ht⟩ := exists_table_at x y p.1
      let ⟨t', ht'⟩ := exists_table_at y x p.2
      ⟨t + t', by simp [valueAt_add, ht, ht', same, Ne.symm same]⟩
    refine le_of_eq (Eq.trans ?_ ((pr_eq_of_unif (law_onto onto (by unfold valueAt; affine)) (0, 0)).trans (by simp [sq])))
    rw [Law.pr_eq]
    exact Law.ex_congr _ fun h => by by_cases e : valueAt h x = 0 <;> simp [hit, e]
  -- If there are `n` zeros, then `2n - n²` is at most the indicator of `n = 1`.
  have pointwise (h : AffineTable A V) : 2 * ∑ x ∈ S, hit x h - ∑ x ∈ S, ∑ y ∈ S, hit x h * hit y h ≤
      if (S.filter fun x => valueAt h x = 0).card = 1 then 1 else 0 := by
    rw [← Finset.sum_mul_sum,
      show ∑ x ∈ S, hit x h = (S.filter fun x => valueAt h x = 0).card from (Finset.natCast_card_filter ..).symm]
    rcases (S.filter fun x => valueAt h x = 0).card with _ | _ | n
    · simp
    · norm_num
    · rw [ite_eq_right (by omega)]
      push_cast
      nlinarith [n.cast_nonneg (α := ℝ)]
  rw [Law.pr_eq]
  refine le_trans ?_ (Law.ex_mono _ pointwise)
  have pairs := Finset.sum_le_sum (s := S) fun x _ => Finset.sum_le_sum (s := S) fun y _ => two x y
  simp +contextual only [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_true, Finset.sum_const, nsmul_eq_mul] at pairs
  simp only [Law.ex_sub, Law.ex_const_mul, Law.ex_sum, one, Finset.sum_const, nsmul_eq_mul]
  have pos : (0 : ℝ) < card V := by exact_mod_cast card_pos
  have lower : (1 : ℝ) ≤ 4 * S.card * (1 / card V) := by rw [mul_one_div, le_div_iff₀ pos, one_mul]; exact_mod_cast lower
  have upper : 2 * S.card * (1 / card V) ≤ (1 : ℝ) := by rw [mul_one_div, div_le_iff₀ pos, one_mul]; exact_mod_cast upper
  nlinarith [mul_nonneg (sub_nonneg.2 lower) (sub_nonneg.2 upper)]

/-- Some fixed equations often leave an odd number of solutions. -/
theorem exists_isolating (μ : Law Ω) (solves : Ω → A → F2) (solvable : ∀ ω ∈ μ.support, ∃ a, solves ω a = 1) :
    ∃ sieve : A → F2, Formula sieve (dim A + 3) ∧ 1 / (8 * (dim A + 1) : ℕ) ≤ μ.pr fun ω => ∑ a, solves ω a * sieve a = 1 := by
  classical
  let sieves (m : Fin (dim A + 1)) : Law (A → F2) :=
    law fun (h : AffineTable A (Fin (m + 2) → F2)) a => ∏ i, (valueAt h a i + 0 + 1)
  -- For each instance, one of the possible numbers of equations is right.
  have often (ω) (mem : ω ∈ μ.support) :
      1 / (8 * (dim A + 1) : ℕ) ≤ ((unif _).bind sieves).pr fun sieve => ∑ a, solves ω a * sieve a = 1 := by
    let S := Finset.univ.filter fun a => solves ω a = 1
    have nonempty : S.card ≠ 0 := let ⟨a, h⟩ := solvable ω mem; (Finset.card_pos.2 ⟨a, by simpa [S] using h⟩).ne'
    have below := Nat.pow_log_le_self 2 nonempty
    have above := Nat.lt_pow_succ_log_self one_lt_two S.card
    have small : Nat.log 2 S.card ≤ dim A :=
      (Nat.pow_le_pow_iff_right one_lt_two).1 (below.trans (S.card_le_univ.trans_eq (card_eq_two_pow_dim A)))
    have good : 1 / 8 ≤ (sieves ⟨_, Nat.lt_succ_of_le small⟩).pr fun sieve => ∑ a, solves ω a * sieve a = 1 := by
      refine (pr_isolates (Fin (Nat.log 2 S.card + 2) → F2) S (by simp [pow_add]; omega) (by simp [pow_add]; omega)).trans
        (Law.pr_mono _ fun h single => ?_)
      refine (F2.sum_eq_card _ _).trans (Eq.trans (congrArg _ (Eq.trans (congrArg _ (Finset.ext fun a => ?_)) single)) Nat.cast_one)
      have := F2.prod_add_add_one (valueAt h a) 0
      simp only [Pi.zero_apply] at this
      simp only [this, S, Finset.mem_filter, F2.mul_eq_one_iff]
      simp
    refine le_trans ?_ ((unif _).mass_mul_le_ex (fun m => (sieves m).pr_nonneg _) ⟨_, Nat.lt_succ_of_le small⟩)
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left good (Law.pr_nonneg _ _))
    rw [mass_unif, card_fin]
    push_cast
    field_simp
  obtain ⟨sieve, mem, likely⟩ := ((unif _).bind sieves).exists_mem_ex_le fun sieve => μ.pr fun ω => ∑ a, solves ω a * sieve a = 1
  refine ⟨sieve, always_bind (P := (Formula · _)) (fun m _ => always_map fun h _ => ?_) _ mem,
    ((μ.const_le_ex_support often).trans_eq (Law.ex_comm _ _ _)).trans likely⟩
  exact (formula_prod _ fun i => .leaf (by unfold valueAt; affine)).mono (by simp; omega)

/-- The bit `β` is often one under the first law and almost never under the second, and the laws look alike. -/
def HardBit {In : Type} [AddCommGroup In] (β : In → F2) (n : ℕ) (ε : ℝ) : Prop :=
  ∃ yes no : Law In, yes ∼[ε] no ∧ 1 / n ≤ (yes.pr fun y => β y = 1) ∧ (no.pr fun y => β y = 1) ≤ ε

theorem HardBit.mono {In : Type} [AddCommGroup In] {β : In → F2} {n : ℕ} {δ : ℝ} (h : HardBit β n ε) (le : ε ≤ δ) : HardBit β n δ :=
  let ⟨yes, no, near, often, rare⟩ := h
  ⟨yes, no, near.mono le, often, rare.trans le⟩

/-- **A hard parity.** The input is a seed with a string, and the solutions are the keys that generate the string. -/
theorem Generator.hard_parity (G : Generator 𝒦 (𝒦 ⊕ 𝒦) size leaves degree ε) (rare : (1 / 2) ^ card 𝒦 ≤ ε)
    (fits : card 𝒦 ≤ dim A) : ∃ (In : Space) (f : In × A → F2), dim In ≤ size + (card 𝒦 + card 𝒦) ∧
      Formula f ((card 𝒦 + card 𝒦) * (leaves + 1 + 1) + 1 + (dim A + 3)) ∧
      HardBit (fun y => ∑ a, f (y, a)) (8 * (dim A + 1)) ε := by
  classical
  obtain ⟨W, stream, short, -, formula, -, dummy, hides⟩ := G
  choose μ near holds using hides
  obtain ⟨embed, back, inverse⟩ := exists_retraction (A := 𝒦 → F2) (V := A) (by simpa using fits)
  let solves (y : W × (𝒦 ⊕ 𝒦 → F2)) (a : A) : F2 := ∏ i, (stream (y.1, back a) i + y.2 i + 1)
  have test (y a) : solves y a = if stream (y.1, back a) = y.2 then 1 else 0 := F2.prod_add_add_one ..
  have checks : Formula (fun p : (W × (𝒦 ⊕ 𝒦 → F2)) × A => solves p.1 p.2) ((card 𝒦 + card 𝒦) * (leaves + 1 + 1) + 1) :=
    (formula_prod _ fun i => ((formula_pre (formula i) fun p : (W × (𝒦 ⊕ 𝒦 → F2)) × A => (p.1.1, back p.2)).add
      (.leaf (by affine))).add (.leaf (.const 1))).mono (by simp)
  obtain ⟨sieve, small, often⟩ := exists_isolating ((unif _).bind fun m => (μ m).map fun seed => (seed, m)) solves
    (always_bind fun m _ => always_map fun seed mem => let ⟨key, h⟩ := holds m seed mem; ⟨embed key, by simp [test, inverse, h]⟩)
  refine ⟨.of F2 (W × (𝒦 ⊕ 𝒦 → F2)), ?_⟩
  dsimp only [FGModuleCat.of_carrier]
  refine ⟨fun p => solves p.1 p.2 * sieve p.2, by simpa using short, checks.mul (formula_pre small fun p : _ × A => p.2), _,
    dummy.prod (unif _), (Near.bind (unif _) fun m _ => (near m).map fun seed => (seed, m)).congr rfl (Law.bind_comm _ _ _),
    often, ?_⟩
  -- A uniform string is twice as long as a key, so it rarely has a solution.
  rw [Law.pr_prod]
  refine Law.ex_le_const _ fun seed => (Law.pr_mono _ (E' := fun m => ∃ key, m = stream (seed, key)) fun m odd => ?_).trans
    ((Law.pr_exists_le_card_mul_const _ fun key => (pr_unif_eq _).le).trans (le_of_eq_of_le ?_ rare))
  · by_contra none
    simp [test, fun a => Ne.symm (not_exists.1 none (back a))] at odd
  · simp only [card_fun, card_sum, ZMod.card, pow_add, one_div_pow]
    push_cast
    field_simp

end OneHardCode.Hinting
