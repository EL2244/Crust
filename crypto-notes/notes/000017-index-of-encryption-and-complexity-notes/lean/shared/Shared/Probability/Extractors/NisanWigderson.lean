import Shared.Probability.Extractors.Basic
import Shared.Probability.Extractors.WeakDesign
import Shared.Probability.Fourier.Cube

/-!
# The Nisan–Wigderson generator as an extractor

This is Trevisan's argument, in the form that Raz, Reingold and Vadhan gave it. The source is encoded with a code whose
words are almost orthogonal, and each output bit is one bit of the codeword, at a position read from part of the seed.

* A random bit of the codeword cannot be predicted from a short leak about the source (`unpredictable_of_leak`).
* The advantage of any test is a sum of advantages in predicting a bit from the earlier ones (`exists_predictors`).
* Once the rest of the seed is fixed, the earlier bits are given by small tables, which are a short leak
  (`next_bit_unpredictable`).
-/

noncomputable section

open Finset WeakDesign

namespace NisanWigderson

variable {α Z Λ : Type} [Finite Z] [Nonempty Z] {m l b : ℕ} {δ p γ : ℝ} {X : Law α}

/-- The correlation of any two different codewords is at most `δ`. -/
def AlmostOrthogonal (C : α → Z → ZMod 2) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ ∀ x x', x ≠ x' → ((unif Z).ex fun z => bitSign (C x z) * bitSign (C x' z)) ≤ δ

/-- By Cauchy–Schwarz, no fixed word is correlated with the codeword of a source. -/
theorem unpredictable {C : α → Z → ZMod 2} (hC : AlmostOrthogonal C δ) (hX : ∀ x, X.mass x ≤ p) {g : Z → ℝ}
    (hg : ∀ z, |g z| ≤ 1) : (X.ex fun x => (unif Z).ex fun z => bitSign (C x z) * g z) ^ 2 ≤ δ + p := by
  rw [Law.ex_comm]
  simp only [Law.ex_mul_const]
  calc _ ≤ (unif Z).ex fun z => ((X.ex fun x => bitSign (C x z)) * g z) ^ 2 := Law.ex_sq_le _ _
    _ ≤ (unif Z).ex fun z => X.ex fun x => X.ex fun x' => bitSign (C x z) * bitSign (C x' z) :=
        Law.ex_mono _ fun z => by
          simp only [Law.ex_const_mul, Law.ex_mul_const]
          rw [mul_pow, ← sq, ← sq_abs (g z)]
          exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) (hg z))
    _ ≤ δ + p := by
        rw [Law.ex_comm]
        refine X.ex_le_const fun x => ?_
        rw [Law.ex_comm]
        refine (X.ex_le_add_pr (bad := (· = x)) hC.1 (fun x' => Law.ex_le_const _ fun z => ?_)
          fun x' ne => hC.2 x x' (Ne.symm ne)).trans (add_le_add le_rfl (hX x))
        exact (le_abs_self _).trans (by simp [abs_mul, abs_bitSign])

/-- The same for a word that depends on the source through a leak with few values. -/
theorem unpredictable_of_leak [Fintype Λ] {C : α → Z → ZMod 2} (hC : AlmostOrthogonal C δ) (hX : ∀ x, X.mass x ≤ p)
    {g : α → Z → ℝ} (hg : ∀ x z, |g x z| ≤ 1) (leak : α → Λ) (determined : ∀ x x', leak x = leak x' → g x = g x') :
    (X.ex fun x => (unif Z).ex fun z => bitSign (C x z) * g x z) ^ 2 ≤ δ + Fintype.card Λ * p := by
  have p_nonneg : 0 ≤ p := X.nonempty.elim fun x => (X.mass_nonneg x).trans (hX x)
  rw [← X.ex_ex_cond leak fun _ x => (unif Z).ex fun z => bitSign (C x z) * g x z]
  calc _ ≤ _ := Law.ex_sq_le _ _
    _ ≤ (X.map leak).ex fun v => δ + p / (X.map leak).mass v := Law.ex_mono_support _ fun v hv => by
        obtain ⟨x₀, hx₀, rfl⟩ := Law.mem_support_map.1 hv
        have pos := Law.pr_fiber_pos leak hx₀
        rw [Law.ex_congr_support _ (ψ := fun x => (unif Z).ex fun z => bitSign (C x z) * g x₀ z) fun x hx => by
          rw [determined x x₀ ((Law.mem_support_cond pos).1 hx).2], Law.mass_map]
        exact unpredictable hC (fun x => (Law.pr_cond_le pos _).trans (div_le_div_of_nonneg_right (hX x) pos.le))
          (hg x₀)
    _ = δ + ∑ v, (X.map leak).mass v * (p / (X.map leak).mass v) := by
        rw [Law.ex_add, Law.ex_const, Law.ex_eq_sum_mass]
    _ ≤ δ + ∑ _v : Λ, p := add_le_add le_rfl <| sum_le_sum fun v _ => by
        by_cases h : (X.map leak).mass v = 0
        · rwa [h, zero_mul]
        · rw [mul_div_cancel₀ _ h]
    _ = _ := by simp

/-- The hybrid argument, as an identity: a bounded function differs from its mean by a sum of terms, each of which is
the sign of one bit times a bounded function of the earlier bits. -/
theorem exists_predictors (f : (Fin m → ZMod 2) → ℝ) (hf : ∀ z, |f z| ≤ 1) :
    ∃ G : Fin m → (Fin m → ZMod 2) → ℝ, (∀ i z, |G i z| ≤ 1) ∧ (∀ i z z', (∀ j < i, z j = z' j) → G i z = G i z') ∧
      ∀ z, f z - (unif _).ex f = ∑ i, bitSign (z i) * G i z := by
  induction m with
  | zero =>
    refine ⟨fun _ _ => 0, by simp, by simp, fun z => ?_⟩
    rw [Law.ex_congr _ fun z' => congrArg f (Subsingleton.elim z' z), Law.ex_const]
    simp
  | succ m ih =>
    choose G bounded early sum using fun c => ih (fun z => f (Fin.cons c z)) fun _ => hf _
    obtain ⟨mean, hmean⟩ : ∃ mean : ZMod 2 → ℝ, ∀ c, ((unif _).ex fun z => f (Fin.cons c z)) = mean c :=
      ⟨_, fun _ => rfl⟩
    have small (c) := abs_le.1 (hmean c ▸ Law.abs_ex_le_const _ fun _ => hf _ : |mean c| ≤ 1)
    have total : (unif _).ex f = (mean 0 + mean 1) / 2 := by
      rw [← law_id, law_finCons, Law.ex_bind, ex_unif_F2, ex_law, ex_law, hmean, hmean]
    refine ⟨Fin.cases (fun _ => (mean 0 - mean 1) / 2) fun i z => G (z 0) i (Fin.tail z), ?_, ?_, fun z => ?_⟩
    · refine Fin.cases (fun z => ?_) fun i z => bounded _ _ _
      simp only [Fin.cases_zero, abs_le]
      constructor <;> linarith [(small 0).1, (small 0).2, (small 1).1, (small 1).2]
    · refine Fin.cases (fun _ _ _ => rfl) fun i z z' h => ?_
      simp only [Fin.cases_succ, h 0 i.succ_pos]
      exact early _ _ _ _ fun j hj => h j.succ (Fin.succ_lt_succ_iff.2 hj)
    · have rest := sum (z 0) (Fin.tail z)
      rw [Fin.cons_self_tail, hmean] at rest
      rw [Fin.sum_univ_succ, total]
      refine Eq.trans ?_ (congrArg (_ + ·) rest)
      obtain h | h := (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (z 0) <;>
        simp only [h, bitSign_zero, bitSign_one, Fin.cases_zero] <;> ring

/-- A seed, arranged in `l` rows of `b + 1` bits. -/
abbrev Seed (l b : ℕ) : Type := Fin l × Fin (b + 1) → ZMod 2

/-- The `i`-th output bit is the bit of the codeword whose position is spelled by the `i`-th set of seed bits. -/
def generator (C : α → (Fin l → ZMod 2) → ZMod 2) (D : Fin m → Choice l b) (x : α) (y : Seed l b) : Fin m → ZMod 2 :=
  fun i => C x fun t => y (t, D i t)

/-- The seed `y` with the bits `z` at the chosen positions. -/
def plant (c : Choice l b) (y : Seed l b) (z : Fin l → ZMod 2) : Seed l b :=
  fun q => if q.2 = c q.1 then z q.1 else y q

theorem ex_plant (c : Choice l b) (φ : Seed l b → ℝ) :
    (unif _).ex φ = (unif _).ex fun y => (unif _).ex fun z => φ (plant c y z) := by
  have swap : Function.Involutive fun w : Seed l b × (Fin l → ZMod 2) => (plant c w.1 w.2, fun t => w.1 (t, c t)) := by
    refine fun w => Prod.ext (funext fun ⟨t, v⟩ => ?_) (funext fun t => ite_eq_left rfl)
    by_cases h : v = c t <;> simp [plant, h]
  rw [← ex_unif_comp (law_fst_of_bijective swap.bijective) φ, ex_unif_pair]

variable {C : α → (Fin l → ZMod 2) → ZMod 2} {D : Fin m → Choice l b}

/-- An output bit cannot be predicted from the seed and the earlier output bits. -/
theorem next_bit_unpredictable (hC : AlmostOrthogonal C δ) (hX : ∀ x, X.mass x ≤ p) (hγ : 0 ≤ γ) (i : Fin m)
    (small : δ + 2 ^ load D i * p ≤ γ ^ 2) {G : Seed l b → (Fin m → ZMod 2) → ℝ} (bounded : ∀ y z, |G y z| ≤ 1)
    (early : ∀ y z z', (∀ j < i, z j = z' j) → G y z = G y z') :
    ((unif (Seed l b)).ex fun y => X.ex fun x => bitSign (generator C D x y i) * G y (generator C D x y)) ≤ γ := by
  rw [ex_plant (D i)]
  refine Law.ex_le_const _ fun y => ?_
  have current (x z) : generator C D x (plant (D i) y z) i = C x z := by simp [generator, plant]
  simp only [current]
  rw [Law.ex_comm]
  -- Each earlier bit is a function of the few planted bits that it reads.
  let tables (x : α) (j : {j // j < i}) (z : {t // D j t = D i t} → ZMod 2) : ZMod 2 :=
    C x fun t => if h : D j t = D i t then z ⟨t, h⟩ else y (t, D j t)
  have count : Fintype.card (∀ j : {j // j < i}, ({t // D j t = D i t} → ZMod 2) → ZMod 2) = 2 ^ load D i := by
    rw [Fintype.card_pi, load, sum_subtype (p := (· < i)) _ (by simp), ← prod_pow_eq_pow_sum]
    exact prod_congr rfl fun j _ => by rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_subtype]
  have bound := unpredictable_of_leak hC hX (g := fun x z => G (plant (D i) y z) (generator C D x (plant (D i) y z)))
    (fun _ _ => bounded _ _) tables fun x x' h => funext fun z =>
      early _ _ _ fun j hj => congrFun (congrFun h ⟨j, hj⟩) fun t => z t
  rw [count, Nat.cast_pow, Nat.cast_ofNat] at bound
  exact le_of_not_gt fun lt => (bound.trans small).not_gt (pow_lt_pow_left₀ lt hγ two_ne_zero)

/-- **Trevisan's theorem.** With an almost orthogonal code and a weak design, the generator is a strong extractor. -/
theorem isStrongExtractor_generator (hC : AlmostOrthogonal C δ) (hγ : 0 ≤ γ) {k : ℕ}
    (small : ∀ i, δ + 2 ^ load D i * 2⁻¹ ^ k ≤ γ ^ 2) : IsStrongExtractor (generator C D) k (m * γ) := by
  classical
  refine fun X hX => Law.uniformGiven_iff.2 fun T => ?_
  choose G bounded early sum using fun y =>
    exists_predictors (fun z => if T y z then 1 else 0) fun z => by split_ifs <;> simp
  calc _ = (unif (Seed l b)).ex fun y => X.ex fun x =>
          ∑ i, bitSign (generator C D x y i) * G y i (generator C D x y) :=
        (Law.ex_prod' _ _ _).trans (Law.ex_congr _ fun y => Law.ex_congr _ fun x => sum y _)
    _ ≤ ∑ _i : Fin m, γ := by
        simp only [Law.ex_sum]
        exact sum_le_sum fun i _ => next_bit_unpredictable hC (Law.isSource_id_iff.2 hX) hγ i (small i)
          (fun y => bounded y i) fun y => early y i
    _ = m * γ := by simp

end NisanWigderson
