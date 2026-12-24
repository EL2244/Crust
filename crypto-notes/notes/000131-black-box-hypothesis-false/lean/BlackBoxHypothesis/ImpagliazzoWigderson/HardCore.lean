import BlackBoxHypothesis.ImpagliazzoWigderson.MildHardness
import Shared.Cryptography.OneWay.HardCore

/-!
# A mildly hard function looks partly random

This is Impagliazzo's hard-core lemma. On a uniform input, no small circuit can tell the value of a mildly hard function from
that of a *blurred* function, which tosses a coin on a fraction `δ` of the inputs. The XOR of several blurred values is a fair
coin as soon as one of them is.
-/

noncomputable section

namespace BlackBoxHypothesis.ImpagliazzoWigderson

open Complexity Cryptography Finset

variable {l : ℕ}

/-- A fuzzy set of inputs. -/
structure Core (l : ℕ) where
  weight : Str l → ℝ
  nonneg : ∀ x, 0 ≤ weight x
  le_one : ∀ x, weight x ≤ 1

/-- A uniform input, with the value that a random function takes there. -/
def labelled (F : Law (Str l → F2)) : Law (Str l × F2) := F.bind fun f => law fun x => (x, f x)

/-- A bit is as close to uniform as its bias is to zero. -/
theorem close_unif_of_bias (μ : Law F2) : Close |μ.ex bitSign| μ (unif F2) := by
  classical
  intro E
  let u (c : F2) : ℝ := if E c then 1 else 0
  have expand (c : F2) : u c = (u 0 + u 1) / 2 + (u 0 - u 1) / 2 * bitSign c := by
    obtain rfl | rfl := F2.eq_zero_or_one c <;> simp only [bitSign_zero, bitSign_one] <;> ring
  rw [Law.pr_eq, Law.pr_eq, μ.ex_congr expand, ex_unif_F2, Law.ex_add, Law.ex_const, Law.ex_const_mul, add_sub_cancel_left,
    abs_mul]
  refine mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ?_)
  simp only [u]
  split_ifs <;> norm_num

namespace Core

variable (H : Core l) (g : Str l → F2)

/-- The fraction of the inputs that are in the core. -/
def density : ℝ := (unif (Str l)).ex H.weight

/-- The random function whose value at `x` is a fair coin with probability `H.weight x`, and otherwise `g x`. -/
def blur : Law (Str l → F2) := Law.pi fun x => (bernoulliBit (H.weight x / 2)).map (g x + ·)

theorem ex_blur (x : Str l) (φ : F2 → ℝ) :
    ((H.blur g).ex fun f => φ (f x)) = H.weight x / 2 * φ (g x + 1) + (1 - H.weight x / 2) * φ (g x) := by
  rw [blur, Law.ex_pi_apply (A := fun _ => F2) _ x φ, Law.ex_map,
    ex_bernoulliBit (by linarith [H.nonneg x]) (by linarith [H.le_one x]), add_zero]

/-- The XOR of independently blurred values is uniform unless all the inputs miss the core. -/
theorem close_xor {J : Type} [Fintype J] (x : J → Str l) :
    Close (∏ j, (1 - H.weight (x j))) (((H.blur g).iid J).map fun f => ∑ j, f j (x j)) (unif F2) := by
  refine (close_unif_of_bias _).mono (le_of_eq ?_)
  simp only [Law.ex_map, bitSign_sum]
  rw [Law.ex_pi_prod (fun _ : J => H.blur g) fun j f => bitSign (f (x j)), abs_prod]
  refine prod_congr rfl fun j _ => ?_
  have bias : ((H.blur g).ex fun f => bitSign (f (x j))) = (1 - H.weight (x j)) * bitSign (g (x j)) := by
    rw [H.ex_blur g (x j) bitSign, bitSign_add, bitSign_one]
    ring
  rw [bias, abs_mul, abs_bitSign, mul_one, abs_of_nonneg (sub_nonneg.2 (H.le_one _))]

/-- The correlation of `C` with `g` on the core. -/
def correlation (C : Str l → F2) : ℝ := (unif (Str l)).ex fun x => H.weight x * bitSign (C x + g x)

theorem correlation_not (C : Str l → F2) : H.correlation g (fun x => C x + 1) = -H.correlation g C := by
  simp only [correlation, ← Law.ex_neg, bitSign_add, bitSign_one]
  exact Law.ex_congr _ fun x => by ring

/-- To notice the blurring is to predict `g` on the core. -/
theorem advantage_eq (D : Str l × F2 → F2) :
    (labelled (.pure g)).pr (D · = 1) - (labelled (H.blur g)).pr (D · = 1) =
      (H.correlation g (fun x => D (x, 1)) - H.correlation g fun x => D (x, 0)) / 4 := by
  simp only [labelled, correlation, Law.pr_eq, Law.ex_bind, Law.ex_pure, ex_law]
  rw [Law.ex_comm (H.blur g), ← Law.ex_sub, ← Law.ex_sub, ← Law.ex_div_const]
  refine Law.ex_congr _ fun x => ?_
  have indicator (c : F2) : (if c = 1 then 1 else 0 : ℝ) = (1 - bitSign c) / 2 := by
    rw [bitSign_zmod]
    split_ifs <;> norm_num
  rw [H.ex_blur g x fun c => if D (x, c) = 1 then 1 else 0]
  obtain h | h := F2.eq_zero_or_one (g x) <;>
    simp only [h, indicator, bitSign_add, bitSign_zero, bitSign_one, zero_add, show (1 + 1 : F2) = 0 from rfl] <;> ring

end Core

/-- **The hard-core lemma.** -/
theorem MildlyHard.exists_core {g : Str l → F2} {s T : ℕ} {δ γ : ℝ} (hard : MildlyHard g (T * (s + 1) + (T + 2) ^ 3) δ)
    (hγ : 0 ≤ γ) (rounds : 1 < T * γ ^ 2) : ∃ H : Core l, δ ≤ H.density ∧ labelled (.pure g) ≈[s, γ] labelled (H.blur g) := by
  obtain ⟨w, range, dense, uncorrelated⟩ := exists_hard_weights (Test := {C : Str l → F2 // HasCirc C (s + 1)}) (unif (Str l))
    (fun C x => bitSign (C.1 x + g x)) (fun _ _ => (bitSign_sq _).le) (δ := δ) hγ rounds fun t ht C => by
      -- The majority of the circuits is a small circuit, and where it is wrong the vote is lost.
      refine (hard _ (hasCirc_majority_of (fun j => (C j).2) ((Fintype.card_fin t).trans_le ht))).trans
        (Law.pr_mono _ fun x wrong => ?_)
      have few := two_mul_card_le_of_majority_ne wrong
      have total := card_filter_add_card_filter_not (s := univ) fun j => (C j).1 x = g x
      rw [card_univ] at total
      simp only [sum_bitSign_eq, F2.add_eq_one_iff, sub_nonpos]
      exact_mod_cast (by omega : Fintype.card (Fin t) ≤ 2 * #{j | ¬(C j).1 x = g x})
  let H : Core l := ⟨w, fun x => (range x).1, fun x => (range x).2⟩
  refine ⟨H, dense, fun D hD => ?_⟩
  have fixed (c : F2) : HasCirc (fun x => D (x, c)) s := hD.comp_proj (by fun_prop)
  have above (c : F2) : H.correlation g (fun x => D (x, c)) ≤ γ := uncorrelated ⟨_, (fixed c).mono s.le_succ⟩
  have below (c : F2) : H.correlation g (fun x => D (x, c) + 1) ≤ γ :=
    uncorrelated ⟨_, (fixed c).op (· + ·) ((IsProj.const 1).hasCirc (s := 0))⟩
  simp only [H.correlation_not] at below
  rw [H.advantage_eq, abs_le]
  constructor <;> linarith [above 0, above 1, below 0, below 1]

end BlackBoxHypothesis.ImpagliazzoWigderson
