import Shared.Probability.Basic
import ShamirLeakage.Definitions.Leakage

/-!
# The view of an adaptive adversary is a product set

Each answer is a condition on one share. So if every secret gives each product set nearly the probability that it has
for independent shares, most views are almost equally likely under all secrets. These are Steps 1, 2 and 4 of the proof
of Theorem 8.5, done by induction on the adversary.
-/

namespace ShamirLeakage.Resilience

open Finset

variable {F : Type} {n θ : ℕ} {ε δ : ℝ}

/-- The product set `B`, cut down by the answer `a` to the question `f` about share `i`. -/
def cut {β : Type} (B : Fin n → F → Prop) (i : Fin n) (f : F → β) (a : β) (j : Fin n) (x : F) : Prop :=
  B j x ∧ (j = i → f x = a)

theorem forall_cut {β : Type} {B : Fin n → F → Prop} {i : Fin n} {f : F → β} {a : β} {x : Fin n → F} :
    (∀ j, cut B i f a j (x j)) ↔ (∀ j, B j (x j)) ∧ f (x i) = a := by
  simp [cut, forall_and]

theorem sum_pr_cut {β : Type} [Fintype β] (μ : Law (Fin n → F)) (B : Fin n → F → Prop) (i : Fin n) (f : F → β)
    (E : β → (Fin n → F) → Prop) :
    ∑ a, μ.pr (fun x => (∀ j, cut B i f a j (x j)) ∧ E a x) = μ.pr fun x => (∀ j, B j (x j)) ∧ E (f (x i)) x := by
  rw [μ.pr_eq_sum_fiber (fun x => (∀ j, B j (x j)) ∧ E (f (x i)) x) fun x => f (x i)]
  exact sum_congr rfl fun a _ => μ.pr_congr fun x => by rw [forall_cut]; grind

variable [Fintype F] [Nonempty F]

/-- The density of the product set `B`, counting only the coordinates in `Θ`. -/
noncomputable def densityOn (Θ : Finset (Fin n)) (B : Fin n → F → Prop) : ℝ := ∏ i ∈ Θ, (unif F).pr (B i)

theorem densityOn_eq (Θ : Finset (Fin n)) (B : Fin n → F → Prop) :
    densityOn Θ B = (unif (Fin n → F)).pr fun x => ∀ i ∈ Θ, B i (x i) := by
  rw [unif_pi, Law.pr_pi_forall_mem (fun _ => unif F) Θ B, densityOn]

theorem densityOn_nonneg (Θ : Finset (Fin n)) (B : Fin n → F → Prop) : 0 ≤ densityOn Θ B :=
  prod_nonneg fun _ _ => Law.pr_nonneg _ _

theorem densityOn_le {Θ Θ' : Finset (Fin n)} {B B' : Fin n → F → Prop} (more : Θ ⊆ Θ') (sub : ∀ i x, B' i x → B i x) :
    densityOn Θ' B' ≤ densityOn Θ B := by
  rw [densityOn_eq, densityOn_eq]
  exact Law.pr_mono _ fun x h i hi => sub i _ (h i (more hi))

theorem sum_densityOn_cut {β : Type} [Fintype β] {Θ : Finset (Fin n)} (B : Fin n → F → Prop) {i : Fin n} (hi : i ∈ Θ)
    (f : F → β) : ∑ a, densityOn Θ (cut B i f a) = densityOn Θ B := by
  simp only [densityOn_eq]
  rw [Law.pr_eq_sum_fiber _ (fun x : Fin n → F => ∀ i ∈ Θ, B i (x i)) fun x => f (x i)]
  exact sum_congr rfl fun a _ => Law.pr_congr _ fun x => by unfold cut; grind

/-- Under every secret, a product set has at least `1 - ε` times its density, unless it is thinner than `δ` outside some
`θ` coordinates. -/
def FillsProductSets (S : Scheme F n) (θ : ℕ) (ε δ : ℝ) : Prop :=
  ∀ s Θ B, #Θ ≤ θ → (1 - ε) * densityOn univ B - δ * densityOn Θ B ≤ (S s).pr fun x => ∀ i, B i (x i)

variable {S : Scheme F n}

/-- An adversary who has confined the shares to `B` and corrupted `Θ`, and has `q` questions left, gives on most of `B`
the same verdict `E` for two secrets. -/
theorem FillsProductSets.confused (h : FillsProductSets S θ ε δ) (hδ : 0 ≤ δ) (s s' : F) (A : Adversary F n)
    (B : Fin n → F → Prop) (Θ : Finset (Fin n)) (q : ℕ) (E : List F → List Bool → Prop) (hΘ : #Θ ≤ θ)
    (budget : ∀ x ∈ (S s).support, (∀ i, B i (x i)) → #Θ + (A.shares x).length ≤ θ ∧ (A.bits x).length ≤ q) :
    (1 - ε) * densityOn univ B - 2 ^ q * δ * densityOn Θ B ≤
      (S s).pr (fun x => (∀ i, B i (x i)) ∧ ¬E (A.shares x) (A.bits x)) +
        (S s').pr fun x => (∀ i, B i (x i)) ∧ E (A.shares x) (A.bits x) := by
  have fills (s : F) (B : Fin n → F → Prop) {Θ : Finset (Fin n)} (q : ℕ) (hΘ : #Θ ≤ θ) :
      (1 - ε) * densityOn univ B - 2 ^ q * δ * densityOn Θ B ≤ (S s).pr fun x => ∀ i, B i (x i) :=
    le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hδ (one_le_pow₀ one_le_two))
      (densityOn_nonneg Θ B)) _) (h s Θ B hΘ)
  -- The budget says nothing about a set that no sharing reaches, but such a set is thin.
  have reached {B : Fin n → F → Prop} {Θ : Finset (Fin n)} {q : ℕ} {X Y : (Fin n → F) → Prop} (hΘ : #Θ ≤ θ)
      (fails : ¬(1 - ε) * densityOn univ B - 2 ^ q * δ * densityOn Θ B ≤ (S s).pr X + (S s').pr Y) :
      ∃ x ∈ (S s).support, ∀ i, B i (x i) :=
    Law.pr_pos_iff.1 (by linarith [fills s B q hΘ, (S s).pr_nonneg X, (S s').pr_nonneg Y, lt_of_not_ge fails])
  induction A generalizing B Θ q E with
  | stop =>
    by_cases verdict : E [] []
    · simpa [Adversary.shares, Adversary.bits, verdict, Law.pr_false] using fills s' B q hΘ
    · simpa [Adversary.shares, Adversary.bits, verdict, Law.pr_false] using fills s B q hΘ
  | corrupt i next ih =>
    by_contra fails
    obtain ⟨x₀, sharing, mem⟩ := reached hΘ fails
    simp only [Adversary.shares, Adversary.bits, List.length_cons] at budget fails
    have card := card_insert_le i Θ
    have total := sum_le_sum fun a (_ : a ∈ univ) => ih a (cut B i id a) (insert i Θ) q (fun l => E (a :: l))
      (by have := budget x₀ sharing mem; omega) fun x hx answered => by
        obtain ⟨mem, rfl⟩ := forall_cut.1 answered
        have := budget x hx mem
        rw [id]
        omega
    rw [sum_add_distrib, sum_pr_cut, sum_pr_cut, sum_sub_distrib, ← mul_sum, ← mul_sum,
      sum_densityOn_cut B (mem_univ i), sum_densityOn_cut B (mem_insert_self i Θ)] at total
    exact fails (le_trans (by gcongr; exact densityOn_le (subset_insert i Θ) fun _ _ => id) total)
  | ask i question next ih =>
    by_contra fails
    obtain ⟨x₀, sharing, mem⟩ := reached hΘ fails
    simp only [Adversary.shares, Adversary.bits, List.length_cons] at budget fails
    obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by have := budget x₀ sharing mem; omega⟩
    have total := sum_le_sum fun a (_ : a ∈ univ) => ih a (cut B i question a) Θ q (fun l bits => E l (a :: bits)) hΘ
      fun x hx answered => by
        obtain ⟨mem, rfl⟩ := forall_cut.1 answered
        have := budget x hx mem
        omega
    rw [sum_add_distrib, sum_pr_cut, sum_pr_cut, sum_sub_distrib, ← mul_sum, sum_densityOn_cut B (mem_univ i),
      Fintype.sum_bool] at total
    have thinner (a : Bool) : 2 ^ q * δ * densityOn Θ (cut B i question a) ≤ 2 ^ q * δ * densityOn Θ B :=
      mul_le_mul_of_nonneg_left (densityOn_le subset_rfl fun _ _ => And.left) (by positivity)
    exact fails (le_trans (by rw [pow_succ]; linarith [thinner true, thinner false]) total)

theorem FillsProductSets.adaptivelyResilient (h : FillsProductSets S θ ε δ) (hδ : 0 ≤ δ) {q ε' : ℝ} (hq : 0 ≤ q)
    (error : ε + 2 ^ q * δ ≤ ε') : S.AdaptivelyResilient θ q ε' := by
  intro Ω coins A budget view s s'
  refine (Close.bind coins fun ω => close_of_pr_le fun E => ?_).statDist_le
  have confused := h.confused hδ s s' (A ω) (fun _ _ => True) ∅ ⌊q⌋₊ (fun l bits => E (ω, l, bits)) (by simp)
    fun x hx _ => ⟨by simpa using (budget ω s x hx).1, Nat.le_floor (budget ω s x hx).2⟩
  simp only [densityOn, Law.pr_true, prod_const_one, implies_true, true_and, Law.pr_not] at confused
  have : 2 ^ ⌊q⌋₊ * δ ≤ 2 ^ q * δ := by
    rw [← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.floor_le hq)) hδ
  rw [Law.pr_map, Law.pr_map]
  linarith

end ShamirLeakage.Resilience
