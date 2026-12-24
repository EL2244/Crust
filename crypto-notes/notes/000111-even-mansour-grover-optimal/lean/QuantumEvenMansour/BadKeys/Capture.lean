import Shared.LinearAlgebra.Estimates
import QuantumEvenMansour.Basic.Points

/-! # Captured entries and sparse tables

Consider one round, with the round key `k K` before it and `k' K` after it. `A` is a set of outputs of the round before,
and `B` a set of inputs of the round after (Definition 11.4). -/

noncomputable section
namespace QuantumEvenMansour.BadKeys
open Finset Function
variable {X Key : Type} [DecidableEq X] [AddCommGroup X] [Fintype Key] {k k' : Key → X}

/-- The keys that link the entry `e` to both `A` and `B`. If there is one, then `e` is captured. -/
def captors (k k' : Key → X) (A B : Finset X) (e : X × X) : Finset Key := {K | e.1 - k K ∈ A ∧ e.2 + k' K ∈ B}

theorem mem_captors {A B : Finset X} {e : X × X} {K : Key} :
    K ∈ captors k k' A B e ↔ e.1 - k K ∈ A ∧ e.2 + k' K ∈ B := by simp [captors]

/-- The number of captured entries. -/
def captured (k k' : Key → X) (A B : Finset X) (I : Table X) : ℕ := #{e ∈ I | (captors k k' A B e).Nonempty}

/-- No two sets capture more than `n` entries for each of their points. -/
def Sparse (n : ℕ) (k k' : Key → X) (I : Table X) : Prop := ∀ A B, captured k k' A B I ≤ n * (#A + #B)

theorem captured_mono (A B : Finset X) {I J : Table X} (sub : J ⊆ I) : captured k k' A B J ≤ captured k k' A B I :=
  card_le_card (filter_subset_filter _ sub)

theorem Sparse.mono {n : ℕ} {I J : Table X} (h : Sparse n k k' I) (sub : J ⊆ I) : Sparse n k k' J :=
  fun A B => (captured_mono A B sub).trans (h A B)

/-- Given one point of an entry, its two neighbours determine the key and the other point. -/
theorem sum_card_captors_le (hk : Injective k) (hk' : Injective k') (A B Y : Finset X) (x : Bool × X) :
    ∑ y ∈ Y, #(captors k k' A B (entry x y)) ≤ #A * #B := by
  rw [← card_sigma, ← card_product]
  refine card_le_card_of_injOn (fun p => ((entry x p.1).1 - k p.2, (entry x p.1).2 + k' p.2))
    (fun p hp => mem_product.2 (mem_captors.1 (mem_sigma.1 hp).2)) ?_
  rintro ⟨y, K⟩ - ⟨y', K'⟩ - same
  obtain ⟨before, after⟩ := Prod.mk.inj same
  obtain ⟨_ | _, x⟩ := x
  · obtain rfl : K = K' := hk (by simpa [entry] using before)
    obtain rfl : y = y' := by simpa [entry] using after
    rfl
  · obtain rfl : K = K' := hk' (by simpa [entry] using after)
    obtain rfl : y = y' := by simpa [entry] using before
    rfl

/-! ## Entries that are captured many times

Such an entry is still captured by small random subsets of `A` and `B`, so a sparse table has few of them. -/

variable [Fintype X]

omit [DecidableEq X] [AddCommGroup X] in
/-- Keep each point of one set with probability `p`, and each point of another with probability `p'`. Of 1 / (p p')
disjoint pairs, one is likely to survive. -/
theorem half_le_pr_survives {f g : Key → X} (hf : Injective f) (hg : Injective g) (D : Finset Key) {p p' : ℝ}
    (h0 : 0 ≤ p) (h1 : p ≤ 1) (h0' : 0 ≤ p') (h1' : p' ≤ 1) (many : 1 ≤ #D * (p * p')) :
    1 / 2 ≤ (((coin p).iid X).prod ((coin p').iid X)).pr fun c => ∃ K ∈ D, c.1 (f K) = true ∧ c.2 (g K) = true := by
  have independent (μ : Law Bool) {f : Key → X} (hf : Injective f) (φ : Key → Bool → ℝ) :
      ((μ.iid X).ex fun a => ∏ K ∈ D, φ K (a (f K))) = ∏ K ∈ D, μ.ex (φ K) := by
    rw [← Law.ex_pi_prod_finset (fun _ => μ), ← Law.pi_map_comp (fun _ : X => μ) hf, Law.ex_map]
  have none : ((((coin p).iid X).prod ((coin p').iid X)).pr fun c => ¬∃ K ∈ D, c.1 (f K) = true ∧ c.2 (g K) = true) =
      (1 - p * p') ^ #D := by
    have indicator (a b : X → Bool) : (if ¬∃ K ∈ D, a (f K) = true ∧ b (g K) = true then (1 : ℝ) else 0) =
        ∏ K ∈ D, if a (f K) = true ∧ b (g K) = true then 0 else 1 := by
      simp only [← ite_not _ (1 : ℝ) 0, prod_boole, not_exists, not_and]
    rw [Law.pr_eq, Law.ex_prod]
    simp only [indicator]
    rw [Law.ex_congr _ fun a : X → Bool => independent (coin p') hg fun K b => if a (f K) = true ∧ b = true then 0 else 1,
      independent (coin p) hf fun _ a => (coin p').ex fun b => if a = true ∧ b = true then 0 else 1, prod_const]
    congr 1
    simp [ex_coin h0 h1, ex_coin h0' h1']
    ring
  have small : (1 - p * p') ^ #D ≤ Real.exp (-1) :=
    (Real.one_sub_pow_le_exp_neg_mul (mul_le_one₀ h1 h0' h1') _).trans (Real.exp_le_exp.2 (by linarith))
  rw [Law.pr_not] at none
  linarith [Real.exp_neg_one_lt_half]

theorem Sparse.card_le_of_many_captors {n : ℕ} {I : Table X} (sparse : Sparse n k k' I) (hk : Injective k)
    (hk' : Injective k') (A B : Finset X) {p p' : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (h0' : 0 ≤ p') (h1' : p' ≤ 1)
    (many : ∀ e ∈ I, 1 ≤ #(captors k k' A B e) * (p * p')) : (#I : ℝ) / 2 ≤ n * (#A * p + #B * p') := by
  let μ := ((coin p).iid X).prod ((coin p').iid X)
  have size {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (A : Finset X) :
      (((coin p).iid X).ex fun a => (#{x ∈ A | a x = true} : ℝ)) = #A * p := by
    have kept (x : X) : (((coin p).iid X).pr fun a => a x = true) = p :=
      (Law.pr_pi_apply (fun _ : X => coin p) x fun b => b = true).trans (pr_coin h0 h1)
    rw [Law.ex_card_filter, sum_congr rfl fun x _ => kept x, sum_const, nsmul_eq_mul]
  calc (#I : ℝ) / 2 = ∑ _e ∈ I, 1 / 2 := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ μ.ex fun c => captured k k' {x ∈ A | c.1 x = true} {x ∈ B | c.2 x = true} I := by
      simp only [captured]
      rw [Law.ex_card_filter]
      refine sum_le_sum fun e he => (half_le_pr_survives (f := fun K => e.1 - k K) (g := fun K => e.2 + k' K)
        (fun K K' h => hk (by simpa using h)) (fun K K' h => hk' (by simpa using h)) _ h0 h1 h0' h1' (many e he)).trans
        (Law.pr_mono _ fun c ⟨K, hK, kept⟩ => ?_)
      exact ⟨K, mem_captors.2 ⟨mem_filter.2 ⟨(mem_captors.1 hK).1, kept.1⟩, mem_filter.2 ⟨(mem_captors.1 hK).2, kept.2⟩⟩⟩
    _ ≤ μ.ex fun c => n * ((#{x ∈ A | c.1 x = true} : ℝ) + #{x ∈ B | c.2 x = true}) :=
      μ.ex_mono fun c => by exact_mod_cast sparse _ _
    _ = n * (#A * p + #B * p') := by
      have first := size h0 h1 A
      have second := size h0' h1' B
      rw [← Law.prod_map_fst ((coin p).iid X) ((coin p').iid X), Law.ex_map] at first
      rw [← Law.prod_map_snd ((coin p).iid X) ((coin p').iid X), Law.ex_map] at second
      rw [Law.ex_const_mul, Law.ex_add, first, second]

end QuantumEvenMansour.BadKeys
