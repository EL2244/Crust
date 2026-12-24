import ThreeXors.Pads.Tree.MonotonicityOfPads
import ThreeXors.Pads.TwoPartDecomposition.DecompositionAndItsSteps
import ThreeXors.Pads.TwoPartDecomposition.LeadingDigitExpansion

/-! # From derivatives in few variables to all derivatives

The induction in the formal proof of Lemma 17.7, which takes the place of the paper's Steps 2 and 3. Suppose that `a t`
times a Hasse derivative of `e u` is 0-good whenever the derivative involves at most 33 (n + 1) variables. Then this
product is good for every derivative (`served_hasse_of_sizeSum_le`). Each use of the determinant allows more binary
digits in the order, and raises the degree by a factor of at most 2 · 2^n + 1. -/

open scoped Classical

noncomputable section
namespace Pke.Halving.Mk
open MvPolynomial Finset Pke.NormalForm

variable {σ J T W : Type} [Fintype σ] [DecidableEq σ] [Finite J] [Add W] {B : T → (J → F2) → W}

omit [DecidableEq σ] in
/-- An order below `2 ^ n` has at most `n` digits for each variable that it involves. -/
theorem sizeSum_le {n : ℕ} {i : σ →₀ ℕ} (hi : ∀ j, i j < 2 ^ n) : sizeSum i ≤ #i.support * n := by
  have e : ∑ j ∈ i.support, (i j).size = ∑ j, (i j).size :=
    sum_subset (subset_univ _) fun j _ hj => Nat.size_eq_zero.2 (Finsupp.notMem_support_iff.1 hj)
  rw [sizeSum, ← e]
  exact sum_le_card_nsmul _ _ n fun j _ => Nat.size_le.2 (hi j)

/-- A smaller order is shorter by at least one digit for each variable that it drops. -/
theorem sizeSum_add_le {i y : σ →₀ ℕ} (hy : ∀ j, y j ≤ i j) {S : Finset σ} (hS : ∀ j ∈ S, y j = 0 ∧ i j ≠ 0) :
    sizeSum y + #S ≤ sizeSum i := by
  have hc : #S ≤ ∑ j, if j ∈ S then 1 else 0 := by
    rw [← card_filter]
    exact card_le_card fun j hj => mem_filter.2 ⟨mem_univ j, hj⟩
  refine (Nat.add_le_add_left hc _).trans ?_
  rw [sizeSum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases hj : j ∈ S
  · have a : (y j).size = 0 := Nat.size_eq_zero.2 (hS j hj).1
    have b : (i j).size ≠ 0 := fun h => (hS j hj).2 (Nat.size_eq_zero.1 h)
    rw [ite_eq_left hj]
    omega
  · rw [ite_eq_right hj]
    exact Nat.size_le.2 ((hy j).trans_lt (Nat.size_le.1 le_rfl))

/-- A number `o` of digits that one step may add, large enough that `66 (n + 1)` steps double the length `b`. -/
theorem exists_step_size (n b : ℕ) : ∃ o, n + 1 ≤ o ∧ (o = n + 1 ∨ 33 * o * n ≤ b) ∧ b ≤ 66 * (n + 1) * o := by
  have lo := Nat.mul_div_le b (33 * (n + 1))
  have hi : b < 33 * (n + 1) * (b / (33 * (n + 1)) + 1) := Nat.lt_mul_div_succ _ (by omega)
  generalize b / (33 * (n + 1)) = q at *
  have two (o : ℕ) (h : q + 1 ≤ 2 * o) : b ≤ 66 * (n + 1) * o :=
    (hi.le.trans (Nat.mul_le_mul_left _ h)).trans_eq (by ring)
  rcases le_total (n + 1) q with h | h
  · refine ⟨q, h, .inr (le_trans ?_ lo), two q (by omega)⟩
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  · exact ⟨n + 1, le_rfl, .inl rfl, two _ (by omega)⟩

variable (St : IsolatesOneProduct) {n : ℕ} (e : (J → F2) →ₗ[F2] MvPolynomial σ F2)
  (ρ : J → MvPolynomial σ F2 →ₗ[F2] MvPolynomial σ F2)
  (hρ : ∀ p μ u, ρ p (μ ^ 2 ^ n * e u) = μ * algebraMap F2 _ (u p)) (a : T → MvPolynomial σ F2)
  (hbase : ∀ i : σ →₀ ℕ, (#i.support ≤ 33 * (n + 1) ∨ ¬∀ j, i j < 2 ^ n) → Served B 0 fun t u => hasse i (e u) * a t)
include St hρ hbase

/-- If the products are good for all orders of total length `b`, then they are good for the length `b + o`, in a higher
degree. Choose `32 o` of the variables of the order and apply `IsolatesOneProduct` to their leading digits. The product
that it isolates is the wanted one, plus terms of shorter order. -/
theorem step {o b G : ℕ} (ho : n + 1 ≤ o) (hb : o = n + 1 ∨ 33 * o * n ≤ b)
    (ih : ∀ i : σ →₀ ℕ, sizeSum i ≤ b → Served B G fun t u => hasse i (e u) * a t) (i : σ →₀ ℕ)
    (hi : sizeSum i ≤ b + o) :
    Served B (2 * 2 ^ n * G + 1) fun t u => hasse i (e u) * a t := by
  have hG : G ≤ 2 * 2 ^ n * G + 1 := (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_succ _)
  induction hs : sizeSum i using Nat.strong_induction_on generalizing i with
  | _ s ihb =>
  subst hs
  by_cases low : sizeSum i ≤ b
  · exact (ih i low).mono hG
  by_cases base : #i.support ≤ 33 * (n + 1) ∨ ¬∀ j, i j < 2 ^ n
  · exact (hbase i base).mono (Nat.zero_le _)
  -- An order that is not covered yet involves at least 33 o variables. Set 32 o of them aside.
  have big : 33 * o ≤ #i.support := by
    have h₁ : ¬#i.support ≤ 33 * (n + 1) := fun h => base (.inl h)
    have h₂ := sizeSum_le (n := n) (i := i) (by_contra fun h => base (.inr h))
    rcases hb with hb | hb
    · omega
    · exact (Nat.lt_of_mul_lt_mul_right (a := n) (by omega)).le
  obtain ⟨O, hOi, hO⟩ := exists_subset_card_eq (show 32 * o ≤ #i.support by omega)
  have out : o ≤ #(i.support \ O) := by
    have := card_sdiff_add_card_eq_card hOi
    omega
  have hpos : ∀ j ∈ O, 0 < topDigit (i j) := fun j hj => topDigit_pos (Finsupp.mem_support_iff.1 (hOi hj))
  -- A term of the Leibniz rule is shorter by one digit for each variable of its outer derivative.
  have hterm : ∀ x ∈ antidiagonal (topOn i O), mchoose (x.1 + (i - topOn i O)) x.1 ≠ 0 →
      sizeSum (x.1 + (i - topOn i O)) + x.2.support.card ≤ sizeSum i := fun x hx h0 => by
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    refine sizeSum_add_card_le (hx ▸ le_self_add) h0 fun j hj => ?_
    have := DFunLike.congr_fun hx j
    simp only [Finsupp.add_apply, topOn_apply, Finsupp.mem_support_iff] at this hj
    split_ifs at this with hj'
    · exact ⟨hj', by omega⟩
    · omega
  -- Give a t the leading digits in a set P, and e u the rest. In each condition for isolating a product the order is
  -- shorter by o digits, so that ih applies.
  obtain ⟨P, hP, hμ⟩ := St J T W (MvPolynomial σ F2) σ ((σ →₀ ℕ) × (σ →₀ ℕ)) B n o G O ho hO e (degLE_linearMap e) ρ hρ
    (fun P u => hasse (i - topOn i P) (e u)) (fun P => degLE_linearMap (hasse _ ∘ₗ e))
    (fun P t => hasse (topOn i P) (a t)) (antidiagonal (topOn i O)) (fun x => x.2.support)
    (fun x t u => descentTerm i O x (e u) (a t))
    (fun P hP P' _ hPP => by
      simp only [hasse_mul_hasse]
      refine Served.sum _ fun x hx => Served.smul_hasse _ fun h0 => ih _ ?_
      rw [HasAntidiagonal.mem_antidiagonal] at hx
      have := sizeSum_add_card_le (S := P \ P') (hx ▸ le_self_add) h0 fun j hj => by
        obtain ⟨hj, hj'⟩ := mem_sdiff.1 hj
        have := DFunLike.congr_fun hx j
        simp only [Finsupp.add_apply, topOn_apply, hj', ite_false] at this
        exact ⟨hj, by have := hpos j (hP hj); omega⟩
      omega)
    (fun P hP t u => hasse_mul_hasse_topOn i hP _ _)
    (fun x hx hcard => Served.smul_hasse _ fun h0 => ih _ (by have := hterm x hx h0; omega))
    (fun P hP => by
      simp only [mul_hasse]
      refine Served.sum _ fun x hx => (ih x.1 ?_).map (hasse x.2)
      have at' (j) : x.1 j + x.2 j = topOn i P j := DFunLike.congr_fun (HasAntidiagonal.mem_antidiagonal.1 hx) j
      have := sizeSum_add_le (i := i) (y := x.1) (S := i.support \ O) (fun j => by
        have := at' j
        have := (topOn_apply_le i P j).trans (topDigit_le _)
        omega) fun j hj => by
          obtain ⟨hj, hj'⟩ := mem_sdiff.1 hj
          have := at' j
          rw [topOn_apply, ite_eq_right fun h => hj' (hP h)] at this
          exact ⟨by omega, Finsupp.mem_support_iff.1 hj⟩
      omega)
  -- The isolated product is the wanted one plus terms of shorter order, which are good by the inner induction.
  have hrest : Served B (2 * 2 ^ n * G + 1) fun t u =>
      ∑ x ∈ ((antidiagonal (topOn i O)).filter fun x => x.2.support ⊆ P).erase (topOn i O, 0),
        descentTerm i O x (e u) (a t) := by
    refine Served.sum _ fun x hx => Served.smul_hasse _ fun h0 => ?_
    obtain ⟨hne, hx⟩ := mem_erase.1 hx
    have hx := (mem_filter.1 hx).1
    have h₁ := hterm x hx h0
    have h₂ : 0 < x.2.support.card := card_pos.2 <| Finsupp.support_nonempty_iff.2 fun h2 =>
      hne (Prod.ext (by simpa [h2] using HasAntidiagonal.mem_antidiagonal.1 hx) h2)
    exact ihb _ (by omega) _ (by omega) rfl
  convert hμ.add hrest using 3 with t u
  rw [hasse_mul_hasse_topOn i hP, ← add_sum_erase _ _ (a := (topOn i O, 0)) (by simp), descentTerm_zero,
    add_add_cancel_right]

/-- `s` steps allow `s * o` more digits. -/
theorem served_hasse_after_steps {o b h : ℕ} (ho : n + 1 ≤ o) (hb : o = n + 1 ∨ 33 * o * n ≤ b)
    (ih : ∀ i : σ →₀ ℕ, sizeSum i ≤ b → Served B ((2 * 2 ^ n + 1) ^ h) fun t u => hasse i (e u) * a t) (s : ℕ) :
    ∀ i : σ →₀ ℕ, sizeSum i ≤ b + s * o → Served B ((2 * 2 ^ n + 1) ^ (h + s)) fun t u => hasse i (e u) * a t := by
  induction s with
  | zero => exact fun i hi => ih i (by omega)
  | succ s ihs =>
    intro i hi
    rw [add_mul, one_mul, ← add_assoc] at hi
    refine (step St e ρ hρ a hbase ho (hb.imp id fun x => x.trans (Nat.le_add_right _ _)) ihs i hi).mono ?_
    have : 0 < (2 * 2 ^ n + 1) ^ (h + s) := Nat.pow_pos (Nat.succ_pos _)
    rw [← add_assoc, pow_succ', add_mul]
    omega

/-- The products are good for all orders of total length `2 ^ w`, after `w` doublings of `66 (n + 1)` steps each. -/
theorem served_hasse_of_sizeSum_le (w : ℕ) : ∀ i : σ →₀ ℕ, sizeSum i ≤ 2 ^ w →
    Served B ((2 * 2 ^ n + 1) ^ (66 * (n + 1) * w)) fun t u => hasse i (e u) * a t := by
  induction w with
  | zero =>
    refine fun i hi => (hbase i (.inl ?_)).mono (Nat.zero_le _)
    have := sizeSum_add_le (i := i) (y := 0) (S := i.support) (fun j => Nat.zero_le _)
      fun j hj => ⟨rfl, Finsupp.mem_support_iff.1 hj⟩
    rw [pow_zero] at hi
    omega
  | succ w ihw =>
    intro i hi
    obtain ⟨o, ho, hb, reach⟩ := exists_step_size n (2 ^ w)
    rw [mul_add _ w, mul_one]
    rw [pow_succ] at hi
    exact served_hasse_after_steps St e ρ hρ a hbase ho hb ihw _ i (by omega)

end Pke.Halving.Mk
