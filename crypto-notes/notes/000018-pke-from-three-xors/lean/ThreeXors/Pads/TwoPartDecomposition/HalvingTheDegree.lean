import ThreeXors.IndependentFactors.Shifts.NoiseFactors.CountingTermsAndPosts
import ThreeXors.Pads.TwoPartDecomposition.LowDegreeModuloProducts

/-! # Halving the degree

Lemma 17.17, and the induction that Lemmas 17.18 and 18.22 have in common. A Boolean function of tables `v + η` is a
polynomial in the tables `η` (`startSt`). One round halves its degree, at the cost of cylinder intersections
(`halveSt`). After logarithmically many rounds, only these and the constant coefficient remain (`roundsSt`). -/

open scoped Classical

noncomputable section
namespace Pke.Halving
open Finset Pke.Keys Pke.BiasedNoise.Node

namespace Halve

/-- Multiplying out at most `d` factors `η l + z l` gives a polynomial of degree at most `d` in `η`. -/
theorem expand {X J L : Type} [Fintype J] [Fintype L] {H : J → Finset X} {η z : L → Table X} {F : ℕ → Table X → Prop}
    (hF : Graded F) {c : Table X} {e e' E d : ℕ} (hc : F e c) (hz : ∀ l, F e' (z l)) {A : Finset L} (hA : #A ≤ d)
    (hE : e + #A * e' ≤ E) :
    Low H η (F E) d 0 (c * ∏ l ∈ A, (η l + z l)) := by
  classical
  rw [prod_add, mul_sum]
  refine (Low.sum (N := 0) (hF.zero E) (fun _ _ => hF.add) _ fun t ht => ?_).mono (fun _ h => h) le_rfl
    (Nat.mul_zero _).le
  rw [mul_comm (∏ l ∈ t, η l), ← mul_assoc]
  refine Low.monom (hF.zero E) (hF.mono (hF.mul hc (hF.prod _ fun l _ => hz l)) (le_trans ?_ hE))
    ((card_le_card (mem_powerset.1 ht)).trans hA)
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_le_card sdiff_subset)) _

open Classical in
/-- The identity of Lemma 17.17, checked for `a = 0` and `a = 1`. If `#M ≤ 2 d + 1`, then the first two sums have degree
at most `d` in `η`. The third involves `a` and `z` only through `z + a η`. -/
theorem split_prod {L : Type} (M : Finset L) (d : ℕ) (a : F2) (η z : L → F2) : a * ∏ l ∈ M, η l =
    (∑ J ∈ M.powerset with #J ≤ d, a * (∏ l ∈ M \ J, z l) * ∏ l ∈ J, (η l + z l)) +
    (∑ J ∈ M.powerset with ¬#J ≤ d, (1 + a) * (∏ l ∈ J, z l) * ∏ l ∈ M \ J, (η l + z l)) +
    ∑ J ∈ M.powerset with ¬#J ≤ d, (∏ l ∈ J, (z l + a * η l)) * ∏ l ∈ M \ J, (η l + (z l + a * η l)) := by
  rcases F2.eq_zero_or_one a with rfl | rfl
  · simp only [zero_mul, add_zero, one_mul, sum_const_zero, zero_add]
    exact (CharTwo.add_self_eq_zero _).symm
  · have two : (1 + 1 : F2) = 0 := by decide
    have e₁ (x y : F2) : x + (y + x) = y := by revert x y; decide
    have e₂ (x y : F2) : x = x + y + y := by revert x y; decide
    simp only [two, zero_mul, one_mul, sum_const_zero, add_zero, e₁]
    rw [prod_congr rfl fun l _ => e₂ (η l) (z l), prod_add (fun l => η l + z l) z M,
      ← sum_filter_add_sum_filter_not M.powerset fun J => #J ≤ d]
    refine congrArg₂ (· + ·) (sum_congr rfl fun J _ => mul_comm _ _) (sum_congr rfl fun J _ => ?_)
    exact congrArg (· * _) (prod_congr rfl fun l _ => add_comm _ _)

end Halve
open Halve

/-- Write `Φ` as a polynomial and multiply out. -/
theorem startSt : ExpansionBeforeHalving := by
  intro X J L _ _ H η v F hF hv Φ
  obtain ⟨c, -, eq⟩ := (DegLE.of_card_le le_rfl Φ).exists_coeff
  have e : (fun x => Φ fun l => v l x + η l x) = ∑ S : Finset L, ((fun _ => c S : Table X) * ∏ l ∈ S, (η l + v l)) := by
    funext x
    rw [eq, Finset.sum_apply]
    refine sum_congr rfl fun S _ => ?_
    rw [Pi.mul_apply, Finset.prod_apply]
    exact congrArg (c S * ·) (prod_congr rfl fun l _ => add_comm _ _)
  rw [e]
  refine (Low.sum (N := 0) (hF.zero _) (fun _ _ => hF.add) _ fun S _ => ?_).mono (fun _ h => h) le_rfl
    (Nat.mul_zero _).le
  exact expand hF (hF.const 0 _) hv (card_le_univ S) (by have := card_le_univ S; omega)

/-- In the halving identity, the first two sums have low degree, and the third is a sum of products of short sums of
cylinder intersections. -/
theorem halveSt : OneHalving := by
  intro X J L _ _ H η z F hF σ e e' n d M hσ hz hn hη hβ hM
  classical
  -- The halving identity at every point.
  have eq : σ * ∏ l ∈ M, η l =
      (∑ J ∈ M.powerset with #J ≤ d, σ * (∏ l ∈ M \ J, z l) * ∏ l ∈ J, (η l + z l)) +
      (∑ J ∈ M.powerset with ¬#J ≤ d, (1 + σ) * (∏ l ∈ J, z l) * ∏ l ∈ M \ J, (η l + z l)) +
      ∑ J ∈ M.powerset with ¬#J ≤ d, (∏ l ∈ J, (z l + σ * η l)) * ∏ l ∈ M \ J, (η l + (z l + σ * η l)) := by
    funext x
    simp only [Pi.add_apply, Pi.mul_apply, Pi.one_apply, Finset.sum_apply, Finset.prod_apply]
    exact Halve.split_prod M d (σ x) (fun l => η l x) fun l => z l x
  have z0 := hF.zero (e + Fintype.card L * e')
  have ad : ∀ σ σ', F (e + Fintype.card L * e') σ → F (e + Fintype.card L * e') σ' →
      F (e + Fintype.card L * e') (σ + σ') :=
    fun _ _ => hF.add
  have ML : #M ≤ Fintype.card L := card_le_univ M
  have deg {a b : ℕ} (h : a + b = #M) : e + a * e' + b * e' ≤ e + Fintype.card L * e' := by
    rw [add_assoc, ← add_mul, h]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ML) _
  -- In the first sum, at most d factors contain η.
  have t₁ := Low.sum (H := H) (η := η) (d := d) (N := 0) z0 ad (M.powerset.filter fun J => #J ≤ d)
    (g := fun J => σ * (∏ l ∈ M \ J, z l) * ∏ l ∈ J, (η l + z l)) fun J hJ =>
      expand hF (hF.mul hσ (hF.prod _ fun l _ => hz l)) hz (mem_filter.1 hJ).2
        (deg (card_sdiff_add_card_eq_card (mem_powerset.1 (mem_filter.1 hJ).1)))
  -- So it is in the second, because the complement of a large set J is small.
  have t₂ := Low.sum (H := H) (η := η) (d := d) (N := 0) z0 ad (M.powerset.filter fun J => ¬#J ≤ d)
    (g := fun J => (1 + σ) * (∏ l ∈ J, z l) * ∏ l ∈ M \ J, (η l + z l)) fun J hJ => by
      have c := card_sdiff_add_card_eq_card (mem_powerset.1 (mem_filter.1 hJ).1)
      have big := (mem_filter.1 hJ).2
      exact expand hF (hF.mul (hF.add (hF.one e) hσ) (hF.prod _ fun l _ => hz l)) hz (by omega) (deg (by omega))
  -- Every factor in the third sum is a sum of at most 2 n cylinder intersections.
  have t₃ : ProdSum H ((4 * n) ^ Fintype.card L)
      (∑ J ∈ M.powerset with ¬#J ≤ d, (∏ l ∈ J, (z l + σ * η l)) * ∏ l ∈ M \ J, (η l + (z l + σ * η l))) := by
    refine (ProdSum.sum (n := (n + n) ^ #M) _ fun J hJ => ?_).mono ?_
    · have c := card_sdiff_add_card_eq_card (mem_powerset.1 (mem_filter.1 hJ).1)
      refine ((ProdSum.prod (n := n + n) J fun l _ => (hβ l).mono (Nat.le_add_right _ _)).mul
        (ProdSum.prod (n := n + n) (M \ J) fun l _ => (hη l).add (hβ l))).mono (le_of_eq ?_)
      rw [← pow_add, add_comm (#J), c]
    · calc _ ≤ 2 ^ #M * (n + n) ^ #M := Nat.mul_le_mul_right _ ((card_filter_le _ _).trans_eq (card_powerset M))
        _ = (4 * n) ^ #M := by rw [← mul_pow, show 2 * (n + n) = 4 * n by omega]
        _ ≤ _ := Nat.pow_le_pow_right (by omega) ML
  rw [eq]
  exact ((t₁.add ad t₂).add ad (Low.of_prodSum z0 t₃)).mono (fun _ h => h) le_rfl
    (by rw [Nat.mul_zero, Nat.mul_zero]; omega)

/-- Each round is applied to every monomial, and after `Q` rounds the degree is 0. -/
theorem roundsSt : RepeatedHalving := by
  intro X J L _ _ H η F Q N h0 hadd step hQ T hT
  -- After q rounds the degree has been halved q times.
  have all (q : ℕ) : q ≤ Q → Low H η (F q) (Fintype.card L / 2 ^ q) (q * (2 ^ Fintype.card L * N)) T := by
    induction q with
    | zero => exact fun _ => hT.mono (fun _ h => h) (by rw [pow_zero, Nat.div_one]) (Nat.zero_le _)
    | succ q ih =>
      intro hq
      obtain ⟨co, B, a, b, p, e⟩ := ih (by omega)
      have half : Fintype.card L / 2 ^ (q + 1) = Fintype.card L / 2 ^ q / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
      have s := Low.sum (H := H) (η := η) (d := Fintype.card L / 2 ^ (q + 1)) (N := N) (h0 (q + 1)) (hadd (q + 1)) univ
        (g := fun M : Finset L => co M * ∏ l ∈ M, η l) fun M _ => by
          by_cases hM : #M ≤ Fintype.card L / 2 ^ q
          · exact step q (by omega) _ (a M) _ M (by omega)
          · rw [b M (by omega), zero_mul]
            exact Low.zero (h0 _)
      rw [card_univ, Fintype.card_finset] at s
      rw [e]
      exact (s.add (hadd _) (Low.of_prodSum (h0 _) p)).mono (fun _ h => h) le_rfl
        (le_of_eq (by rw [add_mul, one_mul, add_comm]))
  -- At the end only the empty monomial is left.
  obtain ⟨co, B, a, b, p, e⟩ := all Q le_rfl
  rw [Nat.div_eq_of_lt hQ] at b
  refine ⟨B, p, ?_⟩
  rw [e, add_add_cancel_right, sum_eq_single_of_mem ∅ (mem_univ _) fun M _ ne => by
    rw [b M (card_pos.2 (nonempty_iff_ne_empty.2 ne)), zero_mul], prod_empty, mul_one]
  exact a ∅

end Pke.Halving
