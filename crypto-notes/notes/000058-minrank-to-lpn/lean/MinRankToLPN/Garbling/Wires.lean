import MinRankToLPN.Conventions
import Shared.Complexity.Bits.Coeff

/-!
# Polynomials with vector values

The vectors on the wires are the coefficients of a polynomial. A uniform polynomial has uniform vectors on all its wires.
-/

noncomputable section
namespace MinRankToLPN.Wires
open Complexity Cryptography PlainMinRank Finset

variable {M d : ℕ} {V : Type} [AddCommGroup V] [Module F2 V]

theorem monomial_induction {P : (Str M → V) → Prop} {F : Str M → V} (h : DegLE F d)
    (monomial : ∀ (S : Finset (Fin M)) v, S.card ≤ d → P fun x => monom S x • v)
    (add : ∀ F G, P F → P G → P (F + G)) : P F := by
  induction h using DegLE.induction with
  | monomial T v hT =>
    have e (x : Str M) : monom (T.image Sigma.fst) x = monom T (bits x) :=
      prod_image fun a _ b _ e => Sigma.ext e HEq.rfl
    simpa only [e] using monomial (T.image Sigma.fst) v (card_image_le.trans hT)
  | zero => simpa only [smul_zero, Pi.zero_def] using monomial ∅ 0 d.zero_le
  | add F G _ _ hF hG => exact add F G hF hG

theorem degLE_smul {f : Str M → F2} (h : DegLE f d) (v : V) : DegLE (fun x => f x • v) d :=
  DegLE.smul (e := 0) (g := fun _ => v) h (DegLE.const v)

theorem degLE_monomial {S : Finset (Fin M)} (h : S.card ≤ d) (v : V) : DegLE (fun x : Str M => monom S x • v) d :=
  degLE_smul (degLE_monom h) v

/-- The wires other than the constant one. -/
abbrev Wire (M d : ℕ) : Type := {S : Finset (Fin M) // S ≠ ∅ ∧ S.card ≤ d}

theorem card_wire_le : Fintype.card (Wire M d) ≤ (M + 1) ^ d := by
  choose T hT using fun S : Wire M d => exists_monVal_eq_monom S.1 S.2.2
  refine (Fintype.card_le_of_injective T fun S S' e => Subtype.ext ?_).trans (by simp)
  have same : monom S.1 = monom S'.1 := funext fun x => by rw [← hT, ← hT, e]
  simpa [monomCoeff_monom] using congrArg (monomCoeff · S'.1) same

/-- The vectors on the wires. -/
def vectors (d : ℕ) : (Str M → V) →+ Wire M d → V :=
  .mk' (fun F S => ∑ T ∈ S.1.powerset, F fun i => if i ∈ T then 1 else 0) fun _ _ => funext fun _ => sum_add_distrib

theorem vectors_monomial (U : Finset (Fin M)) (v : V) (S : Wire M d) :
    vectors d (fun x => monom U x • v) S = if U = S.1 then v else 0 := by
  have : vectors d (fun x => monom U x • v) S = monomCoeff (monom U) S.1 • v := sum_smul.symm
  rw [this, monomCoeff_monom]
  split_ifs <;> simp

theorem vectors_const (v : V) : vectors d (fun _ : Str M => v) = 0 := funext fun S => by
  simpa [monom, S.2.1.symm] using vectors_monomial ∅ v S

/-- The value of the polynomial is the weighted sum. -/
theorem eq_weighted_sum {F : Str M → V} (h : DegLE F d) (x : Str M) :
    F x = F 0 + ∑ S : Wire M d, monom S.1 x • vectors d F S := by
  refine monomial_induction (P := fun F => F x = F 0 + ∑ S : Wire M d, monom S.1 x • vectors d F S) h (fun U v hU => ?_)
    fun F G hF hG => ?_
  · by_cases e : U = ∅
    · simp [e, monom, vectors_const]
    · obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.2 e
      rw [sum_eq_single (⟨U, e, hU⟩ : Wire M d) (fun S _ ne => ?_) (by simp)]
      · simp [vectors_monomial, show monom U (0 : Str M) = 0 from prod_eq_zero hi rfl]
      · rw [vectors_monomial, ite_eq_right fun e => ne (Subtype.ext e.symm), smul_zero]
  · simp only [map_add, Pi.add_apply, smul_add, sum_add_distrib, hF, hG]
    abel

variable [Finite V]

variable (M V) in
/-- A uniform polynomial of degree at most `d`. -/
def randomPoly (d : ℕ) : Law (Str M → V) := law fun U : degLE (Str M) V d => U.1

theorem degLE_of_mem_support {U : Str M → V} (h : U ∈ (randomPoly M V d).support) : DegLE U d := by
  obtain ⟨U, rfl⟩ := mem_support_law.1 h
  exact U.2

/-- A uniform polynomial hides any other of its degree. -/
theorem ex_add_randomPoly {p : Str M → V} (h : DegLE p d) (φ : (Str M → V) → ℝ) :
    ((randomPoly M V d).ex fun U => φ (p + U)) = (randomPoly M V d).ex φ :=
  ex_unif_comp (law_add_left (⟨p, h⟩ : degLE (Str M) V d)) fun U => φ U.1

/-- A linear image of uniform coins is a uniform polynomial if it reaches every monomial. -/
theorem law_eq_randomPoly {Ω : Type} [AddCommGroup Ω] [Finite Ω] (f : Ω →+ Str M → V) (degree : ∀ ω, DegLE (f ω) d)
    (onto : ∀ (S : Finset (Fin M)) v, S.card ≤ d → ∃ ω, f ω = fun x => monom S x • v) : law f = randomPoly M V d := by
  refine law_comp (law_of_surjective (.mk' (fun ω => (⟨f ω, degree ω⟩ : degLE (Str M) V d))
    fun a b => Subtype.ext (map_add f a b)) fun U => ?_) fun U => U.1
  obtain ⟨ω, e⟩ := monomial_induction (P := fun F => ∃ ω, f ω = F) U.2 onto
    fun F G ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [map_add, ha, hb]⟩
  exact ⟨ω, Subtype.ext e⟩

theorem randomPoly_map_vectors : (randomPoly M V d).map (vectors d) = unif _ := by
  refine law_of_surjective (.mk' (fun U : degLE (Str M) V d => vectors d U.1) fun a b => map_add _ a.1 b.1) fun c => ?_
  refine ⟨⟨∑ S : Wire M d, fun x => monom S.1 x • c S, Submodule.sum_mem _ fun S _ => degLE_monomial S.2.2 _⟩, ?_⟩
  funext S
  simp only [AddMonoidHom.mk'_apply, map_sum, Finset.sum_apply, vectors_monomial, ← Subtype.ext_iff, sum_ite_eq', mem_univ, ite_true]

/-- Every monomial of degree `∑ u, d u` is a product of monomials of the degrees `d u`, and these fit in lists of length `J`. -/
theorem exists_lists {n J : ℕ} (d : Fin n → ℕ) (fits : ∀ u, (M + 1) ^ d u ≤ J) :
    ∃ μ : Fin n → Fin J → Str M → F2, (∀ u j, DegLE (μ u j) (d u)) ∧
      ∀ S : Finset (Fin M), S.card ≤ ∑ u, d u → ∃ j : Fin n → Fin J, ∀ x, ∏ u, μ u (j u) x = monom S x := by
  have (u : Fin n) : ∃ f : Fin J → Fin (d u) → Option (Fin M), Function.Surjective f :=
    Function.exists_surjective_iff.2 ⟨inferInstance, Function.Embedding.nonempty_of_card_le (by simpa using fits u)⟩
  choose list onto using this
  refine ⟨fun u j => monVal (list u j), fun u j => degLE_monVal _, fun S hS => ?_⟩
  obtain ⟨T, hT⟩ := exists_monVal_eq_monom S hS
  have e : (Σ u, Fin (d u)) ≃ Fin (∑ u, d u) := Fintype.equivOfCardEq (by simp)
  choose j hj using fun u => onto u fun i => T (e ⟨u, i⟩)
  refine ⟨j, fun x => ?_⟩
  simp only [hj, ← hT, monVal]
  rw [← e.prod_comp, Fintype.prod_sigma]

end MinRankToLPN.Wires
