import AESIndependence.Blocks.Escape
import AESIndependence.Blocks.ZeroSums

/-!
# A random even permutation spreads the affine functions out

Step 1 of Lemma 8.9. After a random even permutation of the block `y`, its affine functions are spread over all the
functions of `y` with sum zero, and the cubic functions are among those. A character of these functions picks out a set
of values of `y`, and it escapes only if the image of that set has sum zero.
-/

noncomputable section
namespace AESIndependence
open Equiv Finset

variable {V X K : Type} [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup X] [Field K] [Fintype K] [DecidableEq K]

omit [DecidableEq K] in
private theorem two_dvd_card [Module (ZMod 2) K] : 2 ∣ Fintype.card K := by
  have large := Fintype.one_lt_card (α := K)
  rw [Binary.card_eq] at large ⊢
  exact dvd_pow_self 2 fun h => by simp [h] at large

omit [DecidableEq K] in
private theorem sum_cubic [Module (ZMod 2) K] [Module (ZMod 2) X] (large : 16 ≤ Fintype.card K) (B A : K →+ X) (d : X) :
    ∑ k, (B (k ^ 3) + A k + d) = 0 := by
  obtain ⟨n, hn⟩ := two_dvd_card (K := K)
  have linear : ∑ k : K, k = 0 := by simpa using FiniteField.sum_pow_lt_card_sub_one (K := K) 1 (by omega)
  rw [sum_add_distrib, sum_add_distrib, ← map_sum, ← map_sum A fun k => k, linear,
    FiniteField.sum_pow_lt_card_sub_one (K := K) 3 (by omega), sum_const, card_univ, hn, two_mul, add_nsmul,
    ZModModule.add_self]
  simp

/-- A character that sees a function with sum zero seldom vanishes on the affine functions of a random even
permutation. -/
theorem pr_escapes_even (large : 16 ≤ Fintype.card K) (x : Block V X) (y : Block V K) (χ : Character (V → X))
    (F : K → X) (sum : ∑ k, F k = 0) (seen : (χ fun v => F (y.proj v)) ≠ 0) :
    ((unif (alternatingGroup K)).pr fun g => ∀ f ∈ affineFunctions X y, (χ fun v => f (y.act g v)) = 0) ≤
      1 / (Fintype.card K - 3) := by
  let _ := x.module; let _ := y.module
  let weight (k : K) : Character X := χ.comp <| .mk' (fun a v => if y.proj v = k then a else 0) fun a b =>
    funext fun v => by by_cases h : y.proj v = k <;> simp [h]
  have expand (F : K → X) : (χ fun v => F (y.proj v)) = ∑ k, weight k (F k) :=
    (congrArg χ (funext fun v => by simp)).trans (map_sum χ (fun k v => if y.proj v = k then F k else 0) univ)
  clear_value weight
  obtain ⟨k₀, a, differ⟩ : ∃ k a, weight k a ≠ weight 0 a := by
    by_contra! constant
    exact seen (by rw [expand, sum_congr rfl fun k _ => constant k _, ← map_sum, sum, map_zero])
  let W : Finset K := {k | weight k a = 1}
  have bits {g : alternatingGroup K} (all : ∀ f ∈ affineFunctions X y, (χ fun v => f (y.act g v)) = 0)
      (φ : Module.Dual (ZMod 2) K) (c : ZMod 2) : ∑ k ∈ W, (φ (g.1 k) + c) = 0 := by
    have zero := all (fun v => (φ (y.proj v) + c) • a)
      ⟨.mk' (fun k => φ k • a) (by simp [add_smul]), c • a, fun _ => add_smul _ _ _⟩
    simp only [Block.proj_act] at zero
    rw [← zero, expand fun k => (φ (g.1 k) + c) • a, sum_filter]
    exact sum_congr rfl fun k _ => by rcases Binary.bit_cases (weight k a) with h | h <;> simp [ZMod.map_smul, h]
  by_cases even : 2 ∣ #W
  · have both : W.Nonempty ∧ Wᶜ.Nonempty := by
      have cases : ∀ b c : ZMod 2, b ≠ c → b = 1 ∧ c ≠ 1 ∨ c = 1 ∧ b ≠ 1 := by decide
      rcases cases _ _ differ with h | h
      · exact ⟨⟨k₀, by simp [W, h.1]⟩, 0, by simp [W, h.2]⟩
      · exact ⟨⟨0, by simp [W, h.1]⟩, k₀, by simp [W, h.2]⟩
    refine (Law.pr_mono _ fun g all => ?_).trans (zeroSum_le
      (by simpa using sum_cubic large 0 (.id K) 0) even (card_compl W ▸ Nat.dvd_sub two_dvd_card even) both.1 both.2)
    by_contra nonzero
    obtain ⟨φ, one⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) nonzero
    simpa [← map_sum, one] using bits all φ 0
  · rw [Law.pr_eq_zero _ fun g all => even ((ZMod.natCast_eq_zero_iff _ _).1 (by simpa using bits all 0 1))]
    exact div_nonneg zero_le_one (sub_nonneg.2 (by exact_mod_cast (by omega : 3 ≤ Fintype.card K)))

variable [Fintype V] {x : Block V X} {y : Block V K}

/-- **Lemma 8.9(a), step 1.** -/
theorem spreads_affineShears_even (large : 16 ≤ Fintype.card K) (h : x.Disjoint y) :
    Spreads (affineShears x y) ((alternatingGroup K).map y.act) (1 / (Fintype.card K - 3)) := by
  let _ := x.module; let _ := y.module
  refine spreads_shears x h.ignores_affine (unif (alternatingGroup K)) (fun g => y.act g)
    (fun _ => ⟨fun ⟨g, hg, e⟩ => ⟨⟨g, hg⟩, e⟩, fun ⟨g, e⟩ => ⟨g, g.2, e⟩⟩)
    (fun g v a => by simp [Block.act_apply, h.right, add_right_comm]) fun χ ⟨g, f, ⟨A, d, e⟩, seen⟩ => ?_
  exact pr_escapes_even large x y χ (fun k => A (g.1 k) + d)
    ((Equiv.sum_comp g.1 fun k => A k + d).trans (by simpa using sum_cubic large 0 A d)) (by simpa [e] using seen)

/-- The two groups generate the cubic shears, since no character could separate one of those from them. -/
theorem cubicShears_le (large : 16 ≤ Fintype.card K) (h : x.Disjoint y) {H : Subgroup (Perm V)}
    (affine : affineShears x y ≤ H) (even : (alternatingGroup K).map y.act ≤ H) : cubicShears x y ≤ H := fun π hπ => by
  let _ := x.module; let _ := y.module
  obtain ⟨⟨f, B, A, d, e⟩, rfl⟩ := (mem_shears_iff_family h.ignores_cubic π).1 hπ
  let reached : AddSubgroup (V → X) :=
    { carrier := {f | shearFamily x f ∈ H}
      zero_mem' := show shearFamily x 0 ∈ H by rw [(shearFamily x).map_zero]; exact H.one_mem
      add_mem' := fun {f f'} hf hf' =>
        show shearFamily x (f + f') ∈ H by rw [(shearFamily x).map_add]; exact H.mul_mem hf hf'
      neg_mem' := fun {f} hf => show shearFamily x (-f) ∈ H by rw [ZModModule.neg_eq_self]; exact hf }
  have conjugate (g : alternatingGroup K) (f : V → X) (hf : f ∈ affineFunctions X y) :
      shearFamily x (fun v => f (y.act g v)) ∈ H := by
    have acts : y.act g ∈ H := even ⟨g, g.2, rfl⟩
    have commutes (v : V) (a : X) : y.act g (v + x.incl a) = y.act g v + x.incl a := by
      simp [Block.act_apply, h.right, add_right_comm]
    rw [← H.mul_mem_cancel_left acts, ← shearFamily_mul (h.ignores_affine f hf) commutes]
    exact H.mul_mem (affine ((mem_shears_iff_family h.ignores_affine _).2 ⟨⟨f, hf⟩, rfl⟩)) acts
  by_contra out
  obtain ⟨χ, one, zero⟩ := exists_character (shearFamily x).add_self (B := reached) (a := f) out
  have seldom := pr_escapes_even large x y χ (fun k => B (k ^ 3) + A k + d) (sum_cubic large B A d)
    fun vanishes => one_ne_zero (one.symm.trans ((congrArg χ (funext e)).trans vanishes))
  have size : (16 : ℝ) ≤ Fintype.card K := by exact_mod_cast large
  have always :
      ((unif (alternatingGroup K)).pr fun g => ∀ f ∈ affineFunctions X y, (χ fun v => f (y.act g v)) = 0) = 1 :=
    Law.pr_eq_one _ fun g f hf => zero _ (conjugate g f hf)
  rw [always, le_div_iff₀ (by linarith)] at seldom
  linarith

end AESIndependence
