import NikeParties.Attack.Finner
import NikeParties.Basic.Bound

/-!
# Secrets that leave someone out can be made up

This is the triangle of Section 2 in general form, inequality (6.3) of the paper. There are `k + d` parties and any
number of independent secrets, each of which is known to at most `k` parties. If the parties' lists tend to meet, then a
Bob with made-up secrets tends to find a key on the real Alice's list.
-/

noncomputable section

namespace NikeParties

open Finset

variable {ι V K : Type} {k d s : ℕ}

/-- The party whose list Eve attacks. -/
def alice (k : ℕ) (j : Fin d) : Fin (k + d) := j.castLE (Nat.le_add_left d k)

/-- The party whom she imitates. Any pairing will do: this is `j + k`, where the paper takes `j + d`. -/
def bob (k : ℕ) (j : Fin d) : Fin (k + d) := j.natAdd k

theorem bob_ne_alice (hk : k ≠ 0) (j : Fin d) : bob k j ≠ alice k j := by
  simpa [bob, alice, Fin.ext_iff] using hk

/-- Hölder's inequality for the sum over the keys, with each Alice paired with her Bob, and then the inequality of
arithmetic and geometric means. -/
theorem φ_le_overlap [NeZero d] [NeZero s] (hdk : d ≤ k) (keys : Finset K) {p : Fin (k + d) → K → ℝ} {a : K → ℝ} {ρ : ℝ}
    (p0 : ∀ i z, 0 ≤ p i z) (size : ∀ i, ∑ z ∈ keys, p i z ≤ s) (a0 : ∀ z, 0 ≤ a z) (ha : ∀ z, a z ^ k ≤ ∏ i, p i z)
    (ρ0 : 0 ≤ ρ) (hρ : ρ ≤ ∑ z ∈ keys, a z) :
    φ k d s ρ ≤ (unif (Fin d)).ex fun j => (∑ z ∈ keys, p (alice k j) z * p (bob k j) z) / s := by
  have s0 : (0 : ℝ) < s := Nat.cast_pos.2 (NeZero.pos s)
  let c (j : Fin d) := ∑ z ∈ keys, p (alice k j) z * p (bob k j) z
  have c0 (j) : 0 ≤ c j := sum_nonneg fun z _ => mul_nonneg (p0 ..) (p0 ..)
  have power : (ρ / s) ^ k ≤ ∏ j, c j / s := by
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hdk
    let G : Fin d ⊕ Fin e → K → ℝ :=
      Sum.elim (fun j z => p (alice _ j) z * p (bob _ j) z) fun l => p ((l.natAdd d).castAdd d)
    have sums := holder_sum (k := d + e) (G := G) keys (by simp [NeZero.ne d]) (by simp) a0
      (by rintro (j | l) z; exacts [mul_nonneg (p0 ..) (p0 ..), p0 ..]) fun z => (ha z).trans_eq (by
        simp only [G, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Fin.prod_univ_add, prod_mul_distrib]
        exact mul_right_comm ..)
    have rest : ∏ l : Fin e, ∑ z ∈ keys, G (.inr l) z ≤ (s : ℝ) ^ e := by
      rw [← Fin.prod_const]
      exact prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => p0 ..) fun _ _ => size _
    rw [Fintype.prod_sum_type] at sums
    rw [div_pow, div_le_iff₀ (by positivity), prod_div_distrib]
    calc ρ ^ (d + e) ≤ (∏ j, c j) * s ^ e :=
        (pow_le_pow_left₀ ρ0 hρ _).trans (sums.trans (mul_le_mul_of_nonneg_left rest (prod_nonneg fun j _ => c0 j)))
      _ = _ := by rw [prod_const, card_univ, Fintype.card_fin, pow_add]; field_simp
  have mean0 (j) (_ : j ∈ univ) : 0 ≤ c j / s := div_nonneg (c0 j) s0.le
  calc φ k d s ρ = ((ρ / s) ^ k) ^ (d : ℝ)⁻¹ := by
        rw [φ, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), div_eq_mul_inv (k : ℝ)]
    _ ≤ (∏ j, c j / s) ^ (d : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) power (by positivity)
    _ = ∏ j, (c j / s) ^ (d : ℝ)⁻¹ := (Real.finsetProd_rpow _ _ mean0 _).symm
    _ ≤ ∑ j, (d : ℝ)⁻¹ * (c j / s) :=
      Real.geom_mean_le_arith_mean_weighted _ (fun _ => (d : ℝ)⁻¹) _ (fun _ _ => by positivity)
        (by simp [NeZero.ne d]) mean0
    _ = _ := by rw [ex_unif, ← mul_sum, Fintype.card_fin, inv_mul_eq_div]

/-- A random position on a list of at most `s` keys finds each of them with probability `1 / s`. -/
theorem card_div_le_pr_position [NeZero s] [DecidableEq K] (keys : Finset K) (A B : List K) (short : B.length ≤ s) :
    (#{z ∈ keys | z ∈ A ∧ z ∈ B} : ℝ) / s ≤ (unif (Fin s)).pr fun l => ∃ z ∈ A, B[l.val]? = some z := by
  classical
  rw [pr_unif, Fintype.card_fin]
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) s.cast_nonneg
  rw [← card_image_of_injective _ (Option.some_injective K)]
  refine (card_le_card fun _ h => ?_).trans (card_image_le (f := fun l : Fin s => B[l.val]?))
  obtain ⟨z, hz, rfl⟩ := mem_image.1 h
  obtain ⟨-, hA, hB⟩ := mem_filter.1 hz
  obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hB
  exact mem_image.2 ⟨⟨l, hl.trans_le short⟩, by simpa [hl] using hA, by simp [hl]⟩

/-- **Inequality (6.3).** Party `i` computes the list `Z i T` from the secrets `T p` of which it is a reader. Then a
random key from the list of a random Bob, whose secrets `T'` are made up, is on the list of his real Alice with
probability at least `φ` of the agreement probability. -/
theorem φ_le_madeUp [NeZero d] [NeZero s] (hdk : d ≤ k) {μ : Law (ι → V)} (hμ : IsProduct μ)
    (readers : ι → Finset (Fin (k + d))) (few : ∀ p, #(readers p) ≤ k) (Z : Fin (k + d) → (ι → V) → List K)
    (own : ∀ i, DependsOn (Z i) {p | i ∈ readers p}) (short : ∀ i T, (Z i T).length ≤ s) :
    φ k d s (μ.pr fun T => ∃ z, ∀ i, z ∈ Z i T) ≤ (unif (Fin d × Fin s)).ex fun c =>
      μ.ex fun T => μ.pr fun T' => ∃ z ∈ Z (alice k c.1) T, (Z (bob k c.1) T')[c.2.val]? = some z := by
  classical
  have hk : k ≠ 0 := by have := NeZero.pos d; omega
  let keys := μ.support.biUnion fun T => (Z (alice k 0) T).toFinset
  have size (i) : ∑ z ∈ keys, μ.pr (z ∈ Z i ·) ≤ s := by
    rw [← Law.ex_card_filter]
    exact μ.ex_le_const fun T => Nat.cast_le.2 <|
      (card_le_card fun z hz => List.mem_toFinset.2 (mem_filter.1 hz).2).trans
        ((List.toFinset_card_le _).trans (short i T))
  have union : (μ.pr fun T => ∃ z, ∀ i, z ∈ Z i T) ≤ ∑ z ∈ keys, μ.pr fun T => ∀ i, z ∈ Z i T :=
    le_trans (μ.pr_mono_support fun T hT ⟨z, hz⟩ => ⟨z, mem_biUnion.2 ⟨T, hT, List.mem_toFinset.2 (hz _)⟩, hz⟩)
      (μ.pr_exists_mem_le ..)
  refine (φ_le_overlap hdk keys (fun _ _ => μ.pr_nonneg _) size (fun _ => μ.pr_nonneg _)
    (fun z => finner hμ hk readers few _ fun i _ _ same => congrArg (z ∈ ·) (own i same))
    (μ.pr_nonneg _) union).trans ?_
  rw [ex_unif_pair]
  refine Law.ex_mono _ fun j => ?_
  simp only [← Law.pr_prod_and]
  rw [← Law.ex_card_filter, ← Law.ex_div_const]
  refine ((μ.prod μ).ex_mono fun w =>
    card_div_le_pr_position keys (Z (alice k j) w.1) _ (short (bob k j) w.2)).trans_eq ?_
  simp only [Law.pr]
  rw [Law.ex_comm]
  simp only [Law.ex_prod]

end NikeParties
