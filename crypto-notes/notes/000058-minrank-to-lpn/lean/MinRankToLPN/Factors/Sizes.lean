import MinRankToLPN.Factors.Standing
import MinRankToLPN.Factors.Stage

/-!
# The induction on the number of factors (Section 10.1)

Suppose that the spare forms and the hidden subspaces have the density `1 / δ`. We write the size of the new mode `I` as `δ q⁵ m`, and the
size of the old modes together, `X`, as `δ q u`. Each pad of the next stage then has `u` linear and `q m u` bilinear forms. The stage squares
the inverse density, up to a factor `q⁵`, and multiplies the number of products by `4 n⁵`.
-/

noncomputable section
namespace MinRankToLPN.Factors
open Complexity PlainMinRank Module
open Fintype (card)

/-- After `g` stages, the spare forms and the hidden subspaces have the density `1 / q ^ deficit g`. -/
def deficit : ℕ → ℕ
  | 0 => 1
  | g + 1 => 2 * deficit g + 5

section
variable {X I : Type} [Fintype X] [Fintype I] {q d n t δ m u : ℕ} {𝒟 : Tests} {ε : ℝ}

/-- The pad of a stage. -/
theorem Standing.stage_pad (h : Standing q d n t 𝒟 ε) (K A S B : Type) [Field K] [Algebra F2 K] [Finite K] [Fintype A] [Fintype S]
    [Fintype B] (δ_pos : 0 < δ) (new : card I = δ * q ^ 5 * m) (old : card X = δ * q * u) (sparse : δ ^ 2 * q ^ 12 ≤ d) (rank : n ≤ m)
    (hI : card I ≤ card X) (hX : card X ≤ t) (hK : finrank F2 K ≤ t) (hA : n * card A ≤ card X) (hS : card S ≤ t) (hB : card B ≤ t) :
    ∃ (R : Type) (_ : Fintype R), card R ≤ 4 * n ^ 5 ∧
      HasExtension K X A S B I R u (q * m * u) (3 * m) (2 * (n * card B)) 𝒟 (6 * ε) := by
  have large := h.large
  have q_pos : 0 < q := by omega
  have wide : n ≤ card I := rank.trans (new ▸ Nat.le_mul_of_pos_left m (by positivity))
  have dense (c i j : ℕ) (le : c ≤ 6 ∧ i ≤ 2 ∧ j ≤ 11) : c * (δ ^ i * q ^ j) ≤ d := calc
    _ ≤ q * (δ ^ 2 * q ^ 11) :=
      Nat.mul_le_mul (le.1.trans large) (Nat.mul_le_mul (Nat.pow_le_pow_right δ_pos le.2.1) (Nat.pow_le_pow_right q_pos le.2.2))
    _ = δ ^ 2 * q ^ 12 := by ring
    _ ≤ d := sparse
  have linear : 2 * card X ≤ d * u := le_of_eq_of_le (by rw [old]; ring) (Nat.mul_le_mul_right u (dense 2 1 1 (by omega)))
  have bilinear : 2 * card X * card I ≤ d * (q * m * u) :=
    le_of_eq_of_le (by rw [old, new]; ring) (Nat.mul_le_mul_right (q * m * u) (dense 2 2 5 (by omega)))
  have two : 2 ≤ δ * q ^ 5 := le_trans (by omega) ((Nat.le_self_pow (by omega) q).trans (Nat.le_mul_of_pos_left _ δ_pos))
  exact h.hasExtension hK hX hS hB (hI.trans hX) (wide.trans hI) hA wide linear bilinear new two (h.margin_le.trans rank)
    (le_of_eq_of_le (by ring) (dense 6 2 11 (by omega)))

/-- The key of a stage. It gives the bilinear forms of all the pads, and the next supply `ι` of spare forms. -/
theorem Standing.stage_key (h : Standing q d n t 𝒟 ε) (ι : Type) [Fintype ι] {copies v : ℕ} (δ_pos : 0 < δ)
    (new : card I = δ * q ^ 5 * m) (old : card X = δ * q * u) (few : copies < q) (rank : q ≤ u) (hI : card I ≤ t) (hX : card X ≤ t)
    (hv : v ≤ m) (hι : card ι ≤ q * m * u) : HasKey X I ((Fin copies × Fin (q * m * u)) ⊕ ι) u (v + copies * (3 * m)) 𝒟 ε := by
  have large := h.large
  have q_pos : 0 < q := by omega
  have secrets : v + copies * (3 * m) ≤ q ^ 2 * m := by
    linarith [Nat.mul_le_mul_right m (Nat.mul_le_mul (Nat.add_one_le_of_lt few) large), Nat.zero_le (copies * m), Nat.zero_le m]
  refine h.hasKey (q * (δ * q) * (q ^ 2 * m)) hX hI old (le_trans (by omega) (Nat.le_mul_of_pos_left q δ_pos)) rank ?room
    (Nat.mul_le_mul_left _ secrets) ?columns
  case room =>
    have := secrets.trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < q * (δ * q)))
    have := Nat.mul_le_mul_right (q * (δ * q) * (q ^ 2 * m)) large
    rw [show card I = q * (q * (δ * q) * (q ^ 2 * m)) by rw [new]; ring]
    omega
  case columns =>
    rw [mul_assoc (q * (δ * q)) _ u]
    refine Nat.mul_le_mul_left _ ?_
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    linarith [Nat.mul_le_mul_right (q * m * u) (Nat.add_one_le_of_lt few)]

end

/-- Tables with `g + 1` factors, by induction. All stages but the last are over the field with two elements. -/
theorem Standing.hasStage {I B : Type} [Fintype I] [Fintype B] {q z n t M copies : ℕ} {𝒟 : Tests} {ε : ℝ}
    (h : Standing q (q ^ z) n t 𝒟 ε) (few : copies < q) (size : card I = q ^ z * M) (nM : n ≤ M) (columns : n * card B ≤ M)
    (remainder : copies * (2 * (n * card B)) ≤ M) (g : ℕ) (sparse : deficit (g + 1) ≤ z) (hI : card I ^ (g + 1) ≤ t)
    (K S ι : Type) [Field K] [Algebra F2 K] [Finite K] [Fintype S] [Fintype ι] {r v : ℕ} (hK : finrank F2 K ≤ t)
    (hS : card S * (4 * n ^ 5) ^ g ≤ t) (hr : (4 * n ^ 5) ^ g ≤ r) (hι : q ^ deficit g * card ι ≤ card I ^ (g + 1))
    (hv : q ^ deficit g * v ≤ card I) : HasStage K I B S ι g r copies v (copies * (2 * (n * card B))) 𝒟 (g * (6 * ε)) := by
  have large := h.large
  have q_pos : 0 < q := by omega
  have n_pos : 0 < n := q_pos.trans_le h.margin_le
  have ε_nonneg := h.nonneg
  induction g generalizing K S ι r v with
  | zero =>
    refine (hasStage_zero hr ?_).mono (by simp) (Nat.zero_le _)
    simp only [deficit, zero_add, pow_one] at hι hv
    linarith [Nat.mul_le_mul_right (v + card ι) large, Nat.zero_le (card I)]
  | succ g ih =>
    -- The numbers `δ`, `m` and `u`.
    obtain ⟨k, hz⟩ : ∃ k, z = 2 * deficit g + 12 + k := Nat.exists_eq_add_of_le (by simp only [deficit] at sparse; omega)
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = q ^ deficit g := ⟨_, rfl⟩
    have δ_pos : 0 < δ := hδ ▸ Nat.pow_pos q_pos
    obtain ⟨m, new, Mm⟩ : ∃ m, card I = δ * q ^ 5 * m ∧ M ≤ m :=
      ⟨q ^ (deficit g + 7 + k) * M, by rw [size, hz, hδ]; ring, Nat.le_mul_of_pos_left M (Nat.pow_pos q_pos)⟩
    have mI : m ≤ card I := new ▸ Nat.le_mul_of_pos_left m (by positivity)
    have I_pos : 0 < card I := by omega
    obtain ⟨u, old, mu⟩ : ∃ u, card I ^ (g + 1) = δ * q * u ∧ m ≤ u :=
      ⟨card I ^ g * q ^ 4 * m, by rw [pow_succ]; nth_rw 2 [new]; ring,
        Nat.le_mul_of_pos_left m (Nat.mul_pos (Nat.pow_pos I_pos) (Nat.pow_pos q_pos))⟩
    have cardX : card (Fin (g + 1) → I) = card I ^ (g + 1) := by simp
    have IX : card I ≤ card I ^ (g + 1) := Nat.le_self_pow g.succ_ne_zero _
    have Xt : card I ^ (g + 1) ≤ t := (Nat.pow_le_pow_right I_pos (Nat.le_succ _)).trans hI
    -- The pad.
    have dense : δ ^ 2 * q ^ 12 ≤ q ^ z := (Nat.le_mul_of_pos_right _ (Nat.pow_pos (n := k) q_pos)).trans_eq (by rw [hz, hδ]; ring)
    have hA : n * card (Fin (g + 1) → B) ≤ card (Fin (g + 1) → I) := calc
      _ ≤ n ^ (g + 1) * card B ^ (g + 1) := Nat.mul_le_mul (Nat.le_self_pow g.succ_ne_zero n) (by simp)
      _ ≤ _ := by rw [cardX, ← mul_pow]; exact Nat.pow_le_pow_left (by omega) _
    obtain ⟨R, _, hR, pad⟩ := h.stage_pad K (Fin (g + 1) → B) S B δ_pos new (cardX.trans old) dense (nM.trans Mm) (by omega) (by omega)
      hK hA ((Nat.le_mul_of_pos_right _ (by positivity)).trans hS) ((Nat.le_mul_of_pos_left _ n_pos).trans (by omega))
    -- The key.
    rw [show q ^ deficit (g + 1) = δ * q ^ 5 * δ by rw [deficit, hδ]; ring] at hι hv
    have vm : v ≤ m := (Nat.le_mul_of_pos_left v δ_pos).trans
      (Nat.le_of_mul_le_mul_left (by rwa [← mul_assoc, ← new]) (by positivity : 0 < δ * q ^ 5))
    have spare : card ι ≤ q * m * u := Nat.le_of_mul_le_mul_left (hι.trans_eq (by rw [pow_succ, old, new]; ring)) (by positivity)
    have key := h.stage_key ι δ_pos new (cardX.trans old) few (by have := h.margin_le; omega) (by omega) (by omega) vm spare
    -- The old tables, which have a slice for each product of the pad.
    refine ((ih (by simp only [deficit] at sparse ⊢; omega) Xt F2 (S × R) _ (r := (4 * n ^ 5) ^ g) ?field ?slices le_rfl ?forms
      ?secrets).succ pad (key.mono (by linarith)) ?products).mono (by push_cast; linarith) le_rfl
    case field => exact (finrank_self F2).trans_le (by omega)
    case slices =>
      refine le_trans ?_ hS
      rw [Fintype.card_prod, mul_assoc, pow_succ' (4 * n ^ 5)]
      gcongr
    case forms =>
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ← hδ, old]
      linarith [Nat.mul_le_mul_right (δ * u) (Nat.add_one_le_of_lt few)]
    case secrets =>
      rw [← hδ, new, mul_assoc δ]
      exact Nat.mul_le_mul_left δ (le_trans (by omega) (Nat.mul_le_mul_right m (large.trans (Nat.le_self_pow (by omega) q))))
    case products => exact (Nat.mul_le_mul_right _ hR).trans (pow_succ' (4 * n ^ 5) g ▸ hr)

end MinRankToLPN.Factors
