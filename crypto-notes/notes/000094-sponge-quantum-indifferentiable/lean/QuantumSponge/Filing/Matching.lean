import QuantumSponge.Filing.HashQueries
import QuantumSponge.Filing.Size
import QuantumSponge.Worlds.Bridge

/-! # Γ matches every query

The estimates of this folder, in the form that the hybrid argument takes. In a run of cost `q`, the map Γ matches each call and each
hash query up to an error of 5√τ for each unit of cost, where τ = (q + 4) / 2^c. -/

noncomputable section
namespace QuantumSponge.Setting
open Matrix Shared.Quantum
variable {Φ Z M Ω X G A : Type} (S : Setting Φ Z M Ω X G)
  [Fintype Φ] [DecidableEq Φ] [Nonempty Φ] [Fintype Z] [DecidableEq Z] [Fintype M] [DecidableEq M] [Fintype Ω] [DecidableEq Ω]
  [Fintype X] [DecidableEq X] [Nonempty X] [Fintype G] [DecidableEq G] [Inhabited G] [Fintype A] [DecidableEq A] [AddCommGroup A]

/-- Γ is a contraction that takes the start of the real world to the start of the ideal world. -/
def bridge (e : S.prim.Embedding) : Bridge Φ S.Ideal where
  Γ := S.Γ e
  contraction := norm_Γ_le e
  degree := S.prim.degreeLE
  size := S.sizeLE
  degree_mono _ _ := IdealOracle.degreeLE_mono
  adjoint_mem _ _ := adjoint_mem e
  real := uniformKet Φ
  ideal := S.idealStart
  real_mem := IdealOracle.uniformKet_mem_degreeLE 0
  ideal_mem := idealStart_mem
  real_isState := isState_uniformKet
  ideal_isState := isState_uniformKet.tensor (isState_ket _)
  initial := Γ_start e

variable {S} {e : S.prim.Embedding} {q : ℕ} (rate : 256 * Fintype.card G ≤ Fintype.card X)
  (close : ∀ t, 4 * t ≤ Fintype.card X → e.Close t (2 / √(Fintype.card X))) (nontrivial : 12 * (q * √(tau G q)) < 1)

theorem sqrt_tau_le {n : ℕ} {k : ℝ} (hk : 0 ≤ k) (h : n + 4 ≤ k ^ 2 * (q + 4)) : √(tau G n) ≤ k * √(tau G q) := by
  rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt tau_nonneg, tau, tau, ← mul_div_assoc]
  gcongr

include rate nontrivial in
/-- Wherever the bound says anything, the estimates apply up to twice the cost. -/
theorem small_of_nontrivial (pos : 1 ≤ q) {n : ℕ} (hn : n ≤ 2 * q) : SmallLoad X G n ∧ 4 * n ≤ Fintype.card X := by
  have root : √(tau G q) ≤ 1 / 12 := by
    linarith [le_mul_of_one_le_left (Real.sqrt_nonneg (tau G q)) (show (1 : ℝ) ≤ q by exact_mod_cast pos)]
  rw [Real.sqrt_le_left (by norm_num), tau, div_le_iff₀ (by exact_mod_cast Fintype.card_pos)] at root
  have : 144 * (q + 4) ≤ Fintype.card G := by exact_mod_cast (by linarith : (144 * (q + 4) : ℝ) ≤ Fintype.card G)
  exact ⟨⟨rate, by omega⟩, by omega⟩

include rate close nontrivial

/-- Lemmas 9.7 and 9.10, for a call. -/
theorem matches_call (shown : X → A) (pos : 1 ≤ q) (z : Z) :
    (S.bridge e).Matches q √(tau G q) 1 (fun φ => shown (S.prim.answer φ z)) (S.idealReading shown z) := by
  have tracks (t) (ht : t ≤ q) :=
    have small := small_of_nontrivial rate nontrivial pos (n := t + 1) (by omega)
    tracks_call e (close _ small.2) small.1 shown z
  refine ⟨fun t χ hχ => ?_, raises_size_call shown z, fun t ht => (tracks t (by omega)).mono ?_, (tracks q le_rfl).mono ?_⟩
  · rw [Reading.plain_select]; exact splice_mem_degreeLE z fun a => hχ (shown a)
  · push_cast; linarith [Real.sqrt_le_sqrt (tau_mono (G := G) ht)]
  · have := sqrt_tau_le (G := G) (n := q + 1) (q := q) (k := 1.132) (by norm_num) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) q])
    push_cast; linarith

/-- Lemmas 9.8 and 9.10, for a hash query along a path of at most `ℓ` blocks. -/
theorem matches_hash {B : Type} [Fintype B] {ℓ : ℕ} {γ : (List M → X) → B} (reads : S.ReadsPath ℓ γ) (hℓ : ℓ ≤ q) :
    (S.bridge e).Matches q √(tau G q) ℓ (fun φ => γ (S.walk (S.prim.eval φ))) (.plain fun k => γ (S.extend S.iv k.1)) := by
  have tracks (t) (ht : t ≤ q) : (Reading.plain fun k : S.Ideal => γ (S.extend S.iv k.1)).Tracks (S.Γ e)
      (fun φ => γ (S.walk (S.prim.eval φ))) (S.prim.degreeLE t) (4 * ℓ * √(tau G (t + ℓ))) := by
    rcases Nat.eq_zero_or_pos ℓ with rfl | pos
    · obtain ⟨p, short, -, only⟩ := reads
      obtain rfl : p = [] := by simpa using short
      exact ⟨S.Γ e, fun _ _ _ => only _ _ fun _ h => funext fun _ => by simp [Iteration.stateAt, List.prefix_nil.1 h], by simp⟩
    · have small := small_of_nontrivial rate nontrivial (by omega) (n := t + ℓ) (by omega)
      exact reads.tracks e (close _ small.2) small.1 le_rfl
  have ℓ0 := Nat.cast_nonneg (α := ℝ) ℓ
  refine ⟨reads.raises_degree, reads.raises_size, fun t ht => (tracks t (by omega)).mono ?_, (tracks q le_rfl).mono ?_⟩
  · linarith [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (tau_mono (G := G) ht)) ℓ0, mul_nonneg ℓ0 (Real.sqrt_nonneg (tau G q))]
  · have := sqrt_tau_le (G := G) (n := q + ℓ) (q := q) (k := 1.415) (by norm_num)
      (by push_cast; linarith [show (ℓ : ℝ) ≤ q by exact_mod_cast hℓ])
    linarith [mul_le_mul_of_nonneg_left this ℓ0]

end QuantumSponge.Setting
