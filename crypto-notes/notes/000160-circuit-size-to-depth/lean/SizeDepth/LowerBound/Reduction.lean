import SizeDepth.Exponents
import SizeDepth.LowerBound.Referee
import Shared.LinearAlgebra.Growth

/-!
# Alternating time reduces to QBF

Lemma 9.2, with an unspecified power of the logarithm. The instance has quantifiers for the moves of the machine
(`PlainMachine`), followed by a description of a referee (`History`, `Referee`).
-/

namespace SizeDepth

open Complexity Shared

private theorem polylog_of_bigO {f : ℕ → ℕ} (h : BigO f (Nat.log 2)) : PolylogBounded f :=
  let ⟨c, le⟩ := h
  have log : PolylogBounded (Nat.log 2) := ⟨1, by simp⟩
  (((PolylogBounded.const c).mul log).add (.const c)).mono le

private theorem quasilinear {p : ℕ → ℕ} (h : PolylogBounded p) :
    ∃ k : ℕ, BigO (fun t => (t + 1) * p t) fun t => t * Nat.log 2 t ^ k := by
  obtain ⟨k, le⟩ := h
  refine ⟨k, 2 * (k + 1), fun t => (Nat.mul_le_mul_left _ (le t)).trans ?_⟩
  rcases lt_or_ge t 2 with small | large
  · have : Nat.log 2 t ^ k ≤ 1 := by rw [Nat.log_of_lt small]; cases k <;> simp
    exact (Nat.mul_le_mul (show t + 1 ≤ 2 from small) (by omega)).trans (Nat.le_add_left ..)
  · have : 1 ≤ Nat.log 2 t ^ k := Nat.one_le_pow _ _ (Nat.log_pos Nat.one_lt_two large)
    calc (t + 1) * (Nat.log 2 t ^ k + k) ≤ 2 * t * ((k + 1) * Nat.log 2 t ^ k) := Nat.mul_le_mul (by omega) (by nlinarith)
      _ ≤ _ := le_trans (le_of_eq (by ring)) (Nat.le_add_right ..)

/-- **Lemma 9.2.** Alternating time `T` reduces to QBF in time `T · polylog T`. Every input is mapped to a closed formula. -/
theorem reduces_to_qbf {L : Lang} {T : ℕ → ℕ} (hL : L ∈ ATIME T) (hT : ConstructibleIn T T) (long : ∀ n, n ≤ T n) :
    ∃ (Φ : List Bool → QuantifiedFormula) (k : ℕ), (∀ x, (Φ x).IsClosed ∧ (encode (Φ x) ∈ QBF ↔ x ∈ L)) ∧
      InTime (fun x => x) (fun x => encode (Φ x)) fun x => T x.length * Nat.log 2 (T x.length) ^ k := by
  obtain ⟨Z, c, decides⟩ := hL
  have clock := hT.inTime_length long
  have known : BTime (fun x : List Bool => enc (Binary.mk (T x.length))) fun x => T x.length := PTree.self
  obtain ⟨Φ, ⟨k, prints⟩, game⟩ := Z.plain.exists_instance (r := fun x => (c + 1) * (T x.length + 1)) clock (by polytime)
    fun x => (long _).trans ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ c.succ_pos))
  obtain ⟨m, bound⟩ := quasilinear
    (p := fun t => 2 + ((c + 2) * (Nat.log 2 ((c + 1) * (t + 1)) + 4) + 1) * (enc (Binary.mk t)).size ^ k) <|
      .add (.const 2) (.mul (by fun_prop) ((polylog_of_bigO bigO_size_binary).pow k))
  refine ⟨Φ, m, fun x => ⟨(game x).1, ?_⟩, prints.mono ((bound.comp fun x : List Bool => T x.length).mono_left fun x => ?_)⟩
  · rw [(game x).2, ((decides x).1.of_le (by nlinarith)).wins_initial_iff, (decides x).2]
  · have le := long x.length
    dsimp only
    generalize T x.length = t at le ⊢
    generalize (enc (Binary.mk t)).size ^ k = piece, Nat.log 2 ((c + 1) * (t + 1)) + 4 = rows
    calc t + x.length + (((c + 1) * (t + 1) + 1) * rows + 1) * piece
        ≤ (t + 1) + (t + 1) + (((c + 1) * (t + 1) + (t + 1)) * rows + (t + 1)) * piece := by gcongr <;> omega
      _ = _ := by ring

/-- The language `Q` gives the right answer on closed formulas. It may do anything with other strings. -/
def AgreesWithQBF (Q : Lang) : Prop := ∀ Φ : QuantifiedFormula, Φ.IsClosed → (encode Φ ∈ Q ↔ encode Φ ∈ QBF)

/-- Alternating time `n ^ a` reduces to QBF in time `n ^ b`, for every `b > a`. -/
theorem AgreesWithQBF.reduces {Q L : Lang} {a b : ℝ} (hQ : AgreesWithQBF Q) (hL : L ∈ ATIME (power a)) (ha : 1 ≤ a) (h : a < b) :
    ∃ f : List Bool → List Bool, (∀ x, f x ∈ Q ↔ x ∈ L) ∧ InTime (fun x => x) f fun x => power b x.length := by
  obtain ⟨c, ac, cb⟩ := exists_between h
  obtain ⟨T, quick, above, below⟩ := exists_between_powers (by linarith) ac
  have above (n) : power a n ≤ T n := (Nat.le_add_right ..).trans (above n)
  have long (n) : n ≤ T n := (le_power ha n).trans (above n)
  obtain ⟨Φ, k, reduces, prints⟩ :=
    reduces_to_qbf (ATIME_subset_of_bigO (.of_le above) hL) (constructibleIn_of_btime quick long) long
  exact ⟨_, fun x => (hQ _ (reduces x).1).trans (reduces x).2,
    prints.mono (((below.mul_small (below.log.pow_small k)).bigO_power cb).comp List.length)⟩

end SizeDepth
