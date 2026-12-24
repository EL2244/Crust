import ThreeXors.Background.Circuits.AffineMapsOfGroups
import ThreeXors.Background.Circuits.UniversalTopology
import ThreeXors.Background.Garbling.NetsFromCircuits
import ThreeXors.Background.RandomizedEncodings.PolynomialTimeLocalEncoding
import ThreeXors.Compression.RunningTime.CircuitForOneEntry
import ThreeXors.GeneralTheorem.Parameters.BoundsForTreeParameters
import ThreeXors.IndependentFactors.CopyAndOpen.WindowsOfCopies
import ThreeXors.IndependentFactors.RunningTime.RelabeledSetSystems
import ThreeXors.PublicKeys.KeyEncapsulation.RunningTimeOfChain
import ThreeXors.PublicKeys.PathHiding.PuncturingNodeKey
import ThreeXors.ThinTables.RunningTime.ListingTreePaths
import ThreeXors.ThinTables.Windows.LargeIntersections

/-! # The tree fits on its coordinates

This is the counterpart of Theorem 18.14(a) and (e) for the tree that the main theorem uses, whose segments have other
sizes than in the paper. -/

open scoped Classical

noncomputable section
namespace Pke.WeakPrfs.Lin
open Finset Pke.Keys

/-- There is an exponent E such that, for every large ω = 2^j and every large scale t, the tree fits on ω^E t
coordinates with u = ω t. In particular it has at most 2^u nodes, and every segment has enough columns and enough
coordinates. The reason is that a constant number of segments, each polynomially larger than the last, need only a fixed
power of ω. -/
theorem fits_gen (ka m a : ℕ) : ∃ E j₀, 0 < E ∧ ∀ j ≥ j₀, ∀ g, ∀ gp : 0 < g, g ^ g ≤ 2 ^ j →
    ∃ t₀, ∀ t ≥ t₀, ∀ ht : 0 < t,
    (sizedShape ka (2 ^ j) m a (2 ^ j) gp ht).Fits (n := 2 ^ (E * j) * t) (sizedFloor ka (2 ^ j) m a (2 ^ j) gp ht)
      ka (2 ^ j) m 0 g (2 ^ j * t) := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  -- There are R segments, and the coefficients of the recursion for their sizes are at most ω^q.
  obtain ⟨R, hR⟩ : ∃ R, R = 2 * (ka + 1) * (ka * (2 * a + ka) + 1 + 2 * a) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = 4 * a + 5 + (4 * m ^ 2) ^ (2 * ka) + 9 := ⟨_, rfl⟩
  obtain ⟨E₀, tot₀⟩ := size_of_segments_le q (2 * ka) R
  obtain ⟨E, hE⟩ : ∃ E, E = E₀ + 1 := ⟨_, rfl⟩
  have tot := fun j A b c h₁ h₂ h₃ h₄ => (tot₀ j A b c h₁ h₂ h₃ h₄).trans
    (pow (Nat.mul_le_mul_right j (show E₀ ≤ E by omega)))
  -- Take j so large that a list of R steps can be named by ω t bits.
  have ev : ∀ᶠ j : ℕ in Filter.atTop, R * (E * j + R + 3) ≤ 2 ^ j := by growth
  obtain ⟨j₀, ev⟩ := Filter.eventually_atTop.1 ev
  refine ⟨E, j₀ + 1, by omega, fun j hj g gp gg => ⟨R + 2 * a + g + m + 3 + g ^ (2 * a), fun t ht t_pos => ?_⟩⟩
  obtain ⟨ht, hp⟩ : R + 2 * a + g + m + 3 ≤ t ∧ g ^ (2 * a) ≤ t :=
    ⟨le_trans (Nat.le_add_right ..) ht, le_trans (Nat.le_add_left ..) ht⟩
  have names := ev j (by omega)
  have wpos := Nat.two_pow_pos j
  have qj : q ≤ q * j := Nat.le_mul_of_pos_right _ (by omega)
  -- The factor in the number of columns is at most ω^q, since g^g ≤ ω.
  have hA : 4 * g ^ ((g + 1) * (2 * a) + 2) * g ≤ 2 ^ (q * j) := by
    have e₁ : (g + 1) * (2 * a) + 2 + 1 ≤ g * (4 * a + 3) := by
      have := Nat.le_mul_of_pos_left (2 * a) gp
      have x₁ : (g + 1) * (2 * a) = g * (2 * a) + 2 * a := by ring
      have x₂ : g * (4 * a + 3) = g * (2 * a) + g * (2 * a) + 3 * g := by ring
      omega
    have e₂ : g ^ ((g + 1) * (2 * a) + 2) * g ≤ 2 ^ (j * (4 * a + 3)) := by
      rw [← pow_succ, pow_mul 2 j]
      exact (Nat.pow_le_pow_right gp e₁).trans (by rw [pow_mul]; exact Nat.pow_le_pow_left gg _)
    have e₃ : j * (4 * a + 3) + 2 ≤ q * j := by
      have := Nat.mul_le_mul_right j (show 4 * a + 3 + 2 ≤ q by omega)
      rw [add_mul, mul_comm (4 * a + 3)] at this
      omega
    have := pow e₃
    rw [pow_add] at this
    rw [mul_assoc]; omega
  -- So all segments together have at most ω^E t coordinates.
  have top : units ka (2 ^ j) m (2 * a) g (2 ^ j) R ≤ 2 ^ (E * j) := by
    have sq : 2 ^ j * 2 ^ j = 2 ^ (2 * j) := by rw [two_mul, pow_add]
    have one : 2 ^ j ≤ 2 ^ (2 * j) := pow (by omega)
    refine tot j _ _ _ (by omega) hA ?_ ?_
    · have : 2 ^ (2 * j + 4) ≤ 2 ^ (q * j) := pow (le_trans (by omega) (Nat.mul_le_mul_right j (show 6 ≤ q by omega)))
      rw [pow_add] at this
      rw [mul_add, mul_left_comm, sq]; omega
    · obtain ⟨x, hx⟩ : ∃ x, x = (4 * m ^ 2) ^ (2 * ka) := ⟨_, rfl⟩
      rw [← hx] at hq ⊢
      have : 2 ^ (2 * j + 7 + x) ≤ 2 ^ (q * j) := pow (by
        have := Nat.mul_le_mul_right j (show x + 9 ≤ q by omega)
        have := Nat.le_mul_of_pos_right x (show 0 < j by omega)
        rw [add_mul] at *; omega)
      refine le_trans ?_ this
      rw [pow_add, pow_add, sq]
      exact Nat.mul_le_mul (by omega) Nat.lt_two_pow_self.le
  generalize hω : 2 ^ j = ω at *
  generalize hn : 2 ^ (E * j) * t = n
  have room : t * units ka ω m (2 * a) g ω R ≤ n := by rw [← hn, mul_comm]; exact Nat.mul_le_mul_right _ top
  have tn : t ≤ n := hn ▸ Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have t_le : t ≤ ω * t := Nat.le_mul_of_pos_left _ wpos
  have pow_le {x : ℕ} (h : x ≤ t) : x ≤ 2 ^ (ω * t) := (h.trans t_le).trans Nat.lt_two_pow_self.le
  -- In units of t, segment number r starts at S r and has y r columns.
  let S := units ka ω m (2 * a) g ω
  let y (r : ℕ) := 4 * g ^ ((g + 1) * (2 * a) + 2) * g * (ω * (8 * ω + 1) + 3 + S r)
  have succ' (r : ℕ) : S (r + 1) = S r + ((8 * (11 * (ω * ω) + 2) * (4 * m ^ 2) ^ (2 * ka) * y r ^ (2 * ka)) + y r) :=
    rfl
  have succ (r : ℕ) : t * S (r + 1) =
      t * S r + (t * (8 * (11 * (ω * ω) + 2) * (4 * m ^ 2) ^ (2 * ka) * y r ^ (2 * ka)) + t * y r) := by
    rw [← mul_add, ← mul_add]
    rfl
  have mono : Monotone fun r => t * S r := fun _ _ h => Nat.mul_le_mul_left t (total_mono _ _ _ _ h)
  let τ := sizedShape ka ω m a ω gp t_pos
  replace hR : R = 2 * τ.half * (τ.steps + τ.h) := hR
  have hf := τ.card_floorOf ka.succ_pos mono ((mono hR.ge).trans room)
  have lt (φ : τ.Floor) : τ.rank φ < R := by rw [Shape.rank_eq, hR]; exact Fin.is_lt _
  have cols (φ : τ.Floor) : t * y (τ.rank φ) ≤ n := by
    have : t * S (τ.rank φ + 1) ≤ n := (mono (lt φ)).trans room
    rw [succ] at this
    omega
  have few (φ : τ.Floor) : y (τ.rank φ) ≤ 2 ^ (E * j) := by
    have : S (τ.rank φ + 1) ≤ 2 ^ (E * j) := (total_mono _ _ _ _ (lt φ)).trans top
    rw [succ'] at this
    omega
  -- Count the steps.
  have step : Fintype.card τ.Step + 1 ≤ 2 ^ ((E * j + R + 3) * t) := by
    have : Fintype.card τ.Step ≤ R * 2 ^ ((E * j + 2) * t) := by
      rw [Fintype.card_sigma]
      refine (sum_le_card_nsmul _ _ (2 ^ ((E * j + 2) * t)) fun φ _ => ?_).trans (le_of_eq (by simp [hR]))
      rw [Fintype.card_finset_len, Fintype.card_fin]
      refine (choose_mul_le_four_mul_pow t (y (τ.rank φ)) t_pos).trans ?_
      rw [pow_mul]
      exact Nat.pow_le_pow_left (by have := few φ; rw [pow_add]; omega) t
    have e : (E * j + R + 3) * t = (R + 1) * t + (E * j + 2) * t := by ring
    have h₁ : R + 1 ≤ 2 ^ ((R + 1) * t) := Nat.lt_two_pow_self.le.trans (pow (Nat.le_mul_of_pos_right _ t_pos))
    have h₂ := Nat.two_pow_pos ((E * j + 2) * t)
    have := Nat.mul_le_mul_right (2 ^ ((E * j + 2) * t)) h₁
    rw [e, pow_add]
    rw [add_mul, one_mul] at this
    omega
  -- Check the conditions one by one.
  refine ⟨ka.lt_succ_self, ?_, gp, ?_, le_trans hp tn, ?_, le_trans (by omega) t_le, pow_le (by omega), ?_, ?_, cols,
    fun φ => needed_columns_le gp t_pos (hf φ).1, fun φ => big_of_le t_pos ?_⟩
  · change ka * (2 * a) + ka ^ 2 < ka * (2 * a + ka) + 1 + 2 * a
    rw [mul_add, sq]
    omega
  · rw [pow_zero]; exact Nat.pow_pos gp
  · exact (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := 2 * a)).le).trans
      ((pow_add 2 _ _).ge.trans (Nat.pow_le_pow_right two_pos (by omega)))
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← hR]
    exact pow_le (by omega)
  -- A node is a list of at most R steps.
  · calc _ ≤ _ := Shape.card_node_le
      _ ≤ (2 ^ ((E * j + R + 3) * t)) ^ R := by
        gcongr
        · exact Nat.one_le_two_pow
        · rw [hR]
          gcongr
          exact Nat.le_add_right _ _
      _ ≤ _ := by
        rw [← pow_mul]
        exact pow ((le_of_eq (by ring)).trans (Nat.mul_le_mul_right t names))
  · exact (Nat.le_add_right _ _).trans (Nat.le_of_add_le_add_left ((succ _).ge.trans (hf φ).2))

end Pke.WeakPrfs.Lin
