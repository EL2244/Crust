import ThreeXors.GeneralTheorem.ExplicitTree.TreeAndStatements

/-! # The tree fits on its coordinates

These are the counts in Theorem 18.14(a) and (e). The number `start κ ω r` is the paper's s_r, the size of the first r
segments in units of z. -/

open scoped Classical

noncomputable section
namespace Pke.GeneralProof
open Finset Pke.Keys Pke.WeakPrfs.Lin Generic

theorem start_succ (κ ω r : ℕ) : start κ ω (r + 1) = start κ ω r + 24 * ω ^ 2 * (ω * (10 * ω ^ 2 + start κ ω r)) ^ κ :=
  rfl
theorem start_mono (κ ω : ℕ) : Monotone (start κ ω) := monotone_nat_of_le_succ fun _ => Nat.le_add_right _ _

/-- The first r segments have at most ω^(e_r) z coordinates, where e_r is `exponent κ r`. -/
theorem start_le {κ ω : ℕ} (hκ : 0 < κ) (two : 2 ≤ ω) : ∀ r, 6 ≤ exponent κ r ∧ start κ ω r ≤ ω ^ exponent κ r
  | 0 => ⟨le_rfl, Nat.zero_le _⟩
  | r + 1 => by
    obtain ⟨six, h⟩ := start_le hκ two r
    have pw {i j : ℕ} (h : i ≤ j) : ω ^ i ≤ ω ^ j := Nat.pow_le_pow_right (by omega) h
    have c (i : ℕ) : 2 ^ i ≤ ω ^ i := Nat.pow_le_pow_left two i
    rw [start_succ, exponent]
    generalize exponent κ r = e at *
    generalize start κ ω r = s at *
    -- In units of z, the next segment has at most ω^(e + 2) columns,
    have a : 10 * ω ^ 2 ≤ ω ^ e :=
      (Nat.mul_le_mul_right _ (le_trans (by decide) (c 4))).trans ((pow_add ..).ge.trans (pw six))
    have b : ω * (10 * ω ^ 2 + s) ≤ ω ^ (e + 2) :=
      (Nat.mul_le_mul_left _ (le_trans (by omega) (Nat.mul_le_mul_right (ω ^ e) two))).trans (le_of_eq (by ring))
    -- and its size is a fixed power of that.
    have d : 24 * ω ^ 2 * (ω * (10 * ω ^ 2 + s)) ^ κ ≤ ω ^ (κ * (e + 2) + 7) :=
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ (le_trans (by decide) (c 5))) (Nat.pow_le_pow_left b κ)).trans
        (le_of_eq (by rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring))
    have f := pw (show e ≤ κ * (e + 2) + 7 by have := Nat.le_mul_of_pos_left (e + 2) hκ; omega)
    have g := Nat.mul_le_mul_left (ω ^ (κ * (e + 2) + 7)) two
    refine ⟨by omega, ?_⟩
    rw [pow_succ ω (κ * (e + 2) + 7)]
    omega

/-- All segments together have at most ω^E z coordinates. So there are at most R (4 ω^E)^z steps, where R is the number
of segments, and a node is a list of at most R of them. -/
theorem fitSt : TreeFitsCoordinates := by
  intro κ j z n hz hκ names hn
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  have ωp := Nat.two_pow_pos j
  let τ := shape κ ωp hz
  obtain ⟨R, hR⟩ : ∃ R, R = segments κ := ⟨_, rfl⟩
  have hR' : R = 2 * τ.half * (τ.steps + τ.h) := hR
  have Rp : 0 < R := by rw [hR]; unfold segments tiers; positivity
  rw [← hR] at names
  have Rω : R ≤ 2 ^ j := le_trans (Nat.le_mul_of_pos_right _ (by omega)) names
  have two : 2 ≤ 2 ^ j := le_trans (le_trans (by omega) (Nat.le_mul_of_pos_left _ Rp)) names
  -- The R segments together have at most n coordinates.
  have eU : Generic.U κ j = 2 ^ (E κ * j) := by rw [Generic.U, ← pow_mul, mul_comm]
  have top : start κ (2 ^ j) R ≤ 2 ^ (E κ * j) := by rw [← eU, hR]; exact (start_le hκ two _).2
  rw [eU] at hn
  have room : z * start κ (2 ^ j) R ≤ n := le_trans (by rw [mul_comm]; exact Nat.mul_le_mul_right _ top) hn
  have mono : Monotone fun r => z * start κ (2 ^ j) r := fun _ _ h => Nat.mul_le_mul_left z (start_mono _ _ h)
  have hf := τ.card_floorOf κ.succ_pos mono ((mono hR'.ge).trans room)
  have lt (φ : τ.Floor) : τ.rank φ < R := by rw [Shape.rank_eq, hR']; exact Fin.is_lt _
  -- Segment number r has z · y r columns.
  let y (r : ℕ) := 2 ^ j * (10 * (2 ^ j) ^ 2 + start κ (2 ^ j) r)
  have cols (φ : τ.Floor) : τ.cols φ = z * y (τ.rank φ) := rfl
  have yp (r) : 0 < y r := by unfold y; positivity
  have succ (r) : start κ (2 ^ j) (r + 1) = start κ (2 ^ j) r + 24 * (2 ^ j) ^ 2 * y r ^ κ := rfl
  have few (φ : τ.Floor) : y (τ.rank φ) ≤ 2 ^ (E κ * j) := by
    have a := (start_mono κ (2 ^ j) (lt φ)).trans top
    have b : y (τ.rank φ) ≤ 24 * (2 ^ j) ^ 2 * y (τ.rank φ) ^ κ :=
      (Nat.le_self_pow hκ.ne' _).trans (Nat.le_mul_of_pos_left _ (by positivity))
    rw [Nat.succ_eq_add_one, succ] at a
    omega
  -- Count the steps.
  have step : Fintype.card τ.Step + 1 ≤ 2 ^ (R + (E κ * j + 2) * z) := by
    have : Fintype.card τ.Step ≤ R * 2 ^ ((E κ * j + 2) * z) := by
      rw [Fintype.card_sigma]
      refine (sum_le_card_nsmul _ _ (2 ^ ((E κ * j + 2) * z)) fun φ _ => ?_).trans (le_of_eq (by simp [hR']))
      rw [Fintype.card_finset_len, Fintype.card_fin]
      refine (choose_mul_le_four_mul_pow z (y (τ.rank φ)) hz).trans ?_
      rw [pow_mul]
      exact Nat.pow_le_pow_left (by have := few φ; rw [pow_add]; omega) z
    have h₂ := Nat.two_pow_pos ((E κ * j + 2) * z)
    have := Nat.mul_le_mul_right (2 ^ ((E κ * j + 2) * z)) (show R + 1 ≤ 2 ^ R from Nat.lt_two_pow_self)
    rw [pow_add]
    rw [add_mul, one_mul] at this
    omega
  refine ⟨hR ▸ Rω, ?_, ?_, fun φ => ?_, fun φ => ?_, fun φ => ?_⟩
  -- The first segment alone has 24 ℓ coordinates.
  · refine le_trans ?_ ((mono (show 0 + 1 ≤ R from Rp)).trans room)
    show _ ≤ z * start κ (2 ^ j) (0 + 1)
    rw [succ]
    refine le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_left z (le_add_left
      (Nat.le_mul_of_pos_right (24 * (2 ^ j) ^ 2) (Nat.pow_pos (yp 0)))))
  -- A node is a list of at most R steps.
  · calc _ ≤ _ := Shape.card_node_le
      _ ≤ (2 ^ (R + (E κ * j + 2) * z)) ^ R :=
        (Nat.pow_le_pow_left step _).trans (Nat.pow_le_pow_right (Nat.two_pow_pos _)
          (hR' ▸ Nat.mul_le_mul_left _ (Nat.le_add_right ..)))
      _ ≤ _ := by
        rw [← pow_mul]
        refine pow (le_trans ?_ (Nat.mul_le_mul_right z names))
        rw [mul_comm, mul_assoc, add_assoc, add_mul R]
        exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hz) _)
  -- The numbers of columns and coordinates are as the recursion defines them.
  · exact le_trans (by rw [cols, mul_comm]; exact Nat.mul_le_mul_right _ (few φ)) hn
  · refine (Nat.mul_le_mul_left _ (Nat.add_le_add_left (hf φ).1 _)).trans (le_of_eq ?_)
    rw [cols]; unfold y; ring
  · have a := (hf φ).2
    beta_reduce at a
    rw [succ, mul_add] at a
    refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_right _ (Nat.le_of_add_le_add_left a))
    rw [cols, mul_pow]; ring

end Pke.GeneralProof
