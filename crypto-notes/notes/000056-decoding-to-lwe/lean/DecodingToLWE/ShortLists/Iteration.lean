import DecodingToLWE.LongLists.Pads
import DecodingToLWE.ShortLists.OneRound
import DecodingToLWE.Translation.Stages

/-! # A constant number of rounds (the proof of Proposition 10.1)

All sizes are powers of one large number `z`, so the bookkeeping is about exponents. A round multiplies the number of rows by a
large power of `z`, and the number of lists only by `z ^ 6`. The lists must be longer than the number of rows by a fixed factor,
which depends on that power but not on the round. So after many rounds that factor no longer matters. -/

noncomputable section
namespace DecodingToLWE.MoreRows
open Classical Filter
local prefix:max "#" => Fintype.card
variable [Subroutines] {C n E p ω β β₀ : ℕ}

/-- Sparse subset sum is hard with `z ^ n` rows and `z ^ ω` lists of length `z ^ β`, modulo every polynomial power of two. -/
def HardAt (n ω β : ℕ) : Prop := ∀ a : ℕ, ∀ᶠ z in atTop, ∀ [NeZero z], ∀ J ≠ 0, 2 ^ J ≤ z ^ a →
  ProgramHard (subsetSumMod J (z ^ n) (z ^ ω) (z ^ β)).adv (z ^ a)

/-! ## The three hypotheses, in powers of `z` -/

omit [Subroutines] in
/-- A change of the security parameter from `u` to `z`, where `u = z ^ n`. -/
theorem at_powers {P : ℕ → Prop} (h : ∃ u₀, ∀ u ≥ u₀, P u) (pos : n ≠ 0) (a : ℕ) :
    ∀ᶠ z in atTop, 2 ≤ z ∧ z ^ a ≤ (z ^ n) ^ a ∧ P (z ^ n) :=
  let ⟨u₀, h⟩ := h
  (eventually_ge_atTop (u₀ + 2)).mono fun z large =>
    have le := Nat.le_self_pow pos z
    ⟨by omega, Nat.pow_le_pow_left le a, h _ (by omega)⟩

theorem longLists_at (long : LongListsForPrograms C) (pos : n ≠ 0) (length : n * C ≤ β) : HardAt n 1 β := fun a => by
  filter_upwards [at_powers (long n (a + β + 1)) pos (a + β + 1)] with z ⟨two, up, hard⟩ _ J _ hQ
  exact (hard J _ _ (le_trans (by poly) up) (by rw [pow_one]) (by poly) (le_trans (by poly) up)).mono (by positivity)
    (le_trans (by poly) up)

theorem binaryLists_at (binary : BinaryListsForPrograms) (pos : n ≠ 0) (a : ℕ) :
    ∀ᶠ z in atTop, ∀ [NeZero z], ProgramHard (subsetSumIn (Fin (z ^ n) → ZMod 2) (Fin z) (ZMod (z ^ n))).adv (z ^ a) := by
  filter_upwards [at_powers (binary n (a + n + 1)) pos (a + n + 1)] with z ⟨two, up, hard⟩ _
  exact (hard z _ le_rfl le_rfl (le_trans (by poly) up)).mono (by positivity) (le_trans (by poly) up)

theorem lpn_at (lpn : AllRatesLPNForPrograms) (pos : p ≠ 0) (a : ℕ) :
    ∀ᶠ z in atTop, ∀ m ≤ z ^ a, ProgramHard (tileLPN (z ^ p) m).adv (z ^ a) := by
  filter_upwards [at_powers (n := p * 3) (lpn 3 a) (by omega) a] with z ⟨two, up, hard⟩ m few
  rw [pow_mul] at up hard
  exact (hard (z ^ p) m le_rfl (by rw [← pow_mul]; poly) (few.trans up)).mono (by positivity) up

/-- Binary lists, one family for each digit, give a pad modulo `2 ^ J`. -/
theorem exists_pad {u I V : Type} [Fintype u] [Fintype I] [Fintype V] [Nonempty V] {K J a : ℕ}
    (binary : ProgramHard (subsetSumIn (Unit × u → ZMod 2) I V).adv (K ^ (a + 200))) (two : 2 ≤ K) (hQ : 2 ^ J ≤ K) (hI : #I ≤ K)
    (hV : #V ≤ K) (hu : #u ≤ K) : ∃ 𝒢 : Law (Fin J × I → V → u → ZMod (2 ^ J)), ProgramHard (singlePad 𝒢).adv (K ^ a) := by
  have hJ : J ≤ K := Nat.lt_two_pow_self.le.trans hQ
  have hard := exactPad_hard (a := a + 100) two hQ (by rw [Fintype.card_unit]; omega) hI hV hu binary le_rfl
  refine ⟨(fun Γ h z => Γ ((), h, z)) <$> padLists J Unit I V u, ((Alike.of_hard (a + 100) hard).bind
    (fun x => pure (fun h z => x.1 ((), h, z), x.2 ())) (by wire; sized)).hard (fun f => ?_) fun f => ?_⟩
  all_goals simp only [pad, singlePad, given, iid, pi_pure, ex_bind, ex_map, ex_pure, add_zero]
  exact ex_congr fun Γ => ex_unif_equiv (Equiv.funUnique Unit _) fun y => f (_, y)

/-! ## The rounds -/

/-- **One round** passes from `z ^ (E + ω + 13)` rows to `z ^ (E + p)`. Besides LPN and binary lists, it uses a subset sum of a
size that depends only on `p`. Pads and disguises have `z` summands, and an index has `z` bits. -/
theorem HardAt.step (old : HardAt n ω β) (lpn : AllRatesLPNForPrograms) (binary : BinaryListsForPrograms)
    (long : HardAt (3 * p + 4) 1 β₀) (pos : p ≠ 0) (rows : E + ω + 13 ≤ n) (length : β₀ + (E + p) ≤ β) :
    HardAt (E + p) (ω + 6) β := fun a => by
  -- The number `K = z ^ A` bounds the attacker and all sizes. The round has to give the hardness `K ^ c`.
  obtain ⟨A, hA⟩ : ∃ A, a + 2 * n + 3 * β ≤ A := ⟨_, le_rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, 30 ≤ c := ⟨_, le_rfl⟩
  filter_upwards [old (A * (c + 1800)), long (A * (c + 1800)), lpn_at lpn pos (A * ((c + 1200 + 401) * 60)),
    binaryLists_at (n := E + p) binary (by omega) (A * (c + 1800)), Large.pow_le_two_pow 1 (A * (c + 1800)),
    eventually_ge_atTop (2 ^ E + 6)] with z old long lpn binary exponential large _ J J₀ hQ
  have z2 : 2 ≤ z := le_trans (by omega) ((Nat.le_add_left ..).trans large)
  have level : z ^ a ≤ z ^ A := by poly
  rw [pow_mul z A] at old long lpn binary exponential
  generalize hK : z ^ A = K at old long lpn binary exponential level
  have up {x : ℕ} (h : x ≤ z ^ A) : x ≤ K := hK ▸ h
  have two : 2 ≤ K := up (by poly)
  have small {b : ℕ} (h : b ≤ c + 1800) : K ^ b ≤ 2 ^ z := le_trans (by rw [one_mul]; poly) exponential
  replace hQ : 2 ^ J ≤ K := hQ.trans level
  have := Gates.arith (L := K ^ 4) (2 ^ J) (by poly) (by poly)
  have digits : J ≤ z := (Nat.pow_le_pow_iff_right one_lt_two).1 (le_trans (by poly) (small le_rfl))
  obtain ⟨hJ, hz, side, hω, hω', hβ, hβ₀⟩ :
      J ≤ K ∧ z ≤ K ∧ z ^ (E + p) ≤ K ∧ z ^ ω ≤ K ∧ z ^ (ω + 6) ≤ K ∧ z ^ β ≤ K ∧ z ^ β₀ ≤ K := by
    and_intros <;> exact up (by poly)
  -- Lemma 10.2 and Corollary 10.3.
  obtain ⟨κ, ρ, _, _, 𝒢, 𝓛, few, rank, designed⟩ := low_rank_noise (Fin (z ^ (E + p))) (ZMod (z ^ (E + p))) (a := c + 1200)
    (by poly) (by poly) large (up (by poly)) (small (by omega)) J₀ hQ (lpn K (by poly))
  have hκ : #κ ≤ K := up (by poly)
  have hρ : #ρ ≤ K := up (by poly)
  have disguises := Disguise.pseudorandom (I := Fin z) (J := ZMod (z ^ β₀)) (a := c + 1000) designed
    ((long J J₀ (by poly)).subsetSum_mono (by poly) (by simp) le_rfl (by positivity) (by poly)) two hκ (up (by poly))
    (up (by poly)) (up (by poly)) (up (by poly))
  -- Lemma 10.6.
  obtain ⟨lists, pad⟩ := exists_pad (u := Fin (z ^ (E + p))) (a := c + 500)
    (binary.subsetSum_mono (by simp) le_rfl le_rfl (by positivity) (by poly)) two hQ (up (by poly)) (up (by poly)) (up (by poly))
  obtain ⟨bits⟩ : Nonempty (ZMod (z ^ (E + p)) ↪ (Fin z → Bool)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using side.trans (le_trans (by poly) (small le_rfl)))
  have new := more_rows (a := c) bits disguises pad ((old J J₀ (by poly)).subsetSum_mono (by poly) le_rfl le_rfl (by positivity)
    (by poly)) (by poly) two (up (by poly)) hρ (up (by poly)) (up (by poly)) (up (by poly)) (up (by poly)) (up (by poly))
  exact new.subsetSum_mono le_rfl (by poly) le_rfl (by positivity) (by poly)

/-- **After enough rounds there are few lists, and they are hardly longer than the number of rows.** Both their number and their
excess length are at most the `e`-th root of `z ^ N`. The proof takes `M` rounds, each of which gains the factor `z ^ g`. -/
theorem exists_hardAt_short (lpn : AllRatesLPNForPrograms) (binary : BinaryListsForPrograms) (long : LongListsForPrograms C)
    (e : ℕ) : ∃ N ω excess, 0 < N ∧ ω * e ≤ N ∧ excess * e ≤ N ∧ HardAt (N + 1) ω (N + excess) := by
  obtain ⟨M, hM⟩ : ∃ M, M = (7 * C + 1) * e := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = 6 * M + 14 := ⟨_, rfl⟩
  have rounds (i : ℕ) (le : i ≤ M) : HardAt (g * i + 2 * g + 1) (6 * i + 1) (g * M + 2 * g + ((3 * (2 * g) + 4) * C + 1)) := by
    induction i with
    | zero =>
      exact longLists_at long (by omega) (le_trans (Nat.mul_le_mul_right C (show _ ≤ 3 * (2 * g) + 4 by omega)) (by omega))
    | succ i ih =>
      have within := Nat.mul_le_mul_left g le
      rw [add_right_comm]
      exact (ih (by omega)).step (p := 2 * g) lpn binary (longLists_at long (by omega) le_rfl) (by omega)
        (by rw [mul_add]; omega) (by omega)
  refine ⟨_, _, _, by omega, le_add_right ?_, le_add_right ?_, rounds M le_rfl⟩
  · exact Nat.mul_le_mul (by omega) (hM ▸ Nat.le_mul_of_pos_left e (by omega))
  · rw [hM, ← mul_assoc g]
    exact Nat.mul_le_mul_right e (by linarith [Nat.mul_le_mul_right C (show 4 ≤ g by omega), M.zero_le])

end DecodingToLWE.MoreRows
