import LpnObfuscation.General.Weaker
import ThreeXors.PostQuantum.FixingAnswers

/-! # Gates against which LPN stays hard (Section 12, Steps 2 and 3)

Three XORs provides gates that simulate quantum attackers and yet keep hard any countable family of problems that is named in advance.
We name one LPN problem for each dimension, each number of samples and each level. -/

noncomputable section
namespace LpnObfuscation
open Complexity Cryptography Shared.Quantum
open ThreeXors.PostQuantum (Simulates Pair fixing_answers indexSize)

theorem len_samples_le (x q : ℕ) : len (Matrix (Fin (2 ^ q)) (Fin (2 ^ x)) F2 × Str (2 ^ q)) ≤ 2 ^ (x + q + 1) := by
  simp only [len_prod, len_matrix, len_fun, len_F2, Fintype.card_fin, pow_add]
  nlinarith [Nat.two_pow_pos x, Nat.two_pow_pos q]

theorem exists_gates_for_quantum {gates : Set QGate} (finite : IsGateSet gates) (advice : Advice) (rates : ℕ → Set ℝ) :
    ∃ G c, Simulates G gates advice ∧ ∀ x q L,
      (∃ μ ∈ rates x, (Attackers.quantum gates finite advice).LpnHard (2 ^ x) (2 ^ q) μ (c * (x + q + L + 1))) →
        ∃ μ ∈ rates x, LpnHardWith G (2 ^ x) (2 ^ q) μ L := by
  obtain ⟨C, fix⟩ := fixing_answers
  -- For each triple, pick a rate at which LPN is hard for quantum attackers, if there is one.
  let Hard (x q L : ℕ) (μ : ℝ) := μ ∈ rates x ∧
    (Attackers.quantum gates finite advice).LpnHard (2 ^ x) (2 ^ q) μ ((4 * C + 1) * (x + q + L + 1))
  let rate (x q L : ℕ) := Classical.epsilon (Hard x q L)
  let problem (x q L : ℕ) : Pair := ⟨(lpn (2 ^ x) (2 ^ q) (rate x q L)).sample, unif _⟩
  obtain ⟨G, simulates, keeps⟩ := fix gates advice ⟨finite.isUnitary, finite.contains⟩
    (fun _ => ⟨Law.pure ((0 : F2), (∅ : Set F2))⟩) fun i => problem (i.getD 0 0) (i.getD 1 0) (i.getD 2 0)
  refine ⟨G, 4 * C + 1, simulates, fun x q L some => ?_⟩
  obtain ⟨allowed, hard⟩ : Hard x q L (rate x q L) := Classical.epsilon_spec some
  -- The number `B = 2 ^ (s + 2)` bounds the name of the problem, the length of its samples, and `2 ^ L`.
  obtain ⟨s, hs⟩ : ∃ s, s = x + q + L + 1 := ⟨_, rfl⟩
  have := s.lt_two_pow_self
  have name : indexSize [x, q, L] = s + 2 := by simp [indexSize]; omega
  have length : len (problem x q L).Sample ≤ 2 ^ s := (len_samples_le x q).trans (two_pow_le (by omega))
  have room : (2 ^ (s + 2) + 1) ^ C ≤ 2 ^ ((4 * C + 1) * (x + q + L + 1)) :=
    calc _ ≤ (2 ^ (4 * s)) ^ C := Nat.pow_le_pow_left (Nat.pow_lt_pow_right Nat.one_lt_two (by omega)) C
      _ ≤ _ := by rw [← pow_mul, ← hs]; exact two_pow_le (Nat.le.intro (k := s) (by ring))
  have stays := keeps.pair [x, q, L] (s := 2 ^ L) (show _ + len (problem x q L).Sample < _ by rw [pow_add]; omega)
    (two_pow_le (by omega)) room hard
  exact ⟨_, allowed, stays.mono le_rfl <|
    (add_le_add (inv_two_pow_le (le_trans (by omega) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))))
      (by push_cast; exact inv_two_pow_le (by omega))).trans_eq (inv_two_pow_add_self L)⟩

end LpnObfuscation
