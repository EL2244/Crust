import ThreeXors.GeneralTheorem.ExplicitTree.EncryptionFromCompression
import ThreeXors.GeneralTheorem.ExplicitTree.ObfuscationFromCompression
import ThreeXors.GeneralTheorem.ExplicitTree.TreeAndStatements
import ThreeXors.GeneralTheorem.Parameters.ObfuscationFromTwoScales

/-! # Schemes and obfuscators for all settings

This is the second half of the proof of Theorem 29.11. The encoding and the generator from two scales give encryption
schemes and obfuscators. They are correct without any assumption, and secure if the hypothesis holds at both scales. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
namespace Pke.GeneralProof
open Filter Notions Pke.Keys Pke.IndependentFactors Pke.WeakPrfs.Lin Unif Pke.Schemes

/-- Four events of probability 2^-J have probability at most 2^-(J - 2) together. -/
theorem four_parts_le {J x : ℕ} (le : x + 2 ≤ J) : 4 * ((1 : ℝ) / 2 ^ J) ≤ lv x := by
  have a : ((4 : ℕ) : ℝ) * lv J ≤ lv x := loss_lv (x := 2) le_rfl le
  have b : lv J = 1 / 2 ^ J := by unfold lv; push_cast; rfl
  rw [b] at a
  exact_mod_cast a

/-- Choose the constants for the exponents of `ccaFamily` and `obfFamily`. One set of good strings serves all levels β,
because the obfuscator is analyzed at the best level. If the hypothesis holds at no level, it is analyzed with advantage
1, which still gives correctness. -/
theorem engSt (P : TwoScalesForAllSettings) : GeneralSchemesExist := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  obtain ⟨γ, e, n, p, ℓ, J, L, w, ok, Q, n₁, n₂, d, σ, N, c, Ω, K, K', A, R, X, G, small, k,
    ⟨hw, hn, hQ, tables, le, rows, cols, scale, hp, hJ, step⟩, rare, good, choice⟩ := P
  -- Build the schemes E and the obfuscators O, and take them at the indices φ.
  obtain ⟨i, ω, κ, ρ, ct, E, hE, enc⟩ := ccaFamily k hw hn hQ tables le rows cols scale hp hJ step
  obtain ⟨i', ω', ρ', b, O, hO, obf⟩ := obfFamily k hw hn hQ tables le rows cols scale hp hJ step
  obtain ⟨c₀, a, φ, best, large, hφ, facts⟩ := choice (i + i' + 1)
  have pos (x : {x // Ok c₀ x}) : 0 < n (φ x) := by
    rw [(facts x).2.1]
    exact Nat.mul_pos (Nat.pow_pos (Nat.pow_pos (Nat.two_pow_pos _)))
      (lt_of_lt_of_le (by decide) (large.2.1.trans x.2.2))
  have less {s t T j : ℕ} (h : t ≤ 2 ^ T) (hj : j ≤ i + i' + 1) : (s + t) ^ j ≤ (s + 2 ^ T) ^ (i + i' + 1) :=
    (Nat.pow_le_pow_left (Nat.add_le_add_left h _) j).trans
      (Nat.pow_le_pow_right (Nat.add_pos_right _ (Nat.two_pow_pos _)) hj)
  refine ⟨c₀, a, large, ⟨_, _, _, _, fun x => E (φ x), hE.pull φ hφ, fun x => ?_⟩,
    _, _, _, fun q => O (φ q.1, q.2),
    hO.pull (fun q : {x // Ok c₀ x} × ℕ × ℕ => (φ q.1, q.2))
      (PTree.node (hφ.pull Prod.fst PTree.self.fst) PTree.self.snd),
    fun ⟨x, l, t⟩ hl ht => ?_⟩
  -- Encryption.
  · obtain ⟨hJ', -, level, big, few, lev⟩ := facts x
    obtain ⟨right, safe⟩ :=
      enc (φ x) (ℓ (φ x)) (pos x) (rare _) (fun y => le_trans (Nat.add_le_add_left (Nat.two_pow_pos _) _) (big y))
      fun y h => let ⟨long_seed, correct, cost_pos, saves, _⟩ := good ⟨⟨φ x, y⟩, h⟩
        ⟨(less (Nat.two_pow_pos _) (by omega)).trans (few y h), long_seed, correct, cost_pos, saves⟩
    refine ⟨right.trans (four_parts_le (by dsimp only; omega)), fun β hyp τ _ A₁ A₂ q₁ q₂ => ?_⟩
    obtain ⟨fine, hβ⟩ := lev β hyp
    refine (safe (L (φ x)) β (le_trans (Nat.mul_le_mul (by omega) (by omega)) level)
      (fun y h => (good ⟨⟨φ x, y⟩, h⟩).2.2.2.2 fine) τ A₁ A₂ q₁ q₂).trans ?_
    have := four_parts_le (J := J (φ x)) (x := 2 ^ x.1.2.2 + 1) (by omega)
    have : (0 : ℝ) ≤ 1 / 2 ^ J (φ x) := by positivity
    dsimp only
    linarith
  -- Obfuscation. Most strings are good for whatever security X and G have.
  · obtain ⟨hJ', -, level, big, few, lev⟩ := facts x
    dsimp only at hl ht ⊢
    have one := Nat.two_pow_pos x.1.2.2
    have code : 2 * l + 2 * t + 5 ≤ 2 ^ (x.1.2.2 + 4) := by rw [pow_add]; omega
    have run (S S' : ℕ) (ε : ℝ) (room : (S' + 1) * 2 ^ (i' * n (φ x)) ≤ S)
        (sec : ∀ y (h : Q ⟨φ x, y⟩), (X ⟨⟨φ x, y⟩, h⟩).Secure S ε ∧ Pseudorandom S ε (G ⟨⟨φ x, y⟩, h⟩)) :
        Good (O (φ x, l, t)) S' (2 ^ l * ((2 ^ (i' * n (φ x)) : ℕ) * ε)) (lv (2 ^ x.1.2.2)) :=
      (obf (φ x, l, t) (ℓ (φ x)) S S' ε (rare _) room fun y h =>
        let ⟨_, correct, cost_pos, saves, _⟩ := good ⟨⟨φ x, y⟩, h⟩
        ⟨le_trans (Nat.add_le_add_left code _) (big y), (less code (by omega)).trans (few y h),
          correct, cost_pos, saves, sec y h⟩).mono le_rfl le_rfl (three_le (show 2 ^ x.1.2.2 + 2 ≤ J (φ x) by omega))
    by_cases fine : ok (φ x)
    -- If they are secure, a string that is good at the best level is good at every level β of the hypothesis.
    · have gap : best x + i' * n (φ x) + 1 ≤ L (φ x) := by
        have : (i + i' + 1) * (best x + n (φ x)) =
            (i * (best x + n (φ x)) + i' * best x) + i' * n (φ x) + best x + n (φ x) := by ring
        have := pos x
        omega
      have room : (2 ^ best x + 1) * 2 ^ (i' * n (φ x)) ≤ 2 ^ L (φ x) := by
        have := Nat.two_pow_pos (best x)
        exact (Nat.mul_le_mul_right _ (show _ ≤ 2 ^ (best x + 1) by rw [pow_succ]; omega)).trans
          ((pow_add ..).ge.trans (pow (by omega)))
      refine le_trans (Law.pr_mono _ fun y => mt fun g => ⟨g.1, fun β hyp => ?_⟩)
        (run _ _ (lv (L (φ x))) room fun y h => (good ⟨⟨φ x, y⟩, h⟩).2.2.2.2 fine)
      have hβ := (lev β hyp).2
      exact hides_le g.2 (pow hβ) (mul_le_mul_of_nonneg_left (loss_lv le_rfl (by omega)) (by positivity))
    -- If not, the hypothesis holds at no level, and only correctness is claimed.
    · exact le_trans (Law.pr_mono _ fun y => mt fun g => ⟨g.1, fun β hyp => absurd (lev β hyp).1 fine⟩)
        (run _ 0 1 le_rfl fun y h => ⟨⟨indist_one _ _ _, fun _ _ _ _ => indist_one _ _ _⟩, indist_one _ _ _⟩)

end Pke.GeneralProof
