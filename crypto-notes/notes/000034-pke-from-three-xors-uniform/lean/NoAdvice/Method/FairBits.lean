import NoAdvice.Method.Experiment
import NoAdvice.Method.Words

/-! # Running on a given number of fair bits

An attacker in the statements is not told its time bound. It is given T coins, and takes a root of T as its bound. -/

open scoped Classical

noncomputable section
namespace NoAdvice
open Pke Unif

/-- An algorithm that is given 2^u in unary, any number T of coins, and a challenge in `X u`. -/
structure Attack (X : ℕ → Type) [∀ u, Coded (X u)] : Type where
  run : ∀ p : ℕ × ℕ, V p.2 × X p.1 → Word
  time : PTime (ext runCode fun p => V p.2 × X p.1) fun q => run q.1 q.2

/-- An attack on the lengths 2^u extends to an algorithm for all lengths. -/
theorem Attack.exists_at_all_lengths {X : ℕ → Type} [∀ n, Coded (X n)] (A : Attack fun u => X (2 ^ u)) (T : ℕ → ℕ) :
    ∃ B : ∀ n, V (T n) × X n → Word, PTime (ext enc fun n => V (T n) × X n) (fun p => B p.1 p.2) ∧
      ∀ u x, B (2 ^ u) x = A.run (u, T (2 ^ u)) x := by
  let e (a : Σ u, V (T (2 ^ u)) × X (2 ^ u)) : Unif.Tree := .node (enc (2 ^ a.1)) (enc a.2)
  have coins : PTime e fun a => a.2.1 := PTree.self.snd.fst
  obtain ⟨run, time, eq⟩ := exists_total_word (e := e)
    (A.time.pull (fun a : Σ u, V (T (2 ^ u)) × X (2 ^ u) => ⟨(a.1, T (2 ^ a.1)), a.2⟩)
      ((PTree.self.fst.node (ptime_tableLength coins)).node PTree.self.snd))
  exact ⟨fun n x => run (enc (n, x)), time.call PTree.self, fun u x => eq ⟨u, x⟩⟩

/-- From T fair bits, an algorithm draws the coins for the time bound T^(1/c), with an error of at most 1/(R + 1). -/
theorem Coins.exists_from_word {Ξ : ℕ × ℕ → Type} [∀ p, Coded (Ξ p)] [∀ p, Finite (Ξ p)] [∀ p, Nonempty (Ξ p)]
    (hΞ : Coins runCode Ξ) {R : ℕ × ℕ → ℕ} (hR : PTime runCode R) :
    ∃ (c : ℕ) (draw : ∀ p : ℕ × ℕ, V p.2 → Ξ (p.1, Nat.nthRoot c p.2)),
      PTime (ext runCode fun p => V p.2) (fun q => draw q.1 q.2) ∧ ∀ {u B T}, (B + 2 ^ u) ^ c ≤ T → 0 < u →
        B ≤ Nat.nthRoot c T ∧ R (u, Nat.nthRoot c T) ≤ T ∧ ∀ φ : Ξ (u, Nat.nthRoot c T) → ℝ, (∀ ξ, 0 ≤ φ ξ ∧ φ ξ ≤ 1) →
          (unif _).ex φ - 1 / (R (u, Nat.nthRoot c T) + 1) ≤ (unif (V T)).ex fun y => φ (draw (u, T) y) := by
  obtain ⟨r, d, hr, hd, share⟩ := hΞ.exists_bits hR
  obtain ⟨c, few⟩ := hr.pbound.add hR.pbound
  let root (p : ℕ × ℕ) : ℕ × ℕ := (p.1, Nat.nthRoot (4 * c + 1) p.2)
  have code : PTree runCode fun p => runCode (root p) := ptime_runLength.pair (ptime_runBudget.nthRoot (4 * c + 1))
  replace code := code.pull _ (ptree_ext (e := runCode) (ι := fun p : ℕ × ℕ => V p.2))
  refine ⟨4 * c + 1, fun p y => d (root p) (readBits _ (wordOf y)),
    hd.substAlong (f := d) _ code (ptime_readBits (hr.pull _ code) (ptime_wordOf ptime_runBudget.weaken .var)),
    fun {u B₀ T} enough pos => ?_⟩
  have large := (Nat.le_nthRoot_iff (Nat.succ_ne_zero _)).2 enough
  have below : Nat.nthRoot (4 * c + 1) T ^ (4 * c + 1) ≤ T := (Nat.le_nthRoot_iff (Nat.succ_ne_zero _)).1 le_rfl
  dsimp only [root, Nat.succ_eq_add_one] at large ⊢
  generalize Nat.nthRoot (4 * c + 1) T = B at large below ⊢
  have two : 2 ≤ 2 ^ u := Nat.pow_le_pow_right two_pos pos
  have size : (runCode (u, B)).size + 1 ≤ B ^ 4 := by
    have := Nat.mul_le_mul_right B (Nat.pow_le_pow_left (show 2 ≤ B by omega) 3)
    rw [← pow_succ] at this
    show (enc (2 ^ u)).size + (enc B).size + 1 + 1 ≤ _
    rw [size_enc_nat, size_enc_nat]
    norm_num at this
    omega
  have both : r (u, B) + R (u, B) ≤ T := (few _).trans ((Nat.pow_le_pow_left size c).trans ((pow_mul ..).ge.trans
    ((Nat.pow_le_pow_right (by omega) (Nat.le_succ _)).trans below)))
  have short : r (u, B) ≤ T := by omega
  have front (y : V T) : readBits (r (u, B)) (wordOf y) = fun j => y (j.castLE short) :=
    funext fun j => congrFun (readBits_wordOf y) (j.castLE short)
  refine ⟨by omega, by omega, fun φ range => ?_⟩
  have lower := share (u, B) φ fun ξ => (range ξ).1
  rw [← law_restrict (Fin.castLE_injective short), one_sub_mul] at lower
  simp only [front]
  exact (sub_le_sub_left (mul_le_of_le_one_right (by positivity) (Law.ex_le_const _ fun ξ => (range ξ).2)) _).trans
    lower

end NoAdvice
