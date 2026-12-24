import EquivalenceEncryption.Implementation.Encryption
import EquivalenceEncryption.Security.FindingTheCells
import EquivalenceEncryption.Security.SamplingErrors

/-! # The solver made from an efficient attacker is efficient

It runs on the same kind of computer as the attacker, and has the same advice. -/

noncomputable section
namespace EquivalenceEncryption
open Complexity Cryptography

/-- The tests can be run to any precision. -/
theorem Computer.Plays.samples_testResults {c : Computer} {α : Type} [Coded α] {p : α → OddPrime} {n t : α → ℕ}
    {S : ∀ a, Strategy (Ciphertext (p a) (n a) (t a))} (h : c.Plays S) (B q j : α → ℕ) (I : ∀ a, Instance (p a) (n a))
    (small : ∀ a, 2 * B a < (p a).val) (hp : PolyTime p) (hn : PolyTime n) (ht : PolyTime t) (hB : PolyTime B)
    (hq : PolyTime q) (hj : PolyTime j) (hI : PolyTime I) :
    ∃ results : ∀ a, Law (Test (n a) → List Bool),
      c.Samples results ∧ ∀ a, Close (1 / 2 ^ j a) (results a) (testResults (B a) (q a) (I a) (S a)) := by
  -- Each challenge is so precise that the errors of all the runs add up to at most `2⁻ʲ`.
  have challenges : PApprox (ext (ext enc fun a => Test (n a)) fun _ => List Bool) fun x =>
      encryptOverwritten (B x.1.1) (t x.1.1) (I x.1.1) (testedCells x.1.2) x.2 := by
    refine papprox_encryptOverwritten (fun x => small x.1.1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> polytime
  obtain ⟨challenge, fast, close⟩ :=
    challenges.exists_sample (k := fun x => n x.1.1 * Nat.clog 2 (n x.1.1) * q x.1.1 + j x.1.1) (by polytime)
  have once := (h.comp (fun x : Σ a, Test (n a) => x.1) (by polytime)).samples_wins
    (encrypt := fun x m => challenge ⟨x, m⟩) (ppt_iff.2 fast)
  have repeated : c.Samples fun x : Σ a, Test (n a) => ((wins (S x.1) fun m => challenge ⟨x, m⟩).iid (Fin (q x.1))).map List.ofFn :=
    (Computer.Samples.pi (ι := fun x : Σ a, Test (n a) => Fin (q x.1)) (by polytime) (once.comp Sigma.fst (by polytime))).map
      (by unfold Efficient; polytime)
  refine ⟨_, .pi (f := fun a test => ((wins (S a) fun m => challenge ⟨⟨a, test⟩, m⟩).iid (Fin (q a))).map List.ofFn)
    (by polytime) repeated, fun a => ?_⟩
  have run (test : Test (n a)) := close_wins (S := S a) (δ := 1 / 2 ^ (n a * Nat.clog 2 (n a) * q a + j a))
    fun _ _ m _ => close ⟨⟨a, test⟩, m⟩
  refine (Close.pi fun test => ((run test).iid (Fin (q a))).map List.ofFn).mono ?_
  have runs : (n a * Nat.clog 2 (n a) * q a : ℝ) ≤ 2 ^ (n a * Nat.clog 2 (n a) * q a) := by exact_mod_cast Nat.lt_two_pow_self.le
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  rw [← mul_assoc, pow_add, mul_one_div, ← div_div]
  exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).2 runs) (by positivity)

/-- The solver of Theorem 9.5 is within `2⁻ᵏ` of an efficient algorithm. -/
theorem Model.HasAttacker.exists_solver {𝓜 : Model} {p : ℕ → OddPrime} (hp : LargePrimes p) {A : Attackers p}
    (hA : 𝓜.HasAttacker A) {ε : ℕ → ℚ} {q : ℕ → ℕ} (hε : PolyTime fun k => Binary.mk (ε k)) (hq : PolyTime q) :
    ∃ solver : ∀ k, Instance (p k) (4 * k) → Law (Table (p k) (4 * k)), 𝓜.HasAlgorithm solver ∧ ∀ k I,
      Close (1 / 2 ^ k) (solver k I) ((testResults (entryBound (p k) (4 * k)) (q k) I (A k I)).map (solveFromTests (ε k) I)) := by
  obtain ⟨advice, machine, allowed, plays, same⟩ := hA
  have primes := hp.computable
  have bounds := hp.polyTime_entryBound
  have counts := hp.polyTime_tableCount
  obtain ⟨results, fast, close⟩ := plays.samples_testResults (fun a => entryBound (p a.1) (4 * a.1)) (fun a => q a.1) (fun a => a.1)
    (fun a => a.2.2) (fun _ => two_mul_entryBound_lt _ _) (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)
    (by polytime) (by polytime)
  have finish : Efficient fun a : Σ k, List Bool × Instance (p k) (4 * k) => solveFromTests (ε a.1) a.2.2 := by
    refine (ptime_solveFromTests ?_ ?_ (hε.ptime.pull _ PTree.self.fst.fst) ?_ ?_).polyTime <;> polytime
  refine ⟨_, ⟨advice, _, allowed, fast.map (g := fun a => solveFromTests (ε a.1) a.2.2) finish, fun _ _ => rfl⟩, fun k I => ?_⟩
  rw [same]
  exact (close ⟨k, advice k, I⟩).map _

end EquivalenceEncryption
