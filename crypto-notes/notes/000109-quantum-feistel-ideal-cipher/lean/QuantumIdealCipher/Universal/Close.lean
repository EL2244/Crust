import QuantumIdealCipher.Universal.RankGuard
import QuantumIdealCipher.Square.Counting
import QuantumIdealCipher.Square.Growth

/-! # A simulator whose table grows with its calls

Call number `j` has to work only for databases of `O(j)` entries. We go around the square as before, with a guard that
also bounds the rank. This guard runs `Ψ`, so the leak is now as large as the error of the square, and we lose a factor
`√q`. -/

noncomputable section
namespace QuantumIdealCipher
open Shared.Quantum Joint Setting
set_option synthInstance.maxSize 2048
variable {net : Network} {n q a b : ℕ}

/-! ## The rank follows the number of calls -/

namespace Joint.Ranked
variable {J : Joint net} {V : Type} [AddCommGroup V] [Module F2 V] {F : Oracle net.roundShape V}
  {K₁ K₂ : Submodule F2 V} {i j H H' : ℕ} (ranked : J.Ranked (net.r * i) j H F K₁) (generic : Generic F) (few : i < q)
  (cells : net.capacity (net.r * q) + 2 * net.r ≤ J.cells)
include ranked generic few cells

/-- A query to a round function raises the rank by at most one. In a Feistel network, a good database of small rank is
small. -/
theorem round (feistel : net.d = 2) {z} (changes : F.Changes z K₁ K₂) :
    IdealFits F (F.learn K₁ z) ((net.r + 1) * (j + 1)) ∧
      J.Advances (J.Ranked (net.r * (i + 1)) (j + 1) H') F K₁ (F.learn K₁ z) K₂ H H' := by
  obtain ⟨roomy, proper⟩ := ranked.proper.round generic few cells changes
  have grown : RankAtMost F (ideal F (F.learn K₁ z)) (j + 1) := generic.rank_learn changes.fg₁ changes.in₁ ranked.rank
  have rank : RankAtMost F (ideal F K₂) (j + 1) := generic.rank_of_learn changes.fg₂ changes.in₂ (changes.same ▸ grown)
  obtain ⟨cycles, entries⟩ := grown.size feistel ranked.proper.good (generic.ideal_subset_entries changes.fg)
    (generic.ideal_finite changes.fg)
  exact ⟨⟨entries, cycles.trans (Nat.le_mul_of_pos_left _ net.r.succ_pos)⟩,
    roomy, ranked.height, fun height => ⟨proper, rank, height⟩⟩

/-- A query to the cipher does not change the rank. -/
theorem cipher {z} (changes : F.cipher.Changes z K₁ K₂) :
    J.Advances (J.Ranked (net.r * (i + 1)) j H) F K₁ (F.cipher.learn K₁ z) K₂ H H := by
  obtain ⟨roomy, proper⟩ := ranked.proper.cipher generic few cells changes
  exact ⟨roomy, ranked.height, fun height => ⟨proper, changes.ideal_eq generic ▸ ranked.rank, height⟩⟩

end Joint.Ranked

/-! ## The constants -/

theorem Setting.Map.rankGuard_cost_le {S : Setting net} (Ψ : S.Map a) (sizes : S.Sizes q a b) (t : ℕ)
    (kind : TestKind) :
    (S.joint.check t).circuit.cost kind + (Ψ.circuit.cost kind + (S.cells ^ 2 : ℕ)) ≤
      (costConstant net.r a b * S.cells ^ kind.degree : ℕ) := by
  refine (add_le_add (Ψ.check_cost_le sizes t kind) (add_le_add (Ψ.cost kind) le_rfl)).trans ?_
  rw [← Nat.cast_add, ← Nat.cast_add, Nat.cast_le]
  calc _ = (checkConstant net.r a b + 1) * S.cells ^ 2 + a * S.cells ^ kind.degree := by ring
    _ ≤ (checkConstant net.r a b + 1) * S.cells ^ kind.degree + a * S.cells ^ kind.degree :=
        Nat.add_le_add_right (monomial_le sizes.cells_pos le_rfl kind.two_le_degree) _
    _ = (checkConstant net.r a b + a + 1) * S.cells ^ kind.degree := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_left ..)

theorem errors_add_le_of_large_leak {c s : ℕ} (hs : q < s) :
    (q + 1) * (184 * c * √((s : ℝ) ^ 5) / 2 ^ (n / 4 : ℝ) +
      2 * √(q + 1) * (184 * c * √((s : ℝ) ^ 5) / 2 ^ (n / 4 : ℝ))) ≤ (552 * c : ℕ) * (s ^ 4 / 2 ^ (n / 4 : ℝ)) := by
  have cells : (q + 1 : ℝ) ≤ s := by exact_mod_cast hs
  have one_le : 1 ≤ √s := Real.one_le_sqrt.2 (Nat.one_le_cast.2 (by omega))
  have cube : √s * √((s : ℝ) ^ 5) = s ^ 3 := by
    rw [← Real.sqrt_mul (by positivity), show (s * s ^ 5 : ℝ) = (s ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  calc _ = (q + 1) * (1 + 2 * √(q + 1)) * (184 * c * √((s : ℝ) ^ 5)) / 2 ^ (n / 4 : ℝ) := by ring
    _ ≤ s * (√s + 2 * √s) * (184 * c * √((s : ℝ) ^ 5)) / 2 ^ (n / 4 : ℝ) := by gcongr
    _ = 552 * c * (s * (√s * √((s : ℝ) ^ 5)) / 2 ^ (n / 4 : ℝ)) := by ring
    _ = _ := by
        rw [cube]
        push_cast
        ring

/-- **The middle step, for a growing table.** The circuits `sim j` answer call number `j`, before which the pool has a
height of at most `H j`. -/
theorem Setting.Map.growing_close {S : Setting net} (Ψ : S.Map a) (sizes : S.Sizes q a b) (feistel : net.d = 2)
    {Z : Type} [Fintype Z] [DecidableEq Z] {request : Z → net.roundShape.Request} {sim : ℕ → Z → S.Answer} {H : ℕ → ℕ}
    (cheap : ∀ j < q, ∀ z, Cheap (sim j z) a S.cells)
    (simulates : ∀ j < q, ∀ z, S.storage.Simulates (sim j z) (request z) ((net.r + 1) * (j + 1)) (H j) (H (j + 1)))
    (pool : ∀ j ≤ q, H j + a * S.cells ^ 2 ≤ S.pool) (D : QueryAlgorithm _ Bool) (few : D.queries ≤ q) :
    |(realExperiment n Bool S.cells request).acceptance D Sum.isLeft -
      (idealExperiment S.cipherCells (fun l => sim (l.count true)) (S.storage.start n)).acceptance D Sum.isLeft| ≤
      (552 * costConstant net.r a b : ℕ) * (S.cells ^ 4 / 2 ^ (n / 4 : ℝ)) := by
  let B := Ψ.bridge sizes TestKind.degree TestKind.two_le_degree fun _ => le_rfl
  -- The guard after `i` queries, of which `j` went to the simulator.
  let guard (i j : ℕ) := if i = 0 then S.joint.check 0 else rankGuard B.Ψ (net.r * i) j (H j)
  have watches {i j : ℕ} (hj : j ≤ i) (hi : i ≤ q) : B.Watches (guard i j) (S.joint.Ranked (net.r * i) j (H j)) := by
    unfold guard
    split_ifs with first
    · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
      exact B.watches_first
    · have cells : net.capacity (net.r * i) ≤ net.capacity (net.r * q) := by
        unfold Network.capacity
        gcongr
      exact B.watches_rankGuard (pool j (hj.trans hi)) (cells.trans (Nat.le_of_add_right_le sizes.cells))
        (Ψ.rankGuard_cost_le sizes _)
  have rounds {i j : ℕ} (hj : j ≤ i) (hi : i < q) :
      B.Connects (guard i j) (guard (i + 1) (j + 1)) n (S.real request).round (S.ideal (sim j)).round :=
    Bridge.connects_round (watches hj hi.le) (watches (Nat.succ_le_succ hj) hi) (simulates j (hj.trans_lt hi))
      (fun z => Ψ.affords sizes (cheap j (hj.trans_lt hi) z)) (pool _ (hj.trans_lt hi))
      fun generic changes ranked => ranked.round generic hi sizes.cells feistel changes
  have ciphers {i j : ℕ} (hj : j ≤ i) (hi : i < q) :
      B.Connects (guard i j) (guard (i + 1) j) n (S.real request).cipher (S.ideal (sim j)).cipher :=
    Bridge.connects_cipher (watches hj hi.le) (watches (hj.trans i.le_succ) hi) (pool j (hj.trans hi.le))
      fun generic changes ranked => ranked.cipher generic hi sizes.cells changes
  have close := B.experiments_close (request := request) (sim := fun l => sim (l.count true)) D true false
    (fun l => guard l.length (l.count true)) rfl
    (fun l short => by simpa using rounds List.count_le_length (short.trans_le few))
    fun l short => by simpa using ciphers List.count_le_length (short.trans_le few)
  rw [Ψ.error_eq, Ψ.leak_eq, show Sum.elim (fun _ => true) (fun _ => false) = Sum.isLeft from
    funext (Sum.rec (fun _ => rfl) fun _ => rfl)] at close
  exact close.trans (errors_add_le_of_large_leak (few.trans_lt (Network.queries_lt_cells sizes.cells)))

end QuantumIdealCipher
