import AaronsonAmbainis.KeyAgreement.LastMessage
import AaronsonAmbainis.Statements.KeyAgreement

/-!
# Quantum key agreement that never errs (Section 10)

Fix the transcript. The part of Alice's purified state in which she outputs the key `k` after at most `qA` queries is a
function `a k` of the oracle, of degree at most `qA`, and likewise Bob has functions `b k`. If the keys never differ, then `a k` and `b j` have
disjoint supports for `k ≠ j`. So the trees of Theorem 9.1 are eavesdroppers: the key is the only index that is active at the leaf.
-/

noncomputable section
namespace AaronsonAmbainis
open Matrix Shared.Quantum
open scoped Kronecker Real

/-! ## A separating tree finds the key -/

namespace Protocol.KeysNeverDiffer
variable {Ω : ProductSpace} {O : QuantumAccess Ω} {Key U V : Type} [Zero U] [Zero V]
  {P : Protocol O (Option Key) (Option Key)} (agree : P.KeysNeverDiffer)
  {a : List P.Message → Key → Ω → U} {b : List P.Message → Key → Ω → V}
  (supports : ∀ t H k j, P.prob H t (some k) (some j) = 0 ↔ a t k H = 0 ∨ b t j H = 0)
include agree supports

/-- The supports are disjoint for any order of the keys, and also with the parties exchanged. -/
theorem disjointSupports [LinearOrder Key] (t : List P.Message) :
    HaveDisjointSupports (a t) (b t) ∧ HaveDisjointSupports (b t) (a t) := by
  have disjoint (k j) (different : k ≠ j) (H) : a t k H = 0 ∨ b t j H = 0 :=
    (supports t H k j).1 (agree H t k j different)
  exact ⟨fun k j lt => disjoint k j lt.ne, fun k j lt H => (disjoint j k lt.ne' H).symm⟩

/-- If both parties can output `k`, then `k` is active. -/
theorem keyIsFoundBy {eve : List P.Message → QueryTree Ω Key} (separates : ∀ t, (eve t).Separates (a t) (b t)) :
    P.KeyIsFoundBy eve := by
  intro H t k j possible
  obtain rfl : k = j := by_contra fun different => possible.ne' (agree H t k j different)
  have active := possible.ne'
  rw [ne_eq, supports, not_or] at active
  exact separates t H k ⟨H, (eve t).mem_leaf_self H, active.1⟩ ⟨H, (eve t).mem_leaf_self H, active.2⟩

end Protocol.KeysNeverDiffer

theorem cubic_bound {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    π ^ 2 / 2 * min (x ^ 2 * y) (x * y ^ 2) < 0.62 * (x + y) ^ 3 := by
  have product : x * y ≤ ((x + y) / 2) ^ 2 := by nlinarith [sq_nonneg (x - y)]
  have smaller : min x y ≤ (x + y) / 2 := by linarith [min_le_left x y, min_le_right x y]
  calc π ^ 2 / 2 * min (x ^ 2 * y) (x * y ^ 2) = π ^ 2 / 2 * (x * y * min x y) := by
        rw [mul_min_of_nonneg x y (by positivity)]
        congr 2 <;> ring
    _ ≤ π ^ 2 / 2 * (((x + y) / 2) ^ 2 * ((x + y) / 2)) := by gcongr
    _ = π ^ 2 / 16 * (x + y) ^ 3 := by ring
    _ < 0.62 * (x + y) ^ 3 := by
        gcongr
        nlinarith [Real.pi_lt_d4, Real.pi_pos]

/-! ## Theorem 10.1 -/

/-- The functions `a k` and `b k`, for every transcript. -/
theorem Protocol.QueriesAtMost.exists_purifications {Ω : ProductSpace} {O : QuantumAccess Ω} {Key : Type}
    {P : Protocol O (Option Key) (Option Key)} {qA qB : ℕ} (queries : P.QueriesAtMost qA qB) :
    ∃ (a : List P.Message → Key → Ω → ℕ → Ket (O.Query × P.WorkA))
      (b : List P.Message → Key → Ω → ℕ → Ket (O.Query × P.WorkB)),
      (∀ t k, DegreeAtMost qA (a t k)) ∧ (∀ t k, DegreeAtMost qB (b t k)) ∧
      (P.conversation.AliceQueriesClassically → ∀ t k, SupportIsUnionOfSubcubes qA (a t k)) ∧
      ∀ t H k j, P.prob H t (some k) (some j) = 0 ↔ a t k H = 0 ∨ b t j H = 0 := by
  choose ρ σ alice bob impossible using queries.exists_branches
  choose a degree_a support_a using fun t k => (alice t (some k)).exists_purification
  choose b degree_b support_b using fun t k => (bob t (some k)).exists_purification
  refine ⟨a, b, degree_a, degree_b, fun classically t k => ?_, fun t H k j => by rw [impossible, support_a, support_b]⟩
  simpa only [SupportIsUnionOfSubcubes, ne_eq, support_a] using (alice t (some k)).exists_certificate classically

/-- **Theorem 10.1(a)**, from Theorem 9.1(a) with the parties in the cheaper order. -/
theorem cubic_eavesdropper : CubicEavesdropper := by
  intro Ω O Key _ _ P qA qB hA hB queries agree
  suffices ∃ eve, P.KeyIsFoundBy eve ∧ ∀ t H, (eve t).queries H ≤ π ^ 2 / 2 * min (qA ^ 2 * qB : ℝ) (qA * qB ^ 2) from
    this.imp fun eve ⟨finds, cost⟩ =>
      ⟨finds, fun t H => ⟨cost t H, (cost t H).trans_lt (cubic_bound (Nat.cast_pos.2 hA) (Nat.cast_pos.2 hB))⟩⟩
  obtain ⟨_, -⟩ := exists_wellFoundedLT Key
  obtain ⟨a, b, degree_a, degree_b, -, supports⟩ := queries.exists_purifications
  have disjoint := agree.disjointSupports supports
  obtain h | h := min_choice (qA ^ 2 * qB : ℝ) (qA * qB ^ 2) <;> rw [h]
  · choose eve separates depth using fun t =>
      separating_tree Ω Key _ _ (a t) (b t) qA qB (degree_a t) (degree_b t) (disjoint t).1
    exact ⟨eve, agree.keyIsFoundBy supports separates, fun t H => (depth t H).trans_eq (by ring)⟩
  · choose eve separates depth using fun t =>
      separating_tree Ω Key _ _ (b t) (a t) qB qA (degree_b t) (degree_a t) (disjoint t).2
    exact ⟨eve, agree.keyIsFoundBy supports fun t H k ha hb => separates t H k hb ha,
      fun t H => (depth t H).trans_eq (by ring)⟩

/-- **Theorem 10.1(b)**, from Theorem 9.1(b). -/
theorem eavesdropper_in_few_rounds : EavesdropperInFewRounds := by
  intro Ω O Key _ _ P qA qB hA hB queries agree
  obtain ⟨_, -⟩ := exists_wellFoundedLT Key
  obtain ⟨a, b, degree_a, degree_b, -, supports⟩ := queries.exists_purifications
  choose eve separates cost using fun t => separating_tree_in_few_rounds Ω Key _ _ (a t) (b t) qA qB hA hB
    (degree_a t) (degree_b t) (agree.disjointSupports supports t).1
  exact ⟨eve, agree.keyIsFoundBy supports separates, cost⟩

/-- **Theorem 10.1(c)**, from Theorem 9.1(c): Alice's own queries are a certificate. -/
theorem eavesdropper_for_classical_alice : EavesdropperForClassicalAlice := by
  intro Ω O Key _ _ P qA qB classically queries agree
  obtain ⟨_, -⟩ := exists_wellFoundedLT Key
  obtain ⟨a, b, -, degree_b, subcubes, supports⟩ := queries.exists_purifications
  choose eve separates cost using fun t => separating_tree_for_subcubes Ω Key _ _ (a t) (b t) qA qB
    (subcubes classically t) (degree_b t) (agree.disjointSupports supports t).1
  exact ⟨eve, agree.keyIsFoundBy supports separates, cost⟩

/-! ## Theorem 10.3 -/

/-- **Theorem 10.3.** The attacker measures the message in a way that reveals Bob's key and changes nothing. -/
theorem quantum_last_message : QuantumLastMessage := by
  intro Ω O Key _ _ _ P M qA qB queries agree
  have honest (t) := M.prob_eq t (transit := id) isChannel_id.hasKraus
  simp only [honest, id] at agree ⊢
  choose ρ σ alice message product using queries.exists_branches
  choose eve depth complete undisturbed using fun t => exists_tree_measurement (alice t) (message t) (M.decode_isPOVM t)
    fun H j k different => product t H k ▸ agree H t j k different
  refine ⟨fun t => (eve t).map fun K k => conjugate (K k), fun t H => ?_⟩
  rw [QueryTree.queries_map, QueryTree.eval_map]
  refine ⟨depth t H, isInstrument_kraus (complete t H), fun k a b => ?_⟩
  have kraus : HasKraus (conjugate ((eve t).eval H k)) := hasKraus_conj _
  rw [M.prob_eq t kraus, ← kraus.onRight_kronecker, product, kraus.onRight_kronecker, undisturbed, ← product]
  obtain rfl | wrong := eq_or_ne k b
  · by_cases same : a = k <;> simp [same, agree]
  · simp [wrong, wrong.symm]

end AaronsonAmbainis
