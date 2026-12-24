import SatTimeSpace.Statements
import SatTimeSpace.Encodings.LocalText
import SatTimeSpace.Encodings.FixedWidth
import SatTimeSpace.Encodings.DistinctVariables
import SatTimeSpace.Encodings.Formats
/-!
# Encodings of formulas (Appendix B.1)

The main text refutes every algorithm that is given two formulas clause by clause. To run a program
for SAT on them, we must produce any bit of their text on demand. So the position of a clause in the
text must not depend on the formula.

With fixed width it does not. In a general format, two things could shift a clause: the lengths of
the numerals and the negation signs. We pass to an equivalent formula φ′ whose variables all have the
same number of digits, and whose signs follow a fixed pattern.
-/
namespace SatTimeSpace
open ProofSystems (CNF)

theorem PairInstance.answer_iff {la : ℕ} {F : Bool → ℕ → Clause} {b : Bool} (h : PairInstance la F b)
    (side : Bool) : b = side ↔ Satisfiable (F side) la := by
  obtain ⟨-, yes, no⟩ := h
  cases b <;> cases side <;> simp_all

/-! ## Fixed width -/

def Clause.literals (c : Clause) : ProofSystems.Clause ℕ :=
  [(c.1.2, c.1.1), (c.2.1.2, c.2.1.1), (c.2.2.2, c.2.2.1)]

def listClauses (la : ℕ) (φ : ℕ → Clause) : CNF ℕ := (List.range (2 ^ la)).map fun k => (φ k).literals

theorem satisfiable_listClauses (la : ℕ) (φ : ℕ → Clause) :
    Satisfiable φ la ↔ (listClauses la φ).Satisfiable := by
  simp only [Satisfiable, Clause.Holds, CNF.Satisfiable, CNF.Holds, ProofSystems.Clause.Holds,
    listClauses, Clause.literals, List.forall_mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

theorem isFixedSize_listClauses {la : ℕ} {φ : ℕ → Clause} (below : ∀ i, (φ i).Below la) :
    IsFixedSize la (listClauses la φ) := by
  refine ⟨by simp [listClauses], List.forall_mem_map.2 fun k _ => ⟨rfl, ?_⟩⟩
  obtain ⟨h₁, h₂, h₃⟩ := below k
  simp only [Clause.literals, List.forall_mem_cons]
  exact ⟨h₁, h₂, h₃, nofun⟩

theorem fixedWidth_local (side : Bool) :
    LocalText fun p F => fixedWidth p.2.val (listClauses p.2.val (F side)) := by
  refine (LocalText.blocks (fun p => 2 ^ p.2.val) (fun _ => 1) (fun _ k => (side, k))
    (fun p _ c => c.literals.flatMap fun l => l.2 :: binary p.2.val l.1)
    (by pt) (by pt) (by pt) (by unfold Clause.literals binary; pt) (by simp)
    (by simp [Clause.literals, binary])).congr fun p F => ?_
  rw [fixedWidth_eq, listClauses, List.flatMap_map]
  rfl

theorem le_length_fixedWidth (la : ℕ) (φ : ℕ → Clause) :
    la ≤ (fixedWidth la (listClauses la φ)).length := by
  rw [fixedWidth_eq, listClauses, List.flatMap_map,
    length_blocks (L := 3 * (la + 1)) fun k => length_literals la (φ k).literals]
  exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos la))

/-- **The two formulas, written with fixed width, are an instance of xSAT₀.** -/
noncomputable def xSat₀Encoding : LocalEncoding fun _ : Unit => xSAT₀ :=
  ((fixedWidth_local true).append (fixedWidth_local false)).encoding
    (fun _ _ => (le_length_fixedWidth ..).trans (List.sublist_append_left ..).length_le) fun _ =>
    ⟨.nil, fun la _ _ pair => ⟨la, _, _, isFixedSize_listClauses (pair.below true),
      isFixedSize_listClauses (pair.below false), rfl,
      (pair.answer_iff true).trans (satisfiable_listClauses ..),
      (pair.answer_iff false).trans (satisfiable_listClauses ..)⟩⟩

/-- **The first of them is an instance of SAT₀.** -/
noncomputable def sat₀Encoding : LocalEncoding fun _ : Unit => SAT₀ :=
  (fixedWidth_local true).encoding (fun _ _ => le_length_fixedWidth ..) fun _ =>
    ⟨.nil, fun la _ _ pair => ⟨la, _, isFixedSize_listClauses (pair.below true), rfl,
      (pair.answer_iff true).trans (satisfiable_listClauses ..)⟩⟩

theorem fixed_width_well_posed : FixedWidthWellPosed :=
  List.forall_mem_cons.2 ⟨fun _ h => SAT₀.wellPosed h.1 h.2,
    List.forall_mem_singleton.2 fun _ h => xSAT₀.wellPosed h.1 h.2⟩

/-! ## Any format -/

namespace Format
open DistinctVariables
variable (F : Format) (la : ℕ) (φ : ℕ → Clause)

/-- The paper's B^j, the least power of the base above the number of new variables. They are
numbered from here on. -/
def offset : ℕ := F.base ^ (Nat.log F.base (6 * 2 ^ la + 1) + 1)

theorem lt_offset : 6 * 2 ^ la + 1 < F.offset la := Nat.lt_pow_succ_log_self F.two_le_base _

theorem offset_le : F.offset la ≤ 2 ^ la * (7 * F.base) := by
  have := Nat.pow_log_le_self F.base (x := 6 * 2 ^ la + 1) (by omega)
  have := Nat.two_pow_pos la
  rw [offset, Nat.pow_succ, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

/-- The formula φ′ for this format. -/
def prepared : CNF ℕ := formula (F.offset la) (2 ^ la) φ

theorem isThreeCNF_prepared : IsThreeCNF (F.prepared la φ) :=
  isThreeCNF (Nat.two_pow_pos la) (by have := F.lt_offset la; omega)

theorem le_length_prepared : la ≤ (F.write (F.prepared la φ)).length := by
  refine le_trans ?_ (F.length_le_write fun C hC => by
    rw [((F.isThreeCNF_prepared la φ).1 C hC).1]; decide)
  have := F.lt_offset la
  have := la.lt_two_pow_self
  rw [prepared, length_formula]
  omega

/-- All blocks of φ′ have texts of one length. -/
theorem length_block (k : ℕ) (c : Clause) : (F.body (block (F.offset la) (2 ^ la) k c)).length =
    (F.body (block (F.offset la) (2 ^ la) 0 default)).length := by
  -- The variables lie between B^j and 2 B^j, so they have j + 1 digits.
  have digits : ∀ v, F.offset la ≤ v ∧ v ≤ F.offset la + 6 * 2 ^ la →
      Nat.log F.base (v + 1) = Nat.log F.base (6 * 2 ^ la + 1) + 1 := fun v between => by
    have := F.lt_offset la
    have := Nat.mul_le_mul_left (F.offset la) F.two_le_base
    exact Nat.log_eq_of_pow_le_of_lt_pow (show F.offset la ≤ _ by omega)
      (show _ < F.offset la * F.base by omega)
  have signs := fun k c => F.length_body (φ := block (F.offset la) (2 ^ la) k c) (N := F.offset la)
    fun C hC l hl => by
      rw [digits _ (variables_between (Nat.two_pow_pos la) C hC l hl), digits (F.offset la) (by omega)]
  rw [signs k c, signs 0 default, signs_fixed]

/-- **Each bit of the text of φ′ is computed from one clause of φ**, by one procedure for all
formats. The text consists of a header, the blocks and an ending. -/
theorem prepared_local (side : Bool) :
    LocalText fun p Φ => (ofTree p.1).write ((ofTree p.1).prepared p.2.val (Φ side)) := by
  obtain ⟨N, hN, value⟩ : ∃ N : Tree × Unary → ℕ,
      PolyTime N ∧ ∀ p, N p = (ofTree p.1).offset p.2.val :=
    ⟨fun p => (ofTree p.1).offset p.2.val, by unfold offset; pt, fun _ => rfl⟩
  have header := LocalText.word
    (fun p => (ofTree p.1).heading (N p + 6 * 2 ^ p.2.val + 1) (N p * 19)) (by pt)
  have clauses := LocalText.blocks N (fun p => 7 * (ofTree p.1).base)
    (fun p k => (side, k % 2 ^ p.2.val))
    (fun p k c => (ofTree p.1).body (block (N p) (2 ^ p.2.val) k c))
    hN (by pt) (by pt) (by unfold block copy; pt) (fun p => (value p).trans_le (offset_le ..))
    fun p k c => by rw [value]; exact length_block ..
  have ending := LocalText.word (fun p => (ofTree p.1).endFormula) (by dsimp only [ofTree]; pt)
  refine ((header.append (clauses.drop (fun p => (ofTree p.1).and.length)
    (by dsimp only [ofTree]; pt))).append ending).congr fun p Φ => ?_
  rw [write_eq, prepared, numVariables_formula (Nat.two_pow_pos _) (Nat.zero_lt_of_lt (lt_offset ..)),
    length_formula, value, formula, body, List.flatMap_assoc]
  rfl

end Format

theorem PairInstance.prepared_iff {la : ℕ} {Φ : Bool → ℕ → Clause} {b : Bool} (h : PairInstance la Φ b)
    (F : Format) (side : Bool) : b = side ↔ (F.prepared la (Φ side)).Satisfiable :=
  (h.answer_iff side).trans ⟨DistinctVariables.satisfiable_of (h.below side),
    DistinctVariables.of_satisfiable (h.below side) (by have := F.lt_offset la; omega)⟩

open Format

/-- **(φ, ψ) ↦ φ′ is a local reduction to 3-SAT**, in every format. -/
noncomputable def threeSatEncoding : LocalEncoding ThreeSAT :=
  (prepared_local true).encoding (fun _ _ => le_length_prepared ..) fun F =>
    let ⟨t, write, _⟩ := F.exists_tree
    ⟨t, fun _ _ _ pair => ⟨_, isThreeCNF_prepared .., congrFun write _, pair.prepared_iff _ true⟩⟩

/-- **(φ, ψ) ↦ (φ′, ψ′) is a local reduction to xSAT**, in every format. -/
noncomputable def xSatEncoding : LocalEncoding xSAT := by
  have between := LocalText.word (fun p => (ofTree p.1).betweenFormulas) (by dsimp only [ofTree]; pt)
  refine (((prepared_local true).append between).append (prepared_local false)).encoding
    (fun p Φ => ?_) fun F => ?_
  · rw [List.length_append]
    exact (le_length_prepared ..).trans (Nat.le_add_left _ _)
  · obtain ⟨t, write, separator⟩ := F.exists_tree
    exact ⟨t, fun la Φ b pair => ⟨_, _, isThreeCNF_prepared (ofTree t) la (Φ true),
      isThreeCNF_prepared (ofTree t) la (Φ false), by rw [← write, ← separator],
      pair.prepared_iff _ true, pair.prepared_iff _ false⟩⟩

end SatTimeSpace
