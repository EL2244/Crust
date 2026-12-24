import QuantumIdealCipher.Oracles.Query.Circuit
import QuantumIdealCipher.Oracles.Query.Averaging
import QuantumIdealCipher.Oracles.Soundness.Blocks

/-! # On quantum states, the circuit is the compressed oracle

A set of entries is represented by the uniform superposition of all tables that hold it: all orders of the entries, all
faces of the unused dice, and all values of the spare words. On these states the circuit for a query acts exactly as
`respond`. This is the first claim of Lemma 9.10, for our tables.

The search only changes the representation, from `closed` to `opened`. In the second one the uniformity test is the
compression operator (`test_opened`), and the addition is the query itself (`add_opened`). -/

noncomputable section
namespace QuantumIdealCipher
open Finset Matrix Shared.Quantum Compressed
open scoped BigOperators
variable {σ : Shape} {s n : ℕ}

/-- A step without uniformity tests permutes the basis vectors. -/
theorem Step.op_mulVec_comp {C W : Type} [Fintype C] [DecidableEq C] [Fintype W] [DecidableEq W] {S : Step C W}
    (h : S.kind = .equality) (ψ : Ket (C × (W → Word n))) :
    S.op n *ᵥ (ψ ∘ S.run fun _ x a => combine x a = 0) = ψ := by
  rw [S.op_eq, h, TestKind.basis, one_kronecker_one, Matrix.one_mul, Matrix.mul_one, basisMap_equiv_mulVec]
  exact funext fun u => congrArg ψ ((S.classical n).apply_symm_apply u)

namespace Compressed

/-- The registers of a compressed oracle. -/
abbrev Memory (σ : Shape) (s n : ℕ) : Type := Hidden σ s × (Cells σ s → Word n)

/-- A state of the compressed oracle on sets of entries. -/
abbrev SetState (σ : Shape) (n : ℕ) : Type := Finset (Entry σ (Word n)) → ℂ

open Classical in
/-- The state of the registers that represents a state on sets (compare Definition 9.8), up to a constant factor. -/
def rep (φ : SetState σ n) : Ket (Memory σ s n) := fun m =>
  if m.1.2 = none ∧ ∃ k, Table.Filled (m.1.1, m.2) k then φ (Table.content (m.1.1, m.2)) else 0

theorem rep_sum {R : Type} [Fintype R] (c : R → ℂ) (φ : R → SetState σ n) (m : Memory σ s n) :
    rep (fun I => ∑ r, c r * φ r I) m = ∑ r, c r * rep (φ r) m := by
  unfold rep
  split_ifs <;> simp

end Compressed

namespace Query
variable (φ : Point σ (Word n) → σ.Block (Word n) → SetState σ n) {z : Point σ (Word n)} {y : σ.Block (Word n)}
  {T : Table σ s (Word n)} {spot : Spot s}

/-! ## The two representations -/

/-- A state of the port and the oracle, given by its amplitudes. -/
def lift (F : Point σ (Word n) → σ.Block (Word n) → Table σ s (Word n) → Cursor s → ℂ) :
    Ket ((σ.Request × Hidden σ s) × (σ.Port ⊕ Cells σ s → Word n)) := fun u =>
  F ⟨u.1.1.1, u.1.1.2, fun a => u.2 (.inl (.inl a))⟩ (fun l => u.2 (.inl (.inr l))) (u.1.2.1, fun c => u.2 (.inr c))
    u.1.2.2

theorem lift_state (F) (cursor : Cursor s) : lift F (state z y T cursor) = F z y T cursor := rfl

/-- The representation of `φ` between queries. -/
def closed (s : ℕ) := lift (s := s) fun z y T cursor => rep (φ z y) ((T.1, cursor), T.2)

/-- The same, with the cursor set to what the search finds. -/
def searched (s : ℕ) := lift (s := s) fun z y T cursor =>
  if T.1.find (T.Hit z) = cursor then rep (φ z y) ((T.1, none), T.2) else 0

/-- The representation of `φ` with the entry at the query point taken out of the table. -/
def opened (s : ℕ) := lift (s := s) fun z y T cursor => searched φ s (state z y (restored z T cursor) cursor)

/-- Here a block is laid out in the bit `found` and the output words of one cell. -/
theorem opened_ready (h : T.Ready z spot) (found : Bool) : opened φ s (state z y T (some (spot, found))) =
    φ z y (extended z T.content (if found then some (T.output spot.1) else none)) := by
  cases found
  · exact (ite_eq_left (Labels.find_eq_some.2 h.finds)).trans (ite_eq_left ⟨rfl, _, h.filled⟩)
  · refine (ite_eq_left (Labels.find_eq_some.2 h.finds_put)).trans ?_
    exact (ite_eq_left ⟨rfl, _, h.filled_put⟩).trans (congrArg (φ z y) h.content_put)

theorem opened_not_ready (h : ¬ T.Ready z spot) (found : Bool) : opened φ s (state z y T (some (spot, found))) = 0 := by
  rw [opened, lift_state, searched, lift_state, ite_eq_right_iff, Labels.find_eq_some]
  refine fun finds => ite_eq_right fun ⟨_, k, filled⟩ => h ?_
  cases found
  · obtain ⟨occupied, die, miss⟩ := finds
    obtain rfl := filled.occupied.unique occupied filled.fits spot.1.2.le
    exact ⟨filled, die, miss⟩
  · obtain ⟨occupied, hits⟩ := finds
    obtain rfl := filled.occupied.unique occupied filled.fits spot.1.2
    exact Table.ready_iff_put.2 ⟨filled, hits⟩

/-- The search succeeds on every set that a query acts on. -/
theorem exists_finds {k : ℕ} (filled : T.Filled k) (block : InBlock s z T.content) : ∃ u, T.1.Finds (T.Hit z) u := by
  classical
  obtain ⟨J, _ | a, hJ, fits, content⟩ := block
  · exact ⟨_, (filled.ready (by rwa [← filled.card_content, content]) (content ▸ hJ)).finds⟩
  have only (e) (he : e ∈ T.content) : e.Matches z ↔ e = z.entry a := by
    rcases mem_insert.1 (content ▸ he) with rfl | old
    · simp [z.entry_matches]
    · exact iff_of_false (hJ e old) fun new => hJ.notMem a (new ▸ old)
  obtain ⟨T, spot, ready, rfl⟩ := filled.exists_put (by simp [content, extended]) only
  exact ⟨_, ready.finds_put⟩

theorem opened_none {χ : Point σ (Word n) → σ.Block (Word n) → SetState σ n}
    (h : ∀ I, ¬ InBlock s z I → φ z y I = χ z y I) : opened φ s (state z y T none) = opened χ s (state z y T none) := by
  refine if_ctx_congr Iff.rfl (fun fails => ?_) fun _ => rfl
  classical
  refine if_ctx_congr Iff.rfl (fun ⟨_, k, filled⟩ => h _ fun block => ?_) fun _ => rfl
  obtain ⟨u, finds⟩ := exists_finds (T := T) filled block
  exact nomatch (Labels.find_eq_some.2 finds).symm.trans fails

/-! ## The search -/

theorem look_closed : (look σ s).op n *ᵥ closed φ s = searched φ s := by
  refine Eq.trans (congrArg _ (funext fun u => ?_)) (Step.op_mulVec_comp rfl _)
  obtain ⟨z, y, T, cursor, rfl⟩ := state_surjective u
  have run : (look σ s).run (fun _ x a => combine x a = 0) (state z y T cursor) =
      state z y T (Equiv.swap none (T.1.find (T.Hit z)) cursor) := by
    refine Prod.ext (next_look (o := fun _ a => combine (state z y T cursor).2 a = 0) z T cursor fun i a _ => ?_) rfl
    simp [compare, state, xor_eq_zero]
  rw [Function.comp_apply, run]
  simp only [closed, searched, lift_state, eq_comm (a := T.1.find _), Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
  split_ifs with blank
  · rw [blank]
  · exact ite_eq_right fun h => blank h.1

theorem restore_opened : (restore σ s).op n *ᵥ opened φ s = searched φ s := by
  refine Eq.trans (congrArg _ (funext fun u => ?_)) (Step.op_mulVec_comp rfl _)
  obtain ⟨z, y, T, cursor, rfl⟩ := state_surjective u
  rw [Function.comp_apply, run_restore, opened, lift_state]

/-! ## The uniformity test -/

theorem test_mulVec (ψ : Ket ((σ.Request × Hidden σ s) × (σ.Port ⊕ Cells σ s → Word n))) (c x) :
    ((test σ s).op n *ᵥ ψ) (c, x) =
      (fourier n *ᵥ fun χ => (fourier n *ᵥ fun x => ψ ((test σ s).next (fun _ a => combine χ a = 0) c, x)) χ) x := by
  have involution (χ) :
      ((test σ s).classical n).symm (c, χ) = ((test σ s).next (fun _ a => combine χ a = 0) c, χ) := by
    refine (Equiv.symm_apply_eq _).2 (Prod.ext ?_ rfl)
    show c = (test σ s).next (fun _ a => combine χ a = 0) ((test σ s).next _ c)
    obtain ⟨r, labels, _ | ⟨spot, found⟩⟩ := c
    · rw [next_test_none, next_test_none]
    · rw [next_test, next_test]
      split_ifs <;> simp
  rw [Step.op_eq, ← mulVec_mulVec, ← mulVec_mulVec, one_kronecker_mulVec, basisMap_equiv_mulVec]
  simp only [Function.comp_apply, involution, one_kronecker_mulVec]
  rfl

/-- The test exchanges the averages over the spare words that go with the two values of `found`, and keeps the rest. -/
theorem test_mulVec_some (ψ : Ket ((σ.Request × Hidden σ s) × (σ.Port ⊕ Cells σ s → Word n))) (found : Bool) :
    ((test σ s).op n *ᵥ ψ) (state z y T (some (spot, found))) = ψ (state z y T (some (spot, found))) +
      𝔼 g, (ψ (state z y (T.shift spot.1 g) (some (spot, !found))) -
        ψ (state z y (T.shift spot.1 g) (some (spot, found)))) := by
  let part (b : Bool) : Ket (σ.Port ⊕ Cells σ s → Word n) := fun x => ψ (((z.back, z.tag), T.1, some (spot, b)), x)
  let w (l : Fin σ.width) : σ.Port ⊕ Cells σ s := .inr (spot.1, σ.answered false l)
  have hadamard : ((test σ s).op n *ᵥ ψ) (state z y T (some (spot, found))) =
      (fourier n *ᵥ (fourier n *ᵥ part found + fun χ =>
        if ∀ l, χ (w l) = 0 then (fourier n *ᵥ (part (!found) - part found)) χ else 0)) (state z y T none).2 := by
    refine (test_mulVec _ _ _).trans (congrFun (congrArg _ (funext fun χ => ?_)) _)
    simp only [next_test, combine_reg, Pi.add_apply, mulVec_sub, Pi.sub_apply, w]
    split_ifs <;> simp [part]
  have shifted (g : σ.Block (Word n)) : (fun i => (state z y T none).2 i + ∑ l, if w l = i then g l else 0) =
      (state z y (T.shift spot.1 g) none).2 := by
    funext i
    cases i <;> simp [state, w, Table.shift]
  rw [hadamard, mulVec_add, fourier_mulVec_fourier, Pi.add_apply]
  refine congrArg (_ + ·) ((congrFun (by convert fourier_project w (part (!found) - part found)) _).trans ?_)
  refine expect_congr rfl fun g _ => ?_
  rw [shifted]
  rfl

/-- **The uniformity test is the compression operator.** -/
theorem test_opened : (test σ s).op n *ᵥ opened φ s = opened (fun z y => compress s z (φ z y)) s := by
  funext u
  obtain ⟨z, y, T, _ | ⟨spot, found⟩, rfl⟩ := state_surjective u
  · refine (test_mulVec _ _ _).trans (Eq.trans ?_ (opened_none φ fun I outside => (compress_outside outside _).symm))
    simp only [next_test_none]
    exact congrFun (fourier_mulVec_fourier _) _
  rw [test_mulVec_some]
  by_cases ready : T.Ready z spot
  swap
  · have still (g) : ¬ (T.shift spot.1 g).Ready z spot :=
      fun h => ready (by simpa only [Table.shift_shift] using h.shift g)
    simp [opened_not_ready _ ready, opened_not_ready _ (still _)]
  have fits : T.content.card < s := ready.filled.card_content ▸ spot.1.2
  have mean : 𝔼 g, φ z y (extended z T.content (some (T.output spot.1 + g))) =
      𝔼 a, φ z y (extended z T.content (some a)) :=
    Fintype.expect_equiv (.addLeft (T.output spot.1)) _ _ fun _ => rfl
  simp only [opened_ready _ ready, opened_ready _ (ready.shift _), ready.content_shift, Table.output_shift,
    compress_extended (Table.miss_iff.1 ready.miss) fits, expect_sub_distrib]
  cases found <;>
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, mean, reflect, average,
      Fintype.expect_const] <;> ring

/-! ## The whole query -/

theorem decompress_closed : (decompress σ s).op n *ᵥ closed φ s = opened (fun z y => compress s z (φ z y)) s := by
  have takenOut : (restore σ s).inv.op n *ᵥ searched φ s = opened φ s := by
    rw [← restore_opened, mulVec_mulVec, Step.op_inv, (Step.isUnitary_op _).conjTranspose_mul, one_mulVec]
  simp only [decompress, TestCircuit.op, Matrix.one_mul, ← mulVec_mulVec]
  rw [look_closed, takenOut, test_opened]

theorem add_opened : (add σ s).op n *ᵥ opened φ s = opened (fun z y I => φ z (y + lookup s z I) I) s := by
  refine Eq.trans (congrArg _ (funext fun u => ?_)) (Step.op_mulVec_comp rfl _)
  obtain ⟨z, y, T, cursor, rfl⟩ := state_surjective u
  rw [Function.comp_apply, run_add]
  obtain _ | ⟨spot, found⟩ := cursor
  · rw [show answer T none = 0 from rfl, add_zero]
    exact opened_none φ fun I outside => by rw [lookup, blockwise_outside outside, Pi.zero_apply, add_zero]
  by_cases ready : T.Ready z spot
  · rw [opened_ready _ ready, opened_ready _ ready, lookup,
      blockwise_extended (Table.miss_iff.1 ready.miss) (ready.filled.card_content ▸ spot.1.2)]
    cases found <;> simp [answer, add_add_cancel_right]
  · rw [opened_not_ready _ ready, opened_not_ready _ ready]

/-- **The first claim of Lemma 9.10.** The circuit answers a query as the compressed oracle on sets does. -/
theorem circuit_closed : (circuit σ s).op n *ᵥ closed φ s = closed (fun z => respond s z (φ z)) s := by
  have back := decompress_closed (s := s) fun z => respond s z (φ z)
  simp only [respond, compress_compress] at back
  rw [circuit, TestCircuit.op_append, TestCircuit.op_append, ← mulVec_mulVec, ← mulVec_mulVec,
    TestCircuit.op_singleton, TestCircuit.op_inv]
  rw [decompress_closed, add_opened, ← back, mulVec_mulVec, (TestCircuit.isUnitary_op _).conjTranspose_mul, one_mulVec]

end Query
end QuantumIdealCipher
