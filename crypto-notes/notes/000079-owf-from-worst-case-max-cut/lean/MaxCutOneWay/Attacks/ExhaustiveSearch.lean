import MaxCutOneWay.Background.Strings
import MaxCutOneWay.Cuts.Parameters
import MaxCutOneWay.Function.Hypergraph
import MaxCutOneWay.Function.Lengths
import MaxCutOneWay.Statements
import MerklePuzzles.Models.BothModels

/-!
# Trying every secret clique (Section 6)

For each puzzle, find the first clique with the given value, and write down bits from which the index and this clique
are drawn.
-/

noncomputable section
namespace MaxCutOneWay
open MerklePuzzles Cryptography
open Complexity (bin)

/-- The shared library's `bin ℓ v` consists of the lowest `ℓ` binary digits of `v`. -/
theorem integer_bin {ℓ v : ℕ} (lt : v < 2 ^ ℓ) : integer (bin ℓ v) = v :=
  (integer_eq_sum _).trans (Complexity.num_bin lt)

theorem local_bin [Scale] [Model] {X : ℕ → Type} [∀ N, Stored (X N)] {v : ∀ N, X N → ℕ} (ℓ m : ℕ → ℕ) [Param ℓ]
    [Small ℓ] [bound : Param m] (hv : Local v) (lt : ∀ N x, v N x < m N) : Local fun N x => bin (ℓ N) (v N x) :=
  have shift : Local fun N (p : X N × Fin (ℓ N)) => v N p.1 / 2 ^ p.2.val :=
    .div_pow ℓ bound.poly (fun N p => (lt N p.1).le) fun _ p => p.2.2.le
  .formula (fun N x i => Complexity.F2.ofBool (v N x / 2 ^ i.val % 2 = 1)) fun _ _ => by
    simp only [← Nat.testBit_eq_decide_div_mod_eq]
    rfl

namespace Parameters

section
variable (P : Parameters)

/-- Bits from which the index `s` and the clique `j` are drawn. -/
def seedOf (s : P.Tables (ZMod P.q)) (j : Clique P.k P.b) : P.Seed :=
  ((fun t u v c => bin P.ℓ (s.1 t u v c).val, fun i t u v c => bin P.ℓ (s.2 i t u v c).val),
    fun p => bin P.ℓ (j p).val)

theorem draw_seedOf [valid : P.Valid] (s : P.Tables (ZMod P.q)) (j : Clique P.k P.b) :
    P.draw (P.seedOf s j) = (s, j) := by
  have many : 0 < 200 * P.m := by have := valid.three_le; unfold m; omega
  have q : P.q ≤ 2 ^ P.ℓ :=
    ((Nat.le_mul_of_pos_left _ many).trans (Nat.le_mul_of_pos_right _ (NeZero.pos P.b))).trans P.le_two_pow_ℓ
  have b : P.b ≤ 2 ^ P.ℓ := (Nat.le_mul_of_pos_left _ (Nat.mul_pos many (NeZero.pos P.q))).trans P.le_two_pow_ℓ
  have residue (z : ZMod P.q) : (integer (bin P.ℓ z.val) : ZMod P.q) = z := by
    rw [integer_bin ((ZMod.val_lt z).trans_le q), ZMod.natCast_zmod_val]
  have vertex (v : Fin P.b) : Fin.ofNat P.b (integer (bin P.ℓ v.val)) = v := by
    rw [integer_bin (v.2.trans_le b)]
    exact Fin.ext (Nat.mod_eq_of_lt v.2)
  simp only [draw, seedOf, residue, vertex]

/-- The first clique that solves the puzzle. -/
def firstSolution (y : P.Puzzle) : Clique P.k P.b :=
  (first fun i : Fin (count (Clique P.k P.b)) => Φ y.1 (number.symm i) = y.2).elim (fun _ => 0) fun i => number.symm i

theorem Φ_firstSolution (s : P.Tables (ZMod P.q)) (j : Clique P.k P.b) : Φ s (P.firstSolution (s, Φ s j)) = Φ s j := by
  unfold firstSolution
  cases found : first fun i : Fin (count (Clique P.k P.b)) => Φ s (number.symm i) = Φ s j with
  | none => exact absurd (by rw [Equiv.symm_apply_apply]) (first_eq_none.1 found (number j))
  | some i => exact (first_eq_some.1 found).1

/-- The attack on one puzzle. -/
def search (y : P.Puzzle) : P.Seed := P.seedOf y.1 (P.firstSolution y)

/-- **It always finds a preimage.** -/
theorem f_search [P.Valid] (z : Fin P.copies → P.Seed) : (P.f fun i => P.search (P.f z i)) = P.f z := by
  funext i
  simp only [f, search, draw_seedOf, Φ_firstSolution]

end

variable [Scale] [Model] (P : ℕ → Parameters) [Tame P] [∀ N, (P N).Valid] {β : ℝ}

omit [∀ N, (P N).Valid] in
theorem local_seedOf :
    Local fun N (p : (P N).Tables (ZMod (P N).q) × Clique (P N).k (P N).b) => (P N).seedOf p.1 p.2 := by
  have residues := local_bin (fun N => (P N).ℓ) (fun N => (P N).q) Local.id.zmod_val
    fun N (z : ZMod (P N).q) => ZMod.val_lt z
  have vertices := local_bin (fun N => (P N).ℓ) (fun N => (P N).b) Local.id.fin_val fun N (v : Fin (P N).b) => v.2
  unfold seedOf
  locality

set_option synthInstance.maxSize 2048 in
/-- **Its cost is the number of secrets,** if the tables are small. -/
theorem fast_search [Small fun N => (P N).b] (secrets : Grows (fun N => (P N).b ^ (P N).k) β) :
    Fast β fun N => (P N).search := by
  have := secrets.nonneg
  have : Count (fun N => Clique (P N).k (P N).b) β := ⟨secrets⟩
  have : Index fun N => Clique (P N).k (P N).b := inferInstance
  have := grows_values P secrets
  have : Index fun N => Option (Fin ((P N).κ + 1) → ZMod (P N).q) := inferInstance
  have : Sized (fun N => (P N).Puzzle) 0 := .infer
  have : Sized (fun N => (P N).Seed) 0 := .infer
  have tests : Local fun N (y : (P N).Puzzle) (i : Fin (count (Clique (P N).k (P N).b))) =>
      Φ y.1 (number.symm i) = y.2 :=
    .table (.index_eq (local_Φ.comp (Local.id.fst.fst.pair Local.id.snd.ofNumber)) Local.id.fst.snd)
  have solving : Fast β fun N => (P N).firstSolution :=
    ((Fast.firstTrue fun N => count (Clique (P N).k (P N).b)).call _ tests).step
      fun N _ found => (found.elim (fun _ => 0) fun i => number.symm i : Clique (P N).k (P N).b)
  exact solving.step (fun N y j => (P N).seedOf y.1 j) ((local_seedOf P).comp (Local.id.fst.fst.pair Local.id.snd))

end Parameters

open Exponential in
theorem exhaustive_search_inverts : ExhaustiveSearchInverts := by
  intro σ C ε pos lt_one C_pos lt
  let _ := circuitsAndPrograms
  have : CutConstants σ C := ⟨pos.le, lt_one.le, C_pos⟩
  have sizes := cutParameters.sizes σ C
  have : Small fun N => (cutParameters σ C N).b := ⟨sizes.vertices⟩
  have tables : 2 * 0 ≤ (σ : ℝ) := by linarith [sizes.secrets.nonneg]
  have inputs := (Parameters.passable_input _ sizes.vertices tables).readable
  have outputs := (Parameters.passable_output _ sizes.vertices tables).readable
  have fast := (Parameters.fast_search (cutParameters σ C) sizes.secrets).times fun N => (cutParameters σ C N).copies
  have explicit := fast.realized.explicit outputs.known inputs.known lt
  simp only [scale_rpow] at explicit
  exact ⟨_, explicit, fun N => (Law.ex_congr _ fun z => ite_eq_left (Parameters.f_search _ z)).trans (Law.ex_const _ 1)⟩

end MaxCutOneWay
