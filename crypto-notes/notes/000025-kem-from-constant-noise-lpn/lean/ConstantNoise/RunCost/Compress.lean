import ConstantNoise.Compression.Sim
import ConstantNoise.RunCost.Visit

/-! # The cost of Compress and Sim

Compress is one visit of the root. Sim draws a uniform public string and uniform parts, expands them, and corrects them
by a preimage of the difference. It solves no equations, and so it is a hundred times cheaper. The costs are sums over
the nodes of the tree, which the kernel adds up. -/

noncomputable section
namespace ConstantNoise
open Complexity Parameters

namespace CompressCost
variable {Env : Type} [Bits Env] {β : Env → Tape} {d : ℕ}

/-! ## Expand, and its preimage -/

def expandCost : {d : ℕ} → Tree d → ℕ
  | _, .plain => 0
  | d, .coded _ => 385 * positions d
  | d + 1, .inner left right => positions d + expandCost left + expandCost right

def preimageCost : {d : ℕ} → Tree d → ℕ
  | _, .plain | _, .coded _ => 0
  | d + 1, .inner left right => positions d + preimageCost left + preimageCost right

theorem computes_expandNode (wired : WiredTape β) (node : Tree d) {o : Env → Tape} (offsets : WiredTape o) :
    Computes (fun p : Env × Str node.partsLength => node.expand (β p.1) (o p.1) p.2) (expandCost node) := by
  induction node generalizing o with simp only [Tree.expand, expandCost]
  | plain => exact IsProj.id.snd.computes
  | @coded d μ =>
    exact Computes.of_program (α := Env × Str (bandColumns μ (positions d))) (program% (env, y) =>
      let offset ← (offsets.take (positions d)).computes at env
      let product ← computes_bandProduct wired μ (positions d) at (env, fun c => y c.rev)
      let word ← computes_plus at (offset, product)
      return word) (by count_bits; omega)
  | @inner d left right ihl ihr =>
    exact Computes.of_program (α := Env × Str (left.partsLength + right.partsLength)) (β := Str (positions d + positions d))
      (program% (env, y) =>
        let u ← ihl offsets at (env, front y)
        let u' ← ihr (offsets.drop left.offsetsLength) at (env, back y)
        let word ← computes_merge at (u, u')
        return word) (by omega)

theorem computes_preimage (node : Tree d) (length : ℕ) :
    Computes (fun Y => ((node.preimage Y).1.take length, (node.preimage Y).2)) (preimageCost node) := by
  induction node with simp only [Tree.preimage, preimageCost]
  | plain => exact ((IsProj.const _).prodMk .id).computes
  | coded μ => exact ((IsProj.id.wiredTape.take length).prodMk (.const 0)).computes
  | @inner d left right ihl ihr =>
    let earlier (i : Fin length) : Fin length := ⟨i - left.offsetsLength, by omega⟩
    exact Computes.of_program (α := Str (positions d + positions d))
      (β := Str length × Str (left.partsLength + right.partsLength))
      (program% Y =>
        let word ← computes_plus at (front Y, back Y)
        let (o, y) ← ihl at word
        let (o', y') ← ihr at back Y
        return (fun i => if i.val < left.offsetsLength then o i else o' (earlier i), Fin.append y y')) (by count_bits; omega)

/-! ## The tree of the scheme -/

theorem tree_costs : leavesFit tree ∧ visitCost tree ≤ 1536 * 10 ^ 9 ∧ expandCost tree + preimageCost tree ≤ 14 * 10 ^ 9 := by
  rw [tree_eq]
  decide +kernel

theorem wired_pieceStream {count l : ℕ} {f : Env → Fin count → Str l} (r : ℕ) (h : IsProj f) :
    WiredTape fun x => pieceStream r (f x) := by
  intro p
  simp only [pieceStream]
  split
  · exact isProj_tape _ (h.at _)
  · exact .const 0

theorem computes_expand : Computes (fun p : PublicString × Compressed => expand p.1 p.2) (expandCost tree) := by
  have ω := IsProj.id (α := PublicString)
  exact (computes_expandNode (wired_pieceStream 21 ω.fst) tree (wired_pieceStream 21 ω.snd)).map_proj
    (isProj_reread IsProj.id.snd)

theorem computes_correction : Computes correction (preimageCost tree) := by
  let place (block : Fin 25816) (j : Fin 1344) : Fin (25816 * 1344) :=
    ⟨512 * (21 * (block / 8) + j / 64) + 64 * (block % 8) + j % 64, by omega⟩
  exact .of_program (program% Y =>
    let (o, y) ← computes_preimage tree (25816 * 1344) at reread Y
    return ((0, fun block j => o (place block j)), y)) (by omega)

theorem len_compressed : len Compressed = 8 * 7718684 := len_str.trans tree_lengths.1

end CompressCost
open CompressCost

theorem len_body : len Body = 85 * 2 ^ 20 := by count_bits; rw [L_eq, n_eq]; norm_num

/-- Compress costs about 17,200 for each bit of the matrix. -/
theorem computes_compress :
    Computes (fun p : PublicString × Coins × Body => compress p.1 p.2.1 p.2.2) (1537 * 10 ^ 9) := by
  have env := IsProj.id (α := PublicString × Coins)
  obtain ⟨_, run, visitRoot, spec⟩ := visit_costs (wired_pieceStream 21 env.fst.fst) tree tree_costs.1 _
    (wired_pieceStream 21 env.fst.snd) ⟨_, 16, wired_pieceStream 17 env.snd⟩
  refine .of_program (program% (ω, coins, Z) =>
    let (ok, y, _) ← visitRoot at ((ω, coins), reread Z, fun _ => .of 56, 0)
    let result ← computes_guard at (ok, y)
    return result) ?_ fun (ω, coins, Z) => ?_
  · have cheap := tree_costs.2.1
    generalize visitCost tree = visiting at cheap
    rw [len_compressed]
    omega
  · have root := spec (ω, coins) (reread Z) (fun _ => .of 56) 0
    have empty (l : ℕ) : (fun r => num ((0 : Fin 32 → Str l) r)) = 0 := by funext; simp [num]
    rw [Cursor.state, empty, show (Bias.of 56).value = 56 by decide] at root
    rw [compress, root]
    exact apply_ite _ _ _ _

/-- Sim costs about 160 for each bit. -/
theorem samples_sim : Samples sim (15 * 10 ^ 9) := by
  refine .of_program (program% Y =>
    let p ← Samples.uniform (PublicString × Compressed) at ()
    let expanded ← computes_expand.samples at p
    let difference ← (computes_plus (β := Body)).samples at (Y, expanded)
    let change ← computes_correction.samples at difference
    let corrected ← (computes_plus (β := PublicString × Compressed)).samples at (p, change)
    return corrected) ?_ fun Y => ?_
  · have cheap := tree_costs.2.2
    generalize expandCost tree = expanding, preimageCost tree = correcting at cheap
    rw [len_body, len_prod, len_compressed]
    count_bits
    omega
  · simp only [sim_eq, sub_eq_iff_eq_add.2 (LinearBits.add_add_cancel_right Y _).symm]
    rfl

end ConstantNoise
