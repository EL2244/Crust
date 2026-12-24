import ConstantNoise.Statements
import ConstantNoise.Background.Halves
import ConstantNoise.Background.Parameters
import ConstantNoise.Compression.ParsedTree
import Shared.Complexity.Bits.Basic

/-! # Expand and Sim

For a fixed sequence β, Expand is a linear map of the offsets and the parts. It is onto: with z = 0, the word of a coded
leaf is its offset. So Sim can draw everything uniformly and then correct the offsets and the plain parts, which is how
the paper defines it. -/

noncomputable section
namespace ConstantNoise
variable {a b d l : ℕ}

theorem merge_add (u u' v v' : Str l) : merge (u + v) (u' + v') = merge u u' + merge v v' :=
  funext fun i => by
    induction i using Fin.addCases <;> simp only [merge, Pi.add_apply, Fin.append_left, Fin.append_right]
    ring

theorem merge_split (Y : Str (l + l)) : merge (front Y + back Y) (back Y) = Y := by
  rw [merge, Complexity.LinearBits.add_add_cancel_right, append_front_back]

theorem le_wholePieces (l : ℕ) : l ≤ wholePieces l := by unfold wholePieces; omega

theorem Tree.expand_add (β : Tape) (node : Tree d) (o o' : Tape) (y y' : Str node.partsLength) :
    node.expand β (o + o') (y + y') = node.expand β o y + node.expand β o' y' := by
  induction node generalizing o o' with
  | plain => simp only [Tree.expand]; rfl
  | coded μ =>
    funext i
    simp only [Tree.expand, Pi.add_apply]
    rw [add_add_add_comm, ← dotProduct_add]; rfl
  | inner left right ihl ihr =>
    simp only [Tree.expand]
    exact (congrArg₂ merge (ihl o o' (front y) (front y')) (ihr (o.drop _) (o'.drop _) (back y) (back y'))).trans (merge_add ..)

/-- Offsets and parts that expand to `Y`, with z = 0 at the coded leaves. -/
def Tree.preimage : {d : ℕ} → (node : Tree d) → (Y : Str (positions d)) → Tape × Str node.partsLength
  | _, plain, Y => (0, Y)
  | _, coded _, Y => (tape Y, 0)
  | _, inner left right, Y =>
    let p := left.preimage (front Y + back Y)
    let q := right.preimage (back Y)
    (fun i => if i < left.offsetsLength then p.1 i else q.1 (i - left.offsetsLength), Fin.append p.2 q.2)

theorem Tree.expand_preimage (β : Tape) (node : Tree d) (Y : Str (positions d)) {o : Tape}
    (h : ∀ i < node.offsetsLength, o i = (node.preimage Y).1 i) : node.expand β o (node.preimage Y).2 = Y := by
  induction node generalizing o with
  | plain => simp only [Tree.expand, preimage]
  | coded μ =>
    funext i
    simp only [offsetsLength, preimage] at h
    simp only [Tree.expand, preimage, h i (i.2.trans_le (le_wholePieces _)), tape_str_val, add_eq_left]
    exact dotProduct_zero _
  | inner left right ihl ihr =>
    simp only [offsetsLength, preimage] at h
    simp only [Tree.expand, preimage]
    rw [front_append, back_append, ihl _ fun i lt => (h i (by omega)).trans (ite_eq_left lt),
      ihr _ (o := o.drop left.offsetsLength) fun i lt => (h (left.offsetsLength + i) (by omega)).trans (by simp)]
    exact merge_split Y

/-- The lengths that the tree of the scheme needs. -/
theorem tree_lengths : tree.partsLength = 8 * 7718684 ∧ tree.offsetsLength ≤ 25816 * 1344 := by
  rw [tree_eq]
  decide +kernel

/-- The hash blocks that give a stream of pieces. -/
def blocksOf {count : ℕ} (s : Tape) : Fin count → Str 1344 := fun block j =>
  s (512 * (21 * (block / 8) + j / 64) + 64 * (block % 8) + j % 64)

theorem pieceStream_blocksOf (s : Tape) {count p : ℕ} (whole : count % 8 = 0) (lt : p < count * 1344) :
    pieceStream 21 (blocksOf (count := count) s) p = s p := by
  simp only [pieceStream]
  rw [dite_eq_left (by omega), tape_str, dite_eq_left (by omega)]
  exact congrArg s (by dsimp only; omega)

theorem pieceStream_add {count : ℕ} (r : ℕ) (x y : Fin count → Str l) :
    pieceStream r (x + y) = pieceStream r x + pieceStream r y := by
  funext p
  simp only [pieceStream, Pi.add_apply, tape_str]
  split_ifs <;> rfl

/-- A preimage of `Y` that leaves β alone. -/
def correction (Y : Body) : PublicString × Compressed :=
  ((0, blocksOf (tree.preimage (reread Y)).1), (tree.preimage (reread Y)).2)

theorem reread_add (x y : Str l) : (reread (x + y) : Fin a → Str b) = reread x + reread y := by
  funext i r
  simp only [reread, ofBits_array (α := Str b), ofBits_str, Pi.add_apply, Tape.take_apply, Tape.drop_apply, tape_str]
  split <;> rfl

theorem expand_add_correction (p : PublicString × Compressed) (Y : Body) :
    expand (p + correction Y).1 (p + correction Y).2 = expand p.1 p.2 + Y := by
  simp only [expand, correction, Prod.fst_add, Prod.snd_add, add_zero, pieceStream_add, Tree.expand_add, reread_add]
  rw [tree.expand_preimage _ _ fun i lt => pieceStream_blocksOf _ rfl (lt.trans_le tree_lengths.2),
    reread_reread (by rw [bitLength_body]; simp)]

/-! ## Fibres

Adding `fix Y` to a point adds `Y` to its image under `f`. So all fibres of `f` are translates of each other. -/

section Fibres
variable {G V : Type} [AddCommGroup G] [Finite G] [AddCommGroup V] [Finite V] {f : G → V} {fix : V → G}

open Classical in
theorem ex_corrected (h : ∀ p Y, f (p + fix Y) = f p + Y) (Y : V) (φ : G → ℝ) :
    ((unif G).ex fun p => φ (p + fix (Y - f p))) = Nat.card V * (unif G).ex fun p => if f p = Y then φ p else 0 := by
  have := Fintype.ofFinite V
  calc _ = ∑ v, (unif G).ex fun p => if f (p + fix v) = Y then φ (p + fix v) else 0 := by
        simp only [← Law.ex_sum, h, ← eq_sub_iff_add_eq', Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    _ = _ := by
      rw [Finset.sum_congr rfl fun v _ => ex_unif_comp (law_add_right (fix v)) fun p => if f p = Y then φ p else 0]
      simp

theorem card_mul_pr_fibre (h : ∀ p Y, f (p + fix Y) = f p + Y) (Y : V) : Nat.card V * (unif G).pr (f · = Y) = 1 :=
  (ex_corrected h Y fun _ => 1).symm.trans (Law.ex_const _ _)

/-- Correcting a uniform point gives a uniform point of the fibre. -/
theorem cond_eq_corrected (h : ∀ p Y, f (p + fix Y) = f p + Y) (Y : V) :
    (unif G).cond (f · = Y) = law fun p => p + fix (Y - f p) := Law.ext' fun φ => by
  classical
  rw [ex_law, ex_corrected h, ← Law.pr_mul_ex_cond, ← mul_assoc, card_mul_pr_fibre h, one_mul]

/-- A uniform point in the fibre of a random `Y` is as likely as its image. -/
theorem ex_bind_fibre (h : ∀ p Y, f (p + fix Y) = f p + Y) (μ : Law V) (φ : G → ℝ) :
    (μ.bind fun Y => (unif G).cond (f · = Y)).ex φ = (unif G).ex fun p => Nat.card V * μ.mass (f p) * φ p := by
  classical
  simp only [Law.ex_bind, cond_eq_corrected h, ex_law, ex_corrected h, ← Law.ex_const_mul]
  rw [Law.ex_comm]
  refine Law.ex_congr _ fun p => ?_
  rw [Law.ex_const_mul, Law.ex_ite, mul_zero, add_zero, ← mul_assoc, μ.pr_congr fun _ => eq_comm, Law.mass]

theorem law_eq_unif_of_corrected (h : ∀ p Y, f (p + fix Y) = f p + Y) : law f = unif V :=
  Law.ext_mass fun Y => by rw [mass_unif']; exact eq_one_div_of_mul_eq_one_right (card_mul_pr_fibre h Y)

end Fibres

/-- Sim as a procedure: draw everything uniformly, and then correct the offsets and the plain parts. -/
theorem sim_eq (Y : Body) : sim Y = law fun p : PublicString × Compressed => p + correction (Y - expand p.1 p.2) :=
  cond_eq_corrected (f := fun p : PublicString × Compressed => expand p.1 p.2) expand_add_correction Y

/-- **Compression**, part (b). -/
theorem sim_is_exact : SimIsExact := by
  refine ⟨fun Y p mem => ?_, ?_⟩
  · obtain ⟨p, rfl⟩ := mem_support_law.1 (sim_eq Y ▸ mem)
    rw [expand_add_correction, add_sub_cancel]
  · rw [← law_eq_unif_of_corrected (f := fun p : PublicString × Compressed => expand p.1 p.2) expand_add_correction]
    exact Law.map_bind_cond _ _

open Parameters in
/-- **Sizes** -/
theorem sizes : Sizes := by
  simp only [Sizes, bitLength_prod, bitLength_array, bitLength_F2, tree_lengths.1, L_eq, k_eq, and_self]

end ConstantNoise
