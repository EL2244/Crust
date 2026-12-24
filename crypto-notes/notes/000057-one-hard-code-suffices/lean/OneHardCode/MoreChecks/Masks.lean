import OneHardCode.Blocks.Amplification
import OneHardCode.Blocks.Decoding
import OneHardCode.Objects.MinRank
import Shared.LinearAlgebra.RankNormalForm

/-!
# Masks for tall matrices

Support learning is a noisy code whose noise has a small column space. Amplifying a small instance of block decoding with it
gives an arbitrarily tall syndrome, up to noise. Cut into pieces, it becomes many syndromes whose noise has one common column
space. They all have the same error, which the symmetries of the problem turn into independent ones.

The masks are shown to look uniform even beside a few more columns from that space. In the paper this is part of the embedding.
-/

noncomputable section
namespace OneHardCode
open Complexity Matrix Fintype Function

variable {M G R R₀ r I B Q : Type} [Fintype M] [Fintype G] [Fintype R] [Fintype R₀] [Fintype r] [Fintype I] [Fintype B]
  [Fintype Q] {ε : ℝ} {u g j : ℕ}

/-- The masks `P * Q g + T g · S g` look uniform beside up to `a` more columns from the span of `P`. Here `P` is drawn from `π`,
the errors `S g` from `ν`, and the public matrices `T g` are uniform. -/
def TallMasks (G : Type) [Fintype G] (π : Law (Matrix M R F2)) (ν : Law (I → Matrix B Q F2)) (a : ℕ) (ε : ℝ) : Prop :=
  ∀ (A : Type) [Fintype A], card A ≤ a → NoisyCodeWith A ε (π.prod ((unif (G → I → Matrix M B F2)).prod (ν.iid G)))
    (fun p => p.2.1) (fun p => p.1) fun p g => dot (p.2.1 g) (p.2.2 g)

/-- A list of matrices, written as the columns of one matrix. -/
def asColumns {M G R : Type} (A : R → Matrix M G F2) : Matrix (M × G) R F2 := .of fun x k => A k x.1 x.2

/-- Support learning as a noisy code, with one instance for each block. -/
theorem SupportLearning.noisyCode (h : SupportLearning M G R r B ε) (I : Type) [Fintype I] :
    NoisyCode (card I * ε) ((unif (R → Matrix M G F2)).prod ((unif (Matrix M r F2 × (B → Matrix r G F2))).iid I))
      (fun p => p.1) (fun p => asColumns p.1) fun p i => asColumns fun j => (p.2 i).1 * (p.2 i).2 j := by
  have many := (Pseudorandom.iid (σ := fun A => A) (Y := fun (A : R → Matrix M G F2)
    (c : (B → R → F2) × Matrix M r F2 × (B → Matrix r G F2)) j => codeword A (c.1 j) + c.2.1 * c.2.2 j) h I).image
    (.mk' (fun Y i => asColumns (Y i)) fun _ _ => rfl) fun Y => ⟨fun i j => .of fun a b => Y i (a, b) j, rfl⟩
  have split := law_onto (f := fun (c : I → (B → R → F2) × Matrix M r F2 × (B → Matrix r G F2)) =>
    (fun i => (c i).2, fun i => (Matrix.of (c i).1)ᵀ)) fun y => ⟨fun i => (fun j k => y.2 i k j, y.1 i), rfl⟩
  refine many.of_eq (each% (unif (R → Matrix M G F2)) fun A _ => ?_)
  rw [← unif_fun, ← unif_fun]
  refine (law_prod fun c : (I → Matrix M r F2 × (B → Matrix r G F2)) × (I → Matrix R B F2) =>
    (A, fun i => asColumns A * c.2 i + asColumns fun j => (c.1 i).1 * (c.1 i).2 j)).symm.trans ((law_comp split _).symm.trans ?_)
  refine law_congr fun c => congrArg (Prod.mk A) ?_
  ext i x j
  simp [asColumns, codeword_def, Matrix.sum_apply, Matrix.mul_apply, mul_comm]

namespace TallMasks

/-- The noise on `j` active blocks is a product of two uniform matrices, of which the first is common to all pieces `g`. -/
theorem law_noise_on_active {W : I → Matrix B Q F2} (clean : ∀ i, ZeroOrActive (W i)) (count : (activeBlocks W).card = j) :
    (law fun (c : I → Matrix M r F2 × (B → Matrix r G F2)) (g : G) => dot (fun i => (c i).1 * of fun a β => (c i).2 β a g) W) =
      law fun (p : Matrix M (Fin j × r) F2 × (G → Matrix (Fin j × r) Q F2)) g => p.1 * p.2 g := by
  classical
  obtain ⟨e⟩ : Nonempty (Fin j ≃ activeBlocks W) := card_eq.1 (by simp [count])
  have one (k) : OneToOne (W (e k)) := (clean _).resolve_left (Finset.mem_filter.1 (e k).2).2
  let gather (c : I → Matrix M r F2 × (B → Matrix r G F2)) : Matrix M (Fin j × r) F2 × (G → Matrix (Fin j × r) Q F2) :=
    (.of fun m x => (c (e x.1)).1 m x.2, fun g => .of fun x q => ∑ β, (c (e x.1)).2 β x.2 g * W (e x.1) β q)
  have onto : Surjective gather := fun y => by
    choose Ξ hΞ using fun k g => (one k).onto (.of fun a => y.2 g (k, a))
    refine ⟨fun i => if h : i ∈ activeBlocks W then (.of fun m a => y.1 m (e.symm ⟨i, h⟩, a),
      fun β => .of fun a g => Ξ (e.symm ⟨i, h⟩) g a β) else 0, Prod.ext (by ext; simp [gather]) ?_⟩
    ext g x q
    simpa [gather, Matrix.mul_apply] using congrFun₂ (hΞ x.1 g) x.2 q
  refine Eq.trans (law_congr fun c => funext fun g => ?_) (law_comp (law_onto onto (by unfold gather; affine)) _)
  rw [dot, ← Finset.sum_subset (activeBlocks W).subset_univ fun i _ h => by simp [show W i = 0 by simpa [activeBlocks] using h],
    ← Finset.sum_coe_sort, ← e.sum_comp]
  simp only [Matrix.mul_assoc]
  ext m q
  simp only [gather, Matrix.sum_apply, Matrix.mul_apply, of_apply, Fintype.sum_prod_type]

/-- A symmetry of block decoding permutes the blocks and changes the basis in each. -/
abbrev Symmetry (I B : Type) [Fintype B] [DecidableEq B] : Type := Equiv.Perm I × (I → (Matrix B B F2)ˣ)

variable [DecidableEq B]

def Symmetry.act (γ : Symmetry I B) (W : I → Matrix B Q F2) (i : I) : Matrix B Q F2 := (γ.2 i).val * W (γ.1 i)

theorem Symmetry.sparse_act (γ : Symmetry I B) {W : I → Matrix B Q F2} (h : BlockSparse u W) : BlockSparse u (γ.act W) := by
  classical
  obtain ⟨clean, S, few, zero⟩ := h
  refine ⟨fun i => .mul (.inr (oneToOne_iff_inverse.2 ⟨_, (γ.2 i).inv_val⟩)) (clean _), S.image γ.1.symm,
    Finset.card_image_le.trans few, fun i hi => ?_⟩
  rw [Symmetry.act, zero _ fun h => hi (Finset.mem_image.2 ⟨_, h, γ.1.symm_apply_apply i⟩), Matrix.mul_zero]

/-- After a uniform symmetry, only the number of active blocks matters. -/
theorem Symmetry.law_act {W W' : I → Matrix B Q F2} (h : ∀ i, ZeroOrActive (W i)) (h' : ∀ i, ZeroOrActive (W' i))
    (same : (activeBlocks W).card = (activeBlocks W').card) :
    (law fun γ : Symmetry I B => γ.act W) = law fun γ : Symmetry I B => γ.act W' := by
  classical
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_map_finset_eq _ _ same
  have basis (i) : ∃ U : (Matrix B B F2)ˣ, W i = U.val * W' (π i) := by
    have : W' (π i) = 0 ↔ W i = 0 := by simpa [activeBlocks, not_iff_not] using Finset.ext_iff.1 hπ.symm (π i)
    by_cases zero : W i = 0
    · exact ⟨1, by rw [zero, this.2 zero, Matrix.mul_zero]⟩
    · exact exists_eq_unit_mul_of_rank_eq_width (oneToOne_iff_rank.1 ((h' _).resolve_left (mt this.1 zero)))
        (oneToOne_iff_rank.1 ((h i).resolve_left zero))
  choose U hU using basis
  have shift : Injective fun γ : Symmetry I B => ((π * γ.1, fun i => γ.2 i * U (γ.1 i)) : Symmetry I B) := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ e
    obtain rfl : a = a' := mul_left_cancel (congrArg Prod.fst e)
    exact Prod.ext rfl (funext fun i => mul_right_cancel (congrFun (congrArg Prod.snd e) i))
  refine Eq.trans (law_congr fun γ => funext fun i => ?_) (law_comp (law_bijective (Finite.injective_iff_bijective.1 shift)) _)
  exact (congrArg _ (hU _)).trans (Matrix.mul_assoc _ _ _).symm

/-- Cuts a tall matrix into one piece for each `g`, and applies the symmetry `γ g` to that piece. -/
def cut (γ : G → Symmetry I B) (H : I → Matrix (M × G) B F2) (g : G) (i : I) : Matrix M B F2 :=
  (H ((γ g).1 i)).submatrix (·, g) id * ((γ g).2 i).inv

theorem affine_cut (γ : G → Symmetry I B) : Affine (cut (M := M) γ) := by unfold cut; affine

theorem cut_onto (γ : G → Symmetry I B) : Surjective (cut (M := M) γ) := fun T =>
  ⟨fun i => .of fun x => (T x.2 ((γ x.2).1.symm i) * ((γ x.2).2 ((γ x.2).1.symm i)).val) x.1, funext₂ fun g i => by
    change T g ((γ g).1.symm ((γ g).1 i)) * ((γ g).2 ((γ g).1.symm ((γ g).1 i))).val * _ = _
    rw [Equiv.symm_apply_apply, Matrix.mul_assoc, Units.val_inv, Matrix.mul_one]⟩

theorem dot_cut (γ : G → Symmetry I B) (H : I → Matrix (M × G) B F2) (g : G) (W : I → Matrix B Q F2) :
    dot (cut γ H g) ((γ g).act W) = dot (fun i => (H i).submatrix (·, g) id) W :=
  Fintype.sum_equiv (γ g).1 _ _ fun i => by
    rw [Symmetry.act, cut, Matrix.mul_assoc, ← Matrix.mul_assoc (Units.inv _), Units.inv_val, Matrix.one_mul]

theorem syndrome_cut (γ : G → Symmetry I B) (H : I → Matrix (M × G) B F2) (c : I → Matrix M r F2 × (B → Matrix r G F2))
    (W : I → Matrix B Q F2) (g : G) : (dot H W + dot (fun i => asColumns fun β => (c i).1 * (c i).2 β) W).submatrix (·, g) id =
      dot (fun i => (c i).1 * of fun a β => (c i).2 β a g) W + dot (cut γ H g) ((γ g).act W) := by
  rw [dot_cut, add_comm]
  ext
  simp only [dot, asColumns, submatrix_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, of_apply, id]

/-- The pieces of a tall noisy syndrome have independent errors, and noise with one column space. -/
theorem law_cut {W : I → Matrix B Q F2} (clean : ∀ i, ZeroOrActive (W i)) (count : (activeBlocks W).card = j) :
    ((unif (G → Symmetry I B)).bind fun γ => (unif (I → Matrix M r F2 × (B → Matrix r G F2))).bind fun c => law fun H =>
      (cut γ H, fun g => (dot H W + dot (fun i => asColumns fun β => (c i).1 * (c i).2 β) W).submatrix (·, g) id)) =
    ((law fun γ : Symmetry I B => γ.act W).iid G).bind fun S =>
      (law fun (p : Matrix M (Fin j × r) F2 × (G → Matrix (Fin j × r) Q F2)) g => p.1 * p.2 g).bind fun N =>
        law fun T : G → I → Matrix M B F2 => (T, fun g => N g + dot (T g) (S g)) := by
  have uniform (γ : G → Symmetry I B) : law (cut (M := M) γ) = unif _ := law_onto (cut_onto γ) (affine_cut γ)
  calc _ = (unif (G → Symmetry I B)).bind fun γ => (law fun (c : I → Matrix M r F2 × (B → Matrix r G F2)) (g : G) =>
        dot (fun i => (c i).1 * of fun a β => (c i).2 β a g) W).bind fun N => (law (cut γ)).map fun T =>
          (T, fun g => N g + dot (T g) ((γ g).act W)) := by
        reorder using exact congrArg (Prod.mk _) (funext (syndrome_cut _ _ _ _))
    _ = _ := by
        rw [law_noise_on_active clean count, Law.iid, ← law_pi_eq_pi fun _ (γ : Symmetry I B) => γ.act W]
        simp only [uniform]
        reorder

end TallMasks

open TallMasks in
/-- **Masks of any height** (Lemma 17.7), from a short instance of block decoding and from support learning. -/
theorem HardErrors.tallMasks (h : HardErrors R I B Q u ε) (minRank : SupportLearning M G R₀ r B ε) (a : ℕ)
    (room : 2 * (card R₀ + (u * card B + card Q + g)) ≤ card R) (small : 1 / 2 ^ g ≤ ε) :
    ∃ j ≤ u, ∃ (π : Law (Matrix M ((Fin j × r) ⊕ Fin (a + g)) F2)) (ν : Law (I → Matrix B Q F2)),
      (∀ S ∈ ν.support, BlockSparse u S) ∧ TallMasks G π ν a ((2 * card I + 4) * ε + 6 * (u + 1) * √ε) := by
  classical
  obtain ⟨j, hj, μ, typical, conditioned⟩ := h.exact_count (R' := Fin (card R₀ + (u * card B + card Q + g))) (by simpa using room)
  have tall := conditioned.amplify (g := g) (σ := fun A => A) (G := asColumns)
    (noise := fun _ (c : Matrix M r F2 × (B → Matrix r G F2)) => asColumns fun j => c.1 * c.2 j)
    (fun W hW => (typical hW).1.2) (fun _ => .const _) (minRank.noisyCode I) (by simp)
    (small.trans (le_add_of_nonneg_left (by positivity)))
  have pieces := Near.bind (unif (G → Symmetry I B)) fun γ _ =>
    Near.image tall (fun x => (cut γ x.1, fun g => x.2.submatrix (·, g) id))
      ((cut_onto γ).prodMap (g := fun (Y : Matrix (M × G) Q F2) g => Y.submatrix (·, g) id) fun L => ⟨.of fun x => L x.2 x.1, rfl⟩)
      (by have := affine_cut (M := M) γ; affine)
  obtain ⟨W₀, hW₀⟩ := μ.support_nonempty
  obtain ⟨ν, hν⟩ : ∃ ν, ∀ W ∈ μ.support, (law fun γ : Symmetry I B => γ.act W) = ν :=
    ⟨_, fun W hW => Symmetry.law_act (typical hW).1.1 (typical hW₀).1.1 ((typical hW).2.trans (typical hW₀).2.symm)⟩
  have code : NoisyCode (2 * (card I * ε) + 3 * (2 * (u + 1) * √ε + ε))
      ((unif (Matrix M (Fin j × r) F2)).prod ((unif (G → I → Matrix M B F2)).prod (ν.iid G)))
      (fun p => p.2.1) (fun p => p.1) fun p g => dot (p.2.1 g) (p.2.2 g) := by
    refine pieces.congr (Eq.trans (each% μ fun W hW => ?_) (μ.bind_const _)) (by reorder)
    have independent := law_cut (M := M) (G := G) (r := r) (typical hW).1.1 (typical hW).2
    rw [hν W hW] at independent
    rw [← unif_fun]
    exact Eq.trans (by reorder) (independent.trans (by reorder))
  refine ⟨j, hj, law fun p : _ × _ => fromCols p.1 p.2, ν, fun S hS => ?_, fun A _ fits =>
    (Near.congr (code.with_exact (A := A) (R₁ := Fin (a + g)) (g := g) (by simpa using fits)) (by reorder) (by reorder)).mono ?_⟩
  · rw [← hν W₀ hW₀, mem_support_law] at hS
    obtain ⟨γ, rfl⟩ := hS
    exact γ.sparse_act (typical hW₀).1
  · linarith

end OneHardCode
