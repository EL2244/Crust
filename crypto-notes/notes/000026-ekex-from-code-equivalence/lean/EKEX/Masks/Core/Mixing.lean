import EKEX.Masks.Core.Spans
import EKEX.Masks.Distinguishers

/-! # Two ways in which the marked coordinates mix the frames

An isometry of the marked coordinates changes the frame within its span. This averages a function well if the function sees
some pairs of frame vectors only through their sums. It does twice as well if the function does not see them at all: the way
from the frame vectors that it sees to the whole span then leads through two isotropic steps of the same size. The paper proves
this second bound differently, on the Grassmannian. -/

noncomputable section
namespace EKEX.Masks
open Geometry LinearCode Finset
variable {p : ℕ} [Modulus p] {I J : Type} {W L V Y : Code p I} {H j D q : ℕ} {c : ℝ} {v : I → ZMod p}

section
variable [Fintype I]

/-- The step from the sums of `D` pairs to the pairs themselves. -/
theorem mixing_sums (r : Regular H W Y) (flat : hull W = ⊥) (le : L ≤ W) (l : SelfOrthogonal D L) (two : 2 ≤ j)
    (size : W.dim = j + 2 * D) (nine : 9 ≤ W.dim) (large : W.dim + 5 ≤ H) : Mixing H W Y L.dual (forgetting p j D) := by
  rw [← one_mul (forgetting p j D)]
  refine mixing_top.step r (dual_le_dual le) le_top (forgetting_pos j D).le fun φ ψ whole part => ?_
  have same : absorb L Y ⊔ W = Y ⊓ L.dual ⊔ W := by rw [absorb, sup_assoc, sup_eq_right.2 le]
  refine covariance_sq_le_modulo (forgets_checks flat le l r.1 r.2 two size large) r.base_le_dual
    (by rw [dual_dual, same]; exact (inf_le_inf_left _ (dual_le_dual le)).trans le_sup_left) (by omega)
    (fun g s a b => whole g s a (b.mono (sup_le_sup_left r.base_le_dual W)) ?_) fun g s a b e => part g s a b ?_
  · rw [inf_top_eq]; exact (b.mono le_sup_right).smul_of_dual_le (dual_dual _).le
  · rw [smul_dual, same] at e; exact dual_injective e

theorem le_room_frameSpan (r : Regular H W Y) (flat : hull W = ⊥) (le : V ≤ W) :
    Fintype.card I + W.dim ≤ room (W ⊔ frameSpan W Y V) + 2 * (H + V.dim) := by
  have a := room_add (W ⊔ frameSpan W Y V)
  rw [hull_sup (Y := frameSpan W Y V) (le_dual_comm.1 inf_le_right), flat, bot_sup_eq] at a
  have : (hull (frameSpan W Y V)).dim ≤ (frameSpan W Y V).dim := dim_mono inf_le_left
  have := dim_sup W (frameSpan W Y V); have := r.dim_frameSpan le
  omega

theorem OfSpan.of_frameSpan {φ : Isom p I → ℝ} (h : OfSpan W Y (V ⊔ W.dual) φ) (le : V ≤ W) (g s : Isom p I)
    (a : Fixes (W ⊔ base W Y) g) (b : Fixes (W ⊔ base W Y) s) (e : s • frameSpan W Y V = frameSpan W Y V) : φ (g * s) = φ g :=
  h g s a b (by rw [frameSpan_sup le, smul_sup, e, b.smul_of_le le_sup_left])

theorem OfSpan.of_fixes {φ : Isom p I → ℝ} (h : OfSpan W Y (V ⊔ W.dual) φ) (le : V ≤ W) (g s : Isom p I)
    (a : Fixes (W ⊔ base W Y) g) (b : Fixes (W ⊔ frameSpan W Y V) s) : φ (g * s) = φ g :=
  h.of_frameSpan le g s a (b.mono (sup_le_sup_left base_le_frameSpan W)) (b.smul_of_le le_sup_right)

/-- The step from not seeing `D` pairs to seeing their sums. -/
theorem Mixing.pairs (m : Mixing H W Y (V ⊔ L ⊔ W.dual) c) (r : Regular H W Y) (flat : hull W = ⊥) (le : V ⊔ L ≤ W)
    (orth : L ≤ dual (V ⊔ L)) (size : dim (V ⊔ L) = V.dim + D)
    (spare : 2 * (H + V.dim + D) + 10 ≤ Fintype.card I + W.dim) : Mixing H W Y (V ⊔ W.dual) (c * forgetting p 10 D) := by
  have le' := le_sup_left.trans le
  have F : Forgets W (frameSpan W Y V) (frameSpan W Y (V ⊔ L)) 10 D := by
    have := r.dim_frameSpan le; have := r.dim_frameSpan le'; have := le_room_frameSpan r flat le'
    refine ⟨inf_le_right, (disjoint_iff.2 flat).mono_right inf_le_right, inf_le_inf_right _ (sup_le_sup_left le_sup_left Y),
      fun x k => ?_, by omega, by omega, by omega, by omega⟩
    obtain ⟨mx, _, k, my⟩ := mem_frameSpan.1 k
    obtain ⟨v, mv, l, ml, rfl⟩ := Submodule.mem_sup.1 k
    obtain ⟨z, mz, ky⟩ := r.exists_frame_vector l
    refine Submodule.mem_sup.2 ⟨x - z, mem_frameSpan.2 ⟨sub_mem mx mz, v, mv, by convert sub_mem my ky using 1; abel⟩, z,
      fun x' k' => ?_, sub_add_cancel ..⟩
    obtain ⟨mx', v', mv', my'⟩ := mem_frameSpan.1 k'
    rw [r.frame_dot mx' mz (le mv') (le (Submodule.mem_sup_right ml)) my' ky, orth ml v' mv', neg_zero]
  refine m.step r le_sup_right (sup_le_sup_right le_sup_left _) (forgetting_pos 10 D).le fun φ ψ more less => ?_
  rw [Law.covariance_comm]
  exact (covariance_sq_le_modulo F base_le_frameSpan (r.base_le_dual_frameSpan le) (by omega) (less.of_fixes le')
    (more.of_frameSpan le)).trans_eq (by ring)

/-- The step from not seeing one frame vector to seeing it. -/
theorem Mixing.single (m : Mixing H W Y (V ⊔ line v ⊔ W.dual) c) (r : Regular H W Y) (flat : hull W = ⊥) (le : V ⊔ line v ≤ W)
    (flat' : hull V = ⊥) (orth : v ∈ V.dual) (vv : v ⬝ᵥ v ≠ 0) (spare : 2 * (H + V.dim) + 9 ≤ Fintype.card I + W.dim) :
    Mixing H W Y (V ⊔ W.dual) (c * 0.066) := by
  have le' := le_sup_left.trans le
  have mv := le (self_mem_sup_line V v)
  obtain ⟨w, mw, my⟩ := r.exists_frame_vector v
  obtain ⟨U, sub, apart, split⟩ : ∃ U : Code p I, U ≤ frameSpan W Y V ∧ Disjoint (base W Y) U ∧ base W Y ⊔ U = frameSpan W Y V :=
    Submodule.exists_disjoint_sup_eq base_le_frameSpan
  have beyond : U ≤ dual (W ⊔ base W Y) := by
    rw [dual_sup]; exact sub.trans (le_inf inf_le_right (le_dual_comm.1 (r.base_le_dual_frameSpan le')))
  have regular : hull U = ⊥ := bot_unique fun x k => by
    obtain ⟨mx, u, mu, ky⟩ := mem_frameSpan.1 (sub k.1)
    have all : x ∈ (frameSpan W Y V).dual := by rw [← split, dual_sup]; exact ⟨dual_le_dual le_sup_right (beyond k.1), k.2⟩
    obtain rfl : u = 0 := (Submodule.mem_bot _).1 (flat'.le ⟨mu, fun u' mu' => by
      obtain ⟨x', mx', ky'⟩ := r.exists_frame_vector u'
      exact neg_eq_zero.1 ((r.frame_dot mx' mx (le' mu') (le' mu) ky' ky).symm.trans (all x' (mem_frameSpan.2 ⟨mx', u', mu', ky'⟩)))⟩)
    exact apart.le_bot ⟨⟨by rwa [add_zero] at ky, mx⟩, k.1⟩
  have perp : w ∈ dual (W ⊔ frameSpan W Y V) := by
    rw [dual_sup]; refine ⟨mw, fun x k => ?_⟩
    obtain ⟨mx, u, mu, ky⟩ := mem_frameSpan.1 k
    rw [r.frame_dot mx mw (le' mu) mv ky my, orth u mu, neg_zero]
  have outside : w ∉ W ⊔ frameSpan W Y V := fun k => vv (neg_eq_zero.1 ((r.frame_dot mw mw mv mv my my).symm.trans (perp w k)))
  have larger : frameSpan W Y V ⊔ line w = frameSpan W Y (V ⊔ line v) := eq_of_dim_le
    (sup_le (inf_le_inf_right _ (sup_le_sup_left le_sup_left Y)) (line_le.2 (mem_frameSpan.2 ⟨mw, v, self_mem_sup_line V v, my⟩))) (by
      rw [dim_sup_line (mt Submodule.mem_sup_right outside)]
      have := r.dim_frameSpan le; have := r.dim_frameSpan le'; have := dim_sup_line_le V v; omega)
  have whole : W ⊔ base W Y ⊔ U = W ⊔ frameSpan W Y V := by rw [sup_assoc, split]
  refine m.step r le_sup_right (sup_le_sup_right le_sup_left _) (by norm_num) fun φ ψ more less => ?_
  rw [Law.covariance_comm]
  refine (covariance_sq_le_variance (U := U) (by rw [whole]; exact less.of_fixes le')
    (Extends.variance_le (w := w) (by rw [whole]; exact ⟨perp, outside⟩) beyond
      ((disjoint_iff.2 regular).mono_right (le_dual_comm.1 beyond)).symm regular
      (by rw [whole]; have := le_room_frameSpan r flat le'; omega) fun g s a b e => more.of_frameSpan le g s a b ?_)).trans_eq (by ring)
  rw [← larger, ← split, sup_assoc, smul_sup, e, b.smul_of_le le_sup_right]

/-- What is left of the variance of a function that does not see `s` of the frame vectors. -/
def unseen (p s : ℕ) : ℝ := 1.22 * 0.066 ^ (s % 2) / p ^ (s / 2 * 2)

/-- The second bound, for a function that does not see `s` of the frame vectors. -/
theorem mixing_unseen {A B : Finset I} {s : ℕ} (r : Regular H (space p B) Y) (sub : A ⊆ B) (size : #B = #A + s) (nine : 9 ≤ #A)
    (large : #B + 5 ≤ H) (spare : 2 * H + #B + 10 ≤ Fintype.card I) :
    Mixing H (space p B) Y (space p A ⊔ (space p B).dual) (unseen p s) := by
  classical
  have flat : hull (space p B) = ⊥ := disjoint_space_dual B
  have even {A : Finset I} {D : ℕ} (sub : A ⊆ B) (size : #B = #A + 2 * D) (nine : 9 ≤ #A) :
      Mixing H (space p B) Y (space p A ⊔ (space p B).dual) (1.22 / p ^ (D * 2)) := by
    obtain ⟨L, l, inside⟩ := exists_selfOrthogonal_le (p := p) D (B \ A) (by have := le_card_sdiff A B; omega)
    have le := inside.trans (space_mono sdiff_subset)
    have perp : L ≤ (space p A).dual := by rw [dual_space]; exact inside.trans (space_mono fun i m => mem_compl.2 (mem_sdiff.1 m).2)
    have orth : L ≤ dual (space p A ⊔ L) := by rw [dual_sup]; exact le_inf perp l.1
    have d := dim_sup (space p A) L
    rw [show space p A ⊓ L = ⊥ from bot_unique ((inf_le_inf_left _ perp).trans (disjoint_space_dual A).le), dim_bot, l.2] at d
    have := dim_space (p := p) A; have := dim_space (p := p) B
    refine (((mixing_sums (j := #A) r flat le l (by omega) (by omega) (by omega) (by omega)).mono
      (sup_le (le_dual_comm.1 orth) (dual_le_dual le)) le_rfl).pairs r flat (sup_le (space_mono sub) le) orth d (by omega)).mono le_rfl ?_
    have q := p_pos (p := p)
    rw [forgetting, forgetting, div_mul_div_comm, pow_mul, sq]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have : (1.2 : ℝ) / 6 ^ (#A - 2) ≤ 1.2 / 6 ^ 7 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_right₀ (by norm_num) (by omega))
    rw [show 10 - 2 = 8 from rfl]; linarith only [this]
  rcases Nat.mod_two_eq_zero_or_one s with e | e <;> rw [unseen, e]
  · exact (even (D := s / 2) sub (by omega) nine).mono le_rfl (by simp)
  obtain ⟨i, mi, n⟩ := exists_mem_notMem_of_card_lt_card (s := A) (t := B) (by omega)
  have := card_insert_of_notMem n
  have m := even (D := s / 2) (insert_subset mi sub) (by omega) (by omega)
  have le := space_mono (p := p) (insert_subset mi sub)
  rw [space_insert] at m le
  exact (m.single r flat le (disjoint_space_dual A) (by rw [dual_space]; exact single_mem_space (mem_compl.2 n) 1) (by simp)
    (by rw [dim_space, dim_space]; omega)).mono le_rfl (le_of_eq (by ring))

end

variable [Coordinates I] [Coordinates J]

/-- A function that reads `q` marked pairs only through their sums keeps about `p ^ (-q)` of its variance. -/
theorem mixes_of_sums {B : Finset I} {pair : Fin q × Bool ↪ I} {Δ : Code p I → ℝ} (marked : ∀ k, pair k ∈ B)
    (size : B.card = j + 2 * q) (two : 2 ≤ j) (nine : 9 ≤ B.card) (large : B.card + 65 ≤ H) (reads : ReadsSums pair Δ) :
    Mixes H (space p B) Δ (forgetting p j q) := fun Y r χ => by
  obtain ⟨G, row⟩ : ∃ G : Matrix (Fin q) I (ZMod p), ∀ k, G k = Pi.single (pair (k, false)) 1 + Pi.single (pair (k, true)) ι :=
    ⟨_, fun _ => rfl⟩
  have perp (x : I → ZMod p) : x ∈ (ofGenerator G).dual ↔ ∀ k, x (pair (k, false)) + ι * x (pair (k, true)) = 0 := by
    rw [ofGenerator, mem_dual_span, Set.forall_mem_range]; simp [row]
  have kept (U : Code p I) : keptBy pair U = U ⊓ (ofGenerator G).dual := congrArg (U ⊓ ·) <| by
    ext x; rw [perp, LinearMap.mem_ker, funext_iff]; rfl
  have := dim_space (p := p) B
  exact (mixing_sums (L := ofGenerator G) (D := q) r (disjoint_space_dual B)
    (ofGenerator_le.2 fun k => row k ▸ add_mem (single_mem_space (marked _) _) (single_mem_space (marked _) _))
    ⟨ofGenerator_le.2 fun k => (perp _).2 fun l => by by_cases e : l = k <;> simp [row, e, Modulus.ι_mul_ι],
      (dim_ofGenerator fun x e => funext fun k => by
        simpa [Matrix.vecMul, dotProduct, row, Pi.single_apply] using congrFun e (pair (k, false))).trans (Fintype.card_fin q)⟩
    two (by omega) (by omega) (by omega)).2 _ fun U V e => congrArg χ (reads U V (by rw [kept, kept, e]))

/-- A function that does not see the marked coordinates `J` at all keeps about `p ^ (-|J|)` of its variance. -/
theorem mixes_of_shortened {A : Finset I} (nine : 9 ≤ A.card) (large : Fintype.card J + A.card + 65 ≤ H)
    (spare : 2 * H + A.card + 10 ≤ Fintype.card I) (Δ : Code p I → ℝ) :
    Mixes H (space p (univ.disjSum A)) (fun Y : Code p (J ⊕ I) => Δ (shortened Y)) (unseen p (Fintype.card J)) := fun Y r χ =>
  (mixing_unseen (A := (∅ : Finset J).disjSum A) r (disjSum_mono (empty_subset _) le_rfl) (by simp; omega) (by simpa using nine)
    (by simp; omega) (by simp; omega)).2 _ fun U V e => congrArg (χ ∘ Δ) <| by
      ext x
      have m : Sum.elim (0 : J → ZMod p) x ∈ space p ((∅ : Finset J).disjSum A) ⊔ (space p ((univ : Finset J).disjSum A)).dual := by
        rw [dual_space]
        refine Submodule.mem_sup.2 ⟨Sum.elim 0 fun i => if i ∈ A then x i else 0, mem_space.2 ?_, _, mem_space.2 ?_, add_sub_cancel ..⟩ <;>
          rintro (j | i) <;> simp +contextual
      rw [mem_shortened, mem_shortened]
      exact ⟨fun k => (e.le ⟨k, m⟩).1, fun k => (e.ge ⟨k, m⟩).1⟩

end EKEX.Masks
