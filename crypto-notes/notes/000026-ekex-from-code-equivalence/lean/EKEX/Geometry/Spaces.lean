import EKEX.Basic
import Shared.Algebra.Codes.Dual
import Shared.LinearAlgebra.Subspaces

/-! # Lines, coordinate spaces, duals and the rank of the dot product -/

noncomputable section
namespace EKEX.Geometry
open Finset LinearCode
variable {p : ℕ} [Modulus p] {I : Type} {h : ℕ} {W X Y : Code p I} {A B : Finset I} {x y : I → ZMod p}

theorem p_large : (37 : ℝ) ≤ p := by exact_mod_cast Modulus.large
theorem p_pos : (0 : ℝ) < p := by linarith [p_large (p := p)]
theorem p_pow_le {a b : ℕ} (le : a ≤ b) : (p : ℝ) ^ a ≤ p ^ b := pow_le_pow_right₀ (by linarith [p_large (p := p)]) le

/-- The probability that we allow for each event on which a random code has an unexpected rank. -/
def negligible : ℝ := 1 / 2 ^ 250

theorem negligible_pos : 0 < negligible := by unfold negligible; positivity

theorem p_pow_div_le {a b k : ℕ} (le : a + k ≤ b) : (p : ℝ) ^ a / p ^ b ≤ 1 / 37 ^ k := by
  have := p_pos (p := p)
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  refine le_trans ?_ (p_pow_le le)
  rw [pow_add]; gcongr; exact p_large

/-! ## Lines and coordinate spaces -/

/-- The multiples of `x`. -/
def line (x : I → ZMod p) : Code p I := ZMod p ∙ x

theorem mem_line : y ∈ line x ↔ ∃ c : ZMod p, c • x = y := Submodule.mem_span_singleton
theorem line_le : line x ≤ X ↔ x ∈ X := Submodule.span_singleton_le_iff_mem _ _
theorem self_mem_line (x : I → ZMod p) : x ∈ line x := Submodule.mem_span_singleton_self x
theorem self_mem_sup_line (W : Code p I) (x : I → ZMod p) : x ∈ W ⊔ line x := line_le.1 le_sup_right

theorem mem_sup_line : y ∈ W ⊔ line x ↔ ∃ c : ZMod p, y - c • x ∈ W := by
  refine ⟨fun m => ?_, fun ⟨c, m⟩ => Submodule.mem_sup.2 ⟨_, m, _, mem_line.2 ⟨c, rfl⟩, sub_add_cancel ..⟩⟩
  obtain ⟨w, hw, _, l, rfl⟩ := Submodule.mem_sup.1 m
  obtain ⟨c, rfl⟩ := mem_line.1 l
  exact ⟨c, by rwa [add_sub_cancel_right]⟩

section
variable [Finite I] {i : I}

variable (p) in
/-- The vectors that vanish outside `B`. -/
def space (B : Finset I) : Code p I := Pi.spanSubset (ZMod p) (B : Set I)

theorem mem_space : x ∈ space p B ↔ ∀ i, i ∉ B → x i = 0 := Pi.mem_spanSubset_iff
theorem space_mono (h : A ⊆ B) : space p A ≤ space p B := Submodule.span_mono (Set.image_mono h)

@[simp] theorem space_univ [Fintype I] : space p (univ : Finset I) = ⊤ := by ext; simp [mem_space]
@[simp] theorem space_empty : space p (∅ : Finset I) = ⊥ := by simp [space, Pi.spanSubset]

variable [DecidableEq I]

theorem single_mem_space (h : i ∈ B) (c : ZMod p) : Pi.single i c ∈ space p B :=
  mem_space.2 fun _ k => Pi.single_eq_of_ne (by rintro rfl; exact k h) _

theorem single_notMem_space (h : i ∉ B) : Pi.single i 1 ∉ space p B := fun k => by simpa using mem_space.1 k i h

theorem space_insert (i : I) (B : Finset I) : space p (insert i B) = space p B ⊔ line (Pi.single i 1) := by
  rw [space, Pi.spanSubset, coe_insert, Set.image_insert_eq, Submodule.span_insert, Pi.basisFun_apply, sup_comm]; rfl

end

/-! ## Dimensions and duals -/

theorem dim_bot : dim (⊥ : Code p I) = 0 := finrank_bot ..

variable [Fintype I]

theorem dim_mono (le : X ≤ Y) : X.dim ≤ Y.dim := Submodule.finrank_mono le
theorem eq_of_dim_le (le : X ≤ Y) (d : Y.dim ≤ X.dim) : X = Y := Submodule.eq_of_le_of_finrank_le le d
theorem eq_bot_of_dim (d : X.dim = 0) : X = ⊥ := Submodule.finrank_eq_zero.1 d
theorem dim_lt (le : X ≤ Y) (m : x ∈ Y) (n : x ∉ X) : X.dim < Y.dim := not_le.1 fun d => n (eq_of_dim_le le d ▸ m)

theorem exists_of_dim_lt (d : X.dim < Y.dim) : ∃ x ∈ Y, x ∉ X := SetLike.not_le_iff_exists.1 (mt dim_mono d.not_ge)

theorem dim_sup (X Y : Code p I) : dim (X ⊔ Y) + dim (X ⊓ Y) = X.dim + Y.dim := Submodule.finrank_sup_add_finrank_inf_eq X Y
theorem dim_sup_line (n : x ∉ X) : dim (X ⊔ line x) = X.dim + 1 := Submodule.finrank_sup_span_singleton n

theorem dim_sup_line_le (X : Code p I) (x : I → ZMod p) : dim (X ⊔ line x) ≤ X.dim + 1 := by
  by_cases m : x ∈ X
  · rw [sup_eq_left.2 (line_le.2 m)]; omega
  · exact (dim_sup_line m).le

theorem dim_line (n : x ≠ 0) : (line x).dim = 1 := finrank_span_singleton n

theorem exists_dim_eq (le : X ≤ Y) (lo : X.dim ≤ h) (hi : h ≤ Y.dim) : ∃ U : Code p I, X ≤ U ∧ U ≤ Y ∧ U.dim = h :=
  Submodule.exists_between_finrank_eq le lo hi

theorem dim_space (B : Finset I) : (space p B).dim = #B := Pi.dim_spanSubset.trans (Set.ncard_coe_finset B)

theorem dot_flip (h : x ⬝ᵥ y = 0) : y ⬝ᵥ x = 0 := (dotProduct_comm _ _).trans h
theorem dual_dot (m : x ∈ X.dual) (k : y ∈ X) : x ⬝ᵥ y = 0 := dot_flip (m y k)
theorem mem_dual_line : y ∈ (line x).dual ↔ x ⬝ᵥ y = 0 := by rw [line, mem_dual_span]; simp

theorem mem_dual_sup_line : y ∈ dual (W ⊔ line x) ↔ y ∈ W.dual ∧ x ⬝ᵥ y = 0 := by
  rw [dual_sup, Submodule.mem_inf, mem_dual_line]

theorem exists_dot (n : x ∉ W) : ∃ w ∈ W.dual, x ⬝ᵥ w ≠ 0 := by
  by_contra k
  exact n (mem_iff_forall_dual.2 fun w m => dot_flip (not_not.1 fun e => k ⟨w, m, e⟩))

/-- The two kernels of the pairing between `X` and `Y`. -/
theorem dim_inf_dual (X Y : Code p I) : dim (X ⊓ Y.dual) + Y.dim = dim (Y ⊓ X.dual) + X.dim := by
  have a := dim_add_dim_dual (Y ⊔ X.dual)
  rw [dual_sup, dual_dual, inf_comm] at a
  have := dim_sup Y X.dual; have := dim_add_dim_dual X
  omega

theorem dual_space [DecidableEq I] (B : Finset I) : (space p B).dual = space p Bᶜ := by
  ext x
  rw [mem_space, space, Pi.spanSubset, mem_dual_span]
  simp

theorem disjoint_space_dual (B : Finset I) : space p B ⊓ (space p B).dual = ⊥ := by
  classical
  rw [dual_space]
  exact bot_unique fun x m => (Submodule.mem_bot _).2 (funext fun i =>
    if a : i ∈ B then mem_space.1 m.2 i (by simpa using a) else mem_space.1 m.1 i a)

/-! ## Self-orthogonal codes -/

theorem orth_mono (o : Y ≤ Y.dual) (le : X ≤ Y) : X ≤ X.dual := (le.trans o).trans (dual_le_dual le)

theorem orth_sup (a : X ≤ X.dual) (b : Y ≤ Y.dual) (o : X ≤ Y.dual) : X ⊔ Y ≤ dual (X ⊔ Y) := by
  rw [dual_sup]; exact sup_le (le_inf a o) (le_inf (le_dual_comm.1 o) b)

theorem orth_line (e : x ⬝ᵥ x = 0) : line x ≤ (line x).dual := line_le.2 (mem_dual_line.2 e)

theorem _root_.EKEX.SelfOrthogonal.two_mul_le (s : SelfOrthogonal h X) : 2 * h ≤ Fintype.card I := by
  have := dim_add_dim_dual X; have := dim_mono s.1; have := s.2; omega

theorem _root_.EKEX.SelfOrthogonal.sup_line (s : SelfOrthogonal h X) (m : x ∈ X.dual) (e : x ⬝ᵥ x = 0) (n : x ∉ X) :
    SelfOrthogonal (h + 1) (X ⊔ line x) :=
  ⟨orth_sup s.1 (orth_line e) (le_dual_comm.1 (line_le.2 m)), by rw [dim_sup_line n, s.2]⟩

theorem exists_selfOrthogonal_le : ∀ (h : ℕ) (B : Finset I), 2 * h ≤ #B → ∃ X : Code p I, SelfOrthogonal h X ∧ X ≤ space p B
  | 0, _, _ => ⟨⊥, ⟨bot_le, dim_bot⟩, bot_le⟩
  | h + 1, B, d => by
    classical
    obtain ⟨a, ha⟩ := card_pos.1 (show 0 < #B by omega)
    have c := card_erase_of_mem ha
    obtain ⟨b, hb⟩ := card_pos.1 (show 0 < #(B.erase a) by omega)
    obtain ⟨X, s, le⟩ := exists_selfOrthogonal_le h ((B.erase a).erase b) (by rw [card_erase_of_mem hb]; omega)
    obtain ⟨ne, hb⟩ := mem_erase.1 hb
    let z : I → ZMod p := Pi.single a 1 + Pi.single b ι
    have dot (v : I → ZMod p) : v ⬝ᵥ z = v a + v b * ι := by simp [z, dotProduct_add]
    have za : z a = 1 := by simp [z, ne.symm]
    have zb : z b = ι := by simp [z, ne]
    refine ⟨_, s.sup_line (x := z) (fun v m => ?_) ?_ fun m => one_ne_zero (za.symm.trans (mem_space.1 (le m) a (by simp))),
      sup_le (le.trans (space_mono ((erase_subset _ _).trans (erase_subset _ _))))
        (line_le.2 (add_mem (single_mem_space ha _) (single_mem_space hb _)))⟩
    · rw [dot, mem_space.1 (le m) a (by simp), mem_space.1 (le m) b (by simp)]; ring
    · rw [dot, za, zb, Modulus.ι_mul_ι]; ring

theorem exists_selfOrthogonal (d : 2 * h ≤ Fintype.card I) : ∃ X : Code p I, SelfOrthogonal h X :=
  (exists_selfOrthogonal_le h univ d).imp fun _ k => k.1

/-! ## The rank of the dot product -/

/-- The codewords that are orthogonal to the whole code. -/
def hull (X : Code p I) : Code p I := X ⊓ X.dual

/-- The rank of the dot product on the dual of `W`: the room that is left for isometries that fix `W`. -/
def room (W : Code p I) : ℕ := W.dual.dim - (hull W).dim

theorem room_add (W : Code p I) : room W + W.dim + (hull W).dim = Fintype.card I := by
  have := dim_add_dim_dual W; have : (hull W).dim ≤ W.dual.dim := dim_mono inf_le_right
  unfold room; omega

theorem le_room (W : Code p I) : Fintype.card I ≤ room W + 2 * W.dim := by
  have := room_add W; have : (hull W).dim ≤ W.dim := dim_mono inf_le_left
  omega

theorem room_space (B : Finset I) : room (space p B) + #B = Fintype.card I := by
  have := room_add (space p B)
  rwa [hull, disjoint_space_dual, dim_bot, dim_space] at this

theorem hull_sup (o : X ≤ Y.dual) : hull (X ⊔ Y) = hull X ⊔ hull Y := by
  rw [hull, dual_sup, inf_comm X.dual, ← inf_assoc, sup_inf_assoc_of_le _ o, sup_comm X,
    sup_inf_assoc_of_le _ (inf_le_left.trans (le_dual_comm.1 o)), sup_comm]; rfl

/-- An orthogonal vector takes two dimensions of room if it is isotropic, and one otherwise. -/
theorem room_sup_line (m : x ∈ W.dual) (n : x ∉ W) : room (W ⊔ line x) + (if x ⬝ᵥ x = 0 then 2 else 1) = room W := by
  have a := room_add W
  have b := room_add (W ⊔ line x)
  rw [dim_sup_line n, hull_sup (le_dual_comm.1 (line_le.2 m))] at b
  split
  · next e =>
    rw [show hull (line x) = line x from inf_eq_left.2 (orth_line e), dim_sup_line (X := hull W) fun k => n k.1] at b; omega
  · next e =>
    have : hull (line x) = ⊥ := bot_unique fun y k => by
      obtain ⟨c, rfl⟩ := mem_line.1 k.1
      have z := mem_dual_line.1 k.2
      rw [dotProduct_smul, smul_eq_mul] at z
      simp [(mul_eq_zero.1 z).resolve_right e]
    rw [this, sup_bot_eq] at b; omega

end EKEX.Geometry
