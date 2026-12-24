import EKEX.Geometry.Forgetting
import EKEX.Geometry.Containment
import Shared.Probability.MarkovChain

/-! # From one code to many with the same parity check

Let `z` be an unknown parity check of a code. We drop a few random dimensions and add a few random isotropic vectors. With some
luck `z` checks all of them but the last, and then the result is nearly as good as a new random code: each step divides by `p`
the variance that is due to the code with which we started. -/

noncomputable section
namespace EKEX.Ends
open Geometry Finset LinearCode Classical
variable {p : ℕ} [Modulus p] {I : Type} [Fintype I] {a b d t : ℕ} {z : I → ZMod p} {X Y : Code p I} {q q' c c' : ℝ}
  {P Q R : Code p I → Prop} {κ κ' : Code p I → Law (Code p I)}

/-- `z` is a parity check of the self-orthogonal code `X`, and not a codeword. -/
def Checked (z : I → ZMod p) (a : ℕ) (X : Code p I) : Prop := SelfOrthogonal a X ∧ z ∈ X.dual ∧ z ∉ X

/-- `z` has a nonzero syndrome. -/
def Unchecked (z : I → ZMod p) (a : ℕ) (X : Code p I) : Prop := SelfOrthogonal a X ∧ Detects X (line z)

omit [Fintype I] in
theorem inf_line (n : z ∉ X) : X ⊓ line z = ⊥ := (Submodule.disjoint_span_singleton_of_notMem n).eq_bot

/-- The codes with the property `P` form one orbit of the isometries that fix `z`. -/
def IsOrbit (z : I → ZMod p) (P : Code p I → Prop) : Prop := ∀ X, P X → ∀ Y, P Y ↔ ∃ g, Fixes (line z) g ∧ g • X = Y

theorem isOrbit_checked (z : I → ZMod p) (a : ℕ) : IsOrbit z (Checked z a) := fun X x Y =>
  ⟨fun y => witt_code x.1 y.1 (by rw [sup_eq_right.2 (le_dual_comm.1 (line_le.2 x.2.1)), sup_eq_right.2 (le_dual_comm.1 (line_le.2 y.2.1))])
    (by rw [inf_line x.2.2, inf_line y.2.2]), fun ⟨g, k, e⟩ => by
      rwa [← e, Checked, selfOrthogonal_smul, ← smul_dual, Geometry.mem_smul, Geometry.mem_smul, k.inv z (self_mem_line z)]⟩

theorem isOrbit_unchecked (z : I → ZMod p) (a : ℕ) : IsOrbit z (Unchecked z a) := fun _ x _ =>
  ⟨fun y => witt_of_detects x.1 y.1 x.2 y.2, fun ⟨_, k, e⟩ => e ▸ ⟨selfOrthogonal_smul.2 x.1, x.2.smul k⟩⟩

/-- With probability `q`, the step `κ` leads from a uniform code in `P` to a uniform code in `Q`. The first code accounts for at
most a share `c` of the variance of any function of the second. -/
structure Smooths (κ : Code p I → Law (Code p I)) (P Q : Code p I → Prop) (q c : ℝ) : Prop where
  chance : 0 ≤ q
  share : 0 ≤ c
  mean : ∀ ψ : Code p I → ℝ, (∀ Y, 0 ≤ ψ Y) → ∃ φ : Code p I → ℝ, (∀ X, 0 ≤ φ X) ∧
    (∀ X, P X → q * φ X ≤ (κ X).ex fun Y => if Q Y then ψ Y else 0) ∧
    (uniformOn P).ex φ = (uniformOn Q).ex ψ ∧ (uniformOn P).variance φ ≤ c * (uniformOn Q).variance ψ

theorem Smooths.pure : Smooths Law.pure P P 1 1 :=
  ⟨zero_le_one, zero_le_one, fun ψ h => ⟨ψ, h, fun X k => by simp [k], rfl, (one_mul _).ge⟩⟩

theorem Smooths.bind (s : Smooths κ P Q q c) (s' : Smooths κ' Q R q' c') : Smooths (fun X => (κ X).bind κ') P R (q * q') (c * c') := by
  refine ⟨mul_nonneg s.chance s'.chance, mul_nonneg s.share s'.share, fun ψ h => ?_⟩
  obtain ⟨φ', h', le', mean', var'⟩ := s'.mean ψ h
  obtain ⟨φ, h'', le, mean, var⟩ := s.mean φ' h'
  refine ⟨φ, h'', fun X k => ?_, mean.trans mean', var.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left var' s.share)⟩
  rw [mul_comm q, mul_assoc]
  refine (mul_le_mul_of_nonneg_left (le X k) s'.chance).trans ?_
  rw [← Law.ex_const_mul, Law.ex_bind]
  refine Law.ex_mono _ fun Y => ?_
  split
  · next m => exact le' Y m
  · rw [mul_zero]; exact Law.ex_nonneg _ _ fun Z => ite_nonneg (h Z) le_rfl

/-- For a step that commutes with isometries, it is enough to bound the correlation of two codes under a random isometry that fixes `z`. -/
theorem smooths_of_equivariant (op : IsOrbit z P) (oq : IsOrbit z Q) (ex : ∃ X, P X) (q0 : 0 < q) (c0 : 0 ≤ c)
    (equi : ∀ (g : Isom p I) X, κ (g • X) = (κ X).map (g • ·)) (likely : ∀ X, P X → q ≤ (κ X).pr Q)
    (weak : ∀ X, P X → ∀ Y ∈ (κ X).support, Q Y → ∀ φ ψ : Code p I → ℝ,
      (fixing (line z)).covariance (fun g => φ (g • X)) (fun g => ψ (g • Y)) ^ 2 ≤
        ((fixing (line z)).variance fun g => φ (g • X)) * (c * (fixing (line z)).variance fun g => ψ (g • Y))) : Smooths κ P Q q c := by
  refine ⟨q0.le, c0, fun ψ h => ?_⟩
  obtain ⟨X, x⟩ := ex
  let φ (X : Code p I) : ℝ := ((κ X).cond Q).ex ψ
  have after (Y) (m : Y ∈ ((κ X).cond Q).support) := (Law.mem_support_cond (q0.trans_le (likely X x))).1 m
  have moved (g) (k : Fixes (line z) g) : φ (g • X) = ((κ X).cond Q).ex fun Y => ψ (g • Y) := by
    have : (fun Y => Q (g • Y)) = Q := funext fun Y => propext
      ⟨fun y => (oq _ y Y).2 ⟨g⁻¹, k.inv, inv_smul_smul ..⟩, fun y => (oq Y y _).2 ⟨g, k, rfl⟩⟩
    simp only [φ, equi, Law.cond_map, this, Law.ex_map]
  have mean : (uniformOn P).ex φ = (uniformOn Q).ex ψ := by
    rw [← fixing_orbit (op X x), Law.ex_map, fixing_congr moved, Law.ex_comm]
    exact (Law.ex_congr_support _ fun Y m => by rw [← fixing_orbit (oq Y (after Y m).2), Law.ex_map]).trans (Law.ex_const _ _)
  refine ⟨φ, fun _ => Law.ex_nonneg _ _ h, fun X x => (mul_le_mul_of_nonneg_right (likely X x) (Law.ex_nonneg _ _ h)).trans_eq
    (Law.pr_mul_ex_cond ..), mean, ?_⟩
  have e : (uniformOn P).variance φ = ((κ X).cond Q).ex fun Y =>
      (fixing (line z)).ex fun g => (φ (g • X) - (uniformOn P).ex φ) * (ψ (g • Y) - (uniformOn Q).ex ψ) := by
    rw [Law.ex_comm, Law.variance, mean, ← fixing_orbit (op X x), Law.ex_map]
    exact fixing_congr fun g k => by rw [Law.ex_const_mul, Law.ex_sub, Law.ex_const, ← moved g k, sq]
  have b : (uniformOn P).variance φ ^ 2 ≤ (uniformOn P).variance φ * (c * (uniformOn Q).variance ψ) :=
    (congrArg (· ^ 2) e).trans_le <| (Law.ex_sq_le ..).trans <| Law.ex_le_const_support _ fun Y m => by
      rw [← fixing_orbit (op X x), ← fixing_orbit (oq Y (after Y m).2)]; exact weak X x Y (after Y m).1 (after Y m).2 φ ψ
  rcases ((uniformOn P).variance_nonneg φ).eq_or_lt with zero | pos
  · exact zero.ge.trans (mul_nonneg c0 (Law.variance_nonneg ..))
  · exact le_of_mul_le_mul_left (by rwa [sq] at b) pos

/-! ## The two steps -/

/-- Drop a random dimension. -/
def down (X : Code p I) : Law (Code p I) := law fun y : I → ZMod p => X ⊓ (line y).dual

/-- An isotropic vector that is orthogonal to `X`. Codes of rate near one half do not occur, and for them nothing is asked. -/
def Addable (X : Code p I) (x : I → ZMod p) : Prop := x ∈ X.dual ∧ (2 * X.dim + 140 ≤ Fintype.card I → x ⬝ᵥ x = 0)

/-- Add a random isotropic vector. -/
def up (X : Code p I) : Law (Code p I) := (uniformOn (Addable X)).map fun x => X ⊔ line x

theorem exists_addable (X : Code p I) : ∃ x, Addable X x := ⟨0, zero_mem _, by simp⟩

theorem down_smul (g : Isom p I) (X : Code p I) : down (g • X) = (down X).map (g • ·) := by
  rw [down, ← law_equiv (MulAction.toPerm g), down, law_map]
  exact law_congr fun y => by rw [smul_inf, smul_dual, smul_line]; rfl

theorem up_smul (g : Isom p I) (X : Code p I) : up (g • X) = (up X).map (g • ·) := by
  rw [up, ← map_uniformOn_equiv (R := Addable (g • X)) (exists_addable X) (MulAction.toPerm g) fun x =>
    show Addable (g • X) (g • x) ↔ _ by rw [Addable, ← smul_dual, Geometry.smul_mem_smul, dim_smul, dot_smul]; rfl, up, Law.map_map, Law.map_map]
  exact Law.map_congr _ fun x => by rw [smul_sup, smul_line]; rfl

theorem num_isotropic (long : 2 * X.dim + 130 ≤ Fintype.card I) :
    0.9999 * ((p : ℝ) ^ X.dual.dim / p) ≤ (num fun x => x ∈ X.dual ∧ x ⬝ᵥ x = 0 ∧ x ∉ X) ∧
      (num fun x => x ∈ X.dual ∧ x ⬝ᵥ x = 0) ≤ 1.0001 * ((p : ℝ) ^ X.dual.dim / p) := by
  have q := p_pos (p := p); have := dim_add_dim_dual X
  have a := abs_le.1 (abs_num_norm_outside_le (le_refl X) long 0 0)
  simp only [sub_zero] at a
  have b : (p : ℝ) ^ X.dim ≤ tiny * (p ^ X.dual.dim / p) := by
    rw [← mul_div_assoc, le_div_iff₀ q, ← pow_succ]; exact p_pow_le_tiny (by omega)
  have c := num_le_add (P := fun x => x ∈ X.dual ∧ x ⬝ᵥ x = 0) (Q := (· ∈ X)) (E := fun x => x ∈ X.dual ∧ x ⬝ᵥ x = 0 ∧ x ∉ X)
    fun _ k n => ⟨k.1, k.2, n⟩
  rw [num_mem] at c
  have M : (0 : ℝ) ≤ p ^ X.dual.dim / p := by positivity
  constructor <;> linarith [a.1, a.2, mul_le_mul_of_nonneg_right tiny_le M]

/-- A parity check survives a new codeword about once in `p` times. -/
theorem Checked.pr_up (x : Checked z a X) (long : 2 * a + 140 ≤ Fintype.card I) :
    0.999 / p ≤ (up X).pr (Checked z (a + 1)) ∧ 0.972 ≤ (up X).pr (Unchecked z (a + 1)) := by
  have q := p_large (p := p); have d := x.1.2; have d' := dim_sup_line x.2.2
  have same (y) : Addable X y ↔ y ∈ X.dual ∧ y ⬝ᵥ y = 0 := and_congr_right fun _ => imp_iff_right (by omega)
  have all := num_isotropic (X := X) (by omega)
  have some := num_isotropic (X := X ⊔ line z) (by omega)
  rw [show (p : ℝ) ^ (dual (X ⊔ line z)).dim = p ^ X.dual.dim / p by
    rw [eq_div_iff (by linarith), ← pow_succ]; congr 1; have := dim_add_dim_dual X; have := dim_add_dim_dual (X ⊔ line z); omega] at some
  have M : (0 : ℝ) < p ^ X.dual.dim / p := by positivity
  generalize (p : ℝ) ^ X.dual.dim / p = m at *
  simp only [up, Law.pr_map, pr_uniformOn (exists_addable X), le_div_iff₀ (num_pos (exists_addable X))]
  rw [num_congr same]
  constructor
  · refine le_trans ?_ (some.1.trans (num_mono fun y ⟨k, yy, n⟩ => ?_))
    · rw [div_mul_eq_mul_div, ← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith [all.2]) (by linarith)
    obtain ⟨k, zy⟩ := mem_dual_sup_line.1 k
    exact ⟨(same y).2 ⟨k, yy⟩, x.1.sup_line k yy (mt Submodule.mem_sup_left n), mem_dual_sup_line.2 ⟨x.2.1, dot_flip zy⟩,
      fun l => n (parallel_symm l x.2.2)⟩
  · have split := num_le_add (P := fun y => y ∈ X.dual ∧ y ⬝ᵥ y = 0) (Q := fun y => y ∈ dual (X ⊔ line z) ∧ y ⬝ᵥ y = 0)
      (E := fun y => Addable X y ∧ Unchecked z (a + 1) (X ⊔ line y)) fun y k n => by
        have zy : z ⬝ᵥ y ≠ 0 := fun e => n ⟨mem_dual_sup_line.2 ⟨k.1, e⟩, k.2⟩
        exact ⟨(same y).2 k, x.1.sup_line k.1 k.2 fun l => zy (dual_dot x.2.1 l),
          (inf_comm ..).trans (inf_line fun l => zy (dot_flip (mem_dual_sup_line.1 l).2))⟩
    have lo := all.1.trans (num_mono (Q := fun y => y ∈ X.dual ∧ y ⬝ᵥ y = 0) fun _ k => ⟨k.1, k.2.1⟩)
    linarith [some.2, div_le_div_of_nonneg_left M.le (by norm_num) q]

theorem exists_checked (n : z ≠ 0) (long : 2 * a + 138 ≤ Fintype.card I) : ∃ X, Checked z a X := by
  induction a with
  | zero => exact ⟨⊥, ⟨bot_le, dim_bot⟩, by simp, by simpa using n⟩
  | succ a ih =>
    obtain ⟨X, x⟩ := ih (by omega)
    exact Law.exists_of_pr_pos _ ((div_pos (by norm_num) p_pos).trans_le (x.pr_up (by omega)).1)

theorem Checked.forgets (x : Checked z a X) (y : Checked z (a + 1) Y) (le : X ≤ Y) (long : 2 * a + 140 ≤ Fintype.card I) :
    Forgets (line z) X Y 10 1 :=
  ⟨le_dual_comm.1 (line_le.2 y.2.1), (disjoint_iff.2 (inf_line y.2.2)).symm, le, y.1.1.trans le_sup_right, by rw [x.1.2, y.1.2],
    by omega, by have := le_room (X ⊔ line z); have := dim_sup_line x.2.2; have := x.1.2; rw [sup_comm]; omega, by omega⟩

theorem smooths_up (n : z ≠ 0) (long : 2 * a + 140 ≤ Fintype.card I) :
    Smooths up (Checked z a) (Checked z (a + 1)) (0.999 / p) (forgetting p 10 1) :=
  smooths_of_equivariant (isOrbit_checked z _) (isOrbit_checked z _) (exists_checked n (by omega)) (div_pos (by norm_num) p_pos)
    (forgetting_pos ..).le up_smul (fun _ x => (x.pr_up long).1) fun X x Y m y φ ψ =>
      (x.forgets y (by obtain ⟨_, _, rfl⟩ := Law.mem_support_map.1 m; exact le_sup_left) long).covariance_sq_le
        (fun g s _ k => by rw [mul_smul, k.smul_of_le le_sup_right]) fun g s _ _ e => by rw [mul_smul, e]

theorem smooths_last (n : z ≠ 0) (long : 2 * a + 140 ≤ Fintype.card I) : Smooths up (Checked z a) (Unchecked z (a + 1)) 0.972 1 :=
  smooths_of_equivariant (isOrbit_checked z _) (isOrbit_unchecked z _) (exists_checked n (by omega)) (by norm_num) zero_le_one up_smul
    (fun _ x => (x.pr_up long).2) fun _ _ _ _ _ _ _ => by rw [one_mul]; exact Law.covariance_sq_le ..

theorem smooths_down (n : z ≠ 0) (pos : 1 ≤ a) (long : 2 * a + 140 ≤ Fintype.card I) :
    Smooths down (Checked z (a + 1)) (Checked z a) 0.999 (forgetting p 10 1) := by
  refine smooths_of_equivariant (isOrbit_checked z _) (isOrbit_checked z _) (exists_checked n (by omega)) (by norm_num)
    (forgetting_pos ..).le down_smul (fun X x => ?_) fun X x Y m y φ ψ => ?_
  · have rare : ((unif (I → ZMod p)).pr fun y => y ∈ X.dual) ≤ 1 / 37 ^ 2 := by
      rw [pr_unif', Nat.card_eq_fintype_card (α := I → ZMod p), Fintype.card_fun, ZMod.card, Nat.cast_pow, ← num, num_mem]
      exact p_pow_div_le (by have := dim_add_dim_dual X; have := x.1.2; omega)
    rw [down, pr_law]
    refine le_trans (by rw [Law.pr_not]; linarith) (Law.pr_mono _ (E := fun y => y ∉ X.dual) fun y k =>
      ⟨⟨orth_mono x.1.1 inf_le_left, ?_⟩, dual_le_dual inf_le_left x.2.1, fun l => x.2.2 l.1⟩)
    have := Detects.dim_inf ((inf_comm ..).trans (inf_line k))
    rwa [dim_line fun e : y = 0 => k (e ▸ zero_mem _), x.1.2, add_left_inj] at this
  · rw [Law.covariance_comm]
    exact ((y.forgets x (by obtain ⟨_, rfl⟩ := mem_support_law.1 m; exact inf_le_left) long).covariance_sq_le
      (φ := fun g => ψ (g • Y)) (ψ := fun g => φ (g • X))
      (fun g s _ k => by rw [mul_smul, k.smul_of_le le_sup_right]) fun g s _ _ e => by rw [mul_smul, e]).trans_eq (by ring)

/-- Drop `d` dimensions, and add `t`. -/
def wander (d t : ℕ) (X : Code p I) : Law (Code p I) := ((Law.pure X).steps down d).bind fun Y => (Law.pure Y).steps up t

theorem smooths_wander (n : z ≠ 0) (pos : 1 ≤ b) (long : 2 * (b + d + t) + 140 ≤ Fintype.card I) :
    Smooths (wander d t) (Checked z (b + d)) (Checked z (b + t)) (0.999 ^ d * (0.999 / p) ^ t) (forgetting p 10 1 ^ (d + t)) := by
  rw [pow_add]
  refine Smooths.bind (Q := Checked z b) ?_ ?_
  · induction d generalizing b with
    | zero => rw [pow_zero, pow_zero]; exact .pure
    | succ d ih =>
      rw [pow_succ, pow_succ, show b + (d + 1) = b + 1 + d by omega]
      exact (ih (by omega) (by omega)).bind (smooths_down n pos (by omega))
  · induction t with
    | zero => rw [pow_zero, pow_zero]; exact .pure
    | succ t ih => rw [pow_succ, pow_succ]; exact (ih (by omega)).bind (smooths_up n (by omega))

end EKEX.Ends
