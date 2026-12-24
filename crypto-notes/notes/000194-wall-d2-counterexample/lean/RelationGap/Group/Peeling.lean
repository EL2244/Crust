import RelationGap.Group.Tape
import RelationGap.Background.Groups.Perfect

/-!
# Peeling from the left

A finitely generated perfect subgroup of G does nothing to the endless tape. Being perfect, it does not move the head. Being
finitely generated, it then reaches only finitely far to the left. And if it leaves everything to the left of a cell alone,
then it acts on that cell through a homomorphism to the solvable group SL₂(𝔽₃), so it leaves that cell alone too.
-/

noncomputable section

namespace RelationGap.Tape

open Subgroup

/-- The matrix by which `g` multiplies the cell `i` of the tape `s`. -/
def multiplier (g : G) (s : Tape ℤ) (i : ℤ) : SL₂₃ := (g • s).cell i * (s.cell i)⁻¹

theorem multiplier_mul (g h : G) (s : Tape ℤ) (i : ℤ) :
    multiplier (g * h) s i = multiplier g (h • s) i * multiplier h s i := by simp [multiplier, mul_smul, mul_assoc]

/-- The exponent sum of t, on G. -/
def shift : G →* Multiplicative ℤ := QuotientGroup.lift R height R_le_ker_height

/-- The head moves by the exponent sum of t. -/
theorem head_smul (g : G) (s : Tape ℤ) : (g • s).head = s.head - (shift g).toAdd := by
  have hB : shift.comp G.ofSL = 1 := MonoidHom.eq_of_eqOn_dense SL₂₃.generators (by rintro _ (rfl | rfl) <;> simp <;> rfl)
  have ha : shift G.a = 1 := rfl
  have ht : shift G.t = .ofAdd 1 := rfl
  induction g using G.induction generalizing s with
  | matrix x => simp [show shift (G.ofSL x) = 1 from DFunLike.congr_fun hB x]
  | mul g h hg hh => simp only [mul_smul, hg, hh, map_mul, toAdd_mul]; ring
  | _ => simp [ha, ht]

/-- An element reaches only finitely far to the left of the head. -/
theorem exists_reach (g : G) : ∃ m, ∀ s : Tape ℤ, ∀ i < s.head + m, (g • s).cell i = s.cell i := by
  induction g using G.induction with
  | a => exact ⟨-1, fun s i hi => by simp [show i ≠ s.head - 1 by omega]⟩
  | matrix x => exact ⟨0, fun s i hi => by simp [smul_cell, show i ≠ s.head by omega]⟩
  | mul g h hg hh =>
    obtain ⟨⟨m, hm⟩, n, hn⟩ := And.intro hg hh
    refine ⟨min (m - (shift h).toAdd) n, fun s i hi => ?_⟩
    rw [mul_smul, hm _ i (by rw [head_smul]; omega), hn s i (by omega)]
  | _ => exact ⟨0, by simp⟩

/-- What happens to a cell depends only on the head and the cells to its left. -/
theorem multiplier_congr (g : G) {s s' : Tape ℤ} {i : ℤ} (head : s.head = s'.head)
    (left : ∀ j < i, s.cell j = s'.cell j) : multiplier g s i = multiplier g s' i := by
  induction g using G.induction generalizing s s' i with
  | a => simp only [multiplier, a_smul, negate_apply, mul_inv_cancel_right, head]
  | matrix x =>
    simp only [multiplier, ofSL_smul, smul_cell, mul_inv_cancel_right, ← head]
    exact ite_congr rfl (fun _ => by rw [left _ (by omega)]) fun _ => rfl
  | mul g h hg hh =>
    rw [multiplier_mul, multiplier_mul, hh head left, hg (s' := h • s') (by rw [head_smul, head_smul, head])]
    intro j hj
    simpa [multiplier, left j hj] using hh (i := j) head fun k hk => left k (hk.trans hj)
  | _ => simp [multiplier]

/-- The elements that do not move the head, and change only cells at least `m` places to its right. -/
def rightOf (m : ℤ) : Subgroup G where
  carrier := {g | shift g = 1 ∧ ∀ s : Tape ℤ, ∀ i < s.head + m, (g • s).cell i = s.cell i}
  one_mem' := by simp
  mul_mem' hg hh := ⟨by simp [hg.1, hh.1], fun s i hi => by
    rw [mul_smul, hg.2 _ i (by simpa [head_smul, hh.1]), hh.2 s i hi]⟩
  inv_mem' {g} hg := ⟨by simp [hg.1], fun s i hi => by
    rw [← hg.2 (g⁻¹ • s) i (by simpa [head_smul, hg.1]), smul_inv_smul]⟩

theorem rightOf_anti {m n : ℤ} (h : m ≤ n) : rightOf n ≤ rightOf m := fun _ hg => ⟨hg.1, fun s i _ => hg.2 s i (by omega)⟩

variable {P : Subgroup G}

/-- Finitely many elements of the commutator subgroup reach only a stretch of the line that has a left end. -/
theorem exists_le_rightOf (fg : P.FG) (hP : P ≤ _root_.commutator G) : ∃ m, P ≤ rightOf m := by
  obtain ⟨generators, rfl⟩ := fg
  choose reach hreach using exists_reach
  obtain ⟨m, hm⟩ := (generators.finite_toSet.image reach).bddBelow
  refine ⟨m, (closure_le _).2 fun g hg => rightOf_anti (hm ⟨g, hg, rfl⟩) ⟨?_, hreach g⟩⟩
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective g
  exact (mem_commutator_iff_height firstFour_mem_R le_rfl w).1 (hP (subset_closure hg))

/-- A perfect subgroup does nothing to the first cell of its stretch. -/
theorem peel [Group.IsPerfect P] {m : ℤ} (h : P ≤ rightOf m) : P ≤ rightOf (m + 1) := by
  refine fun g hg => ⟨(h hg).1, fun s i hi => ?_⟩
  let first : P →* SL₂₃ := .mk' (fun g => multiplier g s i) fun x y => by
    rw [coe_mul, multiplier_mul,
      multiplier_congr x.1 (s' := s) (by simp [head_smul, (h y.2).1]) fun j hj => (h y.2).2 s j (by omega)]
  exact mul_inv_eq_one.1 (hom_eq_one_of_perfect first ⟨g, hg⟩)

/-- A finitely generated perfect subgroup fixes every tape. -/
theorem smul_eq_of_perfect (fg : P.FG) [Group.IsPerfect P] (s : Tape ℤ) (g : G) (hg : g ∈ P) : g • s = s := by
  obtain ⟨m, hm⟩ := exists_le_rightOf fg (commutator_eq_self.ge.trans (commutator_mono le_top le_top))
  have peeled (n : ℕ) : P ≤ rightOf (m + n) := by
    induction n with
    | zero => simpa
    | succ n ih => simpa [add_assoc] using peel ih
  exact Tape.ext (by simp [head_smul, (hm hg).1]) (funext fun i => (peeled (i - s.head - m + 1).toNat hg).2 s i (by omega))

end RelationGap.Tape
