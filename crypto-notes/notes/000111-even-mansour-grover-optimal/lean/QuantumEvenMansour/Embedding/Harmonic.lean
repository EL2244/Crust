import QuantumEvenMansour.Embedding.Tables

/-! # Harmonic vectors

A vector of the database register is *harmonic* if it sums to zero over the extensions of any table at any point. Read as
the coefficients of a polynomial in the entries of a matrix, it then gives the same value when a constant is added to a
row or a column of the matrix. -/

noncomputable section
namespace QuantumEvenMansour.Waves
open Finset
variable {X : Type} [Fintype X] [DecidableEq X] {o : Option (Bool × X)} {t : ℕ} {h : Table X → ℝ} {S : Table X}

/-- The harmonic vectors of one level. -/
def harmonic (o : Option (Bool × X)) (t : ℕ) : Submodule ℝ (Table X → ℝ) where
  carrier := {h | (∀ I, I ∉ level o t → h I = 0) ∧ ∀ J x, Pinned o J → ¬Recorded J x → ∑ y, h (insert (entry x y) J) = 0}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ _ => sum_const_zero⟩
  add_mem' {a b} ha hb := ⟨fun I hI => by simp [ha.1 I hI, hb.1 I hI],
    fun J x hJ hx => by simp [sum_add_distrib, ha.2 J x hJ hx, hb.2 J x hJ hx]⟩
  smul_mem' c a ha := ⟨fun I hI => by simp [ha.1 I hI], fun J x hJ hx => by simp [← mul_sum, ha.2 J x hJ hx]⟩

theorem mem_level_of_harmonic (hh : h ∈ harmonic o t) {I : Table X} (ne : h I ≠ 0) : I ∈ level o t :=
  not_not.1 (mt (hh.1 I) ne)

theorem sum_harmonic_congr (hh : h ∈ harmonic o t) {a b : Table X → ℝ} (same : ∀ I ∈ level o t, a I = b I) :
    ∑ I, h I * a I = ∑ I, h I * b I := by
  refine sum_congr rfl fun I _ => ?_
  by_cases hI : I ∈ level o t
  · rw [same I hI]
  · rw [hh.1 I hI, zero_mul, zero_mul]

/-- The part of a vector on one level. -/
def onLevel (o : Option (Bool × X)) (t : ℕ) (g : Table X → ℝ) (I : Table X) : ℝ := if I ∈ level o t then g I else 0

theorem sqLen_onLevel (g : Table X → ℝ) : sqLen (onLevel o t g) = ∑ I ∈ level o t, g I ^ 2 := by
  rw [← Fintype.sum_ite_mem]
  exact sum_congr rfl fun I _ => by unfold onLevel; split_ifs <;> simp

theorem sum_mul_onLevel (hh : h ∈ harmonic o t) (g : Table X → ℝ) : ∑ I, h I * onLevel o t g I = ∑ I, h I * g I :=
  sum_harmonic_congr hh fun _ hI => ite_eq_left hI

theorem onLevel_mem_harmonic {g : Table X → ℝ} (disjoint : ∀ I, ¬IsMatching I → g I = 0)
    (sums : ∀ J x, #J + 1 = t → Pinned o J → ¬Recorded J x → ∑ y, g (insert (entry x y) J) = 0) :
    onLevel o t g ∈ harmonic o t := by
  refine ⟨fun I hI => ite_eq_right hI, fun J x hJ hx => ?_⟩
  have size (y : X) : #(insert (entry x y) J) = #J + 1 := card_insert_of_notMem (entry_notMem hx y)
  by_cases ht : #J + 1 = t
  · refine (sum_congr rfl fun y _ => ite_eq_left_iff.2 fun out => (disjoint _ fun matching => ?_).symm).trans
      (sums J x ht hJ hx)
    exact out (mem_level.2 ⟨matching, (size y).trans ht, hJ.mono (subset_insert _ _)⟩)
  · exact sum_eq_zero fun y _ => ite_eq_right fun mem => ht ((size y).symm.trans (mem_level.1 mem).2.1)

/-- The polynomial with the coefficients `h`, differentiated in the variables `S` and evaluated at the matrix `m`. -/
def evaluate (h : Table X → ℝ) (S : Table X) (m : X × X → ℝ) : ℝ := ∑ I, h I * if S ⊆ I then ∏ e ∈ I \ S, m e else 0

/-- Adding a constant to one row or one column. -/
theorem evaluate_add_line (hh : h ∈ harmonic o t) (hS : Pinned o S) (m : X × X → ℝ) (x : Bool × X) (c : ℝ) :
    evaluate h S (fun e => m e + if side x.1 e = x.2 then c else 0) = evaluate h S m := by
  have off {J : Table X} (hx : ¬Recorded J x) : ∏ e ∈ J, (m e + if side x.1 e = x.2 then c else 0) = ∏ e ∈ J, m e :=
    prod_congr rfl fun e he => by rw [ite_eq_right (side_ne hx e he), add_zero]
  let F (I : Table X) : ℝ :=
    h I * if S ⊆ I then ∏ e ∈ I \ S, (m e + if side x.1 e = x.2 then c else 0) - ∏ e ∈ I \ S, m e else 0
  suffices ∑ I, F I = 0 by
    rw [← sub_eq_zero, evaluate, evaluate, ← sum_sub_distrib]
    exact (sum_congr rfl fun I _ => by by_cases sub : S ⊆ I <;> simp only [F, sub, ite_true, ite_false] <;> ring).trans this
  have support (I : Table X) (ne : F I ≠ 0) : IsMatching I ∧ S ⊆ I ∧ Recorded (I \ S) x := by
    obtain ⟨sub, changed⟩ := ite_ne_right_iff.1 (right_ne_zero_of_mul ne)
    exact ⟨(mem_level.1 (mem_level_of_harmonic hh (left_ne_zero_of_mul ne))).1, sub,
      not_not.1 fun hx => changed (by rw [off hx, sub_self])⟩
  by_cases inS : Recorded S x
  · refine sum_eq_zero fun I _ => not_not.1 fun ne => ?_
    obtain ⟨matching, sub, y, hy⟩ := support I ne
    obtain ⟨y', hy'⟩ := inS
    exact (mem_sdiff.1 hy).2 (eq_of_side (b := x.1) matching (sub hy') (mem_sdiff.1 hy).1 (by simp only [side_entry]) ▸ hy')
  rw [sum_recorded x fun I ne => ⟨(support I ne).1, recorded_mono sdiff_subset (support I ne).2.2⟩]
  refine sum_eq_zero fun J hJ => ?_
  have hx : ¬Recorded J x := (mem_filter.1 hJ).2
  have hx' : ¬Recorded (J \ S) x := mt (recorded_mono sdiff_subset) hx
  have term (y : X) : F (insert (entry x y) J) = h (insert (entry x y) J) * if S ⊆ J then c * ∏ e ∈ J \ S, m e else 0 := by
    refine congrArg _ (if_congr (subset_insert_iff_of_notMem (entry_notMem inS y)) ?_ rfl)
    rw [insert_sdiff_of_notMem _ (entry_notMem inS y), prod_insert (entry_notMem hx' y), prod_insert (entry_notMem hx' y),
      off hx', ite_eq_left (side_entry x y)]
    ring
  rw [sum_congr rfl fun y _ => term y, ← sum_mul]
  split_ifs with sub
  · rw [hh.2 J x (hS.mono sub) hx, zero_mul]
  · rw [mul_zero]

/-- Adding constants to all the rows and all the columns. -/
theorem evaluate_shift (hh : h ∈ harmonic o t) (hS : Pinned o S) {m m' : X × X → ℝ} (row column : X → ℝ)
    (shift : ∀ e, m' e = m e + row e.1 + column e.2) : evaluate h S m' = evaluate h S m := by
  have lines (a : Bool × X → ℝ) (s : Finset (Bool × X)) :
      evaluate h S (fun e => m e + ∑ x ∈ s, if side x.1 e = x.2 then a x else 0) = evaluate h S m := by
    induction s using Finset.induction_on with
    | empty => simp only [sum_empty, add_zero]
    | insert x s new ih =>
      refine Eq.trans (congrArg _ (funext fun e => ?_)) ((evaluate_add_line hh hS _ x (a x)).trans ih)
      rw [sum_insert new]
      ring
  refine Eq.trans (congrArg _ (funext fun e => ?_)) (lines (fun x => if x.1 then column x.2 else row x.2) univ)
  simp only [shift, Fintype.sum_prod_type, Fintype.sum_bool, sum_ite_eq, mem_univ, ite_true, side, Bool.false_eq_true,
    ite_false]
  ring

end QuantumEvenMansour.Waves
