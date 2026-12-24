import WorstCaseEquivalence.Background.PrimeField

/-! Arithmetic on matrices of rational numbers takes polynomial time, and so does the product of a list of them. -/

noncomputable section
namespace WorstCaseEquivalence
open Complexity Matrix

variable {α : Type} {e : α → Tree} {ι κ μ : α → Type} [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)] [∀ a, Coded (κ a)]
  [∀ a, Fintype (κ a)] [∀ a, Coded (μ a)] [∀ a, Fintype (μ a)] {X Y : ∀ a, Matrix (ι a) (κ a) ℚ}

theorem btime_ratMatrix_entry {i : ∀ a, ι a} {j : ∀ a, κ a} (hX : PTime e X) (hi : PTime e i) (hj : PTime e j) :
    BTime e fun a => X a (i a) (j a) :=
  (by polytime : PTime e fun a => X a (i a) (j a))

theorem btime_ratMatrix_entries (hX : PTime e X) : BTime (ext (ext e ι) fun p => κ p.1) fun p => X p.1.1 p.1.2 p.2 :=
  (by polytime : PTime (ext (ext e ι) fun p => κ p.1) fun p => X p.1.1 p.1.2 p.2)

theorem ptime_ratMatrix (hι : Listed e ι) (hκ : Listed e κ)
    (h : BTime (ext (ext e ι) fun p => κ p.1) fun p => X p.1.1 p.1.2 p.2) : PTime e X :=
  PTime.lam (f := fun a i j => X a i j) hι (PTime.lam (f := fun (p : Σ a, ι a) j => X p.1 p.2 j) (by polytime) h)

theorem ptime_ratMatrix_add (hκ : Listed e κ) (hX : PTime e X) (hY : PTime e Y) : PTime e fun a => X a + Y a :=
  ptime_ratMatrix hX.rows.listed hκ ((btime_ratMatrix_entries hX).addRat (btime_ratMatrix_entries hY))

theorem ptime_ratMatrix_sub (hκ : Listed e κ) (hX : PTime e X) (hY : PTime e Y) : PTime e fun a => X a - Y a :=
  ptime_ratMatrix hX.rows.listed hκ ((btime_ratMatrix_entries hX).subRat (btime_ratMatrix_entries hY))

theorem ptime_ratMatrix_smul {c : α → ℚ} (hκ : Listed e κ) (hc : BTime e c) (hX : PTime e X) : PTime e fun a => c a • X a :=
  ptime_ratMatrix hX.rows.listed hκ (hc.weaken.weaken.mulRat (btime_ratMatrix_entries hX))

theorem ptime_ratMatrix_one [∀ a, DecidableEq (ι a)] (hι : Listed e ι) : PTime e fun a => (1 : Matrix (ι a) (ι a) ℚ) :=
  ptime_ratMatrix hι hι (by simp only [Matrix.one_apply]; polytime)

theorem ptime_ratMatrix_mul {Y : ∀ a, Matrix (κ a) (μ a) ℚ} (hμ : Listed e μ) (hX : PTime e X) (hY : PTime e Y) :
    PTime e fun a => X a * Y a := by
  have hκ := hY.rows.listed
  have entriesX := btime_ratMatrix_entries hX
  have entriesY := btime_ratMatrix_entries hY
  exact ptime_ratMatrix hX.rows.listed hμ (by simp only [Matrix.mul_apply]; polytime)

/-! ## Long products -/

/-- `x` is a fraction with denominator `D` and numerator at most `B`. -/
private def IsFraction (D B : ℕ) (x : ℚ) : Prop := ∃ z : ℤ, x = z / D ∧ |z| ≤ B

private theorem IsFraction.small {D B : ℕ} {x : ℚ} (h : IsFraction D B x) (pos : 0 < D) : x.num.natAbs ≤ B ∧ x.den ≤ D := by
  obtain ⟨z, rfl, le⟩ := h
  obtain rfl | ne := eq_or_ne z 0
  · simpa using Nat.succ_le_of_lt pos
  rw [← Int.cast_natCast, ← Rat.divInt_eq_div]
  exact ⟨(Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd z (by omega)) ne).trans (by zify; exact le),
    Nat.le_of_dvd pos (Int.natCast_dvd_natCast.1 (Rat.den_dvd z D))⟩

private theorem isFraction_prod {ι : Type} [Fintype ι] [DecidableEq ι] {D B : ℕ} (l : List (Matrix ι ι ℚ))
    (h : ∀ X ∈ l, ∀ i j, IsFraction D B (X i j)) (i j : ι) :
    IsFraction (D ^ l.length) ((Fintype.card ι * B) ^ l.length) (l.prod i j) := by
  induction l generalizing i with
  | nil => exact ⟨if i = j then 1 else 0, by by_cases h : i = j <;> simp [Matrix.one_apply, h]⟩
  | cons X l ih =>
    choose x hx x_le using h X List.mem_cons_self i
    choose y hy y_le using ih fun Y hY => h Y (List.mem_cons_of_mem _ hY)
    refine ⟨∑ k, x k * y k, ?_, (Finset.abs_sum_le_sum_abs _ _).trans ?_⟩
    · simp only [List.prod_cons, Matrix.mul_apply, hx, hy, List.length_cons, div_mul_div_comm, ← Finset.sum_div]
      push_cast
      ring
    · refine (Finset.sum_le_sum fun k _ => (abs_mul _ _).trans_le
        (mul_le_mul (x_le k) (y_le k) (abs_nonneg _) (Int.natCast_nonneg _))).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, List.length_cons]
      push_cast
      ring

private theorem smallIf_ratMatrix {N : α → ℕ} (hι : Listed e ι) (hN : BTime e N) :
    SmallIf e fun a (X : Matrix (ι a) (ι a) ℚ) => ∀ i j, (X i j).num.natAbs ≤ N a ∧ (X i j).den ≤ N a := by
  obtain ⟨b, hb, le⟩ := (((SmallIf.of_bounded (P := fun _ _ => True) (.const Bool)).prod (.le_binary hN)).prod (.le_binary hN))
  have entries : Bounded e fun a => {x : ℚ // x.num.natAbs ≤ N a ∧ x.den ≤ N a} :=
    ⟨b, hb, fun a x => le a ((decide (x.1.num < 0), ⟨x.1.num.natAbs⟩), ⟨x.1.den⟩) ⟨⟨trivial, x.2.1⟩, x.2.2⟩⟩
  have forget : PTime (ext e fun a => ι a → ι a → {x : ℚ // x.num.natAbs ≤ N a ∧ x.den ≤ N a}) fun p =>
      Matrix.of fun i j => (p.2 i j).1 := by polytime
  obtain ⟨c, hc, le⟩ := PBound.exists_forall_le forget.size (by polytime)
  exact ⟨c, hc, fun a X h => le ⟨a, fun i j => ⟨X i j, h i j⟩⟩⟩

theorem ptime_ratMatrix_listProd [∀ a, DecidableEq (ι a)] {l : ∀ a, List (Matrix (ι a) (ι a) ℚ)} (hι : Listed e ι)
    (hl : PTime e l) : PTime e fun a => (l a).prod := by
  let entries a : List (Binary ℚ) := (l a).flatMap fun X => (allOf (ι a × ι a)).map fun p => ⟨X p.1 p.2⟩
  have read := btime_ratMatrix_entries (PTime.var (e := e) (ι := fun a => Matrix (ι a) (ι a) ℚ))
  have hentries : PTime e entries := by polytime
  let D a := ((entries a).map fun x => x.val.den).prod
  let B a := ((entries a).map fun x => x.val.num.natAbs).sum * D a
  have pos a : 0 < D a := List.prod_pos (by simp [Rat.den_pos])
  have fraction a : ∀ X ∈ l a, ∀ i j, IsFraction (D a) (B a) (X i j) := fun X hX i j => by
    have mem : ⟨X i j⟩ ∈ entries a := List.mem_flatMap.2 ⟨X, hX, List.mem_map.2 ⟨(i, j), mem_allOf _, rfl⟩⟩
    obtain ⟨c, hc⟩ : (X i j).den ∣ D a := List.dvd_prod (List.mem_map.2 ⟨_, mem, rfl⟩)
    have c_pos : 0 < c := Nat.pos_of_mul_pos_left (hc ▸ pos a)
    refine ⟨(X i j).num * c, ?_, ?_⟩
    · rw [hc]
      push_cast
      rw [mul_div_mul_right _ _ (by positivity), Rat.num_div_den]
    · rw [Int.abs_eq_natAbs, Int.natAbs_mul, Int.natAbs_natCast, Nat.cast_le]
      exact Nat.mul_le_mul (List.single_le_sum (by simp) _ (List.mem_map.2 ⟨_, mem, rfl⟩))
        (Nat.le_of_dvd (pos a) (Dvd.intro_left _ hc.symm))
  refine PTime.listRecursion (σ := fun _ s => s.prod) (fun _ X _ Y => X * Y) (fun _ _ _ => List.prod_cons)
    (smallIf_ratMatrix (N := fun a => (Fintype.card (ι a) * B a + D a) ^ (l a).length) hι (by polytime)) (fun a s hs i j => ?_)
    hl (ptime_ratMatrix_one hι) (ptime_ratMatrix_mul (by polytime) (by polytime) (by polytime))
  have le {x : ℕ} (h : x ≤ Fintype.card (ι a) * B a + D a) := (Nat.pow_le_pow_left h s.length).trans
    (Nat.pow_le_pow_right (Nat.add_pos_right _ (pos a)) hs.length_le)
  obtain ⟨num, den⟩ := (isFraction_prod s (fun X hX => fraction a X (hs.subset hX)) i j).small (Nat.pow_pos (pos a))
  exact ⟨num.trans (le (Nat.le_add_right ..)), den.trans (le (Nat.le_add_left ..))⟩

end WorstCaseEquivalence
