import RangeAvoidance.Proximity.Frames
import RangeAvoidance.Proximity.Grid

/-!
# One level of the recursion

If the rows and the columns of a claim are close to polynomials of low degree, then so are its own tables, with a loss
of a factor 32. This is the inductive step of Lemma 10.6.

The proof `π` has a table for each frame, and `Bad` is the set of positions at which the test fails. Distances are measured
separately for each way `a` of fixing the bits outside the interval.
-/

noncomputable section

namespace RangeAvoidance

open Complexity Polynomial Polynomial.Bivariate

section Averages
variable {k₁ k₂ : ℕ} {A B : Type} [Finite A] [Nonempty A] [Finite B] [Nonempty B]

theorem pr_append (E : Str (k₁ + k₂) → Prop) :
    (unif (Str (k₁ + k₂))).pr E = (unif (Str k₁)).ex fun y₁ => (unif (Str k₂)).pr fun y₂ => E (Fin.append y₁ y₂) :=
  (pr_unif_equiv (Fin.appendEquiv k₁ k₂) E).symm.trans (pr_unif_prod _)

theorem ex_fst (φ : A → ℝ) : ((unif (A × B)).ex fun u => φ u.1) = (unif A).ex φ := by
  simp only [ex_unif_pair, Law.ex_const]

/-- An error in some coset is at most eight times as likely as an error in a random one. -/
theorem pr_some_coset (E : A × Str 3 → Prop) : ((unif A).pr fun y => ∃ z, E (y, z)) ≤ 8 * (unif (A × Str 3)).pr E := by
  rw [pr_unif_prod, ex_pr_comm, ex_unif, card_str]
  refine (Law.pr_exists_le _ fun z y => E (y, z)).trans_eq ?_
  push_cast
  ring

end Averages

variable {F : Type} [Field F] [Algebra F2 F] {h : ℕ}

namespace Claim

/-- The distance between the eight tables `(s, z)` and the polynomial `p`. -/
def distance (b : ℕ → F) (π : Frame h → Str h → F) (ν : Claim h) (a : Str h) (s : Bool) (p : F[X]) : ℝ :=
  (unif (Str ν.len × Str 3)).pr fun u =>
    π (ν.frame s u.2) (fill a ν.start u.1) ≠ p.eval ((ν.coset s u.2).value b ν.start (fill a ν.start u.1))

/-- The claim is true up to `C` times the rate at which the test fails. -/
def Holds (b : ℕ → F) (π : Frame h → Str h → F) (Bad : Str h → Prop) (C : ℝ) (ν : Claim h) : Prop :=
  ∀ a, ∃ p : F[X], p.natDegree < 2 ^ ν.len ∧
    ∀ s, ν.distance b π a s p ≤ C * (unif (Str ν.len)).pr fun y => Bad (fill a ν.start y)

variable {b : ℕ → F} {π : Frame h → Str h → F} {Bad : Str h → Prop} {C : ℝ} {ν : Claim h} {k₁ k₂ : ℕ}

/-- If `Z_(start + k₁) = q(Z_start)`, then the tables differ from `P(X, q(X))` only in rows that do not belong to `P`, or where
they differ from their row. -/
theorem distance_le_rows (len : ν.len = k₁ + k₂) (a : Str h) (s : Bool) (R : Str k₂ × Str 3 → F[X]) (P : F[X][X]) {q : F[X]}
    (hq : vanishing b (ν.start + k₁) = q.comp (vanishing b ν.start)) :
    ν.distance b π a s (P.eval q) ≤
      (unif (Str k₂ × Str 3)).pr (fun v =>
        R v ≠ atX ((ν.coset s v.2).value b (ν.start + k₁) (fill a (ν.start + k₁) v.1)) (swap P)) +
      8 * (unif (Str k₂ × Str 3)).ex fun v => (ν.row k₁ s v.2).distance b π (fill a (ν.start + k₁) v.1) true (R v) := by
  classical
  have byRows : ν.distance b π a s (P.eval q) = (unif (Str k₂ × Str 3)).ex fun v => (unif (Str k₁)).pr fun y =>
      π (ν.frame s v.2) (fill (fill a (ν.start + k₁) v.1) ν.start y) ≠
        (P.eval q).eval ((ν.coset s v.2).value b ν.start (fill (fill a (ν.start + k₁) v.1) ν.start y)) := by
    simp only [fill_row]
    obtain ⟨i, k, outer, inner⟩ := ν
    obtain rfl : k = k₁ + k₂ := len
    rw [ex_unif_pair, Law.ex_comm]
    exact ((pr_unif_prod (Ξ := Str (k₁ + k₂)) _).trans (ex_pr_comm ..)).trans
      (Law.ex_congr _ fun z => (pr_append _).trans (ex_pr_comm ..))
  rw [byRows, Law.pr_eq, ← Law.ex_const_mul, ← Law.ex_add]
  refine Law.ex_mono _ fun v => ?_
  split_ifs with same
  · exact (Law.pr_le_one ..).trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) (Law.pr_nonneg ..)))
  rw [zero_add]
  refine le_trans (Law.pr_mono _ fun y ne => ⟨0, fun eq => ne ?_⟩) (pr_some_coset (A := Str k₁) _)
  have coset : (ν.row k₁ s v.2).coset true 0 = ν.coset s v.2 := Placement.shift_zero ..
  have later : q.eval ((ν.coset s v.2).value b ν.start (fill (fill a (ν.start + k₁) v.1) ν.start y)) =
      (ν.coset s v.2).value b (ν.start + k₁) (fill a (ν.start + k₁) v.1) := by
    rw [Placement.value, ← eval_comp, ← hq]
    exact Placement.value_congr fun t le _ => ite_eq_right (by omega)
  dsimp only at eq
  rw [row_frame_true (by omega), coset, not_not.1 same, eval_atX_swap] at eq
  rwa [Bivariate.eval_eval, later]

/-- **The inductive step of Lemma 10.6.** -/
theorem holds_of_rows_columns (hb : Independent b (h + 3)) (valid : ν.Valid) (len : ν.len = k₁ + k₂)
    (rows : ∀ s z, (ν.row k₁ s z).Holds b π Bad C) (columns : ∀ z, (ν.column k₁ k₂ z).Holds b π Bad C) :
    ν.Holds b π Bad (32 * C) := by
  intro a
  rw [mul_assoc]
  generalize hδ : (C * (unif (Str ν.len)).pr fun y => Bad (fill a ν.start y)) = δ
  rcases le_total (1 / 32) δ with large | small
  · exact ⟨0, Nat.two_pow_pos _, fun s => (Law.pr_le_one ..).trans (by linarith)⟩
  choose R degR nearR using fun s (v : Str k₂ × Str 3) => rows s v.2 (fill a (ν.start + k₁) v.1)
  choose Q degQ nearQ using fun u : Str k₁ × Str 3 => columns u.2 (fill a ν.start u.1)
  -- On average, a row or a column fails the test as often as the whole.
  rw [len, pr_append] at hδ
  have meanR (s s' : Bool) : ((unif (Str k₂ × Str 3)).ex fun v =>
      (ν.row k₁ s v.2).distance b π (fill a (ν.start + k₁) v.1) s' (R s v)) ≤ δ := by
    rw [← hδ, ex_pr_comm, ← Law.ex_const_mul, ← ex_fst (A := Str k₂) (B := Str 3)]
    simp only [← fill_row]
    exact Law.ex_mono _ fun v => nearR s v s'
  have meanQ (s : Bool) : ((unif (Str k₁ × Str 3)).ex fun u =>
      (ν.column k₁ k₂ u.2).distance b π (fill a ν.start u.1) s (Q u)) ≤ δ := by
    rw [← hδ, ← Law.ex_const_mul, ← ex_fst (A := Str k₁) (B := Str 3)]
    simp only [← fill_column]
    exact Law.ex_mono _ fun u => nearQ u s
  have size (k : ℕ) : 8 * (2 ^ k - 1 + 1) ≤ Fintype.card (Str k × Str 3) := by
    have := Nat.two_pow_pos k
    rw [Fintype.card_prod, card_str, card_str]
    omega
  have coset (s : Bool) (z : Str 3) : ν.coset s z = (ν.inner s).shift (ν.start + k₁ + k₂) z := by rw [coset, len, Nat.add_assoc]
  have fits := valid.fits
  have kept := (valid.inner false).1
  obtain ⟨P, hPX, hPY, most⟩ := exists_most_rows (R := R) (Q := Q)
    (γ := fun s v => ((ν.inner s).shift (ν.start + k₁ + k₂) v.2).value b (ν.start + k₁) (fill a (ν.start + k₁) v.1))
    (f := fun s u v => π ((ν.row k₁ s v.2).frame false u.2) (fill a ν.start (Fin.append u.1 v.1)))
    (Placement.value_injective hb (.plain h (ν.start + k₁)) a (by omega) le_rfl)
    (Placement.value_injective hb (ν.inner false) a (by omega) (by omega)) (size k₁) (size k₂)
    (fun s v => Nat.le_sub_one_of_lt (degR s v)) (fun u => Nat.le_sub_one_of_lt (degQ u))
    (fun s => (Law.ex_congr _ fun v => Law.pr_congr _ fun u => by
      rw [← fill_row, Placement.value_congr (a := fill a ν.start u.1) (a' := fill (fill a (ν.start + k₁) v.1) ν.start u.1)
        fun t le lt => (ite_eq_left ⟨le, lt⟩).trans (ite_eq_left ⟨le, lt⟩).symm]
      rfl).trans_le (meanR s false))
    (fun s => (Law.ex_congr _ fun u => Law.pr_congr _ fun v => by
      rw [row_frame_false len, Placement.value_congr (a' := fill (fill a (ν.start + k₁) v.1) ν.start u.1)
        fun t le _ => (ite_eq_right (by omega)).symm, fill_row, ← fill_column]
      rfl).trans_le (meanQ s)) small
  obtain ⟨q, degq, hq⟩ := exists_vanishing_eq_comp b ν.start k₁
  refine ⟨P.eval q, (natDegree_eval_le hPX hPY degq).trans_lt ?_, fun s => (distance_le_rows len a s (R s) P hq).trans ?_⟩
  · have := Nat.two_pow_pos k₁
    have := Nat.le_mul_of_pos_left (2 ^ k₁) (Nat.two_pow_pos k₂)
    rw [len, Nat.add_comm k₁, pow_add, Nat.sub_one_mul]
    omega
  · have nonneg : 0 ≤ δ := (Law.ex_nonneg _ _ fun _ => Law.pr_nonneg ..).trans (meanQ s)
    simp only [coset]
    linarith [most s, meanR s true]

end Claim

end RangeAvoidance
