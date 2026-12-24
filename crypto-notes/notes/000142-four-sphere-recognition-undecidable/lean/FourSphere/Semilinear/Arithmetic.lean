import FourSphere.Semilinear.Automation

/-!
# Linear arithmetic is definable

Order, addition, multiplication by a rational constant, and what can be said with them: maxima, norms and distances.
-/
noncomputable section

namespace FourSphere

open Complexity RealTuple

variable {α ι X Y E : Type} [Coded α] [RealTuple X] [RealTuple Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Coords E] {n : ℕ}

attribute [semilinear] Set.mem_ofPred_eq

/-- The one rule that is not logic: a linear inequality with computable coefficients. -/
theorem Definable.linear {i j k l : α → ℤ} {f g h : α → X → ℝ} (hi : TuringComputable i) (hj : TuringComputable j)
    (hk : TuringComputable k) (hl : TuringComputable l) (hf : DefinableMap f) (hg : DefinableMap g) (hh : DefinableMap h) :
    Definable fun a x => 0 ≤ i a * f a x + j a * g a x + k a * h a x + l a := by
  have : Definable fun a (x : R 3) => 0 ≤ i a * x 0 + j a * x 1 + k a * x 2 + l a :=
    ⟨fun a => [[([(0, i a), (1, j a), (2, k a)], l a, false)]], by computable, fun a x => by
      simp [Formula.Holds, Inequality.Holds, Inequality.value, add_assoc, show values x 0 = x 0 from rfl,
        show values x 1 = x 1 from rfl, show values x 2 = x 2 from rfl]⟩
  exact this.comp (f := fun a x => ![f a x, g a x, h a x]) (.pi fun | 0 => hf | 1 => hg | 2 => hh)

namespace DefinableMap

section Real
variable {f g : α → X → ℝ} {i : α → ℤ} {c : α → ℝ}

private theorem const (k : ℤ) : TuringComputable fun _ : α => k := by computable

/-- The solution `y` of a linear equation `k y = i f + j g + l`. -/
theorem linear {j k l : α → ℤ} {y : α → X → ℝ} (hi : TuringComputable i) (hj : TuringComputable j) (hk : TuringComputable k)
    (hl : TuringComputable l) (hf : DefinableMap f) (hg : DefinableMap g) (ne : ∀ a, k a ≠ 0)
    (eq : ∀ a x, k a * y a x = i a * f a x + j a * g a x + l a) : DefinableMap y := by
  refine ((Definable.linear (k := fun a => -k a) hi hj (by computable) hl hf.weaken hg.weaken id.snd).and
    (Definable.linear (i := fun a => -i a) (j := fun a => -j a) (l := fun a => -l a) (by computable) (by computable) hk
      (by computable) hf.weaken hg.weaken id.snd)).congr fun a p => ?_
  rw [← mul_right_inj' (show (k a : ℝ) ≠ 0 by exact_mod_cast ne a), eq]
  push_cast
  exact ⟨fun h => ⟨by linarith, by linarith⟩, fun h => by linarith [h.1, h.2]⟩

@[semilinear] theorem le (hf : DefinableMap f) (hg : DefinableMap g) : Definable fun a x => f a x ≤ g a x :=
  (Definable.linear (const (-1)) (const 1) (const 0) (const 0) hf hg hg).congr (by simp)

@[semilinear] theorem lt (hf : DefinableMap f) (hg : DefinableMap g) : Definable fun a x => f a x < g a x :=
  (hg.le hf).not.congr fun _ _ => not_le.symm

theorem real_zero : DefinableMap fun (_ : α) (_ : X) => (0 : ℝ) :=
  ((linear (y := fun (_ : α) (_ : X × ℝ) => 0) (const 0) (const 0) (const 1) (const 0) id.snd id.snd
    (by simp) (by simp)).eq id.snd)

@[semilinear] theorem intCast (hi : TuringComputable fun a => i a) : DefinableMap fun a (_ : X) => (i a : ℝ) :=
  linear (const 0) (const 0) (const 1) hi real_zero real_zero (by simp) (by simp)

@[semilinear] theorem natCast {i : α → ℕ} (hi : TuringComputable fun a => i a) : DefinableMap fun a (_ : X) => (i a : ℝ) :=
  (intCast (i := fun a => i a) (TuringComputable.comp (f := fun n : ℕ => (n : ℤ)) (by computable) hi)).congr (by simp)

/-- Multiplication by a computable fraction. -/
theorem fraction_mul {k : α → ℕ} (hi : TuringComputable i) (hk : TuringComputable k) (hf : DefinableMap f) :
    DefinableMap fun a x => i a / (k a + 1) * f a x :=
  linear (k := fun a => k a + 1) hi (const 0) (by computable) (const 0) hf hf (fun _ => by omega) fun a x => by
    have : (k a + 1 : ℝ) ≠ 0 := by positivity
    push_cast; field_simp; ring

end Real

end DefinableMap

/-- A satisfiable formula in one variable has a rational solution: near an irrational number, no inequality changes its
truth value. -/
theorem Formula.exists_rat_holds {φ : Formula} {y : ℝ} (h : φ.Holds (values y)) :
    ∃ q : ℚ, φ.Holds (values (q : ℝ)) := by
  by_cases rational : ∃ q : ℚ, (q : ℝ) = y
  · exact rational.imp fun q e => by rwa [e]
  obtain ⟨c, hc, h⟩ := h
  have near (a) (ha : a ∈ c) : ∀ᶠ z in nhds y, Inequality.Holds a (values z) := by
    obtain ⟨m, k, eq⟩ : ∃ m k : ℤ, ∀ z : ℝ, Inequality.value a (values z) = k + m * z :=
      ⟨Inequality.coefficient a 0, a.2.1, fun z => by
        rw [show values z = 0 + Pi.single 0 z from funext fun | 0 => (zero_add z).symm | _ + 1 => (zero_add 0).symm,
          Inequality.value_add_single]
        simp [Inequality.value]⟩
    have holds := h a ha
    simp only [Inequality.Holds, eq] at holds ⊢
    by_cases hm : (m : ℝ) = 0
    · exact .of_forall fun z => by rwa [hm, zero_mul] at holds ⊢
    have pos : 0 < k + m * y := lt_of_le_of_ne (by split_ifs at holds <;> linarith) fun e =>
      rational ⟨-k / m, by push_cast; rw [div_eq_iff hm]; linarith⟩
    exact ((isOpen_lt continuous_const (g := fun z : ℝ => k + m * z) (by fun_prop)).eventually_mem pos).mono
      fun z (hz : 0 < k + m * z) => by split_ifs; exacts [hz, hz.le]
  obtain ⟨l, u, ⟨hl, hu⟩, sub⟩ :=
    ((Filter.eventually_all_finset c.toFinset).2 (by simpa only [List.mem_toFinset])).exists_Ioo_subset
  obtain ⟨q, hq⟩ := exists_rat_btwn (hl.trans hu)
  exact ⟨q, c, hc, fun a ha => sub hq a (List.mem_toFinset.2 ha)⟩

namespace DefinableMap

section Real
variable {f g : α → X → ℝ} {c : α → ℝ}

/-- A definable constant is a fraction, which can be found by search. -/
theorem exists_fraction (h : DefinableMap fun a (_ : X) => c a) :
    ∃ (i : α → ℤ) (k : α → ℕ), TuringComputable i ∧ TuringComputable k ∧ ∀ a, c a = i a / (k a + 1) := by
  have point : Definable fun a y => c a = y :=
    (Definable.ex (P := fun a y (_ : X) => c a = y) ((h.comp id.snd).eq id.fst)).congr fun _ _ =>
      ⟨fun e => ⟨entries.symm 0, e⟩, fun ⟨_, e⟩ => e⟩
  have test : IsDecidable {p : α × ℤ × ℕ | c p.1 = p.2.1 / (p.2.2 + 1)} := Definable.isDecidable <|
    ((point.reindex (π := fun p : α × ℤ × ℕ => p.1) (by computable)).comp (fraction_mul (i := fun p => p.2.1)
      (k := fun p => p.2.2) (by computable) (by computable) (intCast (const 1)))).congr (by simp)
  obtain ⟨q, hq, eq⟩ := test.exists_computable (q := fun a (q : ℤ × ℕ) => c a = q.1 / (q.2 + 1)) fun a => by
    obtain ⟨φ, -, hφ⟩ := point
    obtain ⟨q, hq⟩ := Formula.exists_rat_holds ((hφ a _).1 rfl)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero q.den_nz
    exact ⟨(q.num, k), ((hφ a _).2 hq).trans (by simp [Rat.cast_def q, hk])⟩
  exact ⟨fun a => (q a).1, fun a => (q a).2, by computable, by computable, eq⟩

@[semilinear] theorem const_mul (hc : DefinableMap fun a (_ : X) => c a) (hf : DefinableMap f) :
    DefinableMap fun a x => c a * f a x := by
  obtain ⟨i, k, hi, hk, eq⟩ := hc.exists_fraction
  exact (fraction_mul hi hk hf).congr fun a x => by rw [eq]

@[semilinear] theorem mul_const (hc : DefinableMap fun a (_ : X) => c a) (hf : DefinableMap f) :
    DefinableMap fun a x => f a x * c a := (hc.const_mul hf).congr fun _ _ => mul_comm _ _

@[semilinear] theorem inv (hc : DefinableMap fun a (_ : X) => c a) : DefinableMap fun a (_ : X) => (c a)⁻¹ :=
  (((hc.weaken.const_mul id.snd).eq (intCast (const 1))).or ((hc.weaken.eq real_zero).and (id.snd.eq real_zero))).congr
    fun a p => by push_cast; grind

@[semilinear] theorem div_const (hc : DefinableMap fun a (_ : X) => c a) (hf : DefinableMap f) :
    DefinableMap fun a x => f a x / c a := (hc.inv.mul_const hf).congr fun _ _ => div_eq_mul_inv _ _

@[semilinear] theorem ratCast (q : ℚ) : DefinableMap fun (_ : α) (_ : X) => (q : ℝ) :=
  ((intCast (const q.den)).div_const (intCast (const q.num))).congr fun _ _ => by simp [Rat.cast_def q]

@[semilinear] theorem one : DefinableMap fun (_ : α) (_ : X) => (1 : ℝ) := (ratCast 1).congr (by simp)

@[semilinear] theorem ofNat [n.AtLeastTwo] : DefinableMap fun (_ : α) (_ : X) => (OfNat.ofNat n : ℝ) :=
  natCast (i := fun _ => n) (by computable)

@[semilinear] theorem pow (hc : DefinableMap fun a (_ : X) => c a) : DefinableMap fun a (_ : X) => c a ^ n := by
  induction n with
  | zero => exact one.congr (by simp)
  | succ n ih => exact (hc.mul_const ih).congr fun _ _ => pow_succ _ _

@[semilinear] theorem max (hf : DefinableMap f) (hg : DefinableMap g) : DefinableMap fun a x => max (f a x) (g a x) :=
  (ite (hf.le hg) hg hf).congr fun _ _ => max_def _ _

@[semilinear] theorem min (hf : DefinableMap f) (hg : DefinableMap g) : DefinableMap fun a x => min (f a x) (g a x) :=
  (ite (hf.le hg) hf hg).congr fun _ _ => min_def _ _

end Real

/-! ## Vectors -/

variable {f g : α → X → E}

@[semilinear] theorem zero : DefinableMap fun (_ : α) (_ : X) => (0 : E) :=
  of_entries fun i => real_zero.congr fun _ _ => congrFun (map_zero (Coords.coord (E := E))) i

@[semilinear] theorem add (hf : DefinableMap f) (hg : DefinableMap g) : DefinableMap fun a x => f a x + g a x :=
  of_entries fun i => linear (const 1) (const 1) (const 1) (const 0) (hf.entry i) (hg.entry i) (by simp)
    (by simp [Coords.entries_add])

@[semilinear] theorem smul {c : α → ℝ} (hc : DefinableMap fun a (_ : X) => c a) (hf : DefinableMap f) :
    DefinableMap fun a x => c a • f a x :=
  of_entries fun i => (hc.const_mul (hf.entry i)).congr (by simp [Coords.entries_smul])

@[semilinear] theorem smul_const {t : α → X → ℝ} {v : α → E} (ht : DefinableMap t)
    (hv : DefinableMap fun a (_ : X) => v a) : DefinableMap fun a x => t a x • v a :=
  of_entries fun i => ((hv.entry i).mul_const ht).congr (by simp [Coords.entries_smul])

@[semilinear] theorem nsmul (hf : DefinableMap f) : DefinableMap fun a x => n • f a x :=
  ((natCast (i := fun _ => n) (by computable)).smul hf).congr fun _ _ => (Nat.cast_smul_eq_nsmul ℝ n _).symm

@[semilinear] theorem neg (hf : DefinableMap f) : DefinableMap fun a x => -f a x :=
  ((ratCast (-1)).smul hf).congr (by simp)

@[semilinear] theorem sub (hf : DefinableMap f) (hg : DefinableMap g) : DefinableMap fun a x => f a x - g a x :=
  (hf.add hg.neg).congr fun _ _ => sub_eq_add_neg _ _

@[semilinear] theorem abs {f : α → X → ℝ} (hf : DefinableMap f) : DefinableMap fun a x => |f a x| :=
  (hf.max hf.neg).congr fun _ _ => abs_eq_max_neg

@[semilinear] theorem sum {s : Finset ι} {f : α → X → ι → E} (h : ∀ i, DefinableMap fun a x => f a x i) :
    DefinableMap fun a x => ∑ i ∈ s, f a x i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact zero.congr (by simp)
  | insert i s hi ih => exact ((h i).add ih).congr fun _ _ => Finset.sum_insert hi

theorem _root_.FourSphere.isSemilinearMap_norm : IsSemilinearMap fun x : R n => ‖x‖ :=
  .of_definable <| of_graph (P := fun _ x y => 0 ≤ y ∧ ∀ r, 0 ≤ r → (y ≤ r ↔ ∀ i, |x i| ≤ r)) (fun _ x y => by
    have key (r) (hr : 0 ≤ r) : (∀ i, |x i| ≤ r) ↔ ‖x‖ ≤ r := (pi_norm_le_iff_of_nonneg (x := x) hr).symm
    exact ⟨by rintro rfl; exact ⟨norm_nonneg x, fun r hr => (key r hr).symm⟩, fun ⟨hy, h⟩ =>
      le_antisymm ((key y hy).1 ((h y hy).1 le_rfl)) ((h _ (norm_nonneg x)).2 ((key _ (norm_nonneg x)).2 le_rfl))⟩)
    (by semilinear)

@[semilinear] theorem norm (hf : DefinableMap f) : DefinableMap fun a x => ‖f a x‖ :=
  (isSemilinearMap_norm.use _ (pi hf.entry)).congr fun _ _ => (Coords.norm_entries _).symm

@[semilinear] theorem dist (hf : DefinableMap f) (hg : DefinableMap g) : DefinableMap fun a x => dist (f a x) (g a x) :=
  (hf.sub hg).norm.congr fun _ _ => dist_eq_norm _ _

/-! ## Tuples -/

variable {t : α → X → ℝ} {v w : α → X → R n}

@[semilinear] theorem vecEmpty : DefinableMap fun (_ : α) (_ : X) => (![] : R 0) := pi fun i => i.elim0

@[semilinear] theorem cons (ht : DefinableMap t) (hv : DefinableMap v) :
    DefinableMap fun a x => (Fin.cons (t a x) (v a x) : R (n + 1)) := pi (Fin.cases ht hv.apply)

@[semilinear] theorem vecCons (ht : DefinableMap t) (hv : DefinableMap v) :
    DefinableMap fun a x => (Matrix.vecCons (t a x) (v a x) : R (n + 1)) := ht.cons hv

@[semilinear] theorem snoc (ht : DefinableMap t) (hv : DefinableMap v) :
    DefinableMap fun a x => (Fin.snoc (v a x) (t a x) : R (n + 1)) :=
  pi (Fin.lastCases (ht.congr (by simp)) fun i => (hv.apply i).congr (by simp))

@[semilinear] theorem update {i : Fin n} (ht : DefinableMap t) (hv : DefinableMap v) :
    DefinableMap fun a x => Function.update (v a x) i (t a x) :=
  pi fun j => (ite (.const (j = i)) ht (hv.apply j)).congr fun _ _ => Function.update_apply ..

@[semilinear] theorem single {i : Fin n} (ht : DefinableMap t) : DefinableMap fun a x => (Pi.single i (t a x) : R n) :=
  ht.update zero

@[semilinear] theorem ones : DefinableMap fun (_ : α) (_ : X) => (1 : R n) := pi fun _ => one

@[semilinear] theorem vector_le (hv : DefinableMap v) (hw : DefinableMap w) : Definable fun a x => v a x ≤ w a x :=
  Definable.all_finite fun i => (hv.apply i).le (hw.apply i)

end DefinableMap

end FourSphere
