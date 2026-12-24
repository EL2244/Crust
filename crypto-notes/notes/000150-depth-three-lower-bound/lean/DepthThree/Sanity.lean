import DepthThree.Explicit
import DepthThree.Product.Criterion

/-!
# The definitions mean what the paper's do

Nothing here is needed for the theorems. These facts close the small distances between the definitions and the paper.
-/

noncomputable section

namespace DepthThree

open Complexity ProofSystems Finset

variable {ι : Type}

/-! ## Free negations save at most half of the gates

The paper's circuits have negations only at the inputs. Ours can imitate them, so our lower bounds hold for them. For
the upper bounds, De Morgan's laws remove the other negations at the cost of a factor `2`. -/

/-- A circuit of plain AND and OR gates whose inputs are the literals gives one of ours, of the same size and depth.
(The conditions leave room for the one gate that a negated variable takes here.) -/
theorem HasCircuit.of_literals {f : (ι → 𝔽₂) → 𝔽₂} {D n : ℕ} {F : (Literal ι → Bool) → Bool}
    (h : InSizeDepth (fun g => ∃ k, g = .and k ∨ g = .or k) F n D)
    (computes : ∀ x : ι → Bool, (F fun l => x l.1 == l.2) = decide (f (cubePoint x) = 1)) (hn : 1 ≤ n) (hD : 1 ≤ D) :
    HasCircuit D f n := by
  classical
  obtain ⟨S, small, network⟩ := inSizeDepth_iff_network.1 h
  let T := S.image fun u (x : ι → Bool) => u fun l => x l.1 == l.2
  have wire {d} {u : (Literal ι → Bool) → Bool} (hu : InNetwork (fun g => ∃ k, g = .and k ∨ g = .or k) ↑S d u) :
      ∃ (w : (ι → Bool) → Bool) (b : Bool), InNetwork .andOr ↑T d w ∧
      (∀ x : ι → Bool, (u fun l => x l.1 == l.2) = (b ^^ w x)) ∧ (b = true → ∃ i, w = fun x => x i) := by
    induction hu with
    | input d l =>
      exact ⟨_, !l.2, .input d l.1, fun x => (by decide : ∀ v c, (v == c) = (!c ^^ v)) _ _, fun _ => ⟨_, rfl⟩⟩
    | const d b => exact ⟨_, false, .const d b, fun _ => (Bool.false_xor b).symm, nofun⟩
    | @gate d g arg hg _ mem ih =>
      choose w b below eq _ using ih
      have plain : GateSet.andOr g := by
        have or {k} (x : Fin k → Bool) : decide (∃ i, x i = true) = (true ^^ decide (∀ i, x i = false)) :=
          Bool.eq_iff_iff.2 (by simp)
        obtain ⟨k, rfl | rfl⟩ := hg
        exacts [.of ⟨k, rfl⟩, GateSet.andOr_iff.2 ⟨fun _ => false, true, or⟩]
      have same (x : ι → Bool) : (g.fn fun a => arg a fun l => x l.1 == l.2) = (g.negate b false).fn fun a => w a x := by
        simp only [Gate.negate, eq, Bool.false_xor]
      exact ⟨_, false, .gate (g := g.negate b false) (plain.negate b false) below
        (mem_image.2 ⟨_, mem, funext same⟩), fun x => (same x).trans (Bool.false_xor _).symm, nofun⟩
  obtain ⟨w, _ | _, below, eq, literal⟩ := wire network
  · exact (inSizeDepth_iff_network.2 ⟨T, card_image_le.trans small, below⟩).congr fun x => by simp [← computes, eq]
  · obtain ⟨i, rfl⟩ := literal rfl
    exact (((inSizeDepth_forall (fun _ : Unit => true) true).rename fun _ => i).mono hn hD).congr fun x => by
      simp [← computes, eq]

/-- Whether a wire has the value `c`, computed from the literals `y` without negations. The gate `j` has the value `t j`
unless each of its arguments `a` has the value `s j a`. -/
def rail (C : Circuit ι Unit) (s : ∀ j, Fin (C.gate j).arity → Bool) (t : Fin C.size → Bool) (y : Literal ι → Bool) :
    Source ι C.size → Bool → Bool
  | .input i, c => y (i, c)
  | .const b, c => b == c
  | .gate j, c =>
    if c = t j then (Gate.or (C.gate j).arity).fn fun a => rail C s t y (C.arg j a) (!s j a)
    else (Gate.and (C.gate j).arity).fn fun a => rail C s t y (C.arg j a) (s j a)
termination_by w => match w with | .gate j => j.val + 1 | _ => 0
decreasing_by all_goals split; exacts [Nat.succ_lt_succ (C.acyclic j a _ ‹_›), Nat.succ_pos _]

/-- A circuit with `n` gates gives one of the same depth with `2n` plain AND and OR gates, whose inputs are the
literals. -/
theorem HasCircuit.without_negations {f : (ι → 𝔽₂) → 𝔽₂} {D n : ℕ} (h : HasCircuit D f n) :
    ∃ F : (Literal ι → Bool) → Bool, InSizeDepth (fun g => ∃ k, g = .and k ∨ g = .or k) F (2 * n) D ∧
      ∀ x : ι → Bool, (F fun l => x l.1 == l.2) = decide (f (cubePoint x) = 1) := by
  classical
  obtain ⟨C, gates, small, depth, computes⟩ := h
  choose s t fn using fun j => GateSet.andOr_iff.1 (gates j)
  let S := univ.image fun (g : Bool × Fin C.size) y => rail C s t y (.gate g.2) g.1
  refine ⟨fun y => rail C s t y (C.out ()) true,
    mapInSizeDepth_iff_network.2 ⟨S, card_image_le.trans (by simpa using small), fun _ => ?_⟩, fun x => ?_⟩
  · refine depth.induction (P := fun d w => ∀ c, InNetwork _ ↑S d fun y => rail C s t y w c) (fun d i c => ?_)
      (fun d b c => ?_) (fun d j ih c => ?_) _ _
    · simpa only [rail] using InNetwork.input d (i, c)
    · simpa only [rail] using InNetwork.const d (b == c)
    · have mem : (fun y => rail C s t y (.gate j) c) ∈ S := mem_image.2 ⟨(c, j), mem_univ _, rfl⟩
      simp only [rail] at mem ⊢
      split_ifs at mem ⊢
      exacts [.gate (g := .or _) ⟨_, .inr rfl⟩ (fun a => ih a _) mem,
        .gate (g := .and _) ⟨_, .inl rfl⟩ (fun a => ih a _) mem]
  · have value (w) : ∀ c, rail C s t (fun l => x l.1 == l.2) w c = (C.wire x w == c) := by
      refine depth.induction (P := fun _ w => ∀ c, rail C s t (fun l => x l.1 == l.2) w c = (C.wire x w == c))
        (fun _ i c => by rw [rail]; rfl) (fun _ b c => by rw [rail]; rfl) (fun _ j ih c => ?_) w
      rw [rail, show C.wire x (.gate j) = _ from C.value_eq x j, fn, Bool.eq_iff_iff]
      cases c <;> cases t j <;> simp [Gate.and, Gate.or, ih, Bool.eq_not]
    dsimp only
    rw [value, beq_true, ← C.eval_eq, computes]

/-! ## Correlation -/

/-- The supremum in `cnfCorrelation` is a maximum. -/
theorem isGreatest_cnfCorrelation [Fintype ι] (k : ℕ) (g : (ι → Bool) → ℝ) :
    IsGreatest {c | ∃ F : CNF ι, F.WidthAtMost k ∧ correlation g F.Holds = c} (cnfCorrelation k g) := by
  have : Nonempty {F : CNF ι // F.WidthAtMost k} := ⟨⟨[], nofun⟩⟩
  have finite : (Set.range fun F : {F : CNF ι // F.WidthAtMost k} => correlation g F.1.Holds).Finite :=
    (Set.finite_range (correlation g)).subset fun _ ⟨F, eq⟩ => ⟨_, eq⟩
  obtain ⟨F, eq⟩ := (Set.range_nonempty _).csSup_mem finite
  exact ⟨⟨F.1, F.2, eq⟩, fun _ ⟨F, width, eq⟩ => eq ▸ (narrow_iff_cnf.2 ⟨F, width, rfl⟩).correlation_le g⟩

/-- The quantity in `WidthReduction` is the paper's `μ_j(g, ρ)`, in which the CNF too is evaluated on the subcube. -/
theorem cnfCorrelation_fill [Fintype ι] (j : ℕ) (g : (ι → Bool) → ℝ) (ρ : Restriction ι) :
    (cnfCorrelation j fun x => g (ρ.fill x)) =
      ⨆ F : {F : CNF ι // F.WidthAtMost j}, correlation (fun x => g (ρ.fill x)) fun x => F.1.Holds (ρ.fill x) := by
  classical
  have : Nonempty {F : CNF ι // F.WidthAtMost j} := ⟨⟨[], nofun⟩⟩
  refine le_antisymm (cnfCorrelation_le fun S hS => ?_) (ciSup_le fun F =>
    ((narrow_iff_cnf.2 ⟨F.1, F.2, rfl⟩).comp fun i => (HasDecisionTree.input i).restrict ρ).correlation_le _)
  let P : Finset ι := {i | ρ i = none}
  refine (correlation_le_ex (unif_eq_bind_piecewise P) _ S).trans (Law.ex_le_const _ fun x => ?_)
  obtain ⟨F, width, holds⟩ := narrow_iff_cnf.1 (hS.comp (hasDecisionTree_piecewise P x))
  have outer (y) : ρ.fill (P.piecewise y x) = ρ.fill y :=
    funext fun i => by cases h : ρ i <;> simp [Restriction.fill, piecewise, P, h]
  have inner (y) : P.piecewise (ρ.fill y) x = P.piecewise y x :=
    funext fun i => by cases h : ρ i <;> simp [Restriction.fill, piecewise, P, h]
  exact le_ciSup_of_le (bddAbove_correlation _ _) ⟨F, width⟩ (by simp only [holds, outer, inner, le_rfl])

/-! ## Objects that fail -/

/-- A product of four variables is not cubic. -/
theorem not_hasDegreeLE_prod : ¬HasDegreeLE (fun x : Fin 4 → 𝔽₂ => ∏ i, x i) 3 := by
  rintro ⟨p, degree, eval⟩
  have zero := MvPolynomial.sum_eval_eq_zero p (by simpa using Nat.lt_succ_of_le degree)
  rw [← sum_congr rfl fun x _ => eval x] at zero
  exact absurd zero (by decide)

theorem isExplicitCubic_parity : IsExplicitCubic fun _ x => ∑ i, x i where
  degree _ := (HasDegreeLEIn.sum fun _ _ => .coord _).mono (by omega)
  polyTime := by polytime

/-- The classical circuits for parity have `2^O(n^(1/(D-1)))` gates at depth `D = d + 2`. -/
theorem size_parity_le [Fintype ι] {L d : ℕ} (h : Fintype.card ι ≤ L ^ (d + 1)) :
    size (d + 2) (fun x : ι → 𝔽₂ => ∑ i, x i) ≤ 2 ^ (L * (2 * d + 1)) + 1 :=
  (size_le_iff (by omega)).2 (((isAndOf_parity L d id 1 h).gate false).congr fun x => by simp)

open Filter Real in
/-- So parity, which is explicit and of degree one, stays below the lower bounds at depth three. -/
theorem size_three_parity_lt {c : ℝ} (pos : 0 < c) :
    ∀ᶠ n : ℕ in atTop, size 3 (fun x : Fin n → 𝔽₂ => ∑ i, x i) < (2 : ℝ) ^ (c * √(n * logb 2 n)) := by
  have large : ∀ᶠ n : ℕ in atTop, ((n.sqrt + 1) * 3 + 1 : ℕ) < c * √(n * logb 2 n) := by growth
  filter_upwards [large] with n large
  have circuit : size 3 _ ≤ 2 ^ ((n.sqrt + 1) * 3 + 1) :=
    (size_parity_le (ι := Fin n) (d := 1) (by simpa [sq] using (Nat.lt_succ_sqrt n).le)).trans
      (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _))
  refine lt_of_le_of_lt ?_ (rpow_lt_rpow_of_exponent_lt one_lt_two large)
  rw [rpow_natCast]
  exact_mod_cast circuit

/-- The bound on the width in `CorrelationBound` is needed: every function is correlated with a CNF of full width. -/
theorem half_le_cnfCorrelation [Fintype ι] (f : (ι → 𝔽₂) → 𝔽₂) : 1 / 2 ≤ cnfCorrelation (Fintype.card ι) (sign f) := by
  have level (b : Bool) : (unif (ι → Bool)).pr (fun x => decide (f (cubePoint x) = 1) ≠ b) ≤
      cnfCorrelation (Fintype.card ι) fun x => bitSign (decide (f (cubePoint x) = 1)) :=
    (Narrow.of_dependsOn (I := univ) le_rfl ((dependsOn_univ _).mono coe_univ.ge)).pr_le fun _ h => h
  have total := (unif (ι → Bool)).pr_not fun x => decide (f (cubePoint x) = 1) ≠ true
  have one := level false
  have zero := level true
  simp only [ne_eq, Bool.not_eq_false, Bool.not_eq_true] at total one zero
  change _ ≤ cnfCorrelation _ fun x => bitSign (decide (f (cubePoint x) = 1))
  linarith

/-- The exceptions in `CorrelationBound` exist: for `a = 0`, the correlation with the empty CNF is `1`. -/
theorem correlation_form_zero (m r : ℕ) :
    correlation (sign fun x => formOfParities m r (Sum.elim 0 x)) (CNF.Holds []) = 1 := by
  simp [correlation, sign, formOfParities, form, CNF.Holds, bitSign, BitType.toBool]

/-- Subfunctions that are all equal to `1` are not nearly orthogonal. An instance that meets the condition is
`nearOrthogonality_tripleProduct`. -/
theorem not_nearlyOrthogonalOn_one {A : Type} [Fintype A] [Fintype ι] [DecidableEq ι] {ε γ : ℝ} (hε : 0 < ε)
    {V : Finset ι} (hV : V.Nonempty) : ¬NearlyOrthogonalOn (A := A) (fun _ => 1) ε γ V := by
  intro h
  have pos : (0 : ℝ) < #V := Nat.cast_pos.2 hV.card_pos
  have lt : (2 : ℝ) ^ (-ε * #V) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by nlinarith)
  have := h (fun _ => false) fun _ => false
  simp only [mul_one, Law.ex_const, abs_one, lt, Law.pr_true] at this
  exact this.not_gt (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 (Real.rpow_pos_of_pos pos _)))

/-! ## The groups -/

/-- Every variable is in exactly one group. -/
theorem existsUnique_mem_group {m r : ℕ} (pos : 0 < r) (v : Fin m) : ∃! i, v ∈ group m r i := by
  have one : 0 < (v.val + 1) * r := by positivity
  have le : (v.val + 1) * r ≤ m * r := Nat.mul_le_mul_right r v.2
  have lt : ((v.val + 1) * r - 1) / m < r := Nat.div_lt_of_lt_mul (by omega)
  have mem : v ∈ group m r ⟨_, lt⟩ := by
    have := Nat.div_mul_le_self ((v.val + 1) * r - 1) m
    have := Nat.lt_div_mul_add (a := (v.val + 1) * r - 1) v.pos
    simp only [group, mem_filter, mem_univ, true_and, Nat.succ_mul _ m]
    omega
  exact ⟨_, mem, fun i hi => by_contra fun ne => disjoint_left.1 (group_disjoint m r ne) hi mem⟩

/-! ## The product of three polynomials -/

open Polynomial in
/-- `tripleProduct` is the coefficient of `X^(2b-2)` in the product of `∑ xᵢ X^i`, `∑ y_l X^l` and
`∑ a_t X^(2b-2-t)`. -/
theorem tripleProduct_eq_coeff {b : ℕ} (a : Fin (2 * b - 1) → 𝔽₂) (x y : Fin b → 𝔽₂) :
    tripleProduct b (Sum.elim a (Sum.elim x y)) =
      ((∑ i, monomial i.val (x i)) * (∑ l, monomial l.val (y l)) *
        ∑ t, monomial (2 * b - 2 - t.val) (a t)).coeff (2 * b - 2) := by
  rw [sum_mul_sum]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum, monomial_mul_monomial, finsetSum_coeff, coeff_monomial]
  refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
  rw [sum_eq_single_of_mem (⟨i.val + l.val, by omega⟩ : Fin (2 * b - 1)) (mem_univ _)
    fun t _ ne => ite_eq_right fun eq => ne (Fin.ext (by dsimp only; omega)), ite_eq_left (by dsimp only; omega)]
  exact mul_rotate _ _ _

end DepthThree
