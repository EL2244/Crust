import AC0OfParities.ExplicitBounds
import AC0OfParities.Asymptotics
import Shared.Complexity.Boolean.Switching
import Shared.LinearAlgebra.Estimates

/-!
# One layer of parity gates, anywhere (Corollary 8.3)

The parity gates cut the circuit into two circuits of AND and OR gates. A random restriction turns the lower one into decision
trees of depth `D`, and leaves a free variable in each inner sum of the hard function. Fixing all but one variable in each sum
then makes the parity gates polynomials of degree `D` and the hard function a generalized inner product. The upper circuit now
contradicts case (i) of Theorem 7.1.
-/

noncomputable section

namespace AC0OfParities

open Complexity Filter Finset

variable {Ω V W : Type} {m D s h : ℕ}

/-! ## Cutting the circuit at its parity gates -/

open Classical in
/-- A gate other than AND and OR is replaced by an AND, whose value nothing of interest will depend on. -/
def withoutParity (g : Gate) : Gate := ⟨g.arity, if GateSet.andOr g then g.fn else fun x => decide (∀ a, x a = true)⟩

theorem andOr_withoutParity (g : Gate) : GateSet.andOr (withoutParity g) := by
  by_cases hg : GateSet.andOr g
  · rwa [withoutParity, ite_eq_left hg]
  · rw [withoutParity, ite_eq_right hg]
    exact GateSet.withNegations.of ⟨g.arity, rfl⟩

theorem withoutParity_fn {g : Gate} (hg : GateSet.andOr g) (x) : (withoutParity g).fn x = g.fn x := congrFun (ite_eq_left hg) x

/-- Below the parity gates: a circuit of AND and OR gates computes all their arguments. -/
theorem OneParityLayer.exists_lower {C : Circuit V Unit} (one : OneParityLayer C) (size : C.size ≤ s) (depth : C.DepthAtMost h) :
    ∃ F : (V → Bool) → Source V C.size → Bool, MapInSizeDepth .andOr F s h ∧
      ∀ j, ¬GateSet.andOr (C.gate j) → ∀ a x, F x (C.arg j a) = C.wire x (C.arg j a) := by
  let lower : Circuit V (Source V C.size) := ⟨C.size, fun j => withoutParity (C.gate j), C.arg, id, C.acyclic⟩
  refine ⟨lower.eval, ⟨lower, fun _ => andOr_withoutParity _, size, depth, rfl⟩, fun j parity a x => ?_⟩
  have same : ∀ i, Relation.TransGen (fun i j => ∃ a, C.arg j a = .gate i) i j → lower.value x i = C.value x i := by
    refine C.gate_induction fun i ih path => ?_
    refine (lower.value_eq x i).trans (.trans ?_ (C.value_eq x i).symm)
    refine (withoutParity_fn ((one i j path).resolve_right parity) _).trans (congrArg _ (funext fun b => ?_))
    change lower.wire x (C.arg i b) = _
    cases e : C.arg i b
    exacts [rfl, rfl, ih b _ e ((Relation.TransGen.single ⟨b, e⟩).trans path)]
  refine (lower.eval_eq x _).trans ?_
  cases e : C.arg j a
  exacts [rfl, rfl, same _ (.single ⟨a, e⟩)]

/-- Above the parity gates: a circuit of AND and OR gates computes the output from their values and the input bits. -/
theorem hasCircuit_upper (C : Circuit V Unit) (size : C.size ≤ s) (depth : C.DepthAtMost h) {A : Set (Ω → ZMod 2)}
    (x : Ω → V → Bool) (inputs : ∀ v, (fun z => ofBool (x z v)) ∈ A)
    (gates : ∀ j, ¬GateSet.andOr (C.gate j) → (fun z => ofBool (C.value (x z) j)) ∈ A) :
    HasCircuit A (fun z => ofBool (C.eval (x z) ())) s h := by
  classical
  let cut : Source V C.size → Source A C.size
    | .input v => .input ⟨_, inputs v⟩
    | .const b => .const b
    | .gate j => if hj : GateSet.andOr (C.gate j) then .gate j else .input ⟨_, gates j hj⟩
  have uncut {w i} (e : cut w = .gate i) : w = .gate i := by
    rcases w with _ | _ | j <;> simp only [cut, reduceCtorEq] at e
    split_ifs at e
    cases e
    rfl
  let upper : Circuit A Unit := ⟨C.size, fun j => withoutParity (C.gate j), fun j a => cut (C.arg j a), fun _ => cut (C.out ()),
    fun j a i e => C.acyclic j a i (uncut e)⟩
  refine ⟨(upper.eval · ()), ⟨upper, fun _ => andOr_withoutParity _, size,
    depth.imp fun _ below j a i e => below j a i (uncut e), rfl⟩, fun z => ?_⟩
  let y (a : A) : Bool := toBool (a.1 z)
  have wire (w) (ih : ∀ i, w = .gate i → GateSet.andOr (C.gate i) → upper.value y i = C.value (x z) i) :
      upper.wire y (cut w) = C.wire (x z) w := by
    rcases w with v | b | j
    · exact toBool_ofBool _
    · rfl
    · simp only [cut]
      split_ifs with hj
      exacts [ih j rfl hj, toBool_ofBool _]
  have same : ∀ i, GateSet.andOr (C.gate i) → upper.value y i = C.value (x z) i := by
    refine C.gate_induction fun i ih hi => (upper.value_eq y i).trans (.trans ?_ (C.value_eq (x z) i).symm)
    exact (withoutParity_fn hi _).trans (congrArg _ (funext fun a => wire _ (ih a)))
  rw [toBool_ofBool, C.eval_eq]
  exact (upper.eval_eq y ()).trans (wire _ fun i _ => same i)

/-! ## Parities of decision trees are polynomials -/

/-- A decision tree of depth `D` that reads parities is a polynomial of degree `D`. -/
theorem tree_mem_polynomials {f : (V → Bool) → Bool} (tree : HasDecisionTree f D) {x : (W → ZMod 2) → V → Bool}
    (affine : ∀ v, (fun z => ofBool (x z v)) ∈ parities W) : (fun z => ofBool (f (x z))) ∈ polynomials W D := by
  refine tree.induction (P := fun D f => HasDegreeLE (fun z => ofBool (f (x z))) D) (fun _ _ => .const _) fun D v next ih => ?_
  refine (((ih false).mono D.le_succ).add (((ih true).sub (ih false)).mul (affine v))).congr fun z => ?_
  dsimp only
  cases x z v <;> simp [show ofBool true = 1 from rfl, show ofBool false = 0 from rfl]

/-- A parity gate does not raise the degree. -/
theorem parityGate_mem_polynomials {g : Gate} (hg : GateSet.andOrMod 2 g) (parity : ¬GateSet.andOr g)
    {x : (W → ZMod 2) → Fin g.arity → Bool} (args : ∀ a, (fun z => ofBool (x z a)) ∈ polynomials W D) :
    (fun z => ofBool (g.fn (x z))) ∈ polynomials W D := by
  obtain ⟨s, t, eq⟩ := (GateSet.andOrMod_iff.1 hg).resolve_left parity
  have literal : ∀ b c : Bool, (if b = c then 1 else 0) = ofBool b + ofBool (!c) := by decide
  have output : ∀ (t : Bool) (n : ZMod 2), ofBool (t ^^ decide (n = 0)) = n + ofBool (!t) := by decide
  refine ((HasDegreeLEIn.sum (I := univ) fun a _ => HasDegreeLEIn.add (args a) (.const (ofBool (!s a)))).add
    (.const (ofBool (!t)))).congr fun z => ?_
  simp only [eq, ← ZMod.natCast_eq_zero_iff, output, ← sum_boole, literal]

/-! ## The restriction -/

/-- Each of `h` restrictions leaves a variable free with probability `p`. The first term bounds the chance that one of `s` gates
needs a tree of depth `r`, and the second the chance that one of the `m * r` sums loses all its variables. -/
def failureBound (m r s h : ℕ) (p : ℝ) : ℝ := s * (5 * p * r) ^ r + m * r * Real.exp (-(m * p ^ h))

theorem eventually_failureBound_lt (h k : ℕ) {γ : ℝ} (pos : 0 < γ) (small : γ * h < 1) :
    ∀ᶠ m : ℕ in atTop, failureBound m (Nat.log 2 m / 2) (m ^ k) h ((m : ℝ) ^ (-γ)) < 1 := by
  have deep : ∀ᶠ m : ℕ in atTop, (m ^ k : ℕ) * (5 * (m : ℝ) ^ (-γ) * (Nat.log 2 m / 2 : ℕ)) ^ (Nat.log 2 m / 2) < 1 / 2 := by
    growth
  have fixed : ∀ᶠ m : ℕ in atTop, m * (Nat.log 2 m / 2 : ℕ) * Real.exp (-(m * ((m : ℝ) ^ (-γ)) ^ h)) < 1 / 2 := by growth
  filter_upwards [deep, fixed] with m deep fixed
  exact (add_lt_add deep fixed).trans_eq (add_halves 1)

/-- By the switching lemma, some restriction collapses a circuit to trees of depth `D` and leaves a free variable in each sum. -/
theorem exists_restriction {F : (Fin m × Fin (D + 1) × Fin m → Bool) → W → Bool} (hF : MapInSizeDepth .andOr F s h) (hD : 1 ≤ D)
    {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (rare : failureBound m (D + 1) s h p < 1) :
    ∃ ρ : Restriction _, (∀ w, HasDecisionTree (fun x => F (ρ.fill x) w) D) ∧ ∀ i j, ∃ t, ρ (i, j, t) = none := by
  have deep := hF.switching_levels (p := fun _ => p) (w := fun _ => D) (ε := (5 * p * (D + 1 : ℕ)) ^ (D + 1))
    (fun _ => h0) (fun _ => h1) (fun _ => hD) (fun _ => le_rfl) fun _ => by gcongr; omega
  rw [prod_const, card_range] at deep
  have cell : (restrictionCell (p ^ h)).pr (· ≠ none) = 1 - p ^ h := by
    simp [Law.pr, ex_restrictionCell (pow_nonneg h0 h) (pow_le_one₀ h0 h1)]
  have fixed (q : Fin m × Fin (D + 1)) :
      ((randomRestriction _ (p ^ h)).pr fun ρ => ∀ t : Fin m, ρ (q.1, q.2, t) ≠ none) ≤ Real.exp (-(m * p ^ h)) := by
    have := Law.pr_pi_forall_mem (fun _ => restrictionCell (p ^ h)) (univ.image fun t : Fin m => (q.1, q.2, t))
      fun _ => (· ≠ none)
    rw [prod_const, cell, card_image_of_injective _ fun _ _ e => by simpa using e, card_univ, Fintype.card_fin] at this
    exact (Law.pr_mono _ fun ρ all => forall_mem_image.2 fun t _ => all t).trans
      (this.trans_le (Real.one_sub_pow_le_exp_neg_mul (pow_le_one₀ h0 h1) m))
  have some_fixed := Law.pr_exists_le_card_mul_const _ fixed
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at some_fixed
  obtain ⟨ρ, -, good⟩ := Law.exists_not_of_pr_lt_one _ (((Law.pr_or_le _ _ _).trans (add_le_add deep some_fixed)).trans_lt rare)
  exact ⟨ρ, by simpa using good⟩

/-- Through one free variable in each sum, the sums can be given any values `z`, by an affine substitution. -/
theorem exists_substitution {r : ℕ} {ρ : Restriction (Fin m × Fin r × Fin m)} (free : ∀ i j, ∃ t, ρ (i, j, t) = none) :
    ∃ x : (Fin m × Fin r → ZMod 2) → _ → Bool, (∀ v, (fun z => ofBool (x z v)) ∈ parities _) ∧
      ∀ z i j, ∑ t, ofBool (ρ.fill (x z) (i, j, t)) = z (i, j) := by
  choose kept free using free
  let fixed (i j t) : ZMod 2 := ofBool ((ρ (i, j, t)).getD false)
  let x (z : Fin m × Fin r → ZMod 2) : Fin m × Fin r × Fin m → Bool :=
    fun (i, j, t) => toBool (if t = kept i j then z (i, j) - ∑ t, fixed i j t else 0)
  refine ⟨x, fun (i, j, t) => ?_, fun z i j => ?_⟩
  · simp only [x, ofBool_toBool]
    split_ifs
    exacts [(hasDegreeLE_apply _).sub (.const _), HasDegreeLEIn.const 0]
  · have bit (t) :
        ofBool (ρ.fill (x z) (i, j, t)) = fixed i j t + if t = kept i j then z (i, j) - ∑ t, fixed i j t else 0 := by
      split_ifs with ht
      · have zero : fixed i j (kept i j) = 0 := by simp [fixed, free, ofBool]
        simp [ht, Restriction.fill, free, x, zero]
      · simp [Restriction.fill, x, ht, fixed, toBool]
    simp [bit, sum_add_distrib]

/-- A circuit with one layer of parity gates for `sumProductSum` gives a circuit on polynomials for generalized inner product. -/
theorem OneParityLayer.hasCircuit_GIP {C : Circuit (Fin m × Fin (D + 1) × Fin m) Unit} (one : OneParityLayer C)
    (gates : C.Over (.andOrMod 2)) (size : C.size ≤ s) (depth : C.DepthAtMost h)
    (computes : ∀ x, C.eval x () = sumProductSum m (D + 1) x) (hD : 1 ≤ D) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (rare : failureBound m (D + 1) s h p < 1) : HasCircuit (polynomials _ D) (GIP m (D + 1)) s h := by
  obtain ⟨F, hF, lower⟩ := one.exists_lower size depth
  obtain ⟨ρ, trees, free⟩ := exists_restriction hF hD h0 h1 rare
  obtain ⟨x, affine, sums⟩ := exists_substitution free
  have upper := hasCircuit_upper C size depth (fun z => ρ.fill (x z))
    (fun v => tree_mem_polynomials (((HasDecisionTree.input v).restrict ρ).mono hD) affine) fun j parity => by
      have := parityGate_mem_polynomials (gates j) parity fun a => tree_mem_polynomials (trees (C.arg j a)) affine
      simpa only [lower j parity, ← C.value_eq] using this
  simp only [computes, sumProductSum, sums, ofBool_toBool] at upper
  exact upper

/-- **Corollary 8.3.** Take `p = m ^ (-1 / (h + 1))`. As `2 ^ D ≤ √m`, the `ν` of Theorem 7.1 is at least `m ^ (1/4)`. -/
theorem one_layer_is_weaker : OneLayerIsWeaker := by
  intro h k
  obtain ⟨γ, pos, small⟩ : ∃ γ : ℝ, 0 < γ ∧ γ * h < 1 :=
    ⟨1 / (h + 1), by positivity, by rw [one_div_mul_eq_div]; exact (div_lt_one (by positivity)).2 (lt_add_one _)⟩
  have sizes : ∀ᶠ m : ℕ in atTop, 1 ≤ m ∧ 2 ≤ Nat.log 2 m / 2 ∧ (m : ℝ) ^ (-γ) ≤ 1 := by growth
  have rare := eventually_failureBound_lt h k pos small
  have large : ∀ᶠ m : ℕ in atTop, (m : ℝ) ^ (1 / 4 : ℝ) ≤ m / (√m * (Nat.log 2 m : ℝ) ^ 2) := by growth
  filter_upwards [sizes, rare, large, eventually_not_hasCircuit h k (by norm_num : (0 : ℝ) < 1 / 4)]
    with m ⟨hm, two, hp⟩ rare large no_circuit
  obtain ⟨D, hD, eq⟩ : ∃ D, 1 ≤ D ∧ Nat.log 2 m / 2 = D + 1 := ⟨Nat.log 2 m / 2 - 1, by omega, by omega⟩
  rw [eq] at rare ⊢
  intro C gates size depth one computes
  refine no_circuit (hard_for_polynomials m D hm hD) (large.trans ?_)
    (one.hasCircuit_GIP gates size depth computes hD (by positivity) hp rare)
  have : 2 ^ (D * 2) ≤ m := Nat.pow_le_of_le_log (by omega) (by omega)
  have : (2 : ℝ) ^ D ≤ √m := Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact_mod_cast this)
  have : D ≤ Nat.log 2 m := by omega
  have : (0 : ℝ) < D := Nat.cast_pos.2 hD
  gcongr

/-! ## Two layers are enough -/

theorem inSizeDepth_sum [Fintype V] : InSizeDepth (.andOrMod 2) (fun x : V → Bool => toBool (∑ v, ofBool (x v))) 1 1 := by
  simpa using inSizeDepth_sum_add (V := V) 0

/-- With two layers of parity gates, the hard function has a small circuit of depth three. -/
theorem two_layers_suffice : TwoLayersSuffice := by
  intro m r
  have products (i : Fin m) := InSizeDepth.all (fun j : Fin r => inSizeDepth_sum.rename fun t : Fin m => (i, j, t))
    fun _ => GateSet.andOr.andOrMod
  have product (b : Fin r → ZMod 2) : ofBool (decide (∀ j, toBool (b j) = true)) = ∏ j, b j :=
    F2.prod_eq_ite _ _ (by simp [toBool])
  refine ((inSizeDepth_sum.comp (MapInSizeDepth.pi products)).mono (by simp [mul_add]) le_rfl).congr fun x => ?_
  exact congrArg toBool (sum_congr rfl fun i _ => by convert (product _).symm)

end AC0OfParities
