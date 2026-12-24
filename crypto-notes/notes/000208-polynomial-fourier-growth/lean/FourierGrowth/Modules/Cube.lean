import FourierGrowth.Modules.Bars
import FourierGrowth.Modules.Fibres
import Shared.Algebra.MvPolynomial.Multilinear
/-!
# The whole cube (Sections 4.1 and 5.3)

The part of degree `j` of the ring Aₙ is the space of the functions of degree at most `j` on the cube. As a module, Aₙ
arises from A₀ by adding `n` free variables. A matrix of polynomials of degree `d` acts on R copies of it. It raises
degrees by `d`, and on the fibre at `x` it has the rank of P(x).
-/
noncomputable section
namespace FourierGrowth.GradedModule
open CategoryTheory Limits Module

variable {K : Type} [Field K] {m n R d : ℕ} {j k : ℤ} {S T x : Fin n → Bool} {f g : (Fin n → Bool) → K}

/-! ## Functions of bounded degree -/

/-- The product of the variables in `S`, as a function on the cube. -/
def monomial (S x : Fin n → Bool) : K := ∏ i, if S i then cubePoint x i else 1

@[simp] theorem monomial_bot : monomial (K := K) (⊥ : Fin n → Bool) = 1 := funext fun _ => Finset.prod_const_one

@[simp] theorem monomial_sup : monomial (K := K) (S ⊔ T) = monomial T * monomial S :=
  funext fun x => .trans (Finset.prod_congr rfl fun i _ => by
    rw [Pi.sup_apply]; cases S i <;> cases T i <;> simp +contextual [cubePoint]) Finset.prod_mul_distrib

@[simp] theorem monomial_oneVar (i : Fin n) : monomial (K := K) (oneVar i) x = if x i then 1 else 0 := by
  simp [monomial, oneVar, cubePoint]

@[simp] theorem monomial_cons (b : Bool) (x : Fin (n + 1) → Bool) :
    monomial (K := K) (Fin.cons b S) x = (if b then cubePoint x 0 else 1) * monomial S (Fin.tail x) :=
  Fin.prod_univ_succ _

variable (K n) in
/-- The functions of degree at most `j`. Only zero has a negative degree. -/
def degreeLE (j : ℤ) : Submodule K ((Fin n → Bool) → K) := .span K (monomial '' {S | weight S ≤ j})

theorem monomial_mem (small : weight S ≤ j) : monomial S ∈ degreeLE K n j := Submodule.subset_span ⟨S, small, rfl⟩

/-- To bound the degree after a linear map, it is enough to look at the monomials. -/
theorem map_mem_degreeLE (φ : ((Fin n → Bool) → K) →ₗ[K] (Fin m → Bool) → K)
    (monomials : ∀ S, weight S ≤ j → φ (monomial S) ∈ degreeLE K m k) (hf : f ∈ degreeLE K n j) :
    φ f ∈ degreeLE K m k :=
  Submodule.span_le (p := (degreeLE K m k).comap φ) |>.2 (Set.image_subset_iff.2 monomials) hf

theorem eq_zero_of_degree_neg (hf : f ∈ degreeLE K n j) (negative : j < 0) : f = 0 := by
  have (S : Fin n → Bool) : ¬ weight S ≤ j := by omega
  simpa [degreeLE, this] using hf

theorem monomial_mul_mem (fits : j + weight S ≤ k) (hf : f ∈ degreeLE K n j) : monomial S * f ∈ degreeLE K n k :=
  map_mem_degreeLE (.mulLeft K (monomial S)) (fun T small => by
    simpa using monomial_mem (K := K) ((zero_add _).ge.trans (fits_sup ((zero_add _).trans_le small) fits))) hf

theorem degreeLE_mono (le : j ≤ k) (hf : f ∈ degreeLE K n j) : f ∈ degreeLE K n k := by
  simpa using monomial_mul_mem (S := ⊥) (k := k) (by simpa) hf

/-- Multiplication by a polynomial of degree `d` raises degrees by at most `d`. -/
theorem mul_mem_degreeLE (hg : HasCubeDegreeLE g d) (le : j + d ≤ k) (hf : f ∈ degreeLE K n j) :
    g * f ∈ degreeLE K n k := by
  induction hg using HasDegreeLEIn.induction generalizing k with
  | const c d => exact Submodule.smul_mem _ c (degreeLE_mono (by omega) hf)
  | add g g' _ _ _ hg hg' => exact add_mul g g' f ▸ add_mem (hg le) (hg' le)
  | mul_coord g d l _ hg =>
    have one : weight (oneVar l) = 1 := by simp [weight, oneVar, Bool.toNat, Bool.cond_decide]
    convert monomial_mul_mem (S := oneVar l) (k := k) (by omega) (hg le_rfl) using 1
    exact funext fun x => by simp [cubePoint]

theorem mem_degreeLE (hf : HasCubeDegreeLE f d) (le : d ≤ j) : f ∈ degreeLE K n j := by
  simpa using mul_mem_degreeLE (j := 0) (k := j) hf (by simpa) (monomial_mem (S := ⊥) (by simp))

theorem mem_degreeLE_of_le (f : (Fin n → Bool) → K) (le : n ≤ j) : f ∈ degreeLE K n j :=
  mem_degreeLE (hasCubeDegreeLE_card f) (by simpa)

/-- The function f₀, in which the first variable is 0. -/
abbrev lowerHalf : ((Fin (n + 1) → Bool) → K) →ₗ[K] (Fin n → Bool) → K := .funLeft K K fun y => Fin.cons false y

/-- The function f₁ - f₀. -/
abbrev slope : ((Fin (n + 1) → Bool) → K) →ₗ[K] (Fin n → Bool) → K :=
  LinearMap.funLeft K K (fun y => (Fin.cons true y : Fin (n + 1) → Bool)) - lowerHalf

/-- The degree of f = f₀ + u (f₁ - f₀). -/
theorem mem_degreeLE_succ {f : (Fin (n + 1) → Bool) → K} :
    f ∈ degreeLE K (n + 1) j ↔ lowerHalf f ∈ degreeLE K n j ∧ slope f ∈ degreeLE K n (j + -1) := by
  have lower (b) (S : Fin n → Bool) : lowerHalf (K := K) (monomial (Fin.cons b S)) = if b then 0 else monomial S := by
    cases b <;> simp [funext_iff, cubePoint]
  have upper (b) (S : Fin n → Bool) : slope (K := K) (monomial (Fin.cons b S)) = if b then monomial S else 0 := by
    cases b <;> simp [funext_iff, cubePoint]
  have ignore {j} {g : (Fin n → Bool) → K} : g ∈ degreeLE K n j → g ∘ Fin.tail ∈ degreeLE K (n + 1) j :=
    map_mem_degreeLE (.funLeft K K Fin.tail) fun S small => by
      convert monomial_mem (K := K) (S := Fin.cons false S) (j := j) (by simpa) using 1
      simp [funext_iff]
  refine ⟨fun hf => ⟨map_mem_degreeLE _ ?_ hf, map_mem_degreeLE _ ?_ hf⟩, fun ⟨h₀, h₁⟩ => ?_⟩
  · simp +contextual [Fin.forall_fin_succ_pi, lower, monomial_mem]
  · simp only [Fin.forall_fin_succ_pi, upper]
    rintro (_ | _) S small
    exacts [zero_mem _, monomial_mem (by simp at small; omega)]
  · convert add_mem (ignore h₀) (monomial_mul_mem (S := Fin.cons true ⊥) (k := j) (by simp) (ignore h₁)) using 1
    simp [funext_iff, Fin.forall_fin_succ_pi, cubePoint]

/-! ## The module Aₙ -/

/-- Multiplication by a monomial. -/
def mulMonomial (fits : j + weight S ≤ k) : degreeLE K n j →ₗ[K] degreeLE K n k :=
  (LinearMap.mulLeft K (monomial S)).restrict fun _ => monomial_mul_mem fits

@[simp] theorem coe_mulMonomial (fits : j + weight S ≤ k) (f : degreeLE K n j) :
    (mulMonomial fits f).1 = monomial S * f.1 := rfl

variable (K n R)

/-- The ring Aₙ, as a module over itself. -/
abbrev cube : GradedModule K n :=
  ofAction (fun j => .of K (degreeLE K n j)) (fun _ _ _ => mulMonomial) (fun _ _ _ => Subtype.ext (by simp))
    fun _ _ _ _ _ _ _ _ => Subtype.ext (by simp [mul_assoc])

/-- A₀ = K[t] is the bar O₀. -/
def cubeZero : cube K 0 ≅ line K 0 := by
  refine isoMk (fun j =>
    { toFun f := ⟨f.1 ⊥, fun negative => congrFun (eq_zero_of_degree_neg f.2 (not_le.1 negative)) ⊥⟩
      invFun c := ⟨fun _ => c.1, ?_⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv f := Subtype.ext (funext fun _ => congrArg f.1 (Subsingleton.elim ..)) }) fun S j k fits f => ?_
  · obtain negative | nonneg := lt_or_ge j 0
    exacts [(c.2 negative.not_ge).symm ▸ zero_mem _, mem_degreeLE (d := 0) (.const _) nonneg]
  · refine Subtype.ext (show monomial S ⊥ * f.1 ⊥ = toOnlyIf K (0 ≤ k) (f.1 ⊥) from ?_)
    obtain negative | nonneg := lt_or_ge k 0
    · simp [eq_zero_of_degree_neg f.2 (show j < 0 by omega)]
    · rw [coe_toOnlyIf, ite_eq_left nonneg, monomial, Fin.prod_univ_zero, one_mul]

/-- Aₙ₊₁ = Ind Aₙ, because f = f₀ + u (f₁ - f₀). -/
def cubeSucc : cube K (n + 1) ≅ (cube K n).ind :=
  let split : ((Fin (n + 1) → Bool) → K) ≃ₗ[K] ((Fin n → Bool) → K) × ((Fin n → Bool) → K) :=
    { __ := lowerHalf.prod slope
      invFun g x := g.1 (Fin.tail x) + cubePoint x 0 * g.2 (Fin.tail x)
      left_inv f := by simp [funext_iff, Fin.forall_fin_succ_pi, cubePoint]
      right_inv g := by simp [Prod.ext_iff, funext_iff, cubePoint] }
  isoMk (fun j =>
    { toFun f := (⟨lowerHalf f.1, (mem_degreeLE_succ.1 f.2).1⟩, ⟨slope f.1, (mem_degreeLE_succ.1 f.2).2⟩)
      invFun g := ⟨split.symm (g.1, g.2), mem_degreeLE_succ.2 <|
        show split (split.symm _) ∈ (degreeLE K n j).prod (degreeLE K n (j + -1)) by simp⟩
      map_add' f g := Prod.ext rfl (Subtype.ext (slope.map_add f.1 g.1))
      map_smul' c f := Prod.ext rfl (Subtype.ext (slope.map_smul c f.1))
      left_inv f := Subtype.ext (split.symm_apply_apply f.1)
      right_inv g := have same := split.apply_symm_apply (g.1, g.2)
        Prod.ext (Subtype.ext (congrArg Prod.fst same)) (Subtype.ext (congrArg Prod.snd same)) })
    fun S _ _ _ _ => by
      induction S using Fin.consCases with | _ b S
      cases b <;> ext <;> simp [cubePoint, mul_sub]

/-- The module Aₙ^R. -/
abbrev cubes : GradedModule K n :=
  ofAction (fun j => .of K (Fin R → degreeLE K n j)) (fun _ _ _ fits => (mulMonomial fits).compLeft (Fin R))
    (fun _ fits v => funext fun s => (cube K n).act_self fits (v s))
    fun _ _ _ _ _ hS hT v => funext fun s => (cube K n).act_act hS hT (v s)

theorem isZero_cubes_zero : IsZero (cubes K n 0) := (isZero_iff _).2 fun _ => inferInstance

/-- The sequence 0 → Aₙ → Aₙ^(R+1) → Aₙ^R → 0. -/
abbrev cubesSucc : ShortComplex (GradedModule K n) :=
  .mk (X₁ := cube K n) (X₂ := cubes K n (R + 1)) (X₃ := cubes K n R)
    (homMk (fun _ => .vecCons .id 0) fun _ _ _ fits _ => funext fun s => by
      cases s using Fin.cases
      exacts [rfl, (mulMonomial (K := K) fits).map_zero.symm])
    (homMk (fun _ => .funLeft K _ Fin.succ) fun _ _ _ _ _ => rfl) rfl

theorem cubesSucc_shortExact : (cubesSucc K n R).ShortExact := by
  refine shortExact _ (fun _ _ _ h => congrFun h 0) (fun _ v => ⟨fun zero => ⟨v 0, ?_⟩, ?_⟩)
    fun _ v => ⟨Fin.cons 0 v, rfl⟩
  · exact funext (Fin.cases rfl (congrFun zero.symm))
  · rintro ⟨_, rfl⟩
    rfl

variable {K n R}

theorem isFinite_cube : ∀ {n}, (cube K n).IsFinite
  | 0 => isFinite_line.of_iso (cubeZero K).symm
  | n + 1 => isFinite_cube.ind.of_iso (cubeSucc K n).symm

theorem isFinite_cubes : (cubes K n R).IsFinite :=
  have one := isFinite_cube (K := K) (n := n)
  ⟨fun _ => inferInstance, one.low.mono fun _ _ => inferInstance, one.high.mono fun _ h => h.comp_left⟩

/-! ## The fibres of Aₙ^R -/

/-- The value of a vector of functions at a point. -/
def evaluate (x : Fin n → Bool) : (cubes K n R).Ungraded →ₗ[K] Fin R → K :=
  onClasses (fun j => (LinearMap.proj x ∘ₗ (degreeLE K n j).subtype).compLeft (Fin R)) fun _ _ _ v =>
    funext fun s => show monomial ⊥ x * (v s).1 x = (v s).1 x by simp

theorem evaluate_classOf (v : Fin R → degreeLE K n j) (s) :
    evaluate x ((cubes K n R).classOf j v) s = (v s).1 x := by
  rw [evaluate, onClasses_classOf]
  rfl

theorem evaluate_ext {w w' : (cubes K n R).Ungraded} (same : ∀ x, evaluate x w = evaluate x w') : w = w' := by
  obtain ⟨j, v, difference⟩ := exists_classOf (w - w')
  obtain rfl : v = 0 := by
    ext s x
    rw [← evaluate_classOf v, difference, map_sub, same, sub_self]
    rfl
  rw [← sub_eq_zero, ← difference, map_zero]

theorem evaluate_select (i b) (w : (cubes K n R).Ungraded) :
    evaluate x ((cubes K n R).select i b w) = if x i = b then evaluate x w else 0 := by
  have times : evaluate x ((cubes K n R).times (oneVar i) w) = monomial (K := K) (oneVar i) x • evaluate x w := by
    obtain ⟨j, v, rfl⟩ := exists_classOf w
    rw [← classOf_act le_rfl]
    exact funext fun s => (evaluate_classOf ..).trans (congrArg (_ * ·) (evaluate_classOf v s).symm)
  cases b <;> cases h : x i <;> simp [select, times, h]

/-- The fibre at `x` consists of the vectors of functions that vanish at all other points. -/
theorem mem_classesAt_cubes {w : (cubes K n R).Ungraded} :
    w ∈ (cubes K n R).classesAt x ↔ ∀ y ≠ x, evaluate y w = 0 := by
  refine ⟨fun mem y ne => ?_, fun zero i => evaluate_ext fun y => ?_⟩
  · obtain ⟨i, differ⟩ := Function.ne_iff.1 ne
    rw [← mem i, evaluate_select, ite_eq_right differ]
  · rw [evaluate_select, ite_eq_left_iff]
    exact fun differ => (zero y fun eq => differ (congrFun eq i)).symm

theorem map_evaluate (x : Fin n → Bool) : ((cubes K n R).classesAt x).map (evaluate x) = ⊤ :=
  eq_top_iff.2 fun c _ => ⟨(cubes K n R).classOf n fun s => ⟨Pi.single x (c s), mem_degreeLE_of_le _ le_rfl⟩,
    mem_classesAt_cubes.2 fun _ ne => funext fun s => (evaluate_classOf _ s).trans (by simp [ne]),
    funext fun s => (evaluate_classOf _ s).trans (by simp)⟩

/-! ## Matrices of polynomials -/

variable (P : (Fin n → Bool) → Matrix (Fin R) (Fin R) K) (degree : ∀ s t, HasCubeDegreeLE (P · s t) d)

/-- Multiplication by a matrix of polynomials of degree `d`, into degree `j`. -/
def mulMatrix (j : ℤ) : (Fin R → degreeLE K n (j + -d)) →ₗ[K] Fin R → degreeLE K n j :=
  .pi fun s => ∑ t, (LinearMap.mulLeft K (P · s t)).restrict (p := degreeLE K n (j + -d))
    (fun _ => mul_mem_degreeLE (degree s t) (by omega)) ∘ₗ .proj t

theorem mulMatrix_apply (v s) : (mulMatrix P degree j v s).1 x = (P x).mulVec (fun t => (v t).1 x) s := by
  simp only [mulMatrix, LinearMap.pi_apply, LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]
  rfl

/-- It is a homomorphism Aₙ^R(-d) → Aₙ^R. -/
def multiply : (twistFunctor K n (-d)).obj (cubes K n R) ⟶ cubes K n R :=
  homMk (A := (cubes K n R).twist (-d)) (mulMatrix P degree) fun S j k fits v => by
    ext s x
    change (mulMatrix P degree k (fun t => mulMonomial (S := S) (j := j + -d) (by omega) (v t)) s).1 x =
      monomial S x * (mulMatrix P degree j v s).1 x
    simp [mulMatrix_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]

/-- If `P` is idempotent at every point, then e² = t^d e. -/
theorem multiply_idempotent (idempotent : ∀ x, P x * P x = P x) :
    (twistFunctor K n (-d)).map (multiply P degree) ≫ multiply P degree =
      (twistFunctor K n (-d)).map (multiply P degree) ≫ (timesT K n d d.cast_nonneg).app (cubes K n R) :=
  hom_ext fun j (v : Fin R → degreeLE K n (j + -d + -d)) => funext fun s => Subtype.ext <| funext fun x =>
    show (mulMatrix P degree j (mulMatrix P degree _ v) s).1 x = monomial ⊥ x * (mulMatrix P degree _ v s).1 x by
      simp [mulMatrix_apply, idempotent]

theorem finrank_range_multiply (x) :
    finrank K (LinearMap.range ((fibre x).map (multiply P degree)).hom) = (P x).rank := by
  refine (finrank_range_fibre (M := cubes K n R) d.cast_nonneg (multiply P degree) (evaluate x) (P x).mulVecLin
    (fun w mem zero => evaluate_ext fun y => ?_) fun j v => funext fun s => ?_).trans ?_
  · obtain rfl | ne := eq_or_ne y x
    exacts [by simpa, by simpa using mem_classesAt_cubes.1 mem y ne]
  · rw [evaluate_classOf, funext (evaluate_classOf v)]
    exact mulMatrix_apply P degree v s
  · rw [map_evaluate, Submodule.map_top, Matrix.rank]

end FourierGrowth.GradedModule
