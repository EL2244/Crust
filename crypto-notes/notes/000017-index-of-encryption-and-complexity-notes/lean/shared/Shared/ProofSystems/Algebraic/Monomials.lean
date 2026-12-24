import Shared.ProofSystems.Algebraic.Multilinear
import Shared.ProofSystems.Expansion.Basic
/-!
# Monomials on the cube

The multilinear monomials are a basis of the functions on the cube. Fixing variables turns a monomial into a smaller one or
into zero, and the polynomial of a clause has as many variables as its degree.
-/
noncomputable section
namespace ProofSystems.PolynomialCalculus
variable {V : Type} (K : Type) [Field K]

/-- The product of the variables in `T`. -/
def term (T : Finset V) : (V → Bool) → K := fun x => if ∀ v ∈ T, x v = true then 1 else 0

/-- The linear combinations of the monomials whose sets of variables satisfy `P`. -/
def spanOf (P : Finset V → Prop) : Submodule K ((V → Bool) → K) := Submodule.span K (term K '' {T | P T})

variable {K} {P Q : Finset V → Prop} {f : (V → Bool) → K} {T A : Finset V} {M : Submodule K ((V → Bool) → K)}

theorem term_empty : term K (∅ : Finset V) = 1 := by
  funext x; simp [term]

theorem term_mem (h : P T) : term K T ∈ spanOf K P := Submodule.subset_span ⟨T, h, rfl⟩

theorem mem_of_mem_spanOf (hf : f ∈ spanOf K P) (h : ∀ T, P T → term K T ∈ M) : f ∈ M :=
  Submodule.span_le.2 (by rintro _ ⟨T, hT, rfl⟩; exact h T hT) hf

theorem spanOf_mono (hf : f ∈ spanOf K P) (h : ∀ T, P T → Q T) : f ∈ spanOf K Q :=
  mem_of_mem_spanOf hf fun T hT => term_mem (h T hT)

theorem map_mem_of_mem_spanOf (L : ((V → Bool) → K) →ₗ[K] (V → Bool) → K) (hf : f ∈ spanOf K P)
    (h : ∀ T, P T → L (term K T) ∈ M) : L f ∈ M :=
  mem_of_mem_spanOf (M := M.comap L) hf h

/-- A function of degree at most `d` is a combination of monomials in at most `d` variables each. -/
theorem mem_spanOf_of_degree {d : ℕ} (hf : HasCubeDegreeLE f d) : f ∈ spanOf K fun T => T.card ≤ d := by
  obtain ⟨p, hp, hf⟩ := hf
  have : f = ∑ s ∈ p.support, p.coeff s • term K s.support := by
    funext x
    rw [hf, MvPolynomial.eval_eq, Finset.sum_apply]
    refine Finset.sum_congr rfl fun s _ => congrArg (p.coeff s * ·) ?_
    by_cases h : ∀ v ∈ s.support, x v = true
    · rw [term, ite_eq_left h]
      exact Finset.prod_eq_one fun v hv => by simp [cubePoint, h v hv]
    · rw [term, ite_eq_right h]
      obtain ⟨v, hv, hx⟩ := not_forall₂.1 h
      exact Finset.prod_eq_zero hv (by simp [cubePoint, hx, Finsupp.mem_support_iff.1 hv])
  rw [this]
  refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ (term_mem ?_)
  refine le_trans ?_ ((Finset.le_sup (f := fun s : V →₀ ℕ => s.sum fun _ e => e) hs).trans hp)
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun v hv => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hv)

variable [DecidableEq V]

theorem coordinate_mul_term (v : V) (T : Finset V) : coordinate K v * term K T = term K (insert v T) := by
  funext x
  cases h : x v <;> simp [coordinate, term, h]

theorem coordinate_mul_mem (v : V) (hf : f ∈ spanOf K P) (h : ∀ T, P T → Q (insert v T)) :
    coordinate K v * f ∈ spanOf K Q :=
  map_mem_of_mem_spanOf (LinearMap.mulLeft K (coordinate K v)) hf fun T hT => by
    rw [LinearMap.mulLeft_apply, coordinate_mul_term]
    exact term_mem (h T hT)

/-! ## Fixing variables -/

/-- Give all variables in `A` the value `b`. -/
def fix (A : Finset V) (b : Bool) : ((V → Bool) → K) →ₗ[K] (V → Bool) → K where
  toFun f x := f fun v => if v ∈ A then b else x v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem fix_apply (b : Bool) (x : V → Bool) : fix A b f x = f fun v => if v ∈ A then b else x v := rfl

theorem fix_term (b : Bool) :
    fix A b (term K T) = if ∀ v ∈ T, v ∈ A → b = true then term K (T \ A) else 0 := by
  funext x
  rw [fix_apply]
  split
  · exact if_congr (by simp only [Finset.mem_sdiff]; grind) rfl rfl
  · exact ite_eq_right (by grind)

theorem fix_term_of_disjoint (b : Bool) (h : ∀ v ∈ T, v ∉ A) : fix A b (term K T) = term K T := by
  funext x
  exact if_congr (forall₂_congr fun v hv => by simp [h v hv]) rfl rfl

theorem fix_mem (A : Finset V) (b : Bool) (hf : f ∈ spanOf K P) (h : ∀ T, P T → Q (T \ A)) :
    fix A b f ∈ spanOf K Q :=
  map_mem_of_mem_spanOf _ hf fun T hT => by
    rw [fix_term]
    split
    · exact term_mem (h T hT)
    · exact Submodule.zero_mem _

/-! ## Subcubes and clauses -/

variable (K) in
/-- The indicator function of the points that agree with `a` on `A`. -/
def subcube (A : Finset V) (a : V → Bool) : (V → Bool) → K := fun x => if ∀ v ∈ A, x v = a v then 1 else 0

theorem subcube_mem (A : Finset V) (a : V → Bool) : subcube K A a ∈ spanOf K (· ⊆ A) := by
  induction A using Finset.induction_on with
  | empty =>
    have : subcube K ∅ a = term K ∅ := by funext x; simp [subcube, term]
    exact this ▸ term_mem (Finset.Subset.refl _)
  | insert v A _ ih =>
    have h₁ : subcube K A a ∈ spanOf K (· ⊆ insert v A) := spanOf_mono ih fun T hT => hT.trans (Finset.subset_insert _ _)
    have h₂ : coordinate K v * subcube K A a ∈ spanOf K (· ⊆ insert v A) :=
      coordinate_mul_mem v ih fun T hT => Finset.insert_subset_insert v hT
    cases ha : a v
    · have : subcube K (insert v A) a = subcube K A a - coordinate K v * subcube K A a := by
        funext x; cases hx : x v <;> simp [subcube, coordinate, ha, hx]
      exact this ▸ Submodule.sub_mem _ h₁ h₂
    · have : subcube K (insert v A) a = coordinate K v * subcube K A a := by
        funext x; cases hx : x v <;> simp [subcube, coordinate, ha, hx]
      exact this ▸ h₂

/-- A subcube has the degree of its codimension: a difference in one of its variables lowers both by one. -/
theorem subcube_notMem (A : Finset V) (a : V → Bool) : subcube K A a ∉ spanOf K fun T => T.card < A.card := by
  induction A using Finset.induction_on with
  | empty =>
    intro h
    have : subcube K ∅ a = 0 := (Submodule.mem_bot K).1 (mem_of_mem_spanOf h fun T hT => absurd hT (by simp))
    simpa [subcube] using congrFun this a
  | insert v A hv ih =>
    intro h
    have hne : ∀ u ∈ A, u ≠ v := fun u hu e => hv (e ▸ hu)
    have : subcube K A a = (fix {v} (a v) - fix {v} (!a v) : ((V → Bool) → K) →ₗ[K] _) (subcube K (insert v A) a) := by
      funext x
      simp +contextual [fix_apply, subcube, hne]
    refine ih (this ▸ map_mem_of_mem_spanOf _ h fun T hT => ?_)
    rw [LinearMap.sub_apply]
    by_cases hvT : v ∈ T
    · have smaller (b : Bool) : fix {v} b (term K T) ∈ spanOf K fun T => T.card < A.card := by
        refine fix_mem (P := (· = T)) _ _ (term_mem rfl) ?_
        rintro U rfl
        rw [Finset.sdiff_singleton_eq_erase]
        have := Finset.card_erase_lt_of_mem hvT
        have := Finset.card_insert_le v A
        omega
      exact Submodule.sub_mem _ (smaller _) (smaller _)
    · have : ∀ u ∈ T, u ∉ ({v} : Finset V) := fun u hu e => hvT (Finset.mem_singleton.1 e ▸ hu)
      rw [fix_term_of_disjoint _ this, fix_term_of_disjoint _ this, sub_self]
      exact Submodule.zero_mem _

theorem holds_of_agree {C : Clause V} {x y : V → Bool} (h : ∀ v ∈ C.vars, y v = x v) : C.Holds x → C.Holds y :=
  fun ⟨l, hl, e⟩ => ⟨l, hl, (h _ (Clause.mem_vars.2 ⟨l.2, hl⟩)).trans e⟩

theorem falsity_eq_subcube {C : Clause V} {a : V → Bool} (ha : ¬C.Holds a) : C.falsity K = subcube K C.vars a := by
  funext x
  by_cases hx : C.Holds x
  · rw [Clause.falsity, ite_eq_left hx, subcube, ite_eq_right fun h => ha (holds_of_agree (fun v hv => (h v hv).symm) hx)]
  · rw [Clause.falsity, ite_eq_right hx, subcube, ite_eq_left]
    intro v hv
    obtain ⟨b, hb⟩ := Clause.mem_vars.1 hv
    have h₁ : x v ≠ b := fun e => hx ⟨_, hb, e⟩
    have h₂ : a v ≠ b := fun e => ha ⟨_, hb, e⟩
    rw [Bool.eq_not_of_ne h₁, Bool.eq_not_of_ne h₂]

/-- A clause of degree at most `d` is a tautology or has at most `d` variables. -/
theorem falsity_cases {C : Clause V} {d : ℕ} (h : HasCubeDegreeLE (C.falsity K) d) :
    C.falsity K = 0 ∨ C.vars.card ≤ d ∧ C.falsity K ∈ spanOf K (· ⊆ C.vars) := by
  by_cases hC : ∀ x, C.Holds x
  · exact .inl (funext fun x => ite_eq_left (hC x))
  · obtain ⟨a, ha⟩ := not_forall.1 hC
    have h := mem_spanOf_of_degree h
    rw [falsity_eq_subcube ha] at h ⊢
    exact .inr ⟨Nat.le_of_not_lt fun hd => subcube_notMem _ a (spanOf_mono h fun T hT => Nat.lt_of_le_of_lt hT hd),
      subcube_mem _ a⟩

/-! ## The monomials are a basis -/

theorem linearIndependent_term : LinearIndependent K (term K (V := V)) := by
  refine linearIndependent_iff'.2 fun s c h T => ?_
  induction T using Finset.strongInduction with
  | H T ih =>
    intro hT
    have := congrFun h fun v => decide (v ∈ T)
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem T hT] at this
    · simpa [term] using this
    · intro U hU hne
      by_cases hUT : U ⊆ T
      · simp [ih U (lt_of_le_of_ne hUT hne) hU]
      · have : term K U (fun v => decide (v ∈ T)) = 0 := ite_eq_right fun h => hUT fun v hv => of_decide_eq_true (h v hv)
        simp [this]

variable [Fintype V]

theorem mem_spanOf_all (f : (V → Bool) → K) : f ∈ spanOf K fun _ => True := by
  have : f = ∑ a, f a • subcube K Finset.univ a := by
    funext x
    simp [Finset.sum_apply, subcube, ← funext_iff]
  rw [this]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (spanOf_mono (subcube_mem _ a) fun _ _ => trivial)

/-- A linear map can take any values on the monomials. -/
theorem exists_linearMap (g : Finset V → (V → Bool) → K) :
    ∃ R : ((V → Bool) → K) →ₗ[K] (V → Bool) → K, ∀ T, R (term K T) = g T := by
  have spans : ⊤ ≤ Submodule.span K (Set.range (term K (V := V))) := fun f _ =>
    mem_of_mem_spanOf (mem_spanOf_all f) fun T _ => Submodule.subset_span ⟨T, rfl⟩
  refine ⟨(Module.Basis.mk linearIndependent_term spans).constr K g, fun T => ?_⟩
  rw [← Module.Basis.mk_apply linearIndependent_term spans, Module.Basis.constr_basis]

end ProofSystems.PolynomialCalculus
