import MALowerBound.World

/-!
# Arithmetizing formulas

A formula of polynomial size in the bits `ξ v` becomes a polynomial of low degree that is easy to evaluate: AND is a
product, NOT is `1 - x`, and a question to the oracle is a value of its low-degree extension.

No syntax of formulas is needed. We call a predicate `Arithmetized` if it has such a polynomial, and show that the
connectives, and the quantifiers over polynomially many values, preserve this property.
-/

noncomputable section

namespace MALowerBound

open Complexity Classical

variable {W : World} {V V' α α' : Type} [Coded V] [Coded V'] {e : α → Tree} {e' : α' → Tree}

/-- The polynomials `g a`, in variables with names in `V`, are evaluated in polynomial time at any point whose
coordinates are computed in polynomial time, over any field of polynomial size. -/
def EasyToEvaluate (W : World) (e : α → Tree) (g : α → ∀ κ, (V → W.𝔽 κ) → W.𝔽 κ) : Prop :=
  ∀ ⦃α' : Type⦄ ⦃e' : α' → Tree⦄ (φ : α' → α) (κ : α' → ℕ) (p : ∀ a, V → W.𝔽 (κ a)),
    PTree e' (fun a => e (φ a)) → PTime e' κ → PBound e' (fun a => 2 ^ κ a) →
    PTime (ext e' fun _ => V) (fun x => p x.1 x.2) → PTimeWith W.O e' fun a => g (φ a) (κ a) (p a)

/-- Over each field, the predicate `P a` agrees on Boolean points with a polynomial that has low degree and is easy to
evaluate. -/
def Arithmetized (W : World) (e : α → Tree) (P : α → (V → Bool) → Prop) : Prop :=
  ∃ (g : α → ∀ κ, (V → W.𝔽 κ) → W.𝔽 κ) (D : α → ℕ), (∀ a κ ξ, g a κ (cubePoint ξ) = if P a ξ then 1 else 0) ∧
    (∀ a κ, HasDegreeLE (g a κ) (D a)) ∧ PTime e D ∧ EasyToEvaluate W e g

namespace Arithmetized

variable {P Q : α → (V → Bool) → Prop}

theorem congr (h : Arithmetized W e P) (same : ∀ a ξ, Q a ξ ↔ P a ξ) : Arithmetized W e Q := by
  rwa [show Q = P from funext fun a => funext fun ξ => propext (same a ξ)]

/-- Computed parameters are substituted, and each variable is renamed or set to 0. -/
theorem subst (h : Arithmetized W e P) (φ : α' → α) (name : α' → V → Option V') (hφ : PTree e' fun a => e (φ a))
    (hname : PTime (ext e' fun _ => V) fun x => name x.1 x.2) :
    Arithmetized W e' fun a ξ => P (φ a) fun v => (name a v).elim false ξ := by
  obtain ⟨g, D, agrees, degree, hD, easy⟩ := h
  refine ⟨fun a κ p => g (φ a) κ fun v => (name a v).elim 0 p, fun a => D (φ a),
    fun a κ ξ => Eq.trans (congrArg _ (funext fun v => by cases h : name a v <;> simp [cubePoint, h])) (agrees _ _ _),
    fun a κ => (degree _ _).comp_affine fun v => ?_, hD.pull φ hφ, fun _ _ ψ κ p hψ hκ small hp => ?_⟩
  · cases name a v
    exacts [.const 0, hasDegreeLE_apply _]
  · have := hname.pull _ (hψ.ext_map fun _ => V)
    exact easy (fun a => φ (ψ a)) κ _ (hφ.pull ψ hψ) hκ small
      (.optionElim this (by ptime) (hp.pull _ (ptree_ext.ext_map fun _ => V')))

/-! ## Atoms -/

/-- A condition on the parameters alone. -/
theorem of_pdec {c : α → Prop} (h : PDec e c) : Arithmetized W e fun a (_ : V → Bool) => c a := by
  refine ⟨fun a _ _ => if c a then 1 else 0, fun _ => 0, fun _ _ _ => rfl, fun _ _ => .const _, .const 0,
    fun _ _ φ κ p hφ hκ small _ => PTime.oTime ?_⟩
  have := h.pull φ hφ
  ptime

/-- A variable. -/
theorem var {v : α → V} (h : PTime e v) : Arithmetized W e fun a ξ => ξ (v a) = true :=
  ⟨fun a _ p => p (v a), fun _ => 1, fun _ _ _ => by simp [cubePoint], fun _ _ => hasDegreeLE_apply _, .const 1,
    fun _ _ φ _ p hφ _ _ hp => (PTime.subst (f := p) hp (h.pull φ hφ)).oTime⟩

/-- A question to the oracle, about a string of variables. -/
theorem ask {n : α → ℕ} {v : ∀ a, Fin (n a) → V} (hn : PTime e n) (hv : PTime e v) :
    Arithmetized W e fun a ξ => (List.ofFn fun i => ξ (v a i)) ∈ W.A := by
  obtain ⟨c, degree⟩ := W.degree
  refine ⟨fun a κ p => W.extension κ (n a) fun i => p (v a i), fun a => c * n a, fun _ _ _ => W.agrees _ _ _,
    fun _ _ => (degree _ _).comp_affine fun _ => hasDegreeLE_apply _, by ptime, fun _ e' φ κ p hφ hκ _ hp => ?_⟩
  have hn := hn.pull φ hφ
  have point : PTime e' fun a i => p a (v (φ a) i) :=
    .lam (by ptime) (PTime.substAlong (f := p) hp Sigma.fst ptree_ext (hv.pull φ hφ).unlam)
  exact OTime.pull W.fast (fun a => ⟨κ a, n (φ a), fun i => p a (v (φ a) i)⟩) (hκ.pair (hn.pair point))

/-! ## Connectives -/

protected theorem not (h : Arithmetized W e P) : Arithmetized W e fun a ξ => ¬P a ξ := by
  obtain ⟨g, D, agrees, degree, hD, easy⟩ := h
  exact ⟨fun a κ p => 1 - g a κ p, D, fun a κ ξ => by by_cases h : P a ξ <;> simp [agrees, h],
    fun a κ => .sub (.const 1) (degree a κ), hD,
    fun _ _ φ κ p hφ hκ small hp => OTime.apply (easy φ κ p hφ hκ small hp) fun _ y => 1 - y⟩

protected theorem and (h : Arithmetized W e P) (h' : Arithmetized W e Q) :
    Arithmetized W e fun a ξ => P a ξ ∧ Q a ξ := by
  obtain ⟨g, D, agrees, degree, hD, easy⟩ := h
  obtain ⟨g', D', agrees', degree', hD', easy'⟩ := h'
  refine ⟨fun a κ p => g a κ p * g' a κ p, fun a => D a + D' a,
    fun a κ ξ => by by_cases h : P a ξ <;> simp [agrees, agrees', h], fun a κ => (degree a κ).mul (degree' a κ),
    by ptime, fun _ _ φ κ p hφ hκ small hp => ?_⟩
  exact (OTime.pair (easy φ κ p hφ hκ small hp) (easy' φ κ p hφ hκ small hp)).apply fun _ y => y.1 * y.2

protected theorem or (h : Arithmetized W e P) (h' : Arithmetized W e Q) : Arithmetized W e fun a ξ => P a ξ ∨ Q a ξ :=
  (h.not.and h'.not).not.congr fun _ _ => by tauto

protected theorem iff (h : Arithmetized W e P) (h' : Arithmetized W e Q) : Arithmetized W e fun a ξ => P a ξ ↔ Q a ξ :=
  ((h.and h').or (h.not.and h'.not)).congr fun _ _ => by tauto

/-- Any computed function of one variable. -/
theorem of_var {v : α → V} (c : α → Bool → Prop) (hv : PTime e v) (hc : ∀ b, PDec e (c · b)) :
    Arithmetized W e fun a ξ => c a (ξ (v a)) :=
  (((var hv).and (of_pdec (hc true))).or ((var hv).not.and (of_pdec (hc false)))).congr fun a ξ => by
    cases ξ (v a) <;> simp

/-! ## Quantifiers -/

variable {β : α → Type} [∀ a, Coded (β a)] {R : ∀ a, β a → (V → Bool) → Prop}

theorem forall_mem {s : ∀ a, Finset (β a)} (hs : PTime e s) (h : Arithmetized W (ext e β) fun x => R x.1 x.2) :
    Arithmetized W e fun a ξ => ∀ b ∈ s a, R a b ξ := by
  obtain ⟨g, D, agrees, degree, hD, easy⟩ := h
  refine ⟨fun a κ p => ∏ b ∈ s a, g ⟨a, b⟩ κ p, fun a => ∑ b ∈ s a, D ⟨a, b⟩, fun a κ ξ => ?_,
    fun a κ => .prod fun _ _ => degree _ _, .sumNat hs hD, fun _ e' φ κ p hφ hκ small hp => ?_⟩
  · simp only [agrees, Finset.prod_boole]
    congr
  · have factor : PTimeWith W.O (ext e' fun a => β (φ a)) fun x => g ⟨φ x.1, x.2⟩ (κ x.1) (p x.1) :=
      easy _ _ _ (hφ.ext_map β) hκ.weaken (by ptime) (hp.pull _ (ptree_ext.ext_map fun _ => V))
    exact ((OTime.map (f := fun a b => g ⟨φ a, b⟩ (κ a) (p a)) (hs.pull φ hφ).sorted factor).apply
      fun _ l => l.prod).congr fun _ => (prod_map_sorted _ _).symm

variable [∀ a, Finite (β a)]

protected theorem all (hβ : Listed e β) (h : Arithmetized W (ext e β) fun x => R x.1 x.2) :
    Arithmetized W e fun a ξ => ∀ b, R a b ξ :=
  have (a : α) := Fintype.ofFinite (β a)
  (forall_mem (.univ hβ) h).congr (by simp)

protected theorem ex (hβ : Listed e β) (h : Arithmetized W (ext e β) fun x => R x.1 x.2) :
    Arithmetized W e fun a ξ => ∃ b, R a b ξ :=
  (Arithmetized.all (R := fun a b ξ => ¬R a b ξ) hβ h.not).not.congr (by simp)

end Arithmetized

end MALowerBound
