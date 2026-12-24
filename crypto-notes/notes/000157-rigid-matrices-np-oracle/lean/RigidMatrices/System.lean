import RigidMatrices.System.Gadgets

/-!
# Expressing a formula by a system

Up to constant factors, the number of equations can be read off a formula: it is the product of the ranges of its
universal quantifiers. The tactic `expressible` follows the formula down to equations between terms. It leaves the
conditions on known data, which are for `checkable`.
-/

noncomputable section

namespace RigidMatrices

variable {Γ Δ : Type} [Context Γ] [Context Δ] {S V : Γ → Type} [∀ γ, Data (S γ)] {L : ∀ γ, Language (S γ) (V γ)}
  {n w v w' v' : Γ → ℕ} {P Q : ∀ γ, (ℕ → V γ) → Prop} {t t' : ∀ γ, (ℕ → V γ) → V γ}

omit [Context Γ] [∀ γ, Data (S γ)] in
theorem Ignorable.const (n : ℕ) : Ignorable L fun _ => n := ⟨n, fun _ => (Nat.lt_pow_self (by omega)).le⟩

omit [Context Γ] [∀ γ, Data (S γ)] in
theorem Ignorable.of_le (le : ∀ γ, n γ ≤ (L γ).slack) : Ignorable L n := ⟨1, fun γ => by have := le γ; simp; omega⟩

theorem ExpressibleBy.expressible (h : ExpressibleBy L (fun γ => w γ + 1) v P) : Expressible L w v P :=
  ⟨0, by simpa using h⟩

theorem Language.cost_le_budget {S V : Type} (L : Language S V) (w v : ℕ) : L.cost ≤ L.budget (w + 1) v := by
  rw [budget, Nat.succ_mul]
  omega

namespace Expressible

theorem congr (h : Expressible L w v P) (same : ∀ γ y, Q γ y ↔ P γ y) : Expressible L w v Q :=
  Exists.imp (fun _ h => h.congr same) h

/-- The bounds may be raised, or lowered by an ignored factor `n`. -/
theorem absorb (h : Expressible L w v P) (hn : Ignorable L n) (hw : ∀ γ, w γ + 1 ≤ n γ * (w' γ + 1))
    (hv : ∀ γ, v γ ≤ n γ * v' γ) : Expressible L w' v' P := by
  obtain ⟨c, h⟩ := h
  obtain ⟨d, le⟩ := hn
  refine ⟨c + d, h.mono (fun γ => ?_) fun γ => ?_⟩ <;> rw [Nat.pow_add, Nat.mul_assoc] <;> apply Nat.mul_le_mul_left
  exacts [(hw γ).trans (Nat.mul_le_mul_right _ (le γ)), (hv γ).trans (Nat.mul_le_mul_right _ (le γ))]

theorem mono (h : Expressible L w v P) (hw : ∀ γ, w γ ≤ w' γ) (hv : ∀ γ, v γ ≤ v' γ) : Expressible L w' v' P :=
  h.absorb (.const 1) (by simpa) (by simpa)

theorem of_constant (h : Expressible L (fun _ => 0) (fun _ => 0) P) : Expressible L w v P := h.mono (by simp) (by simp)

/-- The exponent of the ignored factor can be raised at will. -/
theorem eventually (h : Expressible L w v P) : ∃ c₀, ∀ c, c₀ ≤ c →
    ExpressibleBy L (fun γ => ((L γ).slack + 2) ^ c * (w γ + 1)) (fun γ => ((L γ).slack + 2) ^ c * v γ) P :=
  Exists.imp (fun _ h _ le => h.mono (fun _ => Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) le))
    fun _ => Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) le)) h

/-- A condition on known data is as good as an equation, if it costs the verifier no more. -/
theorem known {P : Γ → Prop} (h : Checks .polylog (fun γ => (L γ).cost) P) : Expressible L w v fun γ _ => P γ :=
  ExpressibleBy.expressible (.known (h.of_le fun _ => Language.cost_le_budget ..))

theorem known_dense {P : Γ → Prop} (h : Checks .polylog (fun γ => (L γ).denseCost) P) (pos : ∀ γ, 0 < v γ) :
    Expressible L w v fun γ _ => P γ :=
  ExpressibleBy.expressible (.known (h.of_le fun γ => (Nat.le_mul_of_pos_left _ (pos γ)).trans (Nat.le_add_left ..)))

/-- A condition that is stated by a single equation. -/
theorem of_equation (R : ∀ γ, S γ → (ℕ → ℕ) → Prop)
    (checks : Checks .polylog (fun x : Σ γ, S γ × (ℕ → Fin (2 ^ logOrder γ)) => (L x.1).cost)
      fun x => R x.1 x.2.1 fun k => x.2.2 k)
    (sound : ∀ γ s names X, R γ s names → (L γ).Solves s X → P γ fun k => X (names k))
    (complete : ∀ γ y, P γ y →
      ∃ f, (L γ).dense f = false ∧ ∀ s name, (L γ).Contains s name f → R γ s fun k => name (y k)) :
    Expressible L w v P :=
  ExpressibleBy.expressible ⟨R, checks.of_le fun _ => Language.cost_le_budget .., sound _ _ _ _, fun p =>
    let ⟨f, light, ensures⟩ := complete _ _ p
    ⟨[f], by simp, by simp [light], fun s name _ contains => ensures s name (contains f (by simp))⟩⟩

theorem same {a b : Γ → ℕ} (ha : Accessible a) (hb : Accessible b) : Expressible L w v fun γ y => y (a γ) = y (b γ) :=
  ExpressibleBy.expressible (.same ha hb)

theorem and (hP : Expressible L w v P) (hQ : Expressible L w v Q) : Expressible L w v fun γ y => P γ y ∧ Q γ y := by
  obtain ⟨c, h⟩ := hP.eventually
  obtain ⟨d, h'⟩ := hQ.eventually
  refine ⟨c + d + 1, ((h (c + d) (by omega)).and (h' (c + d) (by omega))).mono (fun γ => ?_) fun γ => ?_⟩ <;>
    rw [← Nat.add_mul, ← Nat.mul_two] <;> exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))

/-- A fixed finite number of conditions. -/
theorem finite {ι : Type} [Finite ι] {P : ι → ∀ γ, (ℕ → V γ) → Prop} (h : ∀ i, Expressible L w v (P i)) :
    Expressible L w v fun γ y => ∀ i, P i γ y := by
  have lists (l : List ι) : Expressible L w v fun γ y => ∀ i ∈ l, P i γ y := by
    induction l with
    | nil => exact (known (P := fun _ => True) .const).congr (by simp)
    | cons i l ih => exact ((h i).and ih).congr (by simp)
  have := Fintype.ofFinite ι
  exact (lists Finset.univ.toList).congr (by simp)

theorem or (hP : Expressible L w v P) (hQ : Expressible L w v Q) : Expressible L w v fun γ y => P γ y ∨ Q γ y := by
  obtain ⟨c, h⟩ := hP.eventually
  obtain ⟨d, h'⟩ := hQ.eventually
  exact ⟨c + d, (h (c + d) (by omega)).or (h' (c + d) (by omega))⟩

theorem implies {C : Γ → Prop} (hC : Checks .polylog (fun γ => (L γ).cost) fun γ => ¬C γ) (h : Expressible L w v P) :
    Expressible L w v fun γ y => C γ → P γ y :=
  ((known hC).or h).congr fun _ _ => imp_iff_not_or

/-- A condition for each of `n` indices takes `n` times as many equations. -/
theorem all {P : ∀ γ, Fin (n γ) → (ℕ → V γ) → Prop} (hn : Accessible n)
    (h : Expressible (fun x : Σ γ, Fin (n γ) => L x.1) (fun x => w x.1) (fun x => v x.1) fun x y => P x.1 x.2 y) :
    Expressible L (fun γ => n γ * (w γ + 1)) (fun γ => n γ * v γ) fun γ y => ∀ i, P γ i y := by
  obtain ⟨c, h⟩ := h
  refine ⟨c, (ExpressibleBy.all (w := fun γ => ((L γ).slack + 2) ^ c * (w γ + 1))
    (v := fun γ => ((L γ).slack + 2) ^ c * v γ) hn (fun _ => by positivity) h).mono (fun γ => ?_) fun γ => ?_⟩ <;>
    rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (Nat.le_succ _)

/-- A universal quantifier of ignorable range is free. -/
theorem few {P : ∀ γ, Fin (n γ) → (ℕ → V γ) → Prop} (hn : Accessible n) (small : Ignorable L n)
    (h : Expressible (fun x : Σ γ, Fin (n γ) => L x.1) (fun x => w x.1) (fun x => v x.1) fun x y => P x.1 x.2 y) :
    Expressible L w v fun γ y => ∀ i, P γ i y := by
  obtain ⟨c, le⟩ := small
  refine (all hn h).absorb (n := fun γ => n γ + 1) ⟨c + 1, fun γ => ?_⟩ (fun γ => ?_) fun γ => ?_
  · exact (le γ).trans_lt (Nat.pow_lt_pow_right (by omega) c.lt_succ_self)
  all_goals rw [Nat.succ_mul]; omega

theorem few_lt {P : ∀ γ, ℕ → (ℕ → V γ) → Prop} (hn : Accessible n) (small : Ignorable L n)
    (h : Expressible (fun x : Σ γ, Fin (n γ) => L x.1) (fun x => w x.1) (fun x => v x.1) fun x y => P x.1 x.2 y) :
    Expressible L w v fun γ y => ∀ i < n γ, P γ i y :=
  (few (P := fun γ i => P γ i) hn small h).congr fun _ _ => ⟨fun h i => h i i.2, fun h i lt => h ⟨i, lt⟩⟩

theorem exists_known {D : Γ → Type} [∀ γ, Data (D γ)] {P : ∀ γ, D γ → (ℕ → V γ) → Prop} (hD : Guessable .polylog D)
    (h : Expressible (fun x : Σ γ, D γ => L x.1) (fun x => w x.1) (fun x => v x.1) fun x y => P x.1 x.2 y) :
    Expressible L w v fun γ y => ∃ d, P γ d y :=
  Exists.imp (fun _ h => .exists_known hD h) h

/-- New unknowns, indexed by words. -/
theorem exists_array {ι : Γ → Type} [∀ γ, Data (ι γ)] [∀ γ, Word (ι γ)] {P : ∀ γ, (ℕ → V γ) → (ι γ → V γ) → Prop}
    (h : Expressible L w v fun γ y => P γ (fun k => y (previous k)) fun i => y (fresh i)) :
    Expressible L w v fun γ y => ∃ z, P γ y z := by
  refine Exists.imp (fun _ h =>
    (ExpressibleBy.exists_unknowns (P := fun γ y z => P γ y fun i => z (Data.key i)) h).congr
      fun γ y => ⟨fun ⟨z, p⟩ => ⟨Function.extend Data.key z y, ?_⟩, fun ⟨_, p⟩ => ⟨_, p⟩⟩) h
  simpa only [Word.key_injective.extend_apply] using p

theorem exists_array₂ {ι κ : Γ → Type} [∀ γ, Data (ι γ)] [∀ γ, Word (ι γ)] [∀ γ, Data (κ γ)] [∀ γ, Word (κ γ)]
    {P : ∀ γ, (ℕ → V γ) → (ι γ → κ γ → V γ) → Prop}
    (h : Expressible L w v fun γ y => P γ (fun k => y (previous k)) fun i j => y (fresh (i, j))) :
    Expressible L w v fun γ y => ∃ z, P γ y z :=
  (exists_array (ι := fun γ => ι γ × κ γ) (P := fun γ y z => P γ y fun i j => z (i, j)) h).congr fun _ _ =>
    ⟨fun ⟨z, p⟩ => ⟨fun i => z i.1 i.2, p⟩, fun ⟨_, p⟩ => ⟨_, p⟩⟩

theorem exists_unknown {P : ∀ γ, (ℕ → V γ) → V γ → Prop}
    (h : Expressible L w v fun γ y => P γ (fun k => y (previous k)) (y 1)) :
    Expressible L w v fun γ y => ∃ z, P γ y z :=
  Exists.imp (fun _ h => (ExpressibleBy.exists_unknowns (P := fun γ y z => P γ y (z 0)) h).congr fun _ _ =>
    ⟨fun ⟨z, p⟩ => ⟨fun _ => z, p⟩, fun ⟨_, p⟩ => ⟨_, p⟩⟩) h

theorem rename (h : Expressible L w v P) (f : Γ → ℕ → ℕ) (hf : Addresses f) :
    Expressible L w v fun γ y => P γ fun k => y (f γ k) :=
  Exists.imp (fun _ h => h.rename f hf) h

theorem comp (h : Expressible L w v P) (g : Δ → Γ) (hg : Accessible g) (order : ∀ δ, logOrder (g δ) = logOrder δ) :
    Expressible (fun δ => L (g δ)) (fun δ => w (g δ)) (fun δ => v (g δ)) fun δ => P (g δ) :=
  Exists.imp (fun _ h => h.comp g hg order) h

/-- A term can stand wherever an unknown can. -/
theorem let_term {P : ∀ γ, (ℕ → V γ) → V γ → Prop} (ht : IsTerm L t)
    (h : Expressible L w v fun γ y => P γ (fun k => y (previous k)) (y 1)) :
    Expressible L w v fun γ y => P γ y (t γ y) :=
  (exists_unknown (P := fun γ y z => z = t γ y ∧ P γ y z) ((of_constant ht).and h)).congr (by simp)

end Expressible

namespace IsTerm

theorem unknown {a : Γ → ℕ} (ha : Accessible a) : IsTerm L fun γ y => y (a γ) :=
  Expressible.same (a := fun _ => 1) (b := fun γ => previous (a γ)) .const (by checkable)

theorem congr (h : IsTerm L t) (same : ∀ γ y, t' γ y = t γ y) : IsTerm L t' :=
  (funext fun γ => funext (same γ) : t' = t) ▸ h

theorem weaken (h : IsTerm L t) : IsTerm L fun γ y => t γ fun k => y (previous k) :=
  (Expressible.rename h (fun _ k => if k = 1 then 1 else previous k) (by checkable)).congr fun γ y => by
    simp [show ∀ k, previous k ≠ 1 by unfold previous; omega]

/-- A relation between two terms. -/
theorem relation {P : ∀ γ, (ℕ → V γ) → V γ → V γ → Prop} (ht : IsTerm L t) (ht' : IsTerm L t')
    (h : Expressible L w v fun γ y => P γ (fun k => y (previous (previous k))) (y 2) (y 1)) :
    Expressible L w v fun γ y => P γ y (t γ y) (t' γ y) :=
  .let_term (P := fun γ y z => P γ y z (t' γ y)) ht
    (.let_term (P := fun γ y z => P γ (fun k => y (previous k)) (y 1) z) ht'.weaken h)

/-- An operation whose graph can be expressed turns terms into terms. -/
theorem operation (f : ∀ γ, V γ → V γ → V γ) (ht : IsTerm L t) (ht' : IsTerm L t')
    (graph : ∀ a b c, Expressible L (fun _ => 0) (fun _ => 0) fun γ y => y c = f γ (y a) (y b)) :
    IsTerm L fun γ y => f γ (t γ y) (t' γ y) :=
  relation (P := fun γ y z z' => y 1 = f γ z z') ht.weaken ht'.weaken (graph 2 1 4)

end IsTerm

theorem Expressible.eq (ht : IsTerm L t) (ht' : IsTerm L t') : Expressible L w v fun γ y => t γ y = t' γ y :=
  IsTerm.relation (P := fun _ _ z z' => z = z') ht ht' (.same (a := fun _ => 2) (b := fun _ => 1) .const .const)

/-- One step of `expressible`. Each kind of system adds the rules for its own equations. -/
syntax "expressible_step" : tactic

macro_rules | `(tactic| expressible_step) => `(tactic| with_reducible first
  | apply Expressible.known
  | apply Expressible.and
  | apply Expressible.or
  | apply Expressible.exists_unknown
  | apply Expressible.exists_array
  | apply Expressible.exists_array₂
  | apply Expressible.exists_known
  | apply Expressible.few_lt
  | apply Expressible.few
  | apply Expressible.implies
  | apply Expressible.same
  | apply Expressible.eq
  | apply IsTerm.unknown
  | exact Ignorable.const _)

/-- Takes a formula apart. An existential quantifier over values, or arrays of values, introduces unknowns, and any
other one introduces known data. A universal quantifier must have an ignorable range: for the others use
`Expressible.all`. -/
macro "expressible" : tactic => `(tactic| repeat' expressible_step)

end RigidMatrices
