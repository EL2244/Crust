import FregeModP.UpperBounds.SmallFormulas
/-!
# The game of the Prover and the Liar

After Pudlák and Buss. The Liar claims to know an assignment that satisfies some given formulas. The Prover asks for
the truth values of formulas, and wins when the answers contradict a truth table, an axiom or a given formula.

`G.Proves h P` says that in `h` rounds the Prover either wins or collects answers that imply `P`. It behaves like a
logic in which the costs of the steps add up, and in which induction is cheap, because it is binary search.
-/
namespace FregeModP.UpperBounds
open ProofSystems
variable {p : ℕ} {U V β γ δ : Type}

/-- The given formulas, and the limits on the Prover's questions. -/
structure Game (p : ℕ) (V : Type) where
  Given : Formula p V → Prop
  gates : Prop
  logSize : ℕ
  depth : ℕ

/-- The game in which the clauses of `Φ` are given. -/
abbrev Game.against (Φ : CNF V) (gates : Prop) (logSize depth : ℕ) : Game p V :=
  ⟨fun A => ∃ C ∈ Φ, A.IsClause C, gates, logSize, depth⟩

/-- An answer to every possible question. The answers need not be consistent in any way. -/
abbrev Answers (p : ℕ) (V : Type) := Formula p V → Bool

/-- The function `f` depends only on the answers to `w` questions from the class `Q`. -/
def Determined (Q : Formula p V → Prop) (w : ℕ) (f : Answers p V → β) : Prop :=
  ∃ s : Finset (Formula p V), s.card ≤ w ∧ (∀ A ∈ s, Q A) ∧ DependsOn f s

namespace Determined
variable {Q Q' : Formula p V → Prop} {w w' : ℕ} {f : Answers p V → β} {g : Answers p V → γ}

theorem answer {A : Formula p V} (h : Q A) : Determined Q 1 fun α => α A := ⟨{A}, by simp [h, DependsOn]⟩

theorem mono (h : Determined Q w f) (hQ : ∀ A, Q A → Q' A) (hw : w ≤ w') : Determined Q' w' f :=
  let ⟨s, few, allowed, same⟩ := h
  ⟨s, few.trans hw, fun A hA => hQ A (allowed A hA), same⟩

theorem map (h : Determined Q w f) (φ : β → γ) : Determined Q w fun α => φ (f α) :=
  let ⟨s, few, allowed, same⟩ := h
  ⟨s, few, allowed, fun _ _ agree => congrArg φ (same agree)⟩

theorem map₂ (hf : Determined Q w f) (hg : Determined Q w g) (φ : β → γ → δ) :
    Determined Q (2 * w) fun α => φ (f α) (g α) := by
  classical
  obtain ⟨⟨s, few, allowed, same⟩, s', few', allowed', same'⟩ := And.intro hf hg
  refine ⟨s ∪ s', (Finset.card_union_le s s').trans (by omega), Finset.forall_mem_union.2 ⟨allowed, allowed'⟩, ?_⟩
  exact fun α α' agree => congrArg₂ φ (same.mono (by simp) agree) (same'.mono (by simp) agree)

theorem pi [Fintype γ] {f : γ → Answers p V → β} (h : ∀ i, Determined Q w (f i)) :
    Determined Q (Fintype.card γ * w) fun α i => f i α := by
  classical
  choose s few allowed same using h
  refine ⟨Finset.univ.biUnion s, Finset.card_biUnion_le_card_mul _ _ _ fun i _ => few i, fun A hA => ?_, ?_⟩
  · obtain ⟨i, -, hA⟩ := Finset.mem_biUnion.1 hA
    exact allowed i A hA
  · exact fun α α' agree => funext fun i => same i fun A hA => agree A (Finset.mem_biUnion.2 ⟨i, by simp, hA⟩)

theorem answers [Fintype γ] {A : γ → Formula p V} (h : ∀ i, Q (A i)) :
    Determined Q (Fintype.card γ) fun α i => α (A i) := by
  simpa using pi fun i => answer (h i)

end Determined

namespace Game

abbrev Allows (G : Game p V) : Formula p V → Prop := Within G.gates G.logSize G.depth

/-- The clauses, with formulas as their variables, that the Liar cannot dispute. -/
inductive Evident (G : Game p V) : Clause (Formula p V) → Prop
  | question {A} : G.Allows A → Evident G [(A, true), (A, false)]
  | given {A} : G.Allows A → G.Given A ∨ ModAxiom A → Evident G [(A, true)]
  | const (b) : Evident G [(.const b, b)]
  | not {A} (a) : G.Allows (.not A) → Evident G [(A, a), (.not A, a)]
  | or {A B} (a b) : G.Allows (.or A B) → Evident G [(A, !a), (B, !b), (.or A B, a || b)]
  | and {A B} (a b) : G.Allows (.and A B) → Evident G [(A, !a), (B, !b), (.and A B, a && b)]

/-- In each round the Prover names an evident clause, and the Liar has to assert one of its literals. -/
inductive Proves (G : Game p V) : ℕ → (Answers p V → Prop) → Prop
  | obvious {h} {P : Answers p V → Prop} : (∀ α, P α) → Proves G h P
  | round {h C} {P : Answers p V → Prop} :
      G.Evident C → (∀ a ∈ C, Proves G h fun α => α a.1 = a.2 → P α) → Proves G (h + 1) P

variable {G : Game p V} {h h' w k : ℕ} {H P P' : Answers p V → Prop} {A B : Formula p V}

/-! ## Rules of reasoning -/

namespace Proves

theorem imp (hP : G.Proves h P) (implies : ∀ α, P α → P' α) (le : h ≤ h' := by omega) : G.Proves h' P' := by
  induction hP generalizing h' P' with
  | obvious always => exact obvious fun α => implies α (always α)
  | round evident _ ih =>
    obtain ⟨h', rfl⟩ : ∃ n, h' = n + 1 := ⟨h' - 1, by omega⟩
    exact round evident fun a ha => ih a ha (fun α hP said => implies α (hP said)) (by omega)

theorem mono (hP : G.Proves h P) (le : h ≤ h' := by omega) : G.Proves h' P := hP.imp (fun _ => id) le

protected theorem and (hP : G.Proves h P) (hP' : G.Proves h' P') : G.Proves (h + h') fun α => P α ∧ P' α := by
  induction hP with
  | obvious always => exact hP'.imp fun α hP' => ⟨always α, hP'⟩
  | @round h _ _ evident _ ih =>
    rw [Nat.add_right_comm]
    exact round evident fun a ha => (ih a ha).imp fun α both said => ⟨both.1 said, both.2⟩

theorem all [Fintype γ] {P : γ → Answers p V → Prop} (each : ∀ i, G.Proves h (P i)) :
    G.Proves (Fintype.card γ * h) fun α => ∀ i, P i α := by
  classical
  suffices ∀ s : Finset γ, G.Proves (s.card * h) fun α => ∀ i ∈ s, P i α by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact obvious (by simp)
  | insert i s hi ih => exact ((each i).and ih).imp (by simp) (by rw [Finset.card_insert_of_notMem hi]; linarith)

/-- The Prover can find out the value of `f`, and then argue by cases. -/
theorem by_cases {f : Answers p V → β} (hf : Determined G.Allows w f)
    (each : ∀ x, G.Proves h fun α => f α = x → P α) : G.Proves (h + w) P := by
  classical
  obtain ⟨s, few, allowed, same⟩ := hf
  replace each (α₀ : Answers p V) : G.Proves h fun α => (∀ A ∈ s, α A = α₀ A) → P α :=
    (each (f α₀)).imp fun α hP agree => hP (same agree)
  refine mono (h := h + s.card) ?_
  clear few same
  induction s using Finset.induction_on generalizing P with
  | empty => exact (each fun _ => true).imp (by simp)
  | insert A s hA ih =>
    rw [Finset.card_insert_of_notMem hA]
    rw [Finset.forall_mem_insert] at allowed
    refine round (.question allowed.1) fun a ha => ih allowed.2 fun α₀ => ?_
    exact (each fun B => if B = A then a.2 else α₀ B).imp (by grind)

/-- **Induction along a list is binary search**: it costs one step, and logarithmically many tests of the claim. -/
theorem list_induction {l : List γ} (Q : List γ → Answers p V → Prop) (short : l.length ≤ 2 ^ k)
    (test : ∀ t, t <:+ l → Determined G.Allows w (Q t))
    (step : ∀ a t, a :: t <:+ l → G.Proves h fun α => H α → Q t α → Q (a :: t) α) :
    G.Proves (h + k * w) fun α => H α → Q [] α → Q l α := by
  induction k generalizing l Q with
  | zero =>
    match l, short with
    | [], _ => exact obvious fun _ _ => id
    | [a], _ => exact (step a [] List.suffix_rfl).mono
  | succ k ih =>
    obtain ⟨l₁, l₂, rfl, short₁, short₂⟩ : ∃ l₁ l₂, l₁ ++ l₂ = l ∧ l₁.length ≤ 2 ^ k ∧ l₂.length ≤ 2 ^ k :=
      ⟨l.take (2 ^ k), l.drop (2 ^ k), l.take_append_drop _, by grind⟩
    have early {t} (ht : t <:+ l₂) : t <:+ l₁ ++ l₂ := ht.trans (List.suffix_append l₁ l₂)
    have late {t} (ht : t <:+ l₁) : t ++ l₂ <:+ l₁ ++ l₂ := ht.imp fun u hu => by simp [← hu]
    rw [Nat.succ_mul, ← Nat.add_assoc]
    refine by_cases (test l₂ (early List.suffix_rfl)) fun middle => ?_
    rcases em middle with holds | fails
    · exact (ih (fun t => Q (t ++ l₂)) short₁ (fun t ht => test _ (late ht))
        fun a t ht => step a _ (late ht)).imp (by grind)
    · exact (ih Q short₂ (fun t ht => test t (early ht)) fun a t ht => step a t (early ht)).imp (by grind)

end Proves

/-! ## The answers obey the truth tables -/

theorem Evident.proves {C : Clause (Formula p V)} (evident : G.Evident C) : G.Proves 1 C.Holds :=
  .round evident fun a ha => .obvious fun _ said => ⟨a, ha, said⟩

theorem proves_given (allowed : G.Allows A) (given : G.Given A ∨ ModAxiom A) : G.Proves 1 fun α => α A = true :=
  (Evident.given allowed given).proves.imp (by simp [Clause.Holds])

theorem proves_const (b : Bool) : G.Proves 1 fun α => α (.const b) = b :=
  (Evident.const b).proves.imp (by simp [Clause.Holds])

theorem proves_not (allowed : G.Allows A.not) : G.Proves 2 fun α => α A.not = !α A :=
  (Proves.all fun a => (Evident.not a allowed).proves).imp
    (fun α rows => by simpa [Clause.Holds] using rows (!α A)) (by simp)

theorem proves_or (allowed : G.Allows (A.or B)) : G.Proves 4 fun α => α (A.or B) = (α A || α B) :=
  (Proves.all fun a => Proves.all fun b => (Evident.or a b allowed).proves).imp
    (fun α rows => by simpa [Clause.Holds] using rows (α A) (α B)) (by simp)

theorem proves_and (allowed : G.Allows (A.and B)) : G.Proves 4 fun α => α (A.and B) = (α A && α B) :=
  (Proves.all fun a => Proves.all fun b => (Evident.and a b allowed).proves).imp
    (fun α rows => by simpa [Clause.Holds] using rows (α A) (α B)) (by simp)

/-- The cost depends on the size of `θ`, and not on what is substituted in it. -/
theorem proves_subst {θ : Formula p U} (τ : U → Formula p V) (hθ : θ.ModFree) (allowed : G.Allows (θ.subst τ)) :
    G.Proves (4 * θ.size) fun α => α (θ.subst τ) = θ.eval fun u => α (τ u) := by
  induction θ with simp only [Formula.subst, Formula.size, Formula.eval, Formula.ModFree] at hθ allowed ⊢
  | var u => exact .obvious fun _ => trivial
  | const b => exact (proves_const b).mono
  | not θ ih => exact ((proves_not allowed).and (ih hθ allowed.of_not)).imp (by grind)
  | or θ η ihθ ihη =>
    exact ((proves_or allowed).and ((ihθ hθ.1 allowed.of_or.1).and (ihη hθ.2 allowed.of_or.2))).imp (by grind)
  | and θ η ihθ ihη =>
    exact ((proves_and allowed).and ((ihθ hθ.1 allowed.of_and.1).and (ihη hθ.2 allowed.of_and.2))).imp (by grind)

/-- The Liar has to obey the axiom (6.1), whose scheme has size 23. -/
theorem proves_mod {σ d : ℕ} {r : ZMod p} {args : List (Formula p V)} (gate : Within G.gates σ d (.mod r (args ++ [A])))
    (shorter : ∀ r, Within G.gates σ d (.mod r args)) (last : Within G.gates σ d A) (hσ : σ + 46 ≤ G.logSize)
    (hd : d + 23 ≤ G.depth) :
    G.Proves 93 fun α => α (.mod r (args ++ [A])) = if α A then α (.mod (r - 1) args) else α (.mod r args) := by
  let θ : Formula p (Fin 4) := .iff (.var 0) (.or (.and (.var 1) (.not (.var 3))) (.and (.var 2) (.var 3)))
  let τ : Fin 4 → Formula p V | 0 => .mod r (args ++ [A]) | 1 => .mod r args | 2 => .mod (r - 1) args | 3 => A
  have modFree : θ.ModFree := by simp [θ, Formula.iff, Formula.ModFree]
  have size : θ.size = 23 := by simp [θ, Formula.iff, Formula.size]
  have small : ∀ i, Within G.gates σ d (τ i) | 0 => gate | 1 | 2 => shorter _ | 3 => last
  have allowed : G.Allows (θ.subst τ) := (Within.subst small modFree).mono
  have isAxiom : ModAxiom (θ.subst τ) := by simpa [θ, τ, Formula.iff, Formula.subst] using ModAxiom.step r args A
  refine ((proves_given allowed (.inr isAxiom)).and (proves_subst τ modFree allowed)).imp fun α both => ?_
  have holds := both.2.symm.trans both.1
  simp only [θ, τ, Formula.iff, Formula.eval] at holds
  clear * - holds
  grind

theorem proves_conjunction {Γ : List (Literal (Formula p V))} (allowed : G.Allows (conjunction Γ)) :
    G.Proves (6 * Γ.length + 1) fun α => α (conjunction Γ) = true ↔ ∀ a ∈ Γ, α a.1 = a.2 := by
  induction Γ with
  | nil => exact (proves_const true).imp (by simp [conjunction])
  | cons a Γ ih =>
    have first : G.Proves 2 fun α => α (signed a) = true ↔ α a.1 = a.2 := by
      obtain ⟨A, _ | _⟩ := a
      exacts [(proves_not allowed.of_and.1).imp (by simp +contextual [signed]), .obvious fun _ => .rfl]
    exact ((proves_and allowed).and (first.and (ih allowed.of_and.2))).imp (by grind [conjunction]) (by grind)

/-! ## Long disjunctions cost only the logarithm of their length -/

variable {l : List (Formula p V)}

theorem proves_bigOr_cons (allowed : G.Allows (bigOr (A :: l))) :
    G.Proves 4 fun α => α (bigOr (A :: l)) = (α A || α (bigOr l)) := by
  cases l
  exacts [(proves_const false).imp (by simp +contextual [bigOr]), proves_or allowed]

theorem proves_bigOr_intro (allowed : G.Allows (bigOr l)) (short : l.length ≤ 2 ^ k) (hA : A ∈ l) :
    G.Proves (k + 4) fun α => α A = true → α (bigOr l) = true := by
  have search := Proves.list_induction (G := G) (h := 4) (H := fun α => α A = true)
    (fun t α => A ∈ t → α (bigOr t) = true) short
    (fun t ht => (Determined.answer (allowed.of_suffix ht)).map (A ∈ t → · = true))
    fun B t ht => (proves_bigOr_cons (allowed.of_suffix ht)).imp (by grind)
  exact search.imp (by grind)

theorem proves_bigOr_elim (allowed : G.Allows (bigOr l)) (short : l.length ≤ 2 ^ k)
    (each : ∀ A ∈ l, G.Proves h fun α => α A = true → P α) :
    G.Proves (h + k + 5) fun α => α (bigOr l) = true → P α := by
  have search := Proves.list_induction (G := G) (h := h + 4) (H := fun α => ¬P α)
    (fun t α => α (bigOr t) = false) short
    (fun t ht => (Determined.answer (allowed.of_suffix ht)).map (· = false))
    fun A t ht => ((each A (ht.subset (by simp))).and (proves_bigOr_cons (allowed.of_suffix ht))).imp (by grind)
  exact (search.and (proves_const false)).imp (by grind [bigOr])

/-- In `u` rounds, the Prover can make the Liar pick a literal in any clause of `Φ` that is not too long. -/
def Enforces (G : Game p V) (Φ : CNF V) (k u : ℕ) : Prop :=
  ∀ C ∈ Φ, C.length ≤ 2 ^ k → ∀ ⦃h⦄ ⦃P : Answers p V → Prop⦄,
    (∀ a ∈ C, G.Proves h fun α => α (.var a.1) = a.2 → P α) → G.Proves (h + u) P

theorem enforces_against {Φ : CNF V} {gates : Prop} {σ d u : ℕ} (hσ : k + 3 ≤ σ) (hd : 1 ≤ d) (hu : k + 8 ≤ u) :
    (against Φ gates σ d : Game p V).Enforces Φ k u := by
  intro C hC short h P each
  have allowed : (against Φ gates σ d).Allows (clauseFormula p C) := (Within.clauseFormula short).mono hσ hd
  have literals (a) (ha : a ∈ C) : (against Φ gates σ d).Proves (h + 2) fun α => α (.literal a) = true → P α := by
    obtain ⟨v, _ | _⟩ := a
    · exact ((each _ ha).and (proves_not (A := .var v) ((Within.literal (v, false)).mono (by grind)))).imp
        (by grind [Formula.literal])
    · exact (each _ ha).mono
  exact ((proves_given allowed (.inl ⟨C, hC, isClause_clauseFormula C⟩)).and
    (proves_bigOr_elim (k := k) allowed (by simpa using short) (List.forall_mem_map.2 literals))).imp
      fun α both => both.2 both.1

end Game
end FregeModP.UpperBounds
