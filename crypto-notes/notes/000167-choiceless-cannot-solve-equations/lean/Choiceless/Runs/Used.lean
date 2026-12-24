import Choiceless.Model.Objects
/-! The objects used in a step (Definition 8.1), and what the successor of a state contains. -/
namespace Choiceless
open HF

variable {τ δ : Vocabulary} {A : Type} {n : ℕ}

/-- The values that occur in the evaluation of a term. This is the set `Ev(t, α)` of the paper. -/
def Term.values (𝔄 : FinStructure τ) (S : State δ 𝔄.Elem) : {n : ℕ} → Term τ δ n → (Fin n → HF 𝔄.Elem) → Set (HF 𝔄.Elem)
  | _, var v, α => {α v}
  | _, static F args, α => insert ((static F args).value 𝔄 S α) (⋃ i, (args i).values 𝔄 S α)
  | _, dynamic F args, α => insert ((dynamic F args).value 𝔄 S α) (⋃ i, (args i).values 𝔄 S α)
  | _, comprehension body range guard, α =>
    insert ((comprehension body range guard).value 𝔄 S α) (range.values 𝔄 S α ∪
      ⋃ x ∈ (range.value 𝔄 S α).elems, body.values 𝔄 S (Fin.cons x α) ∪ guard.values 𝔄 S (Fin.cons x α))

/-- The values that occur in the evaluation of a rule. Both branches of a conditional are evaluated. -/
def Rule.values (𝔄 : FinStructure τ) (S : State δ 𝔄.Elem) : {n : ℕ} → Rule τ δ n → (Fin n → HF 𝔄.Elem) → Set (HF 𝔄.Elem)
  | _, skip, _ => ∅
  | _, assign _ args t, α => (⋃ i, (args i).values 𝔄 S α) ∪ t.values 𝔄 S α
  | _, ifThenElse guard yes no, α => guard.values 𝔄 S α ∪ (yes.values 𝔄 S α ∪ no.values 𝔄 S α)
  | _, forAll range body, α => range.values 𝔄 S α ∪ ⋃ x ∈ (range.value 𝔄 S α).elems, body.values 𝔄 S (Fin.cons x α)

/-- **Definition 8.1.** The objects *used* in step `i`: the critical objects, the values that occur in the evaluation of
the program, and everything nested inside them. -/
def Program.used (P : Program τ) (𝔄 : FinStructure τ) (i : ℕ) : Set (HF 𝔄.Elem) :=
  tc (critical (P.state 𝔄 i) ∪ P.rule.values 𝔄 (P.state 𝔄 i) Fin.elim0)

/-- An update is a location and its new value. -/
abbrev Update (δ : Vocabulary) (A : Type) := Location δ A × HF A

/-- The objects that occur in an update. -/
def Update.objects (u : Update δ A) : Set (HF A) := {x | x = u.2 ∨ ∃ i, x = u.1.args i}

section
variable {𝔄 : FinStructure τ} {S : State δ 𝔄.Elem} {α : Fin n → HF 𝔄.Elem}

theorem Term.value_mem_values (t : Term τ δ n) : t.value 𝔄 S α ∈ t.values 𝔄 S α := by
  cases t <;> first | exact .inl rfl | exact rfl

/-- All objects in the updates of a rule occur in its evaluation. -/
theorem Rule.objects_subset_values (R : Rule τ δ n) {u : Update δ 𝔄.Elem} (hu : u ∈ R.updates 𝔄 S α) :
    u.objects ⊆ R.values 𝔄 S α := by
  induction R with
  | skip => exact hu.elim
  | assign F args t =>
    obtain rfl : u = _ := hu
    rintro _ (rfl | ⟨i, rfl⟩)
    exacts [.inr t.value_mem_values, .inl (Set.mem_iUnion.2 ⟨i, (args i).value_mem_values⟩)]
  | ifThenElse guard yes no ihy ihn =>
    rw [updates] at hu
    split at hu
    exacts [fun _ h => .inr (.inl (ihy hu h)), fun _ h => .inr (.inr (ihn hu h))]
  | forAll range body ih =>
    obtain ⟨x, hx, hu⟩ := Set.mem_iUnion₂.1 hu
    exact fun _ h => .inr (Set.mem_iUnion₂.2 ⟨x, hx, ih hu h⟩)

end

variable {S : State δ A} {Δ : Set (Update δ A)}

theorem atom_mem_critical (a : A) : atom a ∈ critical S := .inl (.inl ⟨a, rfl⟩)
theorem zero_mem_critical : 0 ∈ critical S := .inl (.inr (.inl rfl))
theorem one_mem_critical : 1 ∈ critical S := .inl (.inr (.inr rfl))

theorem truth_mem_critical (P : Prop) : truth P ∈ critical S := by
  unfold truth
  split
  exacts [one_mem_critical, zero_mem_critical]

theorem apply_mem_critical (l : Location δ A) : S l ∈ critical S := by
  by_cases h : S l = 0
  · rw [h]; exact zero_mem_critical
  · exact .inr ⟨l, h, .inl rfl⟩

/-- The graph of the successor. This is the formula `next` of Lemma 8.3. -/
theorem successor_eq_iff {l : Location δ A} {y : HF A} :
    successor S Δ l = y ↔ (¬Clash Δ ∧ (l, y) ∈ Δ) ∨ (¬(¬Clash Δ ∧ ∃ z, (l, z) ∈ Δ) ∧ S l = y) := by
  unfold successor
  split
  · next h =>
    refine ⟨fun e => .inl ⟨h.1, e ▸ h.2.choose_spec⟩, fun e => e.elim (fun e => ?_) fun e => (e.1 h).elim⟩
    exact by_contra fun ne => h.1 ⟨l, _, y, h.2.choose_spec, e.2, ne⟩
  · next h => exact ⟨fun e => .inr ⟨h, e⟩, fun e => e.elim (fun e => (h ⟨e.1, y, e.2⟩).elim) And.right⟩

/-- A value in the successor comes from an update, or was there before. -/
theorem successor_cases (S : State δ A) (Δ : Set (Update δ A)) (l : Location δ A) :
    (l, successor S Δ l) ∈ Δ ∨ S l = successor S Δ l :=
  (successor_eq_iff.1 rfl).imp And.right And.right

/-- The active objects of a state were all used in the step before. -/
theorem Program.active_succ_subset (P : Program τ) (𝔄 : FinStructure τ) (i : ℕ) :
    active (P.state 𝔄 (i + 1)) ⊆ P.used 𝔄 i := by
  refine tc_subset (isTransitive_tc _) fun x hx => subset_tc _ ?_
  rcases hx with hx | ⟨l, nonzero, hx⟩
  · exact .inl (.inl hx)
  rw [state] at nonzero hx
  rcases successor_cases (P.state 𝔄 i) (P.rule.updates 𝔄 (P.state 𝔄 i) Fin.elim0) l with new | old
  · exact .inr (P.rule.objects_subset_values new hx)
  · rw [← old] at nonzero hx
    exact .inl (.inr ⟨l, nonzero, hx⟩)

end Choiceless
