import LogDepthKeys.Circuits.Depth

/-!
# Private replacements (Definition 11.1)

There is a state `y`, the conversation so far. A sender who has no time to look at it can still choose a function of it,
such as a label `α ψ y + β`, whose value is to be sent. A private replacement lets her send the values of other
functions instead. For anyone who knows the state, the new values determine the old ones and say nothing more.

The paper describes a replacement by a linear map from the old choice and some coins to the new choice. We keep only
its graph, a linear relation: the new choice is uniform among those related to the old one. Coins are put back once, at
the very end.
-/

noncomputable section

namespace LogDepthKeys

open Complexity Finset

variable {Y Y' ι κ μ τ : Type}

/-- The labels of `ψ`. -/
def label (ψ : Y → F2) : Submodule F2 (Y → F2) := .span F2 {ψ, 1}

theorem mem_label {ψ a : Y → F2} : a ∈ label ψ ↔ ∃ α β, ∀ y, a y = α * ψ y + β := by
  simp [label, Submodule.mem_span_pair, funext_iff, eq_comm]

/-- The affine forms in the quantities `φ j`. -/
def affineForms (φ : κ → Y → F2) : Submodule F2 (Y → F2) := .span F2 (insert 1 (Set.range φ))

theorem mem_affineForms [Fintype κ] {φ : κ → Y → F2} {a : Y → F2} :
    a ∈ affineForms φ ↔ ∃ (α : κ → F2) (β : F2), ∀ y, a y = ∑ j, α j * φ j y + β := by
  simp only [affineForms, Submodule.mem_span_insert, Submodule.mem_span_range_iff_exists_fun, exists_exists_eq_and]
  rw [exists_comm]
  simp [funext_iff, add_comm]

theorem apply_mem_affineForms (φ : κ → Y → F2) (j : κ) : φ j ∈ affineForms φ := Submodule.subset_span (.inr ⟨j, rfl⟩)

theorem label_le_affineForms {φ : κ → Y → F2} {ψ : Y → F2} (h : ψ ∈ affineForms φ) : label ψ ≤ affineForms φ :=
  Submodule.span_le.2 (Set.pair_subset h (Submodule.subset_span (.inl rfl)))

/-- A private replacement of a choice of one function from each `A i` by a choice of one from each `B j`. -/
structure Replacement (A : ι → Submodule F2 (Y → F2)) (B : κ → Submodule F2 (Y → F2)) where
  /-- The old choice `a` may be replaced by the new choice `b`. -/
  rel : (ι → Y → F2) → (κ → Y → F2) → Prop
  mem_old : ∀ {a b}, rel a b → ∀ i, a i ∈ A i
  mem_new : ∀ {a b}, rel a b → ∀ j, b j ∈ B j
  total : ∀ a, (∀ i, a i ∈ A i) → ∃ b, rel a b
  add : ∀ {a b a' b'}, rel a b → rel a' b' → rel (a + a') (b + b')
  /-- At each state, the new values determine the old values. -/
  correct : ∀ {a b}, rel a b → ∀ y, (∀ j, b j y = 0) → ∀ i, a i y = 0
  /-- They could have come just as well from any other choice with the same old values. -/
  hides : ∀ {a b}, rel a b → ∀ y a', (∀ i, a' i ∈ A i) → (∀ i, a' i y = a i y) → ∃ b', rel a' b' ∧ ∀ j, b' j y = b j y

namespace Replacement

variable {A : ι → Submodule F2 (Y → F2)} {B : κ → Submodule F2 (Y → F2)} {C : μ → Submodule F2 (Y → F2)}

theorem zero (R : Replacement A B) : R.rel 0 0 := by
  obtain ⟨b, h⟩ := R.total 0 fun _ => zero_mem _
  simpa only [ZModModule.add_self] using R.add h h

/-- One replacement after another. -/
def trans (R : Replacement A B) (R' : Replacement B C) : Replacement A C where
  rel a c := ∃ b, R.rel a b ∧ R'.rel b c
  mem_old := fun ⟨_, h, _⟩ => R.mem_old h
  mem_new := fun ⟨_, _, h'⟩ => R'.mem_new h'
  total a ha :=
    let ⟨b, h⟩ := R.total a ha
    let ⟨c, h'⟩ := R'.total b (R.mem_new h)
    ⟨c, b, h, h'⟩
  add := fun ⟨_, h₁, h₁'⟩ ⟨_, h₂, h₂'⟩ => ⟨_, R.add h₁ h₂, R'.add h₁' h₂'⟩
  correct := fun ⟨_, h, h'⟩ y zero => R.correct h y (R'.correct h' y zero)
  hides := fun ⟨_, h, h'⟩ y a' ha' same =>
    let ⟨b', hb', same⟩ := R.hides h y a' ha' same
    let ⟨c', hc', same⟩ := R'.hides h' y b' (R.mem_new hb') same
    ⟨c', ⟨b', hb', hc'⟩, same⟩

/-- Replacements side by side. -/
def pi {A : τ → ι → Submodule F2 (Y → F2)} {B : τ → κ → Submodule F2 (Y → F2)} (R : ∀ t, Replacement (A t) (B t)) :
    Replacement (fun p : τ × ι => A p.1 p.2) fun p : τ × κ => B p.1 p.2 where
  rel a b := ∀ t, (R t).rel (fun i => a (t, i)) fun j => b (t, j)
  mem_old h p := (R p.1).mem_old (h p.1) p.2
  mem_new h p := (R p.1).mem_new (h p.1) p.2
  total a ha := by
    choose b h using fun t => (R t).total (fun i => a (t, i)) fun i => ha (t, i)
    exact ⟨fun p => b p.1 p.2, h⟩
  add h h' t := (R t).add (h t) (h' t)
  correct h y zero p := (R p.1).correct (h p.1) y (fun j => zero (p.1, j)) p.2
  hides h y a' ha' same := by
    choose b' h' same using fun t =>
      (R t).hides (h t) y (fun i => a' (t, i)) (fun i => ha' (t, i)) fun i => same (t, i)
    exact ⟨fun p => b' p.1 p.2, h', fun p => same p.1 p.2⟩

/-- Padding: the old list is part of the new one, whose other entries are chosen at random. -/
def pad (e : ι ↪ κ) (he : ∀ i, A i ≤ B (e i)) : Replacement A B where
  rel a b := (∀ i, a i ∈ A i) ∧ (∀ j, b j ∈ B j) ∧ ∀ i, b (e i) = a i
  mem_old h := h.1
  mem_new h := h.2.1
  total a ha := by
    refine ⟨Function.extend e a 0, ha, fun j => ?_, e.injective.extend_apply a 0⟩
    by_cases hj : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [e.injective.extend_apply]
      exact he i (ha i)
    · rw [Function.extend_apply' _ _ j hj]
      exact zero_mem _
  add h h' := ⟨fun i => add_mem (h.1 i) (h'.1 i), fun j => add_mem (h.2.1 j) (h'.2.1 j),
    fun i => congrArg₂ (· + ·) (h.2.2 i) (h'.2.2 i)⟩
  correct h y zero i := h.2.2 i ▸ zero (e i)
  hides {a b} h y a' ha' same := by
    have entry (j) : Function.extend e a' b j ∈ B j ∧ Function.extend e a' b j y = b j y := by
      by_cases hj : ∃ i, e i = j
      · obtain ⟨i, rfl⟩ := hj
        rw [e.injective.extend_apply, h.2.2]
        exact ⟨he i (ha' i), same i⟩
      · rw [Function.extend_apply' _ _ j hj]
        exact ⟨h.2.1 j, rfl⟩
    exact ⟨_, ⟨ha', fun j => (entry j).1, e.injective.extend_apply a' b⟩, fun j => (entry j).2⟩

/-- An affine form is a sum of one label of each term. At one state, these may have any values with the right sum. -/
theorem exists_terms [Fintype κ] {φ : κ → Y → F2} {a : Y → F2} (ha : a ∈ affineForms φ) (y : Y) (v : κ → F2)
    (hv : a y = ∑ j, v j) :
    ∃ b : κ → Y → F2, (∀ j, b j ∈ label (φ j)) ∧ (∀ y, a y = ∑ j, b j y) ∧ ∀ j, b j y = v j := by
  obtain ⟨α, β, h⟩ := mem_affineForms.1 ha
  refine ⟨fun j y' => α j * φ j y' + (v j - α j * φ j y), fun j => mem_label.2 ⟨_, _, fun _ => rfl⟩, fun y' => ?_,
    by simp⟩
  rw [sum_add_distrib, sum_sub_distrib, ← hv, h, h]
  ring

/-- **Send the terms** (Section 4.1). An affine form is replaced by its terms, under masks that add up to zero. -/
def terms [Fintype κ] [Nonempty κ] (φ : ι → κ → Y → F2) :
    Replacement (fun i => affineForms (φ i)) fun p : ι × κ => label (φ p.1 p.2) where
  rel a b := (∀ p : ι × κ, b p ∈ label (φ p.1 p.2)) ∧ ∀ i y, a i y = ∑ j, b (i, j) y
  mem_old h i := by
    choose α β e using fun j => mem_label.1 (h.1 (i, j))
    exact mem_affineForms.2 ⟨α, ∑ j, β j, fun y => by simp only [h.2, e, sum_add_distrib]⟩
  mem_new h := h.1
  total a ha := by
    classical
    obtain ⟨j₀⟩ := ‹Nonempty κ›
    choose α β h using fun i => mem_affineForms.1 (ha i)
    exact ⟨fun p y => α p.1 p.2 * φ p.1 p.2 y + if p.2 = j₀ then β p.1 else 0,
      fun _ => mem_label.2 ⟨_, _, fun _ => rfl⟩, by simp [h, sum_add_distrib]⟩
  add := by
    rintro a b a' b' ⟨mem, sum⟩ ⟨mem', sum'⟩
    exact ⟨fun p => (label (φ p.1 p.2)).add_mem (mem p) (mem' p),
      fun i y => by simp only [Pi.add_apply, sum, sum', sum_add_distrib]⟩
  correct h y zero i := by simp [h.2, zero]
  hides {a b} h y a' ha' same := by
    choose b' mem sum value using fun i => exists_terms (ha' i) y (fun j => b (i, j) y) ((same i).trans (h.2 i y))
    exact ⟨fun p => b' p.1 p.2, ⟨fun p => mem p.1 p.2, sum⟩, fun p => value p.1 p.2⟩

end Replacement

/-- One label of each `ψ i` can be privately replaced by one label of each `φ j`. -/
def Replaceable (ψ : ι → Y → F2) (φ : κ → Y → F2) : Prop :=
  Nonempty (Replacement (fun i => label (ψ i)) fun j => label (φ j))

/-! ## The rules of Lemma 7.5 -/

namespace Replaceable

variable {ψ : ι → Y → F2} {φ : κ → Y → F2} {θ : μ → Y → F2}

/-- Composition. -/
theorem trans : Replaceable ψ φ → Replaceable φ θ → Replaceable ψ θ := fun ⟨R⟩ ⟨R'⟩ => ⟨R.trans R'⟩

/-- Concatenation. -/
theorem pi {ψ : τ → ι → Y → F2} {φ : τ → κ → Y → F2} (h : ∀ t, Replaceable (ψ t) (φ t)) :
    Replaceable (fun p : τ × ι => ψ p.1 p.2) fun p : τ × κ => φ p.1 p.2 :=
  ⟨.pi fun t => (h t).some⟩

/-- Padding. -/
theorem pad (e : ι ↪ κ) (he : ∀ i, φ (e i) = ψ i) : Replaceable ψ φ := ⟨.pad e fun i => by simp only [he, le_refl]⟩

/-- Sums. -/
theorem terms [Fintype κ] [Nonempty κ] {φ : ι → κ → Y → F2} (h : ∀ i, ψ i ∈ affineForms (φ i)) :
    Replaceable ψ fun p : ι × κ => φ p.1 p.2 :=
  ⟨.trans (.pad (.refl ι) fun i => label_le_affineForms (h i)) (.terms φ)⟩

/-- Substitution, or a change of the state. -/
theorem comap (h : Replaceable ψ φ) (π : Y' → Y) : Replaceable (fun i y => ψ i (π y)) fun j y => φ j (π y) := by
  obtain ⟨R⟩ := h
  have pull {ψ a : Y → F2} (ha : a ∈ label ψ) : (fun y => a (π y)) ∈ label fun y => ψ (π y) :=
    let ⟨α, β, h⟩ := mem_label.1 ha
    mem_label.2 ⟨α, β, fun y => h (π y)⟩
  have lift {a' : ι → Y' → F2} (h : ∀ i, a' i ∈ label fun y => ψ i (π y)) :
      ∃ a : ι → Y → F2, (∀ i, a i ∈ label (ψ i)) ∧ a' = fun i y => a i (π y) := by
    choose α β e using fun i => mem_label.1 (h i)
    exact ⟨fun i y => α i * ψ i y + β i, fun _ => mem_label.2 ⟨_, _, fun _ => rfl⟩, funext₂ e⟩
  refine ⟨fun a' b' => ∃ a b, R.rel a b ∧ a' = (fun i y => a i (π y)) ∧ b' = fun j y => b j (π y),
    ?mem_old, ?mem_new, ?total, ?add, ?correct, ?hides⟩
  case mem_old =>
    rintro _ _ ⟨a, b, h, rfl, rfl⟩ i
    exact pull (R.mem_old h i)
  case mem_new =>
    rintro _ _ ⟨a, b, h, rfl, rfl⟩ j
    exact pull (R.mem_new h j)
  case total =>
    intro a' ha'
    obtain ⟨a, ha, rfl⟩ := lift ha'
    obtain ⟨b, h⟩ := R.total a ha
    exact ⟨_, a, b, h, rfl, rfl⟩
  case add =>
    rintro _ _ _ _ ⟨a, b, h, rfl, rfl⟩ ⟨a', b', h', rfl, rfl⟩
    exact ⟨_, _, R.add h h', rfl, rfl⟩
  case correct =>
    rintro _ _ ⟨a, b, h, rfl, rfl⟩ y
    exact R.correct h (π y)
  case hides =>
    rintro _ _ ⟨a, b, h, rfl, rfl⟩ y _ mem same
    obtain ⟨a', ha', rfl⟩ := lift mem
    obtain ⟨b', h', same⟩ := R.hides h (π y) a' ha' same
    exact ⟨_, ⟨a', b', h', rfl, rfl⟩, same⟩

end Replaceable

/-! ## Two ways to pad a list -/

/-- A list of at most `n` things can be filled up to the length `n`. -/
theorem exists_fill {V : Type} {n : ℕ} [Fintype κ] [Nonempty V] (v : κ → V) (h : Fintype.card κ ≤ n) :
    ∃ (e : κ ↪ Fin n) (v' : Fin n → V), ∀ j, v' (e j) = v j :=
  let ⟨e⟩ := Function.Embedding.nonempty_of_card_le (h.trans (Fintype.card_fin n).ge)
  let ⟨v₀⟩ := ‹Nonempty V›
  ⟨e, Function.extend e v fun _ => v₀, e.injective.extend_apply _ _⟩

/-- A list with entries in `V` can be cut into batches of equal entries, with one incomplete batch for each entry. -/
theorem exists_batches {V : Type} [Fintype ι] [Fintype V] (ψ : ι → V) (Q : Type) [Fintype Q] [Nonempty Q] :
    ∃ (τ : Type) (_ : Fintype τ) (v : τ → V) (e : ι ↪ τ × Q),
      Fintype.card τ * Fintype.card Q ≤ Fintype.card ι + Fintype.card V * Fintype.card Q ∧ ∀ i, v (e i).1 = ψ i := by
  classical
  let n (v : V) := Fintype.card {i // ψ i = v} / Fintype.card Q + 1
  have fits (v : V) : {i // ψ i = v} ↪ Fin (n v) × Q := (Function.Embedding.nonempty_of_card_le (by
    simpa [n, mul_comm] using (Nat.lt_mul_div_succ (Fintype.card {i // ψ i = v}) (Fintype.card_pos (α := Q))).le)).some
  have inj : Function.Injective fun p : Σ v, {i // ψ i = v} =>
      ((⟨p.1, (fits p.1 p.2).1⟩ : Σ v, Fin (n v)), (fits p.1 p.2).2) := by
    rintro ⟨v, i⟩ ⟨v', i'⟩ h
    obtain rfl : v = v' := congrArg (·.1.1) h
    simp only [Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h
    rw [(fits v).injective (Prod.ext h.1 h.2)]
  refine ⟨Σ v, Fin (n v), inferInstance, Sigma.fst, (Equiv.sigmaFiberEquiv ψ).symm.toEmbedding.trans ⟨_, inj⟩, ?_,
    fun _ => rfl⟩
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv ψ), Fintype.card_sigma, Fintype.card_sigma, sum_mul,
    ← card_univ (α := V), ← smul_eq_mul (#univ), ← sum_const, ← sum_add_distrib]
  exact sum_le_sum fun v _ => by simpa [n, add_mul] using Nat.div_mul_le_self _ _

end LogDepthKeys
