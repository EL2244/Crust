import PolynomialFactoring.Tactic.Invariant

/-!
# Types, conjugation and new sorts (Section 10.1)

The type of an object over a parameter, the conjugates of an invariant function, and the way to make a new sort: as a
quotient of an invariant subset of another.
-/

noncomputable section

namespace PolynomialFactoring.Coloring

open Classical Finset

variable {Ω A B C : Type} [Fintype Ω] [Coding Ω A] [Coding Ω B] [Coding Ω C] {β : Type} {M : Coloring Ω} {a a' : A}
  {b : B} {c : C} {h l : ℕ}

variable (Ω A) in
include Ω in
theorem _root_.PolynomialFactoring.Coding.finite : Finite A := by
  choose u hu using exists_code (Ω := Ω) (A := A)
  exact .of_injective u fun a a' e => Coding.unique (hu a) (e ▸ hu a')

/-! ## New sorts -/

/-- A quotient of part of a sort by an invariant equivalence relation is a sort of the same length. -/
theorem exists_coding (h : ℕ) [short : M.Short h A] {Q : Type} (R : A → Q → Prop) (onto : ∀ q, ∃ a, R a q)
    (unique : ∀ a q q', R a q → R a q' → q = q') (kernel : M.Invariant () fun p : A × A => ∃ q, R p.1 q ∧ R p.2 q) :
    ∃ _ : Coding Ω Q, M.Short h Q ∧ M.Invariant () fun p : A × Q => R p.1 p.2 := by
  let coding : Coding Ω Q :=
    { len := len Ω A
      Codes u q := ∃ a : A, Codes u a ∧ R a q
      exists_code q := let ⟨a, r⟩ := onto q; let ⟨u, hu⟩ := exists_code (Ω := Ω) a; ⟨u, a, hu, r⟩
      unique := fun ⟨a, ha, r⟩ ⟨a', ha', r'⟩ => unique a _ _ r (Coding.unique ha' ha ▸ r') }
  refine ⟨coding, ⟨short.len_le, ?_⟩, .of_imp ?_⟩
  · rintro ι x y π ρ q r ⟨a₁, c₁, r₁⟩ ⟨a₂, c₂, r₂⟩
    obtain ⟨a₁', c₁', -⟩ := short.invariant r c₁ c₁
    obtain ⟨a₂', c₂', -⟩ := short.invariant r c₂ c₂
    have same : M.Same (a₁, a₂) (a₁', a₂') := ⟨ι, x, y, r, within_pair.2 ⟨⟨π, c₁, c₁'⟩, ρ, c₂, c₂'⟩⟩
    obtain ⟨q', r₁', r₂'⟩ := (kernel.eq_of_same same).mp ⟨q, r₁, r₂⟩
    exact ⟨q', ⟨a₁', c₁', r₁'⟩, a₂', c₂', r₂'⟩
  · rintro ⟨a₁, q⟩ ⟨a₁', q'⟩ ⟨ι, x, y, r, within⟩ r₁
    obtain ⟨first, ρ, ⟨a₂, c₂, r₂⟩, a₂', c₂', r₂'⟩ := within_pair.1 (within_pair.1 within).1
    have same : M.Same (a₁, a₂) (a₁', a₂') := ⟨ι, x, y, r, within_pair.2 ⟨first, ρ, c₂, c₂'⟩⟩
    obtain ⟨z, r₁', rz⟩ := (kernel.eq_of_same same).mp ⟨q, r₁, r₂⟩
    exact unique _ _ _ rz r₂' ▸ r₁'

/-- An invariant subset of a sort is a sort. -/
theorem exists_coding_of_injective (h : ℕ) [M.Short h A] [M.Short 20 A] {Q : Type} {f : Q → A} (injective : f.Injective)
    (range : M.Invariant () fun a => ∃ q, f q = a) : ∃ _ : Coding Ω Q, M.Short h Q ∧ M.InvariantMap () f := by
  have kernel : M.Invariant () fun p : A × A => (∃ q, f q = p.1) ∧ p.1 = p.2 := by invariant
  obtain ⟨_, short, graph⟩ := exists_coding (M := M) h (fun a q => f q = a) (fun q => ⟨_, rfl⟩)
    (fun _ _ _ e e' => injective (e.trans e'.symm)) (kernel.congr fun _ => by grind)
  exact ⟨_, short, ⟨fun p p' same => graph (a := (p.2, p.1)) (a' := (p'.2, p'.1)) (by rearrange same)⟩⟩

/-- A quotient of a sort by an invariant equivalence relation is a sort. -/
theorem exists_coding_of_surjective (h : ℕ) [M.Short h A] {Q : Type} {f : A → Q} (surjective : f.Surjective)
    (kernel : M.Invariant () fun p : A × A => f p.1 = f p.2) : ∃ _ : Coding Ω Q, M.Short h Q ∧ M.InvariantMap () f :=
  let ⟨_, short, graph⟩ := exists_coding (M := M) h (fun a q => f a = q) surjective (fun _ _ _ e e' => e.symm.trans e')
    (kernel.congr fun _ => by simp [eq_comm])
  ⟨_, short, ⟨graph⟩⟩

/-! ## Tuples and codes -/

theorem same_tuple {u v : Fin l → Ω} : M.Same u v ↔ M.Rel u v :=
  ⟨fun same => by obtain ⟨_, _, r, rfl, rfl⟩ := same.exists_codes; exact r, fun r => .of_codes r rfl rfl⟩

theorem same_tuples {m : ℕ} {u v : Fin l → Ω} {x y : Fin m → Ω} :
    M.Same (u, x) (v, y) ↔ M.Rel (Sum.elim u x) (Sum.elim v y) := by
  refine ⟨fun ⟨_, _, _, r, within⟩ => ?_, fun r => ⟨_, _, _, r, within_pair.2 ⟨⟨.inl, rfl, rfl⟩, .inr, rfl, rfl⟩⟩⟩
  obtain ⟨⟨π, hu, hv⟩, ρ, hx, hy⟩ := within_pair.1 within
  exact rel_of_entries r (Sum.rec (fun i => ⟨π i, congrFun hu i, congrFun hv i⟩)
    fun i => ⟨ρ i, congrFun hx i, congrFun hy i⟩)

theorem Same.entry {u v : Fin l → Ω} (same : M.Same (u, a) (v, a')) (i : Fin l) : M.Same (u i, a) (v i, a') :=
  let ⟨_, _, _, r, within⟩ := same
  let ⟨⟨π, hu, hv⟩, rest⟩ := within_pair.1 within
  ⟨_, _, _, r, within_pair.2 ⟨⟨fun _ => π i, congrFun hu i, congrFun hv i⟩, rest⟩⟩

@[invariant] theorem invariantMap_entry (i : Fin l) : M.InvariantMap () fun u : Fin l → Ω => u i :=
  ⟨.of_imp <| by
    rintro ⟨u, x⟩ ⟨v, y⟩ same (rfl : u i = x)
    exact (Same.entry (show M.Same (u, u i) (v, y) by rearrange same) i).eq⟩

theorem Determines.tuple {u : Fin l → Ω} (h : ∀ i, M.Determines b (u i)) : M.Determines b u :=
  ⟨fun _ same => funext fun i => (h i).eq (same.entry i)⟩

theorem InvariantMap.tuple {f : A → Fin l → Ω} (h : ∀ i, M.InvariantMap b fun a => f a i) : M.InvariantMap b f :=
  ⟨.of_imp fun (a, u) (a', v) same e => funext fun i =>
    ((h i).graph (a := (a, u i)) (a' := (a', v i)) (by
      rearrange Same.entry (show M.Same (u, a, b) (v, a', b) by rearrange same) i)).mp (congrFun e i)⟩

variable (M) in
theorem determines_entry (u : Fin l → Ω) (i : Fin l) : M.Determines u (u i) :=
  ⟨fun x same => (Same.entry (show M.Same (u, u i) (u, x) by rearrange same) i).eq⟩

variable [M.Short 20 A]

variable (M) in
/-- A code determines its object. -/
theorem determines_of_codes {u : Fin (len Ω A) → Ω} (h : Codes u a) : M.Determines u a :=
  ⟨fun a' same => by
    obtain ⟨z, hz, same⟩ := same.decode h
    obtain rfl : a = z := Coding.unique h hz
    exact Same.eq (M := M) (a := a) (by rearrange same)⟩

/-! ## Types -/

omit [M.Short 20 A] in
@[invariant] theorem invariant_same_as [M.Short 1 A] (z : A) : M.Invariant () fun a : A => M.Same z a :=
  .of_imp fun _ _ same h => h.trans (by rearrange same)

omit [M.Short 20 A] in
@[invariant] theorem invariant_same [M.Short 1 A] : M.Invariant () fun p : A × A => M.Same p.1 p.2 :=
  .of_imp fun p p' same h => (Same.trans (Same.symm (by rearrange same)) h).trans (by rearrange same)

variable (M) in
/-- The type of `a` over `b`. -/
def tp [Fintype A] (a : A) (b : B) : Finset A := {a' | M.Same (a, b) (a', b)}

omit [M.Short 20 A] in
theorem mem_tp [Fintype A] : a' ∈ M.tp a b ↔ M.Same (a, b) (a', b) := by simp [tp]

omit [M.Short 20 A] in
variable (M) in
theorem self_mem_tp [Fintype A] (a : A) (b : B) : a ∈ M.tp a b := mem_tp.2 (.refl _)

omit [M.Short 20 A] in
theorem Invariant.tp_subset [Fintype A] {S : Finset A} (hS : M.Invariant b (· ∈ S)) (ha : a ∈ S) : M.tp a b ⊆ S :=
  fun _ h => (hS (mem_tp.1 h)).mp ha

variable [M.Short 20 B] [M.Short 20 C]

@[invariant] theorem invariant_tp [Fintype A] (a : A) (b : B) : M.Invariant b (· ∈ M.tp a b) := by
  simp only [mem_tp]
  invariant

@[invariant] theorem invariant_mem_tp [Fintype A] : M.Invariant () fun p : A × A × B => p.1 ∈ M.tp p.2.1 p.2.2 := by
  simp only [mem_tp]
  invariant

@[invariant] theorem invariant_determines : M.Invariant () fun p : B × A => M.Determines p.1 p.2 := by
  have : M.Invariant () fun p : B × A => ∀ a', M.Same (p.2, p.1) (a', p.1) → p.2 = a' := by invariant
  exact this.congr fun _ => propext ⟨fun h _ same => h.eq same, fun h => ⟨h⟩⟩

theorem tp_eq [Fintype A] (same : M.Same (a, b) (a', b)) : M.tp a b = M.tp a' b :=
  Finset.ext fun _ => by simpa only [mem_tp] using ⟨same.symm.trans, same.trans⟩

/-- **Conjugation.** A function that is invariant over `b` is the member for `b` of an invariant family. -/
theorem Invariant.exists_family {f : A → β} (hf : M.Invariant b f) :
    ∃ F : B → A → β, M.Invariant () (fun p : B × A => F p.1 p.2) ∧ F b = f := by
  rcases isEmpty_or_nonempty A with _ | _
  · exact ⟨fun _ => f, fun p => isEmptyElim p.2, rfl⟩
  refine ⟨fun b' a' => f (epsilon fun a => M.Same (a, b) (a', b')), fun p p' same => ?_,
    funext fun a => hf (epsilon_spec (p := fun z => M.Same (z, b) (a, b)) ⟨a, .refl _⟩)⟩
  have same : M.Same (p.2, p.1) (p'.2, p'.1) := by rearrange same
  exact congrArg (f <| epsilon ·) (funext fun _ => propext ⟨(·.trans same), (·.trans same.symm)⟩)

/-- A map into a subset of a sort is invariant if it is so as a map into the sort. -/
theorem InvariantMap.of_comp {D : Type} [Coding Ω D] [M.Short 20 D] {g : C → D} {f : A → C} (hg : M.InvariantMap () g)
    (injective : g.Injective) (h : M.InvariantMap b fun a => g (f a)) : M.InvariantMap b f :=
  ⟨Invariant.congr (f := fun p : A × C => g (f p.1) = g p.2) (by invariant) fun _ => propext injective.eq_iff.symm⟩

/-- Iterating an invariant relation needs no longer tuples. -/
theorem Invariant.reflTransGen {R : A → C → C → Prop} (h : M.Invariant b fun p : A × C × C => R p.1 p.2.1 p.2.2) :
    M.Invariant b fun p : A × C × C => Relation.ReflTransGen (R p.1) p.2.1 p.2.2 := by
  refine .of_imp ?_
  rintro ⟨a, x, y⟩ ⟨a', x', y'⟩ same (path : Relation.ReflTransGen (R a) x y)
  induction path generalizing y' with
  | refl => exact Same.eq (M := M) (a := x) (a' := x') (c' := y') (by rearrange same) ▸ .refl
  | @tail z y _ step ih =>
    obtain ⟨z', same⟩ := same.extend z
    exact (ih z' (by rearrange same)).tail ((h (a := (a, z, y)) (a' := (a', z', y')) (by rearrange same)).mp step)

end PolynomialFactoring.Coloring
