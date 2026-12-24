import PolynomialFactoring.Rank.Counting

/-!
# Invariance and definability (Sections 8.1 and 10.1)

Whatever is built from invariant functions by logic, sums and counting is invariant. This file has one rule for each
operation; the tactic `invariant` applies them. The parameter `b` is an object, and `()` stands for no parameter.
-/

noncomputable section

namespace PolynomialFactoring.Coloring

open Classical Finset

variable {Ω A B C D : Type} [Fintype Ω] [Coding Ω A] [Coding Ω B] [Coding Ω C] [Coding Ω D] {β γ ι : Sort*}
  (M : Coloring Ω)

/-- The function or predicate `f` is constant on the types over `b`. -/
def Invariant (b : B) (f : A → β) : Prop := ∀ ⦃a a'⦄, M.Same (a, b) (a', b) → f a = f a'

/-- A map between sorts is invariant if its graph is. -/
structure InvariantMap (b : B) (f : A → C) : Prop where
  graph : M.Invariant b fun p : A × C => f p.1 = p.2

/-- `a` is definable over `b`: it is alone in its type. -/
structure Determines (b : B) (a : A) : Prop where
  eq : ∀ ⦃a'⦄, M.Same (a, b) (a', b) → a = a'

variable {M} {a a' : A} {b : B} {c : C}

theorem Invariant.of_imp {P : A → Prop} (h : ∀ a a', M.Same (a, b) (a', b) → P a → P a') : M.Invariant b P :=
  fun _ _ same => propext ⟨h _ _ same, h _ _ same.symm⟩

theorem Invariant.congr {f g : A → β} (h : M.Invariant b f) (e : ∀ a, g a = f a) : M.Invariant b g :=
  (funext e : g = f) ▸ h

variable (M A b) in
theorem Invariant.const (z : β) : M.Invariant b fun _ : A => z := fun _ _ _ => rfl

theorem Invariant.app {f : A → β → γ} {g : A → β} (hf : M.Invariant b f) (hg : M.Invariant b g) :
    M.Invariant b fun a => f a (g a) := fun _ _ same => _root_.congr (hf same) (hg same)

theorem Invariant.pi {f : ι → A → β} (h : ∀ i, M.Invariant b (f i)) : M.Invariant b fun a i => f i a :=
  fun _ _ same => funext fun i => h i same

theorem Invariant.imp {P Q : A → Prop} (hP : M.Invariant b P) (hQ : M.Invariant b Q) :
    M.Invariant b fun a => P a → Q a := fun _ _ same => implies_congr (hP same) (hQ same)

theorem Invariant.forall_index {P : ι → A → Prop} (h : ∀ i, M.Invariant b (P i)) : M.Invariant b fun a => ∀ i, P i a :=
  fun _ _ same => forall_congr fun i => h i same

theorem Invariant.ite {P : A → Prop} {f g : A → β} (hP : M.Invariant b P) (hf : M.Invariant b f)
    (hg : M.Invariant b g) (_ : DecidablePred P) : M.Invariant b fun a => if P a then f a else g a :=
  fun _ _ same => ite_congr (hP same) (fun _ => hf same) fun _ => hg same

/-- An invariant function takes one value on objects of the same type. -/
theorem Invariant.eq_of_same {f : A → β} (h : M.Invariant () f) (same : M.Same a a') : f a = f a' :=
  h (by rearrange same)

variable (M) in
theorem Determines.unit (b : B) (u : Unit) : M.Determines b u := ⟨fun _ _ => rfl⟩

theorem Determines.pair (ha : M.Determines b a) (hc : M.Determines b c) : M.Determines b (a, c) :=
  ⟨fun _ same => Prod.ext (ha.eq (by rearrange same)) (hc.eq (by rearrange same))⟩

variable [M.Short 10 A]

variable (M) in
theorem Determines.refl (a : A) : M.Determines a a := ⟨fun _ same => same.eq.symm⟩

variable (M A b) in
theorem InvariantMap.id : M.InvariantMap b fun a : A => a :=
  ⟨.of_imp <| by
    rintro ⟨x, y⟩ ⟨x', y'⟩ same (rfl : x = y)
    exact Same.eq (M := M) (a := x) (by rearrange same)⟩

variable [M.Short 10 B] [M.Short 10 C]

/-! ## Changing the parameter -/

theorem Determines.same (h : M.Determines b c) (same : M.Same (a, b) (a', b)) : M.Same (a, c) (a', c) := by
  obtain ⟨c', same⟩ := same.extend c
  obtain rfl : c = c' := h.eq (by rearrange same)
  rearrange same

theorem Determines.trans (h : M.Determines b c) (k : M.Determines c a) : M.Determines b a :=
  ⟨fun _ same => k.eq (h.same same)⟩

theorem Determines.fst {p : A × C} (h : M.Determines b p) : M.Determines b p.1 :=
  ⟨fun a' same =>
    let ⟨c', same⟩ := same.extend p.2
    congrArg Prod.fst (h.eq (a' := (a', c')) (by rearrange same))⟩

theorem Determines.snd {p : A × C} (h : M.Determines b p) : M.Determines b p.2 :=
  ⟨fun c' same =>
    let ⟨a', same⟩ := same.extend p.1
    congrArg Prod.snd (h.eq (a' := (a', c')) (by rearrange same))⟩

theorem Invariant.mono {f : A → β} (h : M.Invariant c f) (k : M.Determines b c) : M.Invariant b f :=
  fun _ _ same => h (k.same same)

/-! ## Quantifiers and sums -/

theorem Invariant.exists {P : A × C → Prop} (h : M.Invariant b P) : M.Invariant b fun a => ∃ c, P (a, c) :=
  .of_imp fun a a' same ⟨c, p⟩ =>
    let ⟨c', same⟩ := same.extend c
    ⟨c', (h (by rearrange same)).mp p⟩

theorem Invariant.forall {P : A × C → Prop} (h : M.Invariant b P) : M.Invariant b fun a => ∀ c, P (a, c) :=
  .of_imp fun a a' same p c' =>
    let ⟨c, same⟩ := same.symm.extend c'
    (h (by rearrange same)).mpr (p c)

@[to_additive] theorem Invariant.prod [Finite C] {R : Type} [CommMonoid R] (s : A → Finset C) {f : A × C → R}
    (hs : M.Invariant b fun p : A × C => p.2 ∈ s p.1) (hf : M.Invariant b f) :
    M.Invariant b fun a => ∏ c ∈ s a, f (a, c) := fun a a' same => by
  have := Fintype.ofFinite C
  obtain ⟨σ, hσ⟩ := same.matching C
  have matched (c : C) : M.Same ((a, c), b) ((a', σ c), b) := by rearrange hσ c
  exact prod_equiv σ (fun c => (hs (matched c)).to_iff) fun c _ => hf (matched c)

theorem Invariant.card [Finite C] (s : A → Finset C) (hs : M.Invariant b fun p : A × C => p.2 ∈ s p.1) :
    M.Invariant b fun a => #(s a) := (Invariant.sum s hs (.const _ M b 1)).congr fun _ => card_eq_sum_ones _

theorem Invariant.ncard [Finite C] (s : A → Set C) (hs : M.Invariant b fun p : A × C => p.2 ∈ s p.1) :
    M.Invariant b fun a => (s a).ncard :=
  have := Fintype.ofFinite C
  (Invariant.card (fun a => (s a).toFinset) (by simpa using hs)).congr fun _ => Set.ncard_eq_toFinset_card' _

/-! ## Maps between sorts -/

theorem InvariantMap.mono [M.Short 10 D] {f : A → D} (h : M.InvariantMap c f) (k : M.Determines b c) :
    M.InvariantMap b f :=
  ⟨fun _ _ same => by
    obtain ⟨c', same⟩ := same.extend c
    obtain rfl : c = c' := k.eq (by rearrange same)
    exact h.graph (by rearrange same)⟩

theorem InvariantMap.same_with [M.Short 10 D] {f : A → C} {d d' : D} (h : M.InvariantMap b f)
    (same : M.Same ((a, d), b) ((a', d'), b)) : M.Same ((f a, d), b) ((f a', d'), b) := by
  obtain ⟨c', same⟩ := same.extend (f a)
  obtain rfl : f a' = c' := (h.graph (a := (a, f a)) (a' := (a', c')) (by rearrange same)).mp rfl
  rearrange same

/-- An invariant map takes a type to a type. -/
theorem InvariantMap.same {f : A → C} (h : M.InvariantMap b f) (same : M.Same (a, b) (a', b)) :
    M.Same (f a, b) (f a', b) := by
  rearrange h.same_with (a := a) (a' := a') (d := ()) (d' := ()) (by rearrange same)

theorem Invariant.comp {g : C → β} {f : A → C} (hg : M.Invariant b g) (hf : M.InvariantMap b f) :
    M.Invariant b fun a => g (f a) := fun _ _ same => hg (hf.same same)

theorem InvariantMap.comp [M.Short 10 D] {g : C → D} {f : A → C} (hg : M.InvariantMap b g) (hf : M.InvariantMap b f) :
    M.InvariantMap b fun a => g (f a) :=
  ⟨fun p p' same => hg.graph (hf.same_with (a := p.1) (d := p.2) (a' := p'.1) (d' := p'.2) same)⟩

theorem Invariant.eq {f g : A → C} (hf : M.InvariantMap b f) (hg : M.InvariantMap b g) :
    M.Invariant b fun a => f a = g a := fun a a' same =>
  hf.graph (a := (a, g a)) (a' := (a', g a')) <| by
    rearrange hg.same_with (a := a) (a' := a') (d := a) (d' := a') (by rearrange same)

omit [M.Short 10 A] [M.Short 10 B] [M.Short 10 C] in
variable (A) in
theorem InvariantMap.const (h : M.Determines b c) : M.InvariantMap b fun _ : A => c :=
  ⟨.of_imp <| by
    rintro ⟨x, y⟩ p' same (rfl : c = y)
    exact h.eq (by rearrange same)⟩

omit [M.Short 10 A] [M.Short 10 B] [M.Short 10 C] in
theorem InvariantMap.pair {f : A → C} {g : A → D} (hf : M.InvariantMap b f) (hg : M.InvariantMap b g) :
    M.InvariantMap b fun a => (f a, g a) :=
  ⟨fun (x, y, z) (x', y', z') same => by
    simp only [Prod.mk.injEq]
    exact congrArg₂ And (hf.graph (a := (x, y)) (a' := (x', y')) (by rearrange same))
      (hg.graph (a := (x, z)) (a' := (x', z')) (by rearrange same))⟩

theorem InvariantMap.fst [M.Short 10 D] {f : A → C × D} (hf : M.InvariantMap b f) : M.InvariantMap b fun a => (f a).1 :=
  ⟨.of_imp <| by
    rintro ⟨x, y⟩ ⟨x', y'⟩ same (rfl : (f x).1 = y)
    obtain ⟨z', same⟩ := same.extend (f x).2
    exact congrArg Prod.fst ((hf.graph (a := (x, f x)) (a' := (x', y', z')) (by rearrange same)).mp rfl)⟩

theorem InvariantMap.snd [M.Short 10 D] {f : A → C × D} (hf : M.InvariantMap b f) : M.InvariantMap b fun a => (f a).2 :=
  ⟨.of_imp <| by
    rintro ⟨x, z⟩ ⟨x', z'⟩ same (rfl : (f x).2 = z)
    obtain ⟨y', same⟩ := same.extend (f x).1
    exact congrArg Prod.snd ((hf.graph (a := (x, f x)) (a' := (x', y', z')) (by rearrange same)).mp rfl)⟩

/-- An invariant map takes definable objects to definable objects. -/
theorem InvariantMap.determines {f : A → C} (hf : M.InvariantMap b f) (h : M.Determines b a) : M.Determines b (f a) :=
  ⟨fun c' same => by
    obtain ⟨a', same⟩ := same.extend a
    obtain rfl : a = a' := h.eq (by rearrange same)
    exact (hf.graph (a := (a, f a)) (a' := (a, c')) (by rearrange same)).mp rfl⟩

end PolynomialFactoring.Coloring
