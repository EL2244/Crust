import ShannonKEM.Definitions.Assumptions
/-!
# Circuits that permute the basis states and change their signs

Apart from two layers of Hadamard gates, the circuit that answers a hash query is of this kind. Such
a circuit can be understood one basis state at a time, with no amplitudes. Each of its layers applies
one basic operation in many places at once.

The costs here include undoing the permutation at the end, which leaves only the signs
(`Phases.lean`). So a gate that computes a bit counts twice, and a gate that changes a sign once.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation
open Classical Sum Function
variable {W W' W'' Q Q' Q'' J J' : Type} {g g' d d' r r' : ℝ}

/-- The random function of the solver. -/
abbrev RandomFunction : Type := Bits (Fin 1600) → Bits (Fin 1088)

/-- A circuit maps `|z⟩` to `(-1)^phase |act⟩`, given the random function and the classical wires. -/
@[ext] structure Action (W Q : Type) where
  act : RandomFunction → Bits W → Bits Q → Bits Q
  phase : RandomFunction → Bits W → Bits Q → Bit

namespace Action

def skip : Action W Q := ⟨fun _ _ z => z, fun _ _ _ => 0⟩

def andThen (a b : Action W Q) : Action W Q :=
  ⟨fun R c z => b.act R c (a.act R c z), fun R c z => a.phase R c z + b.phase R c (a.act R c z)⟩

/-- Copies of one circuit side by side. Copy `j` has the qubits `E (j, ·)` and the wires `w j`. -/
def spread [Fintype J] (a : Action W Q) (E : J × Q ↪ Q') (w : J → W → W') : Action W' Q' where
  act R c z := extend E (fun p => a.act R (c ∘ w p.1) (fun q => z (E (p.1, q))) p.2) z
  phase R c z := ∑ j, a.phase R (c ∘ w j) fun q => z (E (j, q))

section
variable [Fintype J] [Fintype J'] (a b : Action W Q) (E : J × Q ↪ Q') (w : J → W → W')

theorem spread_inside (R c z) (j : J) (q : Q) :
    (a.spread E w).act R c z (E (j, q)) = a.act R (c ∘ w j) (fun q => z (E (j, q))) q := by
  simp only [spread, E.injective.extend_apply]

theorem spread_outside (R c z) {q : Q'} (h : ¬ ∃ p, E p = q) : (a.spread E w).act R c z q = z q := by
  simp only [spread, extend_apply' _ _ _ h]

theorem spread_phase (R c z) :
    (a.spread E w).phase R c z = ∑ j, a.phase R (c ∘ w j) fun q => z (E (j, q)) := rfl

theorem spread_skip : (skip : Action W Q).spread E w = skip := by
  refine Action.ext (funext fun R => funext fun c => funext fun z => funext fun q => ?_) ?_
  · by_cases h : ∃ p, E p = q
    · obtain ⟨⟨j, q⟩, rfl⟩ := h
      exact spread_inside ..
    · exact spread_outside _ _ _ _ _ _ h
  · funext R c z
    exact Finset.sum_const_zero

theorem spread_andThen : (a.andThen b).spread E w = (a.spread E w).andThen (b.spread E w) := by
  refine Action.ext (funext fun R => funext fun c => funext fun z => funext fun q => ?_) ?_
  · by_cases h : ∃ p, E p = q
    · obtain ⟨⟨j, q⟩, rfl⟩ := h
      simp only [andThen, spread_inside]
    · simp only [andThen, spread_outside _ _ _ _ _ _ h]
  · funext R c z
    simp only [andThen, spread_phase, spread_inside, Finset.sum_add_distrib]

/-- The qubits of copies of copies. -/
def nested (E : J × Q ↪ Q') (E' : J' × Q' ↪ Q'') : (J' × J) × Q ↪ Q'' :=
  ⟨fun p => E' (p.1.1, E (p.1.2, p.2)), by
    rintro ⟨⟨i, j⟩, q⟩ ⟨⟨i', j'⟩, q'⟩ h
    obtain ⟨rfl, h⟩ := Prod.mk.inj (E'.injective h)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (E.injective h)
    rfl⟩

theorem spread_spread (E' : J' × Q' ↪ Q'') (w' : J' → W' → W'') :
    (a.spread E w).spread E' w' = a.spread (nested E E') fun p => w' p.1 ∘ w p.2 := by
  refine Action.ext (funext fun R => funext fun c => funext fun z => funext fun q => ?_) ?_
  · by_cases h : ∃ p, nested E E' p = q
    · obtain ⟨⟨⟨i, j⟩, q⟩, rfl⟩ := h
      exact ((spread_inside _ E' w' R c z i _).trans (spread_inside a E w R _ _ j q)).trans
        (spread_inside a (nested E E') (fun p => w' p.1 ∘ w p.2) R c z (i, j) q).symm
    · rw [spread_outside _ _ _ _ _ _ h]
      by_cases h' : ∃ p, E' p = q
      · obtain ⟨⟨i, q⟩, rfl⟩ := h'
        rw [spread_inside, spread_outside]
        rintro ⟨⟨j, p⟩, rfl⟩
        exact h ⟨((i, j), p), rfl⟩
      · exact spread_outside _ _ _ _ _ _ h'
  · funext R c z
    simp only [spread_phase, Fintype.sum_prod_type]
    rfl

end

/-- The basic operations, with their gates, layers and exchanges of names. -/
inductive IsBasic {W : Type} : {Q : Type} → Action W Q → ℝ → ℝ → ℝ → Prop
  | gate {Q : Type} [Fintype Q] (small : Fintype.card Q ≤ 3) (controls : Option W)
    (π : Bits Q → Bits Q) (undo : ∀ z, π (π z) = z) :
    IsBasic ⟨fun _ c z => if ∀ w ∈ controls, c w = 1 then π z else z, fun _ _ _ => 0⟩ 2 2 0
  | sign {Q : Type} [Fintype Q] (small : Fintype.card Q ≤ 3) (φ : Bits Q → Bit) :
    IsBasic ⟨fun _ _ z => z, fun _ _ z => φ z⟩ 1 1 0
  | query : IsBasic (Q := Fin 1600 ⊕ Fin 1088)
    ⟨fun R _ z => z + ((0 : Bits (Fin 1600)) ⧺ R (z ∘ inl)), fun _ _ _ => 0⟩ 301124 388 0
  | phaseQuery : IsBasic (Q := Fin 1600 ⊕ Fin 1088)
    ⟨fun _ _ z => z, fun R _ z => ∑ o, z (inr o) * R (z ∘ inl) o⟩ 152738 196 0
  | swap (w : W) :
    IsBasic (Q := Bool) ⟨fun _ c z => if c w = 1 then z ∘ not else z, fun _ _ _ => 0⟩ 0 0 2

/-- The circuit consists of layers of basic operations, with at most `g` gates, depth `d` and `r`
exchanges of names. -/
inductive Costs {W Q : Type} : Action W Q → ℝ → ℝ → ℝ → Prop
  | nil {g d r : ℝ} : 0 ≤ g → 0 ≤ d → 0 ≤ r → Costs skip g d r
  | cons {W₀ Port J : Type} [Fintype J] {b : Action W₀ Port} {rest : Action W Q}
    {g₀ d₀ r₀ g₁ d₁ r₁ g d r : ℝ} (basic : IsBasic b g₀ d₀ r₀) (E : J × Port ↪ Q) (w : J → W₀ → W) :
    Costs rest g₁ d₁ r₁ → Fintype.card J * g₀ + g₁ ≤ g → d₀ + d₁ ≤ d → Fintype.card J * r₀ + r₁ ≤ r →
    Costs ((b.spread E w).andThen rest) g d r

theorem IsBasic.layer [Fintype J] {a : Action W Q} (h : IsBasic a g d r) (E : J × Q ↪ Q')
    (w : J → W → W') : Costs (a.spread E w) (Fintype.card J * g) d (Fintype.card J * r) := by
  have same : (a.spread E w).andThen skip = a.spread E w :=
    Action.ext rfl (funext fun _ => funext fun _ => funext fun _ => add_zero _)
  exact same ▸ Costs.cons h E w (.nil le_rfl le_rfl le_rfl) (add_zero _).le (add_zero _).le
    (add_zero _).le

/-- The qubits of a single copy. -/
def once (e : Q ↪ Q') : Unit × Q ↪ Q' :=
  ⟨fun p => e p.2, fun _ _ h => Prod.ext rfl (e.injective h)⟩

theorem IsBasic.costs {a : Action W Q} (h : IsBasic a g d r) : Costs a g d r := by
  have same : a.spread (once (Embedding.refl Q)) (fun _ => id) = a := Action.ext
    (funext fun R => funext fun c => funext fun z => funext fun q =>
      spread_inside a (once (Embedding.refl Q)) (fun _ => id) R c z () q)
    (by funext R c z; rw [spread_phase, Fintype.sum_unique]; rfl)
  simpa [same] using h.layer (once (Embedding.refl Q)) fun _ => id

namespace Costs
variable {a b : Action W Q}

theorem mono (h : Costs a g d r) (hg : g ≤ g') (hd : d ≤ d') (hr : r ≤ r') : Costs a g' d' r' := by
  induction h with
  | nil g0 d0 r0 => exact .nil (g0.trans hg) (d0.trans hd) (r0.trans hr)
  | cons basic E w rest gates depth names _ =>
    exact .cons basic E w rest (gates.trans hg) (depth.trans hd) (names.trans hr)

theorem andThen (ha : Costs a g d r) (hb : Costs b g' d' r') :
    Costs (a.andThen b) (g + g') (d + d') (r + r') := by
  induction ha with
  | nil g0 d0 r0 =>
    have same : skip.andThen b = b :=
      Action.ext rfl (funext fun _ => funext fun _ => funext fun _ => zero_add _)
    rw [same]
    exact hb.mono (by linarith) (by linarith) (by linarith)
  | cons basic E w _ gates depth names ih =>
    have assoc (x y : Action W Q) : (x.andThen y).andThen b = x.andThen (y.andThen b) :=
      Action.ext rfl (funext fun _ => funext fun _ => funext fun _ => add_assoc ..)
    rw [assoc]
    exact .cons basic E w ih (by linarith) (by linarith) (by linarith)

theorem spread [Fintype J] (h : Costs a g d r) (E : J × Q ↪ Q') (w : J → W → W') :
    Costs (a.spread E w) (Fintype.card J * g) d (Fintype.card J * r) := by
  induction h with
  | nil g0 d0 r0 =>
    rw [spread_skip]
    exact .nil (mul_nonneg (Nat.cast_nonneg _) g0) d0 (mul_nonneg (Nat.cast_nonneg _) r0)
  | cons basic E₀ w₀ _ gates depth names ih =>
    rw [spread_andThen, spread_spread]
    refine .cons basic _ _ ih ?_ depth ?_ <;>
      rw [Fintype.card_prod, Nat.cast_mul, mul_assoc, ← mul_add] <;>
      exact mul_le_mul_of_nonneg_left ‹_› (Nat.cast_nonneg _)

/-- A circuit can be put on any distinct qubits. -/
theorem place (h : Costs a g d r) (e : Q ↪ Q') : ∃ a' : Action W Q', Costs a' g d r ∧ ∀ R c z,
    (∀ q, a'.act R c z (e q) = a.act R c (z ∘ e) q) ∧
    (∀ q', (∀ q, e q ≠ q') → a'.act R c z q' = z q') ∧ a'.phase R c z = a.phase R c (z ∘ e) :=
  ⟨a.spread (once e) fun _ => id, by simpa using h.spread (once e) fun _ => id, fun R c z =>
    ⟨spread_inside a (once e) (fun _ => id) R c z (),
      fun _ h => spread_outside _ _ _ _ _ _ fun ⟨p, hp⟩ => h p.2 hp,
      by rw [spread_phase, Fintype.sum_unique]; rfl⟩⟩

end Costs

/-- If the wire `w` holds 1, the qubits are renamed by `π`. -/
def rename (w : W) (π : Q → Q) : Action W Q :=
  ⟨fun _ c z => if c w = 1 then z ∘ π else z, fun _ _ _ => 0⟩

theorem costs_swap (w : W) {p q : Q} (h : p ≠ q) :
    Costs (rename w (Equiv.swap p q)) 0 0 2 := by
  obtain ⟨e, ep, eq⟩ : ∃ e : Bool ↪ Q, e true = p ∧ e false = q :=
    ⟨⟨fun b => cond b p q, by rintro (_ | _) (_ | _) <;> simp [h, h.symm]⟩, rfl, rfl⟩
  obtain ⟨a, costs, spec⟩ := (IsBasic.swap w).costs.place e
  have same : a = rename w (Equiv.swap p q) := by
    refine Action.ext (funext fun R => funext fun c => funext fun z => funext fun x => ?_)
      (funext fun R => funext fun c => funext fun z => (spec R c z).2.2)
    obtain ⟨inside, outside, -⟩ := spec R c z
    by_cases hp : x = p
    · rw [hp, ← ep, inside]
      by_cases lit : c w = 1 <;> simp [rename, lit, ep, eq]
    by_cases hq : x = q
    · rw [hq, ← eq, inside]
      by_cases lit : c w = 1 <;> simp [rename, lit, ep, eq]
    refine (outside x fun | true, h => hp (h.symm.trans ep) | false, h => hq (h.symm.trans eq)).trans ?_
    by_cases lit : c w = 1 <;> simp [rename, lit, Equiv.swap_apply_of_ne_of_ne hp hq]
  exact same ▸ costs

/-- A permutation of `n` qubits takes `n` exchanges of names. -/
theorem costs_rename (w : W) (s : Finset Q) {π : Q → Q} (injective : Injective π)
    (fixed : ∀ q ∉ s, π q = q) : Costs (rename w π) 0 0 (s.card * 2) := by
  induction s using Finset.induction_on generalizing π with
  | empty =>
    obtain rfl : π = id := funext fun q => fixed q (by simp)
    have same : rename w (id : Q → Q) = skip :=
      Action.ext (funext fun _ => funext fun _ => funext fun _ => ite_self _) rfl
    rw [same]
    exact .nil le_rfl le_rfl (by simp)
  | insert p s new ih =>
    rw [Finset.card_insert_of_notMem new, Nat.cast_succ]
    by_cases hp : π p = p
    · refine (ih injective fun q hq => ?_).mono le_rfl le_rfl (by linarith)
      by_cases h : q = p
      · rw [h, hp]
      · exact fixed q (by simp [h, hq])
    have rest := ih (π := Equiv.swap p (π p) ∘ π) ((Equiv.injective _).comp injective) fun q hq => by
      by_cases h : q = p
      · simp [h]
      · have stays := fixed q (by simp [h, hq])
        rw [comp_apply, stays]
        exact Equiv.swap_apply_of_ne_of_ne h fun e => h (injective (stays.trans e))
    have same : (rename w (Equiv.swap p (π p))).andThen (rename w (Equiv.swap p (π p) ∘ π)) =
        rename w π := Action.ext
      (funext fun _ => funext fun c => funext fun z => funext fun q => by
        by_cases lit : c w = 1 <;> simp [rename, andThen, lit])
      (funext fun _ => funext fun _ => funext fun _ => add_zero _)
    rw [← same]
    exact ((costs_swap w (Ne.symm hp)).andThen rest).mono (by simp) (by simp) (by linarith)

end Action
end ShannonKEM.KEM.Simulation
