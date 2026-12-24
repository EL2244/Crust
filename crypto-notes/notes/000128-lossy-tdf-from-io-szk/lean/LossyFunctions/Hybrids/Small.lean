import LossyFunctions.Hybrids.Data
import Shared.Complexity.Circuit.Bool

/-!
# Small circuits

The rules for building circuits of polynomial size. The tactic `small` applies them.
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter Function Regime

theorem hasCirc_prop {α : Type} [Bits α] {p : α → Prop} [DecidablePred p] {s : ℕ} :
    HasCirc p s ↔ HasCirc (fun x => if p x then (1 : F2) else 0) s := by
  rw [show (fun x => if p x then (1 : F2) else 0) = fun x => bit (α := Prop) () (p x) from
    funext fun x => by by_cases h : p x <;> simp [bit, h]]
  exact Iff.rfl

variable [Regime] {s t : Scale} {X Y Z J : Index → Type} [∀ i, Bits (X i)] [∀ i, Bits (Y i)] [∀ i, Bits (Z i)] {m : Index → ℕ}

/-- `f` has a circuit with `poly(s)` inputs, outputs and gates. -/
structure Small (s : Scale) (f : ∀ i, X i → Y i) : Prop where
  dom : Short s X
  cod : Short s Y
  circuit : ∃ p, Poly s p ∧ ∀* i, HasCirc (f i) (p i)

/-- The same for a function of two arguments, such as a key and an input. -/
abbrev Small₂ (s : Scale) (f : ∀ i, X i → Y i → Z i) : Prop := Small s fun i (p : X i × Y i) => f i p.1 p.2

namespace Small
variable {f f' : ∀ i, X i → Y i} {g : ∀ i, X i → Z i} {p q : ∀ i, X i → Prop}

theorem mono (h : Small t f) (le : t ≤ s) : Small s f :=
  ⟨h.dom.mono le, h.cod.mono le, h.circuit.imp fun _ h => ⟨h.1.mono le, h.2⟩⟩

theorem congr' (h : Small s f) (e : ∀* i, ∀ x, f' i x = f i x) : Small s f' :=
  ⟨h.dom, h.cod, h.circuit.imp fun _ h => ⟨h.1, (h.2.and e).mono fun _ h => h.1.congr h.2⟩⟩

theorem congr (h : Small s f) (e : ∀ i x, f' i x = f i x) : Small s f' := h.congr' (.of_forall e)

theorem comp {h : ∀ i, Y i → Z i} (hh : Small s h) (hf : Small s f) : Small s fun i x => h i (f i x) := by
  obtain ⟨⟨a, pa, ha⟩, b, pb, hb⟩ := And.intro hh.circuit hf.circuit
  exact ⟨hf.dom, hh.cod, _, pa.add pb, (ha.and hb).mono fun _ h => h.1.comp h.2⟩

theorem call {h : ∀ i, Y i → Z i} (hh : Small t h) (f : ∀ i, X i → Y i) (le : t ≤ s) (hf : Small s f) :
    Small s fun i x => h i (f i x) := (hh.mono le).comp hf

theorem of_isProj (h : ∀ i, IsProj (f i)) (hX : Short s X) (hY : Short s Y) : Small s f :=
  ⟨hX, hY, _, .const 0, .of_forall fun i => (h i).hasCirc⟩

/-- Rearranging wires costs nothing. -/
theorem wires (hf : Small s f) (h : ∀ i, Y i → Z i) (hh : ∀ i, IsProj (h i)) (hZ : Short s Z) :
    Small s fun i x => h i (f i x) := (of_isProj hh hf.cod hZ).comp hf

theorem id (hX : Short s X) : Small s fun i (x : X i) => x := of_isProj (fun _ => .id) hX hX

theorem const (c : ∀ i, Y i) (hX : Short s X) (hY : Short s Y) : Small s fun i (_ : X i) => c i :=
  of_isProj (fun _ => .const _) hX hY

@[small_rule] theorem fst {f : ∀ i, X i → Y i × Z i} (hf : Small s f) : Small s fun i x => (f i x).1 :=
  hf.wires (fun _ y => y.1) (fun _ => .fst .id) hf.cod.left

@[small_rule] theorem snd {f : ∀ i, X i → Y i × Z i} (hf : Small s f) : Small s fun i x => (f i x).2 :=
  hf.wires (fun _ y => y.2) (fun _ => .snd .id) hf.cod.right

@[small_rule] theorem pair (hf : Small s f) (hg : Small s g) : Small s fun i x => (f i x, g i x) := by
  obtain ⟨⟨a, pa, ha⟩, b, pb, hb⟩ := And.intro hf.circuit hg.circuit
  exact ⟨hf.dom, hf.cod.prod hg.cod, _, pa.add pb, (ha.and hb).mono fun _ h => h.1.prodMk h.2⟩

/-- If every family of circuits from `S` is small, then one polynomial bounds them all. -/
theorem uniformly [∀ i, Nonempty (J i)] (S : ∀ i, Finset (J i)) {f : ∀ i, J i → X i → Y i}
    (h : ∀ j : ∀ i, J i, (∀* i, j i ∈ S i) → Small s fun i => f i (j i)) :
    ∃ p, Poly s p ∧ ∀* i, ∀ j ∈ S i, HasCirc (f i j) (p i) := by
  classical
  have worst (i) : ∃ j, (S i).Nonempty → j ∈ S i ∧ ∀ p, HasCirc (f i j) p → ∀ j' ∈ S i, HasCirc (f i j') p := by
    by_cases ne : (S i).Nonempty
    swap
    · exact ⟨Classical.arbitrary _, fun h => absurd h ne⟩
    by_cases all : ∀ j ∈ S i, ∃ p, HasCirc (f i j) p
    · obtain ⟨j, hj, max⟩ := (S i).exists_max_image (fun j => if h : ∃ p, HasCirc (f i j) p then Nat.find h else 0) ne
      refine ⟨j, fun _ => ⟨hj, fun p hp j' hj' => (Nat.find_spec (all j' hj')).mono ?_⟩⟩
      have := max j' hj'
      simp only [dite_eq_left (all j hj), dite_eq_left (all j' hj')] at this
      exact this.trans (Nat.find_min' _ hp)
    · simp only [not_forall, not_exists] at all
      obtain ⟨j, hj, none⟩ := all
      exact ⟨j, fun _ => ⟨hj, fun p hp => absurd hp (none p)⟩⟩
  choose j hj using worst
  rcases large.em fun i => (S i).Nonempty with yes | no
  · obtain ⟨p, hp, circ⟩ := (h j (yes.mono fun i ne => (hj i ne).1)).circuit
    exact ⟨p, hp, (yes.and circ).mono fun i h => (hj i h.1).2 _ h.2⟩
  · exact ⟨_, .const 0, no.mono fun i h j hj => absurd ⟨j, hj⟩ h⟩

/-- A loop with polynomially many rounds. -/
theorem loop (state : ∀ i, ℕ → X i → Y i) (step : ∀ i, ℕ → X i × Y i → Y i) (hm : Poly s m)
    (start : Small s fun i => state i 0) (steps : ∀ j : Index → ℕ, (∀* i, j i < m i) → Small s fun i => step i (j i))
    (next : ∀ i, ∀ j < m i, ∀ x, state i (j + 1) x = step i j (x, state i j x)) : Small s fun i => state i (m i) := by
  obtain ⟨a, pa, ha⟩ := start.circuit
  obtain ⟨b, pb, hb⟩ := uniformly (s := s) (f := step) (fun i => Finset.range (m i)) fun j hj => steps j (by simpa using hj)
  exact ⟨start.dom, start.cod, _, pa.add (hm.mul pb), (ha.and hb).mono fun i h =>
    HasCirc.iterate h.1 (fun j hj => h.2 j (Finset.mem_range.2 hj)) (next i)⟩

/-- Looking up a value in a fixed table of polynomial size. -/
theorem table [∀ i, Faithful (Y i)] (hf : Small s f) (h : ∀ i, Y i → Z i) (few : Poly s fun i => Nat.card (Y i))
    (hZ : Short s Z) : Small s fun i x => h i (f i x) := by
  let _ (i) := @Fintype.ofFinite (Y i) (Finite.of_injective _ (Faithful.inj (α := Y i)))
  exact comp ⟨hf.cod, hZ, _, few.mul (hf.cod.poly.add ((Poly.const 2).mul hZ.poly)), .of_forall fun i =>
    (HasCirc.table (h i)).mono (by rw [Nat.card_eq_fintype_card])⟩ hf

/-! ## Bits and tests -/

/-- Any operation on types of constant size is a gate. -/
theorem gate {α β γ : Type} [Bits α] [Bits β] [Bits γ] [Faithful α] [Faithful β] (op : α → β → γ) {f : ∀ i, X i → α}
    {g : ∀ i, X i → β} (hf : Small s f) (hg : Small s g) : Small s fun i x => op (f i x) (g i x) :=
  (hf.pair hg).table (fun _ y => op y.1 y.2) (.const _) .const

variable {a b : ∀ i, X i → Bool} {c d : ∀ i, X i → F2}

@[small_rule] theorem and (hp : Small s p) (hq : Small s q) : Small s fun i x => p i x ∧ q i x := gate And hp hq
@[small_rule] theorem or (hp : Small s p) (hq : Small s q) : Small s fun i x => p i x ∨ q i x := gate Or hp hq
@[small_rule] theorem imp (hp : Small s p) (hq : Small s q) : Small s fun i x => p i x → q i x := gate (fun p q : Prop => p → q) hp hq
@[small_rule] theorem not (hp : Small s p) : Small s fun i x => ¬ p i x := gate (fun p _ : Prop => ¬ p) hp hp
@[small_rule] theorem band (ha : Small s a) (hb : Small s b) : Small s fun i x => a i x && b i x := gate Bool.and ha hb
@[small_rule] theorem mul (hc : Small s c) (hd : Small s d) : Small s fun i x => c i x * d i x := gate (· * ·) hc hd

@[small_rule] theorem ite {dec : ∀ i x, Decidable (p i x)} (hp : Small s p) (hf : Small s f) (hf' : Small s f') :
    Small s fun i x => if p i x then f i x else f' i x := by
  obtain ⟨⟨a, pa, ha⟩, ⟨b, pb, hb⟩, c, pc, hc⟩ := And.intro hp.circuit (And.intro hf.circuit hf'.circuit)
  refine ⟨hf.dom, hf.cod, _, ((pa.add pb).add pc).add ((Poly.const 3).mul hf.cod.poly), ?_⟩
  filter_upwards [ha, hb, hc] with i ha hb hc
  exact ((hasCirc_prop.1 ha).ite hb hc).congr fun x => by by_cases h : p i x <;> simp [h]

@[small_rule] theorem decide {dec : ∀ i x, Decidable (p i x)} (hp : Small s p) : Small s fun i x => Decidable.decide (p i x) :=
  (ite (dec := dec) hp (const (fun _ => true) hp.dom .const) (const (fun _ => false) hp.dom .const)).congr (by simp)

@[small_rule] theorem eq [∀ i, Faithful (Y i)] (hf : Small s f) (hf' : Small s f') : Small s fun i x => f i x = f' i x := by
  classical
  obtain ⟨⟨a, pa, ha⟩, b, pb, hb⟩ := And.intro hf.circuit hf'.circuit
  exact ⟨hf.dom, .const, _, (pa.add pb).add ((Poly.const 2).mul hf.cod.poly), (ha.and hb).mono fun _ h =>
    hasCirc_prop.2 (h.1.eqTest h.2)⟩

@[small_rule] theorem swap [∀ i, Faithful (Y i)] {dec : ∀ i, DecidableEq (Y i)} {y y' : ∀ i, X i → Y i} (hy : Small s y)
    (hy' : Small s y') (hf : Small s f) : Small s fun i x => Equiv.swap (y i x) (y' i x) (f i x) :=
  (ite (dec := fun i _ => dec i _ _) (hf.eq hy) hy' (ite (dec := fun i _ => dec i _ _) (hf.eq hy') hy hf)).congr
    fun _ _ => Equiv.swap_apply_def _ _ _

/-! ## Optional values -/

variable {o o' : ∀ i, X i → Option (Y i)}

@[small_rule] theorem some (hf : Small s f) : Small s fun i x => Option.some (f i x) :=
  hf.wires (fun _ => Option.some) (fun _ j => match j with | .inl _ => const_mem_inputs 1 | .inr j => bit_mem_inputs j)
    hf.cod.option

theorem present (ho : Small s o) : Small s fun i x => (o i x).isSome = true :=
  ho.wires (fun _ o => o.isSome = true) (fun i _ => by
    convert bit_mem_inputs (α := Option (Y i)) (Sum.inl ()) using 1
    funext o
    cases o <;> simp [bit]) .const

@[small_rule] theorem getD (ho : Small s o) (hf : Small s f) : Small s fun i x => (o i x).getD (f i x) := by
  have short : Short s fun i => Idx (Y i) → F2 := ⟨by simpa [card_idx] using hf.cod.poly⟩
  have content := ho.wires (fun i o (j : Idx (Y i)) => bit (α := Option (Y i)) (Sum.inr j) o) (fun _ => .pi fun _ => .bit _ .id) short
  have all : Small s fun i x => bits ((o i x).getD (f i x)) :=
    (ite (dec := fun _ _ => inferInstance) ho.present content (hf.wires (fun _ => bits) (fun _ => .bits .id) short)).congr
      fun i x => by cases o i x <;> rfl
  exact ⟨hf.dom, hf.cod, all.circuit.imp fun _ h => ⟨h.1, h.2.mono fun _ => hasCirc_bits.1⟩⟩

@[small_rule] theorem elim [∀ i, Data (Y i)] {h : ∀ i, X i → Y i → Z i} (ho : Small s o) (hg : Small s g)
    (hh : Small₂ s h) : Small s fun i x => (o i x).elim (g i x) (h i x) := by
  have content := ho.getD (const (fun i => Classical.arbitrary (Y i)) ho.dom ho.cod.of_option)
  exact (ite (dec := fun _ _ => inferInstance) ho.present (comp hh ((id ho.dom).pair content)) hg).congr
    fun i x => by cases o i x <;> rfl

@[small_rule] theorem map [∀ i, Data (Y i)] {h : ∀ i, X i → Y i → Z i} (ho : Small s o) (hh : Small₂ s h) :
    Small s fun i x => (o i x).map (h i x) :=
  (elim (h := fun i x y => Option.some (h i x y)) ho (const (fun _ => none) ho.dom hh.cod.option) (Small.some hh)).congr
    fun i x => by cases o i x <;> rfl

@[small_rule] theorem orElse [∀ i, Data (Y i)] (ho : Small s o) (ho' : Small s o') :
    Small s fun i x => (o i x).or (o' i x) :=
  (elim (h := fun _ _ y => Option.some y) ho ho' (id (ho.dom.prod ho.cod.of_option)).snd.some).congr
    fun i x => by cases o i x <;> rfl

end Small

end LossyFunctions
