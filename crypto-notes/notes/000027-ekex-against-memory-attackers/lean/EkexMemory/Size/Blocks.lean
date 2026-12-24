import EKEX.Size.Streams
import EkexMemory.Definitions.Decoding

/-! # Three more ways to write a message

Fifteen elements of the field with 53 elements fit into 86 bits. A message may be written with the help of the one before it. And a
short message may be sent as it is. -/

noncomputable section
namespace EkexMemory
open Complexity EKEX EKEX.Size
variable {X Y Z J : Type} [Bits X] [Bits Y] [Bits Z] {n m s t : ℕ}

/-- Each further digit gives off six bits, and leaves a carry that shrinks. -/
theorem shrink_carry {a : ℕ} (h : ∃ (Y : Type) (_ : Bits Y), len Y ≤ m ∧ Embeds (Fin n → ZMod 53) (Fin (a + 1) × Y) (n * 2 ^ 32))
    (small : a < 150000) : ∃ (Y : Type) (_ : Bits Y), len Y ≤ 6 + m ∧
      Embeds (Fin (n + 1) → ZMod 53) (Fin (53 * (a + 1) / 64 + 1) × Y) ((n + 1) * 2 ^ 32) := by
  obtain ⟨Y, _, length, f, g, hf, hg, back⟩ := h
  obtain ⟨u, v, hu, hv, inverse⟩ := Embeds.table (X := ZMod 53 × Fin (a + 1)) (Y := Fin (53 * (a + 1) / 64 + 1) × (Fin 6 → Bool))
    (by simp; omega) (by simp; omega) (by circuit) (by circuit)
  have tail : HasCirc (fun x : Fin (n + 1) → ZMod 53 => Fin.tail x) 0 := Circuit.recode Circuit.input fun j => ⟨⟨j.1.succ, j.2⟩, fun _ => rfl⟩
  have forward : HasCirc (fun y : (Fin (n + 1) → ZMod 53) × Fin (a + 1) × Y => ((u (y.1 0, y.2.1)).1, (u (y.1 0, y.2.1)).2, y.2.2)) (2 ^ 32) := by circuit
  have backward : HasCirc (fun y : Fin _ × (Fin 6 → Bool) × Y => ((v (y.1, y.2.1)).1, (v (y.1, y.2.1)).2, y.2.2)) (2 ^ 32) := by circuit
  refine ⟨(Fin 6 → Bool) × Y, inferInstance, Size.len_prod (by circuit) length, _, _,
    Circuit.mono (Circuit.share _ _ (Circuit.after hf _ tail) forward) (by omega),
    Circuit.mono (Circuit.after (Circuit.after Circuit.cons _ (Circuit.pair Circuit.fst (Circuit.after hg _ Circuit.snd))) _ backward) (by omega),
    fun x => ?_⟩
  simp only [Prod.mk.eta, inverse, back]
  exact Fin.cons_self_tail x

theorem blocks_53 : Blocks 53 15 86 := by
  have h : ∃ (Y : Type) (_ : Bits Y), len Y ≤ 0 ∧ Embeds (Fin 3 → ZMod 53) (Fin (148876 + 1) × Y) (3 * 2 ^ 32) :=
    have ⟨f, g, hf, hg, back⟩ := Embeds.table (X := Fin 3 → ZMod 53) (Y := Fin (148876 + 1) × Unit) (by simp) (by simp) (by circuit) (by circuit)
    ⟨Unit, inferInstance, Size.len_unit, f, g, Circuit.mono hf (by omega), Circuit.mono hg (by omega), back⟩
  iterate 12 replace h := shrink_carry h (by decide)
  obtain ⟨Y, _, length, f, g, hf, hg, back⟩ := h
  exact ⟨by decide, _, inferInstance, Size.len_prod (m := 14) (Size.clog_le (by decide)) length, f, g,
    Circuit.mono hf (by decide), Circuit.mono hg (by decide), back⟩

/-- Any message may be sent bit for bit. -/
theorem streams_plain (turn : Idx X → ℕ) : Streams turn (fun _ : X => True) (len X) 0 :=
  ⟨Idx X, inferInstance, turn, id, id, le_rfl, Circuit.input, fun _ _ j h => h j le_rfl, Circuit.input, fun _ _ j h => h j le_rfl, fun _ _ => rfl⟩

/-- Changing the last message, in a way that may depend on the earlier ones, is causal. -/
theorem change_last {turn : Idx X → ℕ} {time : ℕ} (early : ∀ i, turn i ≤ time) {f : X × Y → Z} (hf : HasCirc f t) :
    ∃ F : (Idx (X × Y) → Bool) → Idx (X × Z) → Bool, HasCirc F t ∧
      Causal (Sum.elim turn fun _ => time) (Sum.elim turn fun _ => time) F ∧ ∀ x, F (wiresOf x) = wiresOf (x.1, f x) := by
  obtain ⟨F, circuit, same⟩ := on_wires hf
  refine ⟨fun z => Sum.elim (z ∘ Sum.inl) (F z),
    Circuit.mono (Circuit.after Circuit.join _ (Circuit.pair (rewire (A := Idx (X × Y)) Sum.inl) circuit)) (by omega), ?_,
    fun x => funext (Sum.rec (fun _ => rfl) (congrFun (same x)))⟩
  rintro x y (j | j) h
  exacts [h (.inl j) le_rfl, congrArg (F · j) (funext (Sum.rec (fun i => h (.inl i) (early i)) fun i => h (.inr i) le_rfl))]

/-- A message may be written in any form from which the receiver can restore it. -/
theorem streams_given {turn : Idx X → ℕ} {time : ℕ} {S : X × Z → Prop} (h : Streams (X := X × Z) (Sum.elim turn fun _ => time) S n s)
    (early : ∀ i, turn i ≤ time) {f : X × Y → Z} {g : X × Z → Y} (hf : HasCirc f t) (hg : HasCirc g t) :
    Streams (X := X × Y) (Sum.elim turn fun _ => time) (fun x => S (x.1, f x) ∧ g (x.1, f x) = x.2) n (s + t) := by
  obtain ⟨K, _, sent, w, r, size, hw, cw, hr, cr, back⟩ := h
  obtain ⟨F, hF, cF, eF⟩ := change_last early hf
  obtain ⟨G, hG, cG, eG⟩ := change_last early hg
  refine ⟨K, ‹_›, sent, fun z => w (F z), fun z => G (r z), size, Circuit.after hw _ hF,
    fun x y j h => cw _ _ j fun i le => cF x y i fun k le' => h k (le'.trans le), Circuit.mono (Circuit.after hG _ hr) (by omega),
    fun x y j h => cG _ _ j fun i le => cr x y i fun k le' => h k (le'.trans le), fun x hx => ?_⟩
  simp only [eF, back _ hx.1, eG, hx.2]

/-- Two messages of each run, whose turns may depend on the run. -/
theorem streams_by_run [Finite J] {turn : Idx (J → X) → ℕ} {turn' : Idx (J → Y) → ℕ} {S : (J → X) × (J → Y) → Prop}
    (h : Streams (X := (J → X) × (J → Y)) (Sum.elim turn turn') S n s) :
    Streams (fun i : Idx (J → X × Y) => Sum.elim (fun k => turn ⟨i.1, k⟩) (fun k => turn' ⟨i.1, k⟩) i.2)
      (fun x => S (fun j => (x j).1, fun j => (x j).2)) n s :=
  h.recode (fun x : J → X × Y => (fun j => (x j).1, fun j => (x j).2)) (Sum.elim (fun i => ⟨i.1, .inl i.2⟩) fun i => ⟨i.1, .inr i.2⟩)
    (by rintro ⟨j, i | i⟩; exacts [⟨.inl ⟨j, i⟩, rfl⟩, ⟨.inr ⟨j, i⟩, rfl⟩]) (by rintro (_ | _) <;> exact ⟨rfl, fun _ => rfl⟩)

end EkexMemory
