import EKEX.Size.Packs
import EKEX.Size.Turns

/-! # From field elements to a stream of bits

Each message is written on its own, so writing and reading are causal. Nineteen elements of the field with 37 elements fit into
99 bits. -/

noncomputable section
namespace EKEX.Size
open Complexity
variable {p : ℕ} [Modulus p] {X Y J : Type} [Bits X] [Bits Y] {S : X → Prop} {T : Y → Prop} {n m s t : ℕ}

/-- A circuit can be run on any string of bits, whether or not it encodes an input. -/
theorem on_wires {f : X → Y} (h : HasCirc f s) : ∃ g : (Idx X → Bool) → Idx Y → Bool, HasCirc g s ∧ ∀ x, g (wiresOf x) = wiresOf (f x) := by
  obtain ⟨n, le, W, gates, out⟩ := h
  have same : ∀ b : F2, (if decide (b = 1) = true then 1 else 0) = b := by decide
  have : ∃ W', AddGates (inputs (Idx X → Bool)) n W' ∧ ∀ w ∈ W, ∃ w' ∈ W', ∀ x, w' (wiresOf x) = w x := by
    clear le out
    induction gates with
    | start =>
      refine ⟨_, .start, ?_⟩
      rintro _ (⟨i, rfl⟩ | ⟨c, rfl⟩)
      exacts [⟨_, .inl ⟨⟨i, ()⟩, rfl⟩, fun x => same _⟩, ⟨_, .inr ⟨c, rfl⟩, fun _ => rfl⟩]
    | gate op _ ha hb ih =>
      obtain ⟨W', gates, lifts⟩ := ih
      obtain ⟨a', ha', ea⟩ := lifts _ ha
      obtain ⟨b', hb', eb⟩ := lifts _ hb
      refine ⟨_, .gate op gates ha' hb', ?_⟩
      rintro w (rfl | old)
      exacts [⟨_, .inl rfl, fun x => congrArg₂ op (ea x) (eb x)⟩, (lifts w old).imp fun _ h => ⟨.inr h.1, h.2⟩]
  obtain ⟨W', gates, lifts⟩ := this
  choose g mem agree using fun j => lifts _ (out j)
  exact ⟨fun z j => g j z = 1, ⟨n, le, W', gates, fun j => (congrArg (· ∈ W') (funext fun z => same (g j.1 z))).mpr (mem j.1)⟩,
    fun x => funext fun j => congrArg (fun b => decide (b = 1)) (agree j x)⟩

/-- Circuits of `s` gates write every `x` in `S` as at most `n` bits and read it back, turn by turn. -/
def Streams (turn : Idx X → ℕ) (S : X → Prop) (n s : ℕ) : Prop :=
  ∃ (K : Type) (_ : Finite K) (sent : K → ℕ) (write : (Idx X → Bool) → K → Bool) (read : (K → Bool) → Idx X → Bool),
    Nat.card K ≤ n ∧ HasCirc write s ∧ Causal turn sent write ∧ HasCirc read s ∧ Causal sent turn read ∧
      ∀ x, S x → read (write (wiresOf x)) = wiresOf x

/-- Circuits of `s` gates write `X` as `Y` and read it back. -/
def Embeds (X Y : Type) [Bits X] [Bits Y] (s : ℕ) : Prop := ∃ (f : X → Y) (g : Y → X), HasCirc f s ∧ HasCirc g s ∧ ∀ x, g (f x) = x

/-- `digits` field elements fit into `width` bits. -/
def Blocks (p : ℕ) [Modulus p] (digits width : ℕ) : Prop :=
  0 < digits ∧ ∃ (Y : Type) (_ : Bits Y), len Y ≤ width ∧ Embeds (Fin digits → ZMod p) Y (2 ^ 37)

theorem Embeds.table [Fintype X] [Fintype Y] [Faithful X] [Faithful Y] [Nonempty X] (fits : Fintype.card X ≤ Fintype.card Y)
    (small : Fintype.card Y ≤ 2 ^ 24) (hX : len X ≤ 40) (hY : len Y ≤ 40) : Embeds X Y (2 ^ 31) :=
  have ⟨e⟩ := Function.Embedding.nonempty_of_card_le fits
  ⟨e, Function.invFun e, (HasCirc.table e).mono (Nat.mul_le_mul (m₂ := 2 ^ 7) (fits.trans small) (by omega)),
    (HasCirc.table _).mono (Nat.mul_le_mul (m₂ := 2 ^ 7) small (by omega)),
    Function.leftInverse_invFun e.injective⟩

/-- Each further digit gives off five bits, and leaves a carry that grows slowly. -/
theorem carry_digit {a : ℕ} (h : ∃ (Y : Type) (_ : Bits Y), len Y ≤ m ∧ Embeds (Fin n → ZMod 37) (Fin (a + 1) × Y) (n * 2 ^ 32))
    (small : a < 450000) : ∃ (Y : Type) (_ : Bits Y), len Y ≤ 5 + m ∧
      Embeds (Fin (n + 1) → ZMod 37) (Fin (37 * (a + 1) / 32 + 1) × Y) ((n + 1) * 2 ^ 32) := by
  obtain ⟨Y, _, length, f, g, hf, hg, back⟩ := h
  obtain ⟨u, v, hu, hv, inverse⟩ := Embeds.table (X := ZMod 37 × Fin (a + 1)) (Y := Fin (37 * (a + 1) / 32 + 1) × (Fin 5 → Bool))
    (by simp; omega) (by simp; omega) (by circuit) (by circuit)
  have tail : HasCirc (fun x : Fin (n + 1) → ZMod 37 => Fin.tail x) 0 := Circuit.recode Circuit.input fun j => ⟨⟨j.1.succ, j.2⟩, fun _ => rfl⟩
  have forward : HasCirc (fun y : (Fin (n + 1) → ZMod 37) × Fin (a + 1) × Y =>
      ((u (y.1 0, y.2.1)).1, (u (y.1 0, y.2.1)).2, y.2.2)) (2 ^ 32) := by circuit
  have backward : HasCirc (fun y : Fin _ × (Fin 5 → Bool) × Y => ((v (y.1, y.2.1)).1, (v (y.1, y.2.1)).2, y.2.2)) (2 ^ 32) := by circuit
  refine ⟨(Fin 5 → Bool) × Y, inferInstance, Size.len_prod (by circuit) length, _, _,
    Circuit.mono (Circuit.share _ _ (Circuit.after hf _ tail) forward) (by omega),
    Circuit.mono (Circuit.after (Circuit.after Circuit.cons _ (Circuit.pair Circuit.fst (Circuit.after hg _ Circuit.snd))) _ backward) (by omega),
    fun x => ?_⟩
  simp only [Prod.mk.eta, inverse, back]
  exact Fin.cons_self_tail x

theorem blocks_37 : Blocks 37 19 99 := by
  have h : ∃ (Y : Type) (_ : Bits Y), len Y ≤ 0 ∧ Embeds (Fin 3 → ZMod 37) (Fin (50652 + 1) × Y) (3 * 2 ^ 32) :=
    have ⟨f, g, hf, hg, back⟩ := Embeds.table (X := Fin 3 → ZMod 37) (Y := Fin (50652 + 1) × Unit) (by simp) (by simp) (by circuit) (by circuit)
    ⟨Unit, inferInstance, Size.len_unit, f, g, Circuit.mono hf (by omega), Circuit.mono hg (by omega), back⟩
  iterate 16 replace h := carry_digit h (by decide)
  obtain ⟨Y, _, length, f, g, hf, hg, back⟩ := h
  exact ⟨by decide, _, inferInstance, Size.len_prod (m := 19) (Size.clog_le (by decide)) length, f, g,
    Circuit.mono hf (by decide), Circuit.mono hg (by decide), back⟩

namespace Streams
variable {turn : Idx X → ℕ} {turn' : Idx Y → ℕ}

theorem mono {S' : X → Prop} : Streams turn S n s → (∀ x, S' x → S x) → n ≤ m → s ≤ t → Streams turn S' m t
  | ⟨K, _, sent, w, r, size, hw, cw, hr, cr, back⟩, fewer, more, slower =>
    ⟨K, ‹_›, sent, w, r, size.trans more, Circuit.mono hw slower, cw, Circuit.mono hr slower, cr, fun x h => back x (fewer x h)⟩

theorem prod : Streams turn S n s → Streams turn' T m t → Streams (X := X × Y) (Sum.elim turn turn') (fun x => S x.1 ∧ T x.2) (n + m) (s + t)
  | ⟨K, _, sent, w, r, size, hw, cw, hr, cr, back⟩, ⟨K', _, sent', w', r', size', hw', cw', hr', cr', back'⟩ => by
    have both {A B A' B' : Type} [Finite A] [Finite B] [Finite A'] [Finite B'] {f : (A → Bool) → B → Bool} {f' : (A' → Bool) → B' → Bool}
        (h : HasCirc f s) (h' : HasCirc f' t) : HasCirc (fun z : A ⊕ A' → Bool => Sum.elim (f (z ∘ Sum.inl)) (f' (z ∘ Sum.inr))) (s + t) :=
      Circuit.mono (Circuit.after Circuit.join _ (Circuit.pair (Circuit.after h _ (rewire _)) (Circuit.after h' _ (rewire _)))) (by omega)
    exact ⟨K ⊕ K', inferInstance, Sum.elim sent sent', _, _, Nat.card_sum.trans_le (add_le_add size size'),
      both hw hw', fun x y => Sum.rec (fun j h => cw _ _ j fun i => h (.inl i)) fun j h => cw' _ _ j fun i => h (.inr i),
      both hr hr', fun x y => Sum.rec (fun j h => cr _ _ j fun i => h (.inl i)) fun j h => cr' _ _ j fun i => h (.inr i),
      fun x h => funext (Sum.rec (congrFun (back _ h.1)) (congrFun (back' _ h.2)))⟩

/-- The same bits in another order. -/
theorem recode (h : Streams turn' T n s) (f : X → Y) (e : Idx Y → Idx X) (onto : e.Surjective)
    (same : ∀ j, turn (e j) = turn' j ∧ ∀ x, bit (e j) x = bit j (f x)) : Streams turn (fun x => T (f x)) n s := by
  obtain ⟨K, _, sent, w, r, size, hw, cw, hr, cr, back⟩ := h
  choose e' inverse using onto
  refine ⟨K, ‹_›, sent, fun z => w (z ∘ e), fun z => r z ∘ e', size, Circuit.after hw _ (rewire e),
    fun x y k h => cw _ _ k fun j le => h _ ((same j).1.trans_le le), Circuit.mono (Circuit.after (rewire e') _ hr) (by omega),
    fun x y i h => cr _ _ _ fun k le => h k (by rwa [← (same _).1, inverse] at le), fun x hx => funext fun i => ?_⟩
  have wires : wiresOf x ∘ e = wiresOf (f x) := funext fun j => congrArg (fun b => decide (b = 1)) ((same j).2 x)
  show r (w (wiresOf x ∘ e)) (e' i) = _
  rw [wires, back _ hx, ← wires, Function.comp, inverse]

theorem later (delay : ℕ) : Streams turn S n s → Streams (fun i => turn i + delay) S n s
  | ⟨K, _, sent, w, r, size, hw, cw, hr, cr, back⟩ =>
    ⟨K, ‹_›, fun k => sent k + delay, w, r, size, hw, fun x y j h => cw x y j fun i le => h i (Nat.add_le_add_right le _), hr,
      fun x y j h => cr x y j fun i le => h i (Nat.add_le_add_right le _), back⟩

theorem numbered (h : Streams turn S n s) :
    ∃ (length : ℕ) (sent : Fin length → ℕ) (write : (Idx X → Bool) → Fin length → Bool) (read : (Fin length → Bool) → Idx X → Bool),
      length ≤ n ∧ HasCirc write s ∧ Causal turn sent write ∧ HasCirc read s ∧ Causal sent turn read ∧
        ∀ x, S x → read (write (wiresOf x)) = wiresOf x := by
  obtain ⟨K, _, sent, w, r, size, hw, cw, hr, cr, back⟩ := h
  have e := Finite.equivFin K
  exact ⟨_, sent ∘ e.symm, fun z => w z ∘ e.symm, fun z => r (z ∘ e), size, Circuit.mono (Circuit.after (rewire _) _ hw) (by omega),
    fun x y _ => cw x y _, Circuit.after hr _ (rewire e), fun x y i h => cr _ _ i fun k le => h _ (by simpa),
    fun x hx => by simpa [Function.comp_def] using back x hx⟩

/-- Two messages of many runs. -/
theorem zip [Finite J] {S : (J → X) → Prop} {T : (J → Y) → Prop} (h : Streams (fun i : Idx (J → X) => turn i.2) S n s)
    (h' : Streams (fun i : Idx (J → Y) => turn' i.2) T m t) :
    Streams (fun i : Idx (J → X × Y) => Sum.elim turn turn' i.2) (fun x => (S fun j => (x j).1) ∧ T fun j => (x j).2) (n + m) (s + t) :=
  (h.prod h').recode (fun x : J → X × Y => (fun j => (x j).1, fun j => (x j).2)) (Sum.elim (fun i => ⟨i.1, .inl i.2⟩) fun i => ⟨i.1, .inr i.2⟩)
    (by rintro ⟨j, i | i⟩; exacts [⟨.inl ⟨j, i⟩, rfl⟩, ⟨.inr ⟨j, i⟩, rfl⟩]) (by rintro (_ | _) <;> exact ⟨rfl, fun _ => rfl⟩)

end Streams

/-- One message, in blocks of field elements. -/
theorem Packs.streams {digits width : ℕ} (h : Packs p S n s) (blocks : Blocks p digits width) (short : n < 2 ^ 39) (time : ℕ) :
    Streams (fun _ => time) S ((n / digits + 1) * width) (s + 2 ^ 76) := by
  classical
  obtain ⟨K, _, pack, unpack, size, hp, hu, back⟩ := h
  obtain ⟨pos, Y, _, length, f, g, hf, hg, inverse⟩ := blocks
  obtain ⟨e⟩ : Nonempty (K ↪ Fin (n / digits + 1) × Fin digits) :=
    Function.Embedding.nonempty_of_card_le (size.trans (by simpa [mul_comm] using (Nat.lt_mul_div_succ n pos).le))
  have few : Fintype.card (Fin (n / digits + 1)) ≤ 2 ^ 39 := by have := Nat.div_le_self n digits; simp only [Fintype.card_fin]; omega
  have wire (k) : HasCirc (fun v : K → ZMod p => Function.extend e v 0 k) 0 := by
    by_cases h : ∃ a, e a = k
    · exact Circuit.congr (Circuit.entry Circuit.input h.choose) fun c => by rw [Function.extend_def, dite_eq_left h]
    · exact Circuit.congr (Circuit.const 0) fun c => Function.extend_apply' _ _ _ h
  obtain ⟨write, hw, writes⟩ := on_wires <| Circuit.after (Circuit.table (fun (v : K → ZMod p) b => f fun d => Function.extend e v 0 (b, d)) few
    fun b => Circuit.after hf _ (Circuit.table _ le_rfl fun d => wire (b, d))) _ hp
  have split : HasCirc (fun (y : Fin (n / digits + 1) → Y) (k : K) => g (y (e k).1) (e k).2) _ :=
    Circuit.recode (Circuit.table (fun (y : Fin (n / digits + 1) → Y) b => g (y b)) few fun b => Circuit.after hg _ (Circuit.entry Circuit.input b))
      fun i => ⟨⟨(e i.1).1, (e i.1).2, i.2⟩, fun _ => rfl⟩
  obtain ⟨read, hr, reads⟩ := on_wires (Circuit.after hu _ split)
  refine ⟨_, inferInstance, fun _ => time, write, read, Size.len_pi (Fintype.card_fin _).le fun _ => length, Circuit.mono hw (by omega),
    fun x y _ h => by rw [funext fun i => h i le_rfl], Circuit.mono hr (by omega), fun x y _ h => by rw [funext fun i => h i le_rfl], fun x hx => ?_⟩
  simp only [writes, reads, inverse, Prod.mk.eta, e.injective.extend_apply, back x hx]

end EKEX.Size
