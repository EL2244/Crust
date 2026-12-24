import AnyHardCode.Codes.Time
import AnyHardCode.Exponential.Layouts.Random
import AnyHardCode.Protocol.Lengths

/-! # Layouts are drawn and checked in polynomial time -/

noncomputable section
namespace AnyHardCode.Layout
open Complexity Cryptography Finset

section
variable {F : Type} [Field F] {n y : ℕ}

theorem fields_injective : Function.Injective fun L : Layout F n y => (L.scalar, L.anchor, L.cell, L.free) :=
  fun _ _ h => by simpa [Layout.ext_iff] using h

instance [Coded F] : Coded (Layout F n y) :=
  .comap (fun L : Layout F n y => (L.scalar, L.anchor, L.cell, L.free)) fields_injective

instance [Finite F] : Finite (Layout F n y) := .of_injective _ fields_injective

/-- A crude bound on the length of a layout. -/
theorem codeLength_le (F : Type) [Field F] [Finite F] [Coded F] :
    ∃ c, ∀ n y, y ≤ n → ∀ L : Layout F n y, codeLength L ≤ c * (n + 1) ^ 3 := by
  obtain ⟨q, scalar⟩ := Finite.exists_le (codeLength : Fˣ → ℕ)
  refine ⟨q + 400, fun n y le L => ?_⟩
  have index {m} (i : Fin m) := (Length.fin i).le
  have set (U : Finset (Fin n)) : codeLength U ≤ n * (2 * n + 1) + 1 :=
    (Length.list_le (l := sorted U) fun i _ => index i).trans (by gcongr; simpa using card_le_univ U)
  show codeLength (L.scalar, L.anchor, L.cell, L.free) ≤ _
  grw [Length.pair, Length.pair, Length.pair, Length.table fun i => add_le_add (index i) (scalar (L.scalar i)),
    Length.table fun k => add_le_add (index k) (index (L.anchor k)),
    Length.table fun j => add_le_add (index j) (set (L.cell j)), set L.free, Nat.card_fin, Nat.card_fin, Nat.card_fin, le]
  ring_nf
  omega

end

variable {α : Type} {e : α → Tree} {F : α → Type} [∀ a, Field (F a)] [∀ a, Coded (F a)] {n y : α → ℕ}
  {L : ∀ a, Layout (F a) (n a) (y a)}

@[ptime] theorem ptime_scalar (hL : PTime e L) : PTime e fun a => (L a).scalar := PTree.fst hL
@[ptime] theorem ptime_anchor (hL : PTime e L) : PTime e fun a => (L a).anchor := (PTree.snd hL).fst
@[ptime] theorem ptime_cell (hL : PTime e L) : PTime e fun a => (L a).cell := (PTree.snd hL).snd.fst
@[ptime] theorem ptime_free (hL : PTime e L) : PTime e fun a => (L a).free := (PTree.snd hL).snd.snd

@[ptime] theorem ptime_named (hL : PTime e L) : PTime e fun a => (L a).named := by
  have := (ptime_cell hL).listed
  unfold named
  polytime

@[ptime] theorem ptime_rest (hL : PTime e L) : PTime e fun a => (L a).rest := by
  have := (ptime_scalar hL).listed
  unfold rest
  polytime

@[ptime] theorem pdec_valid {cap : α → ℕ} (hL : PTime e L) (hcap : PTime e cap) : PDec e fun a => (L a).Valid (cap a) := by
  have := (ptime_cell hL).listed
  simp only [valid_iff, Function.Injective]
  polytime

variable [∀ a, Finite (F a)]

@[ptime] theorem bounded (hF : PRing e F) (hn : PTime e n) (hy : PTime e y) : Bounded e fun a => Layout (F a) (n a) (y a) := by
  obtain ⟨b, hb, le⟩ : Bounded e fun a =>
    (Fin (n a) → (F a)ˣ) × (Fin 13 → Fin (n a)) × (Fin (y a) → Finset (Fin (n a))) × Finset (Fin (n a)) := by polytime
  exact ⟨b, hb, fun a L => le a (L.scalar, L.anchor, L.cell, L.free)⟩

@[ptime] theorem ptime_lift {σ : ∀ a, Equiv.Perm (Fin (n a))} (hF : PRing e F) (hL : PTime e L) (hσ : PTime e σ) :
    PTime e fun a => (L a).lift (σ a) := by
  have := (ptime_scalar hL).listed
  simp only [lift, MonoidHom.mk'_apply]
  polytime

@[ptime] theorem ptime_cycle {i j k : ∀ a, Fin (n a)} (hF : PRing e F) (hL : PTime e L) (hi : PTime e i) (hj : PTime e j)
    (hk : PTime e k) : PTime e fun a => (L a).cycle (i a) (j a) (k a) :=
  have listed := (ptime_scalar hL).listed
  ptime_lift hF hL ((PTime.swap listed hi hj).permMul (.swap listed hj hk))

@[ptime] theorem ptime_target (hF : PRing e F) (hL : PTime e L) : PTime e fun a => (L a).target := by
  unfold target
  polytime

omit [∀ a, Finite (F a)] in
@[ptime] theorem ptime_ofLabels {A B : α → ℕ} {anchor : ∀ a, Fin 13 → Fin (n a)} {ω : ∀ a, Fin (n a) → Label (F a) (A a) (B a)}
    (hy : PTime e y) (hanchor : PTime e anchor) (hω : PTime e ω) : PTime e fun a => ofLabels (y a) (anchor a) (ω a) := by
  have := hω.listed
  unfold ofLabels
  polytime

@[ptime] theorem papprox_random {ℓ : ℕ} {A : α → ℕ} [∀ a, NeZero (n a)] [∀ a, NeZero (A a)] (hF : PRing e F) (hn : PTime e n)
    (hy : PTime e y) (hA : PTime e A) : PApprox e fun a => random (F a) (n a) (y a) ℓ (A a) := by
  unfold random
  polytime

end AnyHardCode.Layout
