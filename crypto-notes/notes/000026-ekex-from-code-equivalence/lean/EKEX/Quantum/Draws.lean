import EKEX.Cost.Samples
import Shared.Quantum.Programs.Experiment
import Shared.Complexity.Circuit.OnBits
import Shared.Probability.Distance

/-! # Quantum circuits that read and write codes, vectors and the like

A circuit acts on bit strings. It draws from a law on some type of data if it draws the bits of a sample, whenever its input is the
bits of a datum. As with classical samplers, a tiny error is allowed. It is quadratic in the number of gates, so that it leaves room
for amplitude amplification. -/

noncomputable section
namespace EKEX
open Complexity Shared.Quantum
variable {α β γ : Type} [Bits α] [Bits β] [Bits γ] {g g' q q' : ℝ} {s : ℕ}

instance : Register F2 := {}
instance (priority := low) : DecidableEq (Idx α) := Classical.decEq _

/-- All bit strings of the length of an `α`. -/
abbrev Raw (α : Type) [Bits α] : Type := Idx α → F2

theorem bits_pair (x : α) (y : β) : bits (x, y) = Sum.elim (bits x) (bits y) := funext (by rintro (_ | _) <;> rfl)

/-- `f` keeps some of the bits, without repeating any. -/
def Selects (f : α → β) : Prop := ∃ e : Idx β → Idx α, e.Injective ∧ ∀ j x, bit (e j) x = bit j (f x)

theorem Selects.snd : Selects (Prod.snd : α × β → β) := ⟨.inr, Sum.inr_injective, fun _ _ => rfl⟩
theorem Selects.fst : Selects (Prod.fst : α × β → α) := ⟨.inl, Sum.inl_injective, fun _ _ => rfl⟩

theorem Selects.wiring {f : α → β} (h : Selects f) :
    ∃ (R : Type) (_ : Register R) (w : Raw α ≃ Raw β × R), IsWiring w ∧ ∀ x, (w (bits x)).1 = bits (f x) := by
  classical
  obtain ⟨e, injective, he⟩ := h
  let split : Idx β ⊕ ↥(Set.range e)ᶜ ≃ Idx α := ((Equiv.ofInjective e injective).sumCongr (.refl _)).trans (Equiv.Set.sumCompl _)
  exact ⟨_, inferInstance, _, (IsWiring.renumber split).trans .cut, fun x => funext fun j => he j x⟩

variable [Model]

/-- A circuit of `g` gates with a work register of `q` qubits reads `x` and draws from `K H x`, when its oracle is `H`. -/
def Draws (K : Oracle → α → Law β) (g q : ℝ) : Prop :=
  ∃ R : Oracle → Raw α → Law (Raw β), Gives g q R ∧ ∀ H x, Close (g ^ 2 / 2 ^ 2000) (R H (bits x)) ((K H x).map bits)

namespace Draws
variable {K : Oracle → α → Law β}

theorem nonneg : Draws K g q → 0 ≤ g ∧ 0 ≤ q
  | ⟨_, h, _⟩ => h.nonneg

theorem mono : Draws K g q → g ≤ g' → q ≤ q' → Draws K g' q'
  | ⟨R, h, close⟩, hg, hq => ⟨R, h.mono hg hq, fun H x => (close H x).mono (by have := h.nonneg.1; gcongr)⟩

theorem congr {K' : Oracle → α → Law β} (h : Draws K g q) (e : ∀ H x, K H x = K' H x) : Draws K' g q := funext₂ e ▸ h

theorem select {f : β → γ} (h : Draws K g q) (hf : Selects f) : Draws (fun H x => (K H x).map f) g q := by
  obtain ⟨R, h, close⟩ := h
  obtain ⟨_, _, w, wiring, hw⟩ := hf.wiring
  exact ⟨_, h.forget wiring, fun H x => by simpa only [Law.map_map, hw] using (close H x).map fun r => (w r).1⟩

theorem ignore {f : γ → α} (h : Draws K g q) (hf : Selects f) : Draws (fun H z => K H (f z)) g q := by
  obtain ⟨R, h, close⟩ := h
  obtain ⟨_, _, w, wiring, hw⟩ := hf.wiring
  exact ⟨_, h.ignore wiring, fun H z => by simpa only [hw] using close H (f z)⟩

theorem pair {K' : Oracle → α × β → Law γ} (h : Draws K g q) (h' : Draws K' g' q') :
    Draws (fun H x => (K H x).bind fun y => (K' H (x, y)).map (y, ·)) (g + g') (q + q') := by
  obtain ⟨R, h, close⟩ := h
  obtain ⟨R', h', close'⟩ := h'
  have join (α β : Type) [Bits α] [Bits β] : IsWiring (β := Raw (α × β) × Unit)
      ((Equiv.sumArrowEquivProdArrow (Idx α) (Idx β) F2).symm.trans (Equiv.prodPUnit _).symm) := IsWiring.cut.symm.trans .withUnit
  refine ⟨_, (h.pair (h'.ignore (join α β))).forget (join β γ), fun H x => ?_⟩
  have first := (close H x).bind_left fun r => (R' H (Sum.elim (bits x) r)).map fun r' => (Sum.elim r r' : Raw (β × γ))
  have second := Close.bind (K H x) fun y => (close' H (x, y)).map fun r' => (Sum.elim (bits y) r' : Raw (β × γ))
  simp only [Law.map_map, ← bits_pair] at second
  simp only [Law.map_bind, ← bits_pair] at first
  refine (Close.trans first second).mono ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by nlinarith [h.nonneg.1, h'.nonneg.1]) (by positivity)

theorem bind {K' : Oracle → α × β → Law γ} (h : Draws K g q) (h' : Draws K' g' q') :
    Draws (fun H x => (K H x).bind fun y => K' H (x, y)) (g + g') (q + q') :=
  (h.pair h').select .snd

/-- A short outcome can be decoded by a table. -/
theorem decode {β : Type} [Register β] {K : Oracle → α → Law β} (h : Draws K g q) (short : len β ≤ 4) :
    ∃ R : Oracle → Raw α → Law β, Gives (g + 2 ^ 13) q R ∧ ∀ H x, Close (g ^ 2 / 2 ^ 2000) (R H (bits x)) (K H x) := by
  obtain ⟨R, h, close⟩ := h
  have hlen : len (Raw β) = len β := by simp [len_fun, len_F2, card_idx]
  have hcard : Fintype.card (Raw β) ≤ 2 ^ 4 := card_le_two_pow_len.trans (Nat.pow_le_pow_right two_pos (hlen ▸ short))
  have table : Computes (2 ^ 12) (Function.invFun (bits : β → Raw β)) :=
    ⟨2 ^ 4 * 12, (HasCirc.table _).mono (Nat.mul_le_mul hcard (show len (Raw β) + 2 * len β ≤ 12 by omega)), by
      have : (len β : ℝ) ≤ 4 := by exact_mod_cast short
      rw [hlen]; push_cast; linarith⟩
  exact ⟨_, (h.map table).mono (by linarith) le_rfl, fun H x => by
    simpa only [Law.map_map, show ∀ b : β, Function.invFun bits (bits b) = b from Function.leftInverse_invFun Faithful.inj, Law.map_id] using
      (close H x).map (Function.invFun (bits : β → Raw β))⟩

end Draws

/-- A circuit whose outcome is a datum. -/
theorem _root_.Shared.Quantum.Gives.draws {β : Type} [Register β] {R : Oracle → Raw α → Law β} (h : Gives g q R) :
    Draws (fun H (x : α) => R H (bits x)) (g + 2 ^ 10 * len β) q := by
  have write : Computes (2 ^ 9 * len β) (bits : β → Raw β) :=
    ⟨0, IsProj.id.bits.hasCirc, by simp only [len_fun, len_F2, card_idx]; push_cast; linarith⟩
  exact ⟨_, (h.map write).mono (by linarith) le_rfl, fun H x => .of_eq rfl (by positivity)⟩

/-- A classical sampler, with its coins in superposition. -/
theorem Samples.draws {K : α → Law β} (h : Samples K s) : Draws (fun _ => K) (9 * s + 2 ^ 9 * len β) s := by
  obtain ⟨r, few, f, circuit, close⟩ := h
  obtain ⟨F, circuit, hF⟩ := circuit.exists_on_bits
  have few' : (r : ℝ) ≤ s := by exact_mod_cast few
  have circuit : HasCirc (fun y : Raw α × (Fin r → Bool) => F (Sum.elim y.1 (bits y.2))) s :=
    circuit.comp_proj (IsProj.id.fst.sumElim IsProj.id.snd.bits)
  refine ⟨_, ((Gives.coins (Fin r)).bind (.of_circuit circuit)).mono ?_ (by simpa using few), fun H x => ?_⟩
  · simp only [len_fun, len_F2, card_idx, Fintype.card_fin, mul_one]; linarith
  · have : (s : ℝ) ≤ (9 * s + 2 ^ 9 * len β) ^ 2 := by exact_mod_cast le_trans (by omega) (Nat.le_self_pow two_ne_zero _)
    have close := ((close x).map bits).mono (div_le_div_of_nonneg_right this (by positivity))
    simp only [law_map, ← hF, bits_pair] at close
    exact close

end EKEX
