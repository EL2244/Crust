import EKEM.Straight.Enumeration
import EKEM.Straight.Options
import EKEM.Costs.Instance
import EKEM.Scheme.Lists

/-! # Encoding sets and lists of symbols -/

noncomputable section
namespace EKEM
open Complexity Finset

variable {α ι : Type} [Bits α] {a m s : ℕ}

/-- The same as `Straight.stage`, for a string. -/
theorem Straight.stageString {β : Type} [Bits β] {f : α → β} {g : α → List Bool} {t : ℕ} (hf : Straight f s)
    (hg : ∀ _ : Bits α, Straight f 0 → StraightString g a t) : StraightString g a (s + t) :=
  let ⟨_, hv, eq⟩ := hg (.comap f) (straight_comap f)
  ⟨_, hf.of_comap hv, eq⟩

/-- A list of symbols, each of which has a fixed place in the input. -/
def Laid (f : α → List F) : Prop := ∃ l : List (α → F), (∀ g ∈ l, IsProj g) ∧ ∀ x, f x = l.map (· x)

namespace Laid

theorem map (l : List ι) (v : α → ι → F) (h : ∀ i, IsProj (v · i) := by intro; fun_prop) : Laid fun x => l.map (v x) :=
  ⟨l.map fun i x => v x i, by simpa using fun i _ => h i, by simp⟩

theorem append {f g : α → List F} (hf : Laid f) (hg : Laid g) : Laid fun x => f x ++ g x := by
  obtain ⟨l, hl, eq⟩ := hf
  obtain ⟨l', hl', eq'⟩ := hg
  exact ⟨l ++ l', List.forall_mem_append.2 ⟨hl, hl'⟩, by simp [eq, eq']⟩

theorem flatMap (l : List ι) {f : ι → α → List F} (h : ∀ i, Laid (f i)) : Laid fun x => l.flatMap (f · x) := by
  induction l with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons i l ih => exact (h i).append ih

theorem isProj {f : α → List F} (hf : Laid f) (i : ℕ) : IsProj fun x => (f x).getD i 0 := by
  obtain ⟨l, hl, eq⟩ := hf
  simp only [eq, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h : l[i]?
  exacts [.const 0, hl _ (List.mem_of_getElem? h)]

/-- One table turns three symbols into two bytes. -/
theorem encode [Nonempty α] {f : α → List F} (hf : Laid f) :
    ∃ a, (∀ x, (f x).length = a) ∧ StraightString (fun x => encodeSymbols (f x)) ((a + 2) / 3 * 16)
      (12 * a + 2 ^ 23) := by
  obtain ⟨a, length⟩ : ∃ a, ∀ x, (f x).length = a := hf.elim fun l h => ⟨l.length, by simp [h.2]⟩
  have triples := (Straight.free (fun x (i : Fin ((a + 2) / 3)) (j : Fin 3) => (f x).getD (3 * i + j) 0)
    (.pi fun _ => .pi fun _ => hf.isProj _)).map fun c (b : Fin 16) => (∑ j : Fin 3, 37 ^ j.val * (c j).val).testBit b
  have join := StraightString.flatMap (List.finRange ((a + 2) / 3))
    (f := fun (v : Fin ((a + 2) / 3) → Fin 16 → Bool) i => .ofFn (v i))
    fun i _ => (Straight.free fun v : Fin ((a + 2) / 3) → Fin 16 → Bool => v i).ofFn
  refine ⟨a, length, ((join.comp triples).congr fun x => ?_).cast (by simp) (by add_up)⟩
  rw [encodeSymbols, length, show a ⌈/⌉ 3 = (a + 2) / 3 from rfl, ← List.map_coe_finRange_eq_range, List.flatMap_map]
  simp only [binary, first_eq_ofFn, sum_range]

end Laid

/-- To encode a list, first gather its symbols. -/
theorem Straight.encodeSymbols {β : Type} [Bits β] [Nonempty β] {f : α → List F} {g : α → β} {l : β → List F}
    (hg : Straight g s) (hl : Laid l) (eq : ∀ x, f x = l (g x)) (length : ∀ x, (f x).length = a) :
    StraightString (fun x => encodeSymbols (f x)) ((a + 2) / 3 * 16) (s + (12 * a + 2 ^ 23)) := by
  rcases isEmpty_or_nonempty α with _ | ⟨⟨x⟩⟩
  · exact ⟨_, (const fun _ => false).mono (Nat.zero_le _), isEmptyElim⟩
  obtain ⟨b, length', h⟩ := hl.encode
  obtain rfl : b = a := by rw [← length x, eq, length']
  exact (h.comp hg).congr fun x => by rw [eq]

theorem Straight.encodeSet {S : α → Finset (Fin m)} (hS : Straight S s) (a : ℕ) (ha : a ≤ m) :
    StraightString (fun x => encodeSet a (S x)) ((a + 7) / 8 * 8) (s + (2 * a + 2)) := by
  classical
  have bits : StraightString (fun x => EKEM.first a fun i => ∃ j ∈ S x, j.val = i) a _ :=
    first (((hS.then_free fun S (i : Fin a) => i.castLE ha ∈ S).map fun p => Decidable.decide p).congr fun x =>
      funext fun i => decide_eq_decide.2 ⟨fun h => ⟨_, h, rfl⟩, fun ⟨j, h, eq⟩ => (Fin.ext eq : j = i.castLE ha) ▸ h⟩)
  exact ((bits.first _).congr fun x => by simp [EKEM.encodeSet, padTo, Nat.ceilDiv_eq_add_pred_div]).mono (by add_up)

theorem straight_encodeMessage : StraightString encodeMessage 528 (2 ^ 30) := by
  have encoded := (Straight.free fun K : Message => K).encodeSymbols (f := fun K => .ofFn K) (a := κ)
    (Laid.map (List.finRange κ) fun (K : Message) i => K i) (fun _ => List.ofFn_eq_map) fun _ => List.length_ofFn
  exact (encoded.congr fun K => (encodeMessage.eq_1 K).symm).cast (by add_up) (by add_up)

/-- Symbol number `j` of an encoded list. -/
def symbolAt (s : ℕ → Bool) (j : ℕ) : F := (number (.ofFn fun b : Fin 16 => s (16 * (j / 3) + b)) / 37 ^ (j % 3) : ℕ)

theorem symbolAt_encode {l : List F} {j : ℕ} (hj : j < l.length) :
    symbolAt (padded (encodeSymbols l)) j = l.getD j 0 := by
  obtain ⟨i, d, hd, rfl⟩ : ∃ i d, d < 3 ∧ j = 3 * i + d := ⟨j / 3, j % 3, by omega, by omega⟩
  have bits (b : Fin 16) : padded (encodeSymbols l) (16 * i + b) =
      (∑ d ∈ range 3, 37 ^ d * (l.getD (3 * i + d) 0).val).testBit b := by
    rw [padded, encodeSymbols, List.getD_eq_getElem?_getD, getElem?_flatMap (fun _ => length_binary) _ _ b.2,
      Nat.ceilDiv_eq_add_pred_div, List.getElem?_range (by omega)]
    simp [binary]
  have lt (d) := (l.getD (3 * i + d) 0).val_lt
  have := lt 0; have := lt 1; have := lt 2
  rw [symbolAt, show (3 * i + d) / 3 = i by omega, show (3 * i + d) % 3 = d by omega, funext bits,
    ← first_eq_ofFn, ← binary]
  simp only [sum_range_succ, sum_range_zero]
  rw [number_binary (by omega), ← ZMod.natCast_mod, ← ZMod.natCast_zmod_val (l.getD (3 * i + d) 0)]
  exact congrArg _ (by interval_cases d <;> omega)

theorem StraightString.symbols {f : α → List Bool} (hf : StraightString f a s) (m : ℕ) :
    Straight (fun x (j : Fin m) => symbolAt (padded (f x)) j) (s + m * 2 ^ 19) :=
  ((Straight.vector fun j : Fin m => (Straight.free fun (v : Fin m × Fin 16 → Bool) b => v (j, b)).small fun v =>
    ((number (.ofFn v) / 37 ^ (j.val % 3) : ℕ) : F)).comp (hf.read fun p :
      Fin m × Fin 16 => 16 * (p.1.val / 3) + p.2)).mono
    (by add_up)

theorem straight_decodeMessage :
    Straight (fun x : Fin 528 → Bool => solution fun K => encodeMessage K = .ofFn x) (2 ^ 32) := by
  have input := (Straight.free fun x : Fin 528 → Bool => x).ofFn
  refine ((input.symbols κ).solution (P := fun x K => encodeMessage K = .ofFn x)
    ((straight_encodeMessage.comp (input.symbols κ)).eq input) fun x K eq => funext fun j => ?_).mono (by add_up)
  rw [← eq, encodeMessage, symbolAt_encode (by simp)]
  simp

end EKEM
