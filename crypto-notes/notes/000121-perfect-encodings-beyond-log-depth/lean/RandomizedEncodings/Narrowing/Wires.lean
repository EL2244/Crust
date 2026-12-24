import RandomizedEncodings.Calls.Depth
import Shared.Complexity.Boolean.GateSets
import Shared.Complexity.Circuit.Bool

/-! # The wires of a circuit, level by level -/

noncomputable section

namespace RandomizedEncodings

open Complexity Finset

namespace Narrowing

variable {ℓ k : ℕ} (C : Circuit (Fin ℓ) (Fin k))

/-- A wire, as a predicate on the inputs. -/
def wire (w : Source (Fin ℓ) C.size) : Str ℓ → F2 := fun z => F2.ofBool (C.wire z w)

theorem outputBit_eq (i : Fin k) : outputBit C.eval i = wire C (C.out i) :=
  funext fun z => congrArg F2.ofBool (C.eval_eq z i)

/-- A gate with at most two arguments adds one to their depth. -/
theorem hasDepth_gate {S : Set (Str ℓ → F2)} {d : ℕ} {j : Fin C.size} (hj : GateSet.binary (C.gate j))
    (h : ∀ a, HasDepth S d (wire C (C.arg j a))) : HasDepth S (d + 1) (wire C (.gate j)) := by
  obtain ⟨b, e⟩ | ⟨op, a, b, e⟩ := hj.cases
  · exact (HasDepth.const (F2.ofBool b)).congr fun z => congrArg F2.ofBool ((C.value_eq z j).trans (e _))
  · refine ((h a).gate (fun u v => F2.ofBool (op (F2.toBool u) (F2.toBool v))) (h b)).congr fun z => ?_
    simpa [wire] using congrArg F2.ofBool ((C.value_eq z j).trans (e _))

variable (level : Fin C.size → ℕ)

/-- The inputs, and the gates on the first `i` levels. -/
def wiresBelow (i : ℕ) : Finset (Str ℓ → F2) :=
  univ.image (outputBit (id : Str ℓ → Str ℓ)) ∪ (univ.filter (level · < i)).image fun j => wire C (.gate j)

variable {C level}

theorem hasDepth_wire (hC : C.Over .binary) (hlevel : ∀ j a i, C.arg j a = .gate i → level i < level j) (i e : ℕ)
    (w : Source (Fin ℓ) C.size) (hw : ∀ j, w = .gate j → level j < i + e) :
    HasDepth ↑(wiresBelow C level i) e (wire C w) := by
  induction e using Nat.strong_induction_on generalizing w with | _ e ih => ?_
  cases w with
  | input a => exact .input (mem_union_left _ (mem_image_of_mem (outputBit id) (mem_univ a)))
  | const b => exact .const (if b then 1 else 0)
  | gate j =>
    by_cases hj : level j < i
    · exact .input (mem_union_right _ (mem_image_of_mem (fun j => wire C (.gate j)) (by simpa)))
    · have := hw j rfl
      obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
      exact hasDepth_gate C (hC j) fun a => ih e (by omega) (C.arg j a) fun j' h => by have := hlevel j a j' h; omega

end Narrowing

open Narrowing in
/-- A circuit gives sets of wires `V 0, V 1, …`, from the inputs to the outputs, each one gate above the last. -/
theorem HasSizeDepth.exists_levels {ℓ k s d : ℕ} {depth : ℝ} {f : Str ℓ → Str k} (h : HasSizeDepth f s depth)
    (hd : ⌊depth⌋₊ ≤ d) :
    ∃ V : ℕ → Finset (Str ℓ → F2), (∀ i, #(V i) ≤ 2 * s) ∧ ↑(V 0) = Set.range (outputBit (id : Str ℓ → Str ℓ)) ∧
      (∀ i e, ∀ w ∈ V (i + e), HasDepth ↑(V i) e w) ∧ ∀ i, HasDepth ↑(V d) 0 (outputBit f i) := by
  obtain ⟨hℓ, -, C, hC, hs, ⟨level, hlevel⟩, rfl⟩ := h
  have depth_wire := hasDepth_wire (level := fun j => level j) hC hlevel
  refine ⟨wiresBelow C fun j => level j, fun i => ?_, by ext; simp [wiresBelow], fun i e w hw => ?_, fun i => ?_⟩
  · refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le (card_image_le.trans (card_le_univ _))).trans ?_)
    simp only [card_univ, Fintype.card_fin] at hℓ ⊢
    omega
  · simp only [wiresBelow, mem_union, mem_image] at hw
    obtain ⟨a, -, rfl⟩ | ⟨j, hj, rfl⟩ := hw
    · exact depth_wire i e (.input a) (by simp)
    · exact depth_wire i e (.gate j) (by simpa using hj)
  · rw [outputBit_eq]
    exact depth_wire d 0 _ fun j _ => (level j).2.trans_le hd

/-- The outputs of a circuit of depth `d` have depth `d` in its inputs. -/
theorem HasSizeDepth.hasDepth {ℓ k s d : ℕ} {f : Str ℓ → Str k} (h : HasSizeDepth f s d) (i : Fin k) :
    HasDepth (Set.range (outputBit (id : Str ℓ → Str ℓ))) d (outputBit f i) := by
  obtain ⟨V, -, h0, hV, hf⟩ := h.exists_levels (Nat.floor_natCast d).le
  rw [← h0]
  exact (hf i).trans fun w hw => hV 0 d w (by rwa [zero_add])

end RandomizedEncodings
