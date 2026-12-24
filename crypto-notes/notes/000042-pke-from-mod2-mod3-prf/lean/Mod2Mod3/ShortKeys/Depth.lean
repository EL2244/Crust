import Mod2Mod3.Definitions
import Shared.Complexity.Bits.Projection

/-! # Trees of gates

A tree of depth d reads at most 2^d bits, and its top b levels can be seen as one gate with at most 2^b arguments. -/

namespace Mod2Mod3
open Complexity Cryptography Finset Function

variable {α β : Type} [Bits α] [Bits β] {f : α → F2} {d d' : ℕ}

theorem HasDepth.mono (h : HasDepth f d) (le : d ≤ d') : HasDepth f d' := by
  induction h generalizing d' with
  | input i => exact .input i _
  | const c => exact .const c _
  | gate op _ _ first second =>
    obtain _ | d' := d'
    · omega
    · exact .gate op (first (by omega)) (second (by omega))

theorem HasDepth.comp_proj (h : HasDepth f d) {π : β → α} (free : IsProj π) : HasDepth (fun x => f (π x)) d := by
  induction h with
  | input i d =>
    obtain ⟨j | c, same⟩ := mem_inputs_iff.1 (free i) <;> rw [← same]
    · exact .input j d
    · exact .const c d
  | const c d => exact .const c d
  | gate op _ _ first second => exact .gate op first second

/-- A tree of depth d reads at most 2^d bits. -/
theorem HasDepth.reads_few (h : HasDepth f d) :
    ∃ S : Finset (Idx α), #S ≤ 2 ^ d ∧ ∀ x x', (∀ i ∈ S, bit i x = bit i x') → f x = f x' := by
  classical
  induction h with
  | input i d => exact ⟨{i}, by simpa using Nat.one_le_two_pow, fun _ _ agree => agree i (by simp)⟩
  | const c d => exact ⟨∅, by simp, fun _ _ _ => rfl⟩
  | gate op _ _ first second =>
    obtain ⟨S, few, reads⟩ := first
    obtain ⟨S', few', reads'⟩ := second
    refine ⟨S ∪ S', (card_union_le S S').trans (by omega), fun x x' agree => ?_⟩
    rw [forall_mem_union] at agree
    exact congrArg₂ op (reads x x' agree.1) (reads' x x' agree.2)

/-- So its second argument can be cut down to 2^d bits, however long that is. -/
theorem HasDepth.shorten {n m : ℕ} {f : Str n → Str m → F2} (h : HasDepth (uncurry f) d) :
    ∃ (p : ℕ) (keep : Str m → Str p) (g : Str n → Str p → F2), p ≤ 2 ^ d ∧ IsProj keep ∧ HasDepth (uncurry g) d ∧
      ∀ k x, g k (keep x) = f k x := by
  classical
  obtain ⟨S, few, reads⟩ := h.reads_few
  let wire (j : Fin m) : Idx (Str n × Str m) := .inr ⟨j, ()⟩
  let number := Fintype.equivFin {j // wire j ∈ S}
  let place (i) : Fin m := (number.symm i).1
  have distinct : Injective place := Subtype.val_injective.comp number.symm.injective
  refine ⟨_, fun x i => x (place i), fun k x => f k (extend place x 0), le_trans ?_ few, by fun_prop,
    h.comp_proj (IsProj.id.fst.prodMk (.extend place IsProj.id.snd (.const 0))), fun k x => reads (k, _) (k, x) ?_⟩
  · rw [← Fintype.card_coe S]
    exact Fintype.card_le_of_injective (fun j => ⟨wire j.1, j.2⟩) fun j j' same =>
      Subtype.ext (congrArg Sigma.fst (Sum.inr.inj (congrArg Subtype.val same)))
  · rintro (i | ⟨j, ⟨⟩⟩) used
    · rfl
    · obtain ⟨i, rfl⟩ : ∃ i, place i = j := ⟨number ⟨j, used⟩, congrArg Subtype.val (number.symm_apply_apply _)⟩
      exact distinct.extend_apply (fun i => x (place i)) 0 i

/-- The top b levels of a tree form one gate with at most 2^b arguments. -/
theorem HasDepth.cut {b : ℕ} (h : HasDepth f (d + b)) :
    ∃ (ι : Type) (_ : Fintype ι) (g : ι → α → F2) (φ : (ι → F2) → F2),
      Fintype.card ι ≤ 2 ^ b ∧ (∀ i, HasDepth (g i) d) ∧ ∀ x, f x = φ fun i => g i x := by
  induction b generalizing f with
  | zero => exact ⟨Unit, inferInstance, fun _ => f, fun v => v (), by simp, fun _ => h, fun _ => rfl⟩
  | succ b ih =>
    have one : Fintype.card Unit ≤ 2 ^ (b + 1) := by simpa using Nat.one_le_two_pow
    cases (h : HasDepth f (d + b + 1)) with
    | input i => exact ⟨Unit, inferInstance, fun _ => bit i, fun v => v (), one, fun _ => .input i d, fun _ => rfl⟩
    | const c => exact ⟨Unit, inferInstance, fun _ _ => c, fun v => v (), one, fun _ => .const c d, fun _ => rfl⟩
    | gate op first second =>
      obtain ⟨ι, _, g, φ, few, below, value⟩ := ih first
      obtain ⟨ι', _, g', φ', few', below', value'⟩ := ih second
      exact ⟨ι ⊕ ι', inferInstance, Sum.elim g g', fun v => op (φ fun i => v (.inl i)) (φ' fun i => v (.inr i)),
        by rw [Fintype.card_sum]; omega, Sum.rec below below', fun x => congrArg₂ op (value x) (value' x)⟩

end Mod2Mod3
