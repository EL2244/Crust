import QuantumSponge.Circuit.Unpadding
import QuantumSponge.Hashing.MultiRate

/-! # Undoing the padding of a smaller rate

Cut each block down to that rate, undo the padding there, and check that only zeros were cut off. -/

noncomputable section
namespace QuantumSponge
open Complexity Circuit
variable {r r' ℓ size size' : ℕ}

theorem Unpads.mono {pad : List Bit → List (Word r)} (h : Unpads pad ℓ size) (le : size ≤ size') : Unpads pad ℓ size' :=
  h.imp fun _ h => ⟨h.1.mono le, h.2⟩

theorem unpad_resize {w w' : ℕ} (le : w ≤ w') (s : Word w) : unpad (List.ofFn (s.resize w')) = unpad (List.ofFn s) := by
  have filled : s.resize w' = fun i : Fin w' => (List.ofFn s).getD i 0 :=
    funext fun i => by by_cases h : i.val < w <;> simp [Word.resize, Word.bit, h]
  rw [filled, ofFn_getD (by simpa), unpad_append_zeros]

theorem map_resize_eq_iff (le : r' ≤ r) (p : List (Word r')) (x : Fin ℓ → Word r) : p.map (Word.resize r) = List.ofFn x ↔
    (p = List.ofFn fun i => (x i).resize r') ∧ (fun i => ((x i).resize r').resize r) = x := by
  have back : Word.resize r' ∘ Word.resize r = (id : Word r' → Word r') :=
    funext fun m => funext fun i => (Word.bit_resize le m i).trans (m.bit_val i)
  refine ⟨fun e => ?_, fun ⟨short, zeros⟩ => by rw [short, List.map_ofFn]; exact congrArg _ zeros⟩
  have short := congrArg (List.map (Word.resize r')) e
  rw [List.map_map, back, List.map_id, List.map_ofFn] at short
  rw [short, List.map_ofFn] at e
  exact ⟨short, List.ofFn_injective e⟩

theorem Unpads.resize {pad : List Bit → List (Word r')} (h : Unpads pad ℓ size) (le : r' ≤ r) :
    Unpads (fun M => (pad M).map (Word.resize r)) ℓ (size + 2 * (ℓ * r) + 3 * ℓ) := by
  obtain ⟨f, circuit, undoes⟩ := h
  have wires {w w' : ℕ} : IsProj (Word.resize w' : Word w → _) := .pi fun _ => isProj_bit _
  let cut (x : Fin ℓ → Word r) (i : Fin ℓ) := (x i).resize r'
  let finish (y : (Word (ℓ * r' + 1) × Word ℓ) × (Fin ℓ → Word r)) : Word (ℓ * r + 1) × Word ℓ :=
    (y.1.1.resize _, if (fun i => (cut y.2 i).resize r) = y.2 then y.1.2 else 0)
  have first : HasCirc (fun x => (f (cut x), x)) (size + 0) :=
    (circuit.comp_proj (.pi fun i => wires.comp (.apply i))).prodMk IsProj.id.hasCirc
  have restored : IsProj fun x i => (cut x i).resize r := .pi fun i => wires.comp (wires.comp (.apply i))
  have second : HasCirc finish _ := ((wires.comp IsProj.id.fst.fst).hasCirc (s := 0)).prodMk
    (.ifThenElse (.decideEq ((restored.comp IsProj.id.snd).hasCirc (s := 0)) (IsProj.id.snd.hasCirc (s := 0)))
      (IsProj.id.fst.snd.hasCirc (s := 0)) ((IsProj.const _).hasCirc (s := 0)))
  refine ⟨fun x => finish (f (cut x), x), (second.comp first).mono (by simp; omega), fun x M j => ?_⟩
  rw [← Word.resize_zero (r' := r'), ← List.map_replicate, ← List.map_append, map_resize_eq_iff le, undoes]
  simp only [finish, unpad_resize (Nat.succ_le_succ (Nat.mul_le_mul_left ℓ le))]
  split_ifs with zeros
  exacts [and_iff_left zeros, iff_of_false (zeros ·.2) (by simp)]

/-- The usual padding rules of any rate up to `r` are undone by Õ(ℓ r) gates. -/
theorem unpads_smallerRate : ∃ k : ℕ, ∀ (r r' ℓ : ℕ) (pad : List Bit → List (Word r')), 0 < r' ∧ r' ≤ r → UsualPadding pad →
    Unpads (fun M => (pad M).map (Word.resize r)) ℓ (ℓ * r * (Nat.log 2 (ℓ * r) + 2) ^ k) := by
  obtain ⟨k, unpads⟩ := unpads_usualPadding
  refine ⟨k + 3, fun r r' ℓ pad ⟨pos, le⟩ usual => ((unpads r' ℓ pad pos usual).resize le).mono ?_⟩
  have bits := Nat.mul_le_mul_left ℓ le
  have old := Nat.mul_le_mul bits (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log_mono_right (b := 2) bits) 2) k)
  have test : ℓ * r ≤ ℓ * r * (Nat.log 2 (ℓ * r) + 2) ^ k := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  have flags : ℓ ≤ ℓ * r := Nat.le_mul_of_pos_right ℓ (by omega)
  rw [Nat.pow_add, ← Nat.mul_assoc (ℓ * r)]
  exact le_trans (by omega) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_left 2 _) 3))

end QuantumSponge
