import RamSpace.Background.Machines
import RamSpace.Background.Universal

/-! # Numbers on a tape, and space-constructible functions -/

namespace RamSpace

open Context

variable {α : Type} {Γ : Context α} {n : α → ℕ} {z : α → List Bool}

namespace Context

theorem Computes.bits (h : Γ.Computes n) : Γ.Computes fun a => (n a).bits := by
  refine Reads.computes ⟨?_, ?_⟩ ?_ <;> simp only [Nat.size_eq_bits_len, getElem?_bits] <;> space

theorem Reads.of_unary (h : Γ.Reads fun a => unary (n a) ++ z a) : Γ.Computes n ∧ Γ.Reads z :=
  ⟨h.leadingOnes.congr (by simp), h.afterUnary.congr (by simp)⟩

theorem Reads.of_binary (h : Γ.Reads fun a => binary (n a) ++ z a) (fits : Γ.Fits fun a => Nat.size (n a)) :
    Γ.Computes n ∧ Γ.Reads z := by
  simp only [binary, List.append_assoc] at h
  obtain ⟨length, rest⟩ := h.of_unary
  exact ⟨(rest.readNumber length (by simpa only [Nat.size_eq_bits_len])).congr fun _ => (readNumber_bits ..).symm,
    (rest.drop length).congr (by simp)⟩

/-- With room for a word there is room for a position in the input. -/
theorem Fits.reads_input {w : α → ℕ} (fits : Γ.Fits w) (long : ∀ a, (Γ.input a).length ≤ 2 ^ w a) : Γ.Reads Γ.input :=
  .input ((fits.add (.const 1)).of_le fun a => natSize_le_succ (long a))

end Context

variable {f g : ℕ → ℕ}

theorem SpaceConstructible.computes (h : SpaceConstructible f) (hz : Γ.Reads z) (fits : Γ.Fits fun a => f (z a).length) :
    Γ.Computes fun a => f (z a).length := by
  obtain ⟨T, c, run⟩ := h
  have short : Γ.Fits fun a => (f (z a).length).bits.length := fits.of_le fun _ => Nat.size_eq_bits_len _ ▸ natSize_le_self _
  have digits := (Computes.of_machine (fun a => run (z a)) hz (by space) short).reads
  exact (digits.readNumber digits.length short).congr fun a => by simpa using (readNumber_bits _ []).symm

theorem spaceConstructible_of_computes (h : (initial (fun x => x) fun x => f x.length).Computes fun x => f x.length) :
    SpaceConstructible f := h.bits.exists_machine

theorem SpaceConstructible.const_mul (h : SpaceConstructible f) (long : ∀ n, n ≤ 2 ^ f n) {c : ℕ} (pos : 0 < c) :
    SpaceConstructible fun n => c * f n :=
  have fits : (initial (fun x => x) fun x => c * f x.length).Fits fun x => f x.length :=
    Fits.space.of_le fun _ => Nat.le_mul_of_pos_left _ pos
  spaceConstructible_of_computes ((Computes.const c).mul (h.computes (fits.reads_input fun _ => long _) fits))

/-- The usual word lengths are space constructible. -/
theorem spaceConstructible_log (k : ℕ) : SpaceConstructible fun n => (k + 1) * (n.log2 + 1) :=
  have long (n : ℕ) : n ≤ 2 ^ (n.log2 + 1) := Nat.lt_log2_self.le
  have input := (Fits.space (Γ := initial (fun x => x) fun x => x.length.log2 + 1)).reads_input fun _ => long _
  (spaceConstructible_of_computes (f := fun n => n.log2 + 1) input.length.log2.succ).const_mul long k.succ_pos

end RamSpace
