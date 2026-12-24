import Shared.Complexity.PolyTime.Binary.ZMod
import Shared.Complexity.Circuit.Universal
import Shared.Cryptography.Efficient

/-!
# Keeping data in a string of bits

Numbers, and any data with a short code, can be written into a memory of polynomial size and read back in polynomial time.
-/

noncomputable section
namespace SmallMemory.Parties
open Complexity Cryptography

section Numbers
variable {α : Type} {e : α → Tree} {k x : α → ℕ}

theorem btime_num {s : ∀ a, Str (k a)} (hk : PTime e k) (hs : PTime e s) : BTime e fun a => num (s a) :=
  .sumNat (by ptime) (.mulNat (PTime.btime (by ptime)) (.powNat (PTime.btime (.const 2)) (by ptime)))

theorem ptime_bin (hk : PTime e k) (hx : BTime e x) : PTime e fun a => bin (k a) (x a) := by
  unfold bin binDigit
  polytime

theorem ptime_finOfNat (hk : PTime e k) (hx : BTime e x) : PTime e fun a => Fin.ofNat (k a + 1) (x a) :=
  PTime.modBinary hx hk.succ fun _ => Nat.succ_pos _

end Numbers

/-- A way to keep the values that satisfy `fits` in `m` bits, such that a blank memory holds `blank`. -/
structure Storage {S : Type} (fits : S → Prop) (blank : S) (m : ℕ) where
  write : S → Str m
  read : Str m → S
  write_blank : write blank = 0
  read_write : ∀ s, fits s → read (write s) = s

/-- Short values can be kept in any memory of a large enough polynomial size. -/
theorem exists_storage {S : ℕ → Type} [∀ n, Coded (S n)] {fits : ∀ n, S n → Prop} {blank : ∀ n, S n}
    (known : Recognized enc S) (short : SmallIf enc fits) (hblank : PTime enc blank) :
    ∃ ℓ : ℕ → ℕ, PTime enc ℓ ∧ ∀ m : ℕ → ℕ, PTime enc m → (∀ n, ℓ n ≤ m n) →
      ∃ σ : ∀ n, Storage (fits n) (blank n) (m n), Efficient (fun n => (σ n).write) ∧ Efficient fun n => (σ n).read := by
  obtain ⟨b, hb, le⟩ := short
  obtain ⟨ℓ, write, read, hℓ, hwrite, hread, back⟩ := known.exists_fixed_length hb
  refine ⟨ℓ, hℓ, fun m hm room => ⟨fun n =>
    { write s i := (List.ofFn fun j => write n s j - write n (blank n) j).getD i 0
      read y := (read n fun j => y (j.castLE (room n)) + write n (blank n) j).getD (blank n)
      write_blank := by ext i; by_cases hi : i.val < ℓ n <;> simp [hi]
      read_write s hs := by simp [back n s ((codeLength_eq s).trans_le (le n s hs))] }, ?_, ?_⟩⟩
  all_goals efficient [((efficient_iff (f := write)).2 hwrite).call, ((efficient_iff (f := read)).2 hread).call]

end SmallMemory.Parties
