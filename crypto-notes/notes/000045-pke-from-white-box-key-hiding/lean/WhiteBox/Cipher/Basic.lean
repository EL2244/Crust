import Shared.Complexity.Math.F2
import WhiteBox.Definitions.Cipher

/-! # Table ciphers: lookups can be undone, and only the entries that are read matter -/

noncomputable section
namespace WhiteBox
open Complexity Cryptography Function

variable {p : Params}

/-! ## One lookup -/

@[simp] theorem addr_withWord (x : Block p) (y : Str p.b) : addr (withWord x y) = addr x :=
  funext fun i => dite_eq_right fun h => absurd i.2 (not_lt.2 h.1)

@[simp] theorem word_withWord (x : Block p) (y : Str p.b) : word (withWord x y) = y :=
  funext fun j => by simp [word, withWord]

@[simp] theorem withWord_withWord (x : Block p) (y z : Str p.b) : withWord (withWord x y) z = withWord x z :=
  funext fun i => by unfold withWord; split_ifs <;> rfl

@[simp] theorem withWord_word (x : Block p) : withWord x (word x) = x := funext fun i => by
  unfold withWord word
  split_ifs with h
  exacts [congrArg x (Fin.ext (Nat.add_sub_cancel' h.1)), rfl]

/-- The inverse of a lookup. -/
def unlookup (T : Tables p) (ℓ : Fin p.L) (y : Block p) : Block p := withWord y ((p.op ℓ).undo (word y) (T ℓ (addr y)))

variable (P : Rounds p) (T : Tables p)

@[simp] theorem addr_lookup (ℓ : Fin p.L) (x : Block p) : addr (lookup T ℓ x) = addr x := addr_withWord ..

@[simp] theorem unlookup_lookup (ℓ : Fin p.L) (x : Block p) : unlookup T ℓ (lookup T ℓ x) = x := by
  simp [unlookup, lookup, Operation.undo_combine]

theorem lookup_bijective (ℓ : Fin p.L) : Bijective (lookup T ℓ) :=
  Finite.injective_iff_bijective.1 (LeftInverse.injective (unlookup_lookup T ℓ))

/-- The states on the two sides of a lookup give away its entry. -/
theorem solve_lookup (ℓ : Fin p.L) (x : Block p) : (p.op ℓ).solve (word x) (word (lookup T ℓ x)) = T ℓ (addr x) := by
  simp [lookup, Operation.solve_combine]

/-- With XOR, a lookup adds the padded entry to the state. -/
theorem lookup_xor (xor : p.UsesXor) (T : Tables p) (ℓ : Fin p.L) (x : Block p) :
    lookup T ℓ x = x + withWord 0 (T ℓ (addr x)) := by
  rw [lookup, xor]
  funext i
  have old := congrFun (withWord_word x) i
  simp only [withWord, Operation.xor, Pi.add_apply] at old ⊢
  split_ifs at old ⊢ <;> simp [old]

@[simp] theorem whiten_whiten (K : Str p.n') (x : Block p) : whiten K (whiten K x) = x := funext fun i => by
  unfold whiten
  split_ifs
  exacts [(by decide : ∀ a b : F2, a + b + b = a) _ _, rfl]

/-! ## A whole encryption -/

variable (v : Block p)

@[simp] theorem state_zero : state P T v 0 = P 0 v := rfl

@[simp] theorem state_succ (ℓ : Fin p.L) : state P T v ℓ.succ = P ℓ.succ (lookup T ℓ (state P T v ℓ.castSucc)) := rfl

/-- The input of each round permutation. -/
def roundInput : Fin (p.L + 1) → Block p := Fin.cases v fun ℓ => lookup T ℓ (state P T v ℓ.castSucc)

theorem state_eq (ℓ : Fin (p.L + 1)) : state P T v ℓ = P ℓ (roundInput P T v ℓ) := by
  cases ℓ using Fin.cases <;> rfl

/-- The tables that hold the entry `s ℓ` at every address. -/
def constTables (s : Entries p) : Tables p := fun ℓ _ => s ℓ

variable {P T v}

/-- A state depends only on the entries that were read on the way to it. -/
theorem state_congr {T' : Tables p} {ℓ : Fin (p.L + 1)}
    (same : ∀ i : Fin p.L, i.val < ℓ.val → T' i (accessPattern P T v i) = T i (accessPattern P T v i)) :
    state P T' v ℓ = state P T v ℓ := by
  induction ℓ using Fin.induction with
  | zero => rfl
  | succ ℓ ih =>
    rw [state_succ, state_succ, ih fun i hi => same i (Nat.lt_succ_of_lt hi), lookup, lookup]
    exact congrArg (fun s => P ℓ.succ (withWord _ ((p.op ℓ).combine _ s))) (same ℓ (Nat.lt_succ_self _))

theorem accessPattern_congr {T' : Tables p} {ℓ : Fin p.L}
    (same : ∀ i : Fin p.L, i.val < ℓ.val → T' i (accessPattern P T v i) = T i (accessPattern P T v i)) :
    accessPattern P T' v ℓ = accessPattern P T v ℓ := congrArg addr (state_congr same)

theorem state_injective (hP : ∀ ℓ, Injective (P ℓ)) (T : Tables p) (ℓ : Fin (p.L + 1)) : Injective (state P T · ℓ) := by
  induction ℓ using Fin.induction with
  | zero => exact hP 0
  | succ ℓ ih => exact (hP ℓ.succ).comp ((lookup_bijective T ℓ).1.comp ih)

/-- A table cipher is a permutation. -/
theorem encrypt_bijective (hP : ∀ ℓ, Injective (P ℓ)) (k : Key p) : Bijective (encrypt P k) :=
  Finite.injective_iff_bijective.1 ((LeftInverse.injective (whiten_whiten k.2)).comp (state_injective hP k.1 _))

end WhiteBox
