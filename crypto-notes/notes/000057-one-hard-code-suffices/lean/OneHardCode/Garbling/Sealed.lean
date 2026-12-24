import OneHardCode.Garbling.LooksLike
import OneHardCode.Ring.Cipher

/-!
# Pads that a program can cancel

Encrypt the secrets of some sparse pads under a short key. Without the key the pads still look uniform. With the key, a cheap
program recomputes any of them, up to noise. This is all that the garbling needs of the conditions (Sparse-pad) and (Short-key).
-/

noncomputable section
namespace OneHardCode.Planting
open Complexity Cryptography Fintype

variable {P P' K K' V D Name : Type} [AddCommGroup P] [AddCommGroup P'] [AddCommGroup V] [Module F2 V] {noise : Set V}
  {a c k w : ℕ} {ε : ℝ}

/-- `f p key` is a combination of public values, whose coefficients a program of size `2 ^ a` and cost `2 ^ c` computes. -/
def Computes (f : P → (K → F2) → V) (a c : ℕ) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (values : P → α → V) (F : P × (K → F2) → α → F2),
    card α ≤ 2 ^ a ∧ Affine values ∧ Program F (2 ^ a) (2 ^ c) ∧ ∀ p key, f p key = codeword (values p) (F (p, key))

/-- Run a program only if a guard holds, and on a key that is itself computed. -/
theorem Computes.guarded {f : P → (K → F2) → V} (h : Computes f a c) {data : P' → P} {guard : P' × (K' → F2) → F2}
    {key : P' × (K' → F2) → K → F2} (affine : Affine data) (hguard : Bit guard (2 ^ c) (2 ^ c))
    (hkey : ∀ i, Bit (fun x => key x i) (2 ^ c) (2 ^ c)) (large : 100 ≤ c) (le : c ≤ a) :
    Computes (fun p y => guard (p, y) • f (data p) (key (p, y))) (4 * a) (4 * c) := by
  obtain ⟨α, _, values, F, outputs, linear, program, eq⟩ := h
  exact ⟨α, inferInstance, fun p => values (data p), _, Exponent.mono outputs (by omega), affine.map linear,
    ((program.subst affine hkey).guard hguard).mono (by count_bits) (by count_bits), fun p y => by rw [codeword_smul, ← eq]⟩

/-- **A sparse pad** (Definition 15.2). Any value can be hidden as a sum of `w` entries of a public list, up to noise. -/
def SparseMask (noise : Set V) (D : Type) [Fintype D] (w : ℕ) (ε : ℝ) : Prop :=
  Hides ε fun (U : V) (Ξ : D → V) => ∃ e, Sparse w e ∧ U + codeword Ξ e ∈ noise

/-- A public text and a pad for each name. -/
abbrev PadTable (Name P V : Type) : Type := (Name → P) × (Name → V)

variable [Finite V]

/-- **Sealed pads.** The pads look uniform given the texts. But from its text and one common key of `k` bits, a program recomputes
each pad, up to noise. -/
def Sealed (noise : Set V) (Name : Type) [Fintype Name] (k a c : ℕ) (ε : ℝ) : Prop :=
  ∃ (P : Type) (_ : AddCommGroup P) (reopen : P → Str k → V) (μ : Law (PadTable Name P V)) (key : PadTable Name P V → Str k),
    Computes reopen a c ∧ LooksLike ε μ (unif _) ∧ ∀ θ ∈ μ.support, ∀ n, θ.2 n + reopen (θ.1 n) (key θ) ∈ noise

theorem Sealed.mono [Fintype Name] {a' c' : ℕ} {ε' : ℝ} (h : Sealed noise Name k a c ε) (ha : a ≤ a') (hc : c ≤ c')
    (hε : ε ≤ ε') : Sealed noise Name k a' c' ε' :=
  let ⟨P, group, reopen, μ, key, ⟨α, fintype, values, F, outputs, affine, program, eq⟩, hidden, correct⟩ := h
  ⟨P, group, reopen, μ, key, ⟨α, fintype, values, F, Exponent.mono outputs ha, affine,
    program.mono (Nat.pow_le_pow_right two_pos ha) (Nat.pow_le_pow_right two_pos hc), eq⟩, hidden.mono hε, correct⟩

/-- The text of a sealed pad is the list of a sparse pad, with the encrypted positions of its summands. -/
theorem sealed [Fintype D] [Fintype Name] (mask : SparseMask noise D w ε) (cipher : SparseCipher Name D (Fin k) w a c ε)
    (hD : card D ≤ 2 ^ a) (hName : card Name ≤ 2 ^ a) (large : 100 ≤ c) (le : c ≤ a) :
    Sealed noise Name k (2 * a) (2 * c) (2 ^ (2 * a) * ε) := by
  obtain ⟨P, _, decrypt, program, -, encrypts⟩ := cipher
  have nonneg := Hides.nonneg mask
  have masks := (Hides.pi fun _ : Name => mask).imp fun _ _ => Classical.skolem.1
  have all : Hides _ fun (U : Name → V) (p : Name → (D → V) × P) =>
      ∃ key, ∀ n, U n + codeword (p n).1 (decrypt ((p n).2, key)) ∈ noise :=
    (masks.seq encrypts).map id (fun p n => (p.1 n, p.2 n)) fun U p ⟨e, pads, key, opens⟩ =>
      ⟨key, fun n => by simpa only [opens n (pads n).1, id] using (pads n).2⟩
  obtain ⟨μ, correct, hidden⟩ := all.exists_pseudorandom
  choose! key correct using correct
  exact ⟨(D → V) × P, inferInstance, fun p key => codeword p.1 (decrypt (p.2, key)), μ, key,
    ⟨D, inferInstance, fun p => p.1, _, Exponent.mono hD (by omega), by affine,
      (program.read_part fun p : (D → V) × P => p.2).mono (by count_bits) (by count_bits), fun _ _ => rfl⟩,
    ⟨μ.map Prod.fst, hidden.near.mono (by count_bits)⟩, correct⟩

end OneHardCode.Planting
