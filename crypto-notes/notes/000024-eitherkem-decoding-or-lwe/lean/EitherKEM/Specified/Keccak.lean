import EitherKEM.Circuits.HashCircuits
import EitherKEM.Definitions.Specified
/-!
# The gates of SHAKE256 and SHA3-384

A round of Keccak takes four gates for each of 320 parities, and two for each bit in each of the steps θ and χ. The
steps ρ and π only rename wires, and the round constant changes the type of some gates.
-/
noncomputable section
namespace EitherKEM.Specified
open ShannonKEM.KEM hiding State
open ShannonKEM.Keccak
open Complexity (HasCirc IsProj)
open ShannonKEM (Bit Bits)
variable {α : Type} [Wired α] {k s : ℕ} {S R : α → ℕ → Bit}

scoped instance wiredState : Wired State := .comap fun A (i : Fin 1600) => A[i]

theorem isProj_bit {A : α → State} (h : IsProj A) (x y z : ℕ) : IsProj fun a => (A a).bit x y z :=
  isProj_at (v := fun a (i : Fin 1600) => (A a)[i]) h ⟨64 * (5 * (y % 5) + x % 5) + z % 64, by omega⟩

theorem hasCirc_of {f : α → ℕ → ℕ → ℕ → Bit} (h : ∀ x y z, HasCirc (f · x y z) s) :
    HasCirc (fun a => State.of (f a)) (1600 * s) :=
  HasCirc.congr (g := fun a (i : Fin 1600) => (State.of (f a))[i])
    ((HasCirc.pi_const fun i : Fin 1600 => h (i / 64 % 5) (i / 320) (i % 64)).mono (by simp))
    fun _ => funext fun _ => Vector.getElem_ofFn _

attribute [local irreducible] State.of State.bit

theorem hasCirc_round (c : ℕ) : HasCirc (fun A => χι c (ρπ (θ A))) 7680 := by
  have wire (x y z : ℕ) := (isProj_bit IsProj.id x y z).hasCirc (s := 0)
  have parities : HasCirc (fun A (p : Fin 5 × Fin 64) => parity A p.1 p.2) 1280 :=
    (HasCirc.pi_const fun p : Fin 5 × Fin 64 => ((((wire p.1 0 p.2).add (wire p.1 1 p.2)).add (wire p.1 2 p.2)).add
      (wire p.1 3 p.2)).add (wire p.1 4 p.2)).mono (by simp)
  have both := IsProj.id (α := State × (Fin 5 × Fin 64 → Bit))
  have stored (x z : ℕ) := (isProj_at both.snd (⟨x % 5, by omega⟩, ⟨z % 64, by omega⟩)).hasCirc (s := 0)
  have theta : HasCirc θ (1280 + 1600 * 2) := ((parities.share (hasCirc_of fun x y z =>
    (((wire x y z).comp_proj both.fst).add (stored (x + 4) z)).add (stored (x + 1) (z + 63)))).mono (by simp)).congr
      fun A => by simp only [θ, parity, State.bit, Nat.mod_mod]
  have moved : HasCirc ρπ (1600 * 0) := hasCirc_of fun _ _ _ => wire _ _ _
  have mixed : HasCirc (χι c) (1600 * 2) := hasCirc_of fun x y z =>
    HasCirc.op (fun u v => u + v + if x = 0 ∧ y = 0 ∧ c.testBit z then 1 else 0) (wire x y z)
      (HasCirc.op (fun u v => (u + 1) * v) (wire (x + 1) y z) (wire (x + 2) y z))
  exact mixed.comp (moved.comp theta)

theorem hasCirc_permute : HasCirc permute (24 * 7680) := by
  have rounds (l : List ℕ) : HasCirc (fun A => l.foldl (fun A c => χι c (ρπ (θ A))) A) (l.length * 7680) := by
    induction l with
    | nil => exact IsProj.id.hasCirc
    | cons c l ih =>
      simp only [List.foldl_cons, List.length_cons, Nat.succ_mul l.length]
      exact ih.comp (hasCirc_round c)
  exact rounds roundConstants

attribute [local irreducible] permute

/-- The gates for one block. -/
abbrev blockGates : ℕ := 24 * 7680 + 1600 * 1

/-- A sponge of any rate. -/
theorem hasCirc_sponge {state : (ℕ → Bit) → ℕ → State} {start : State} (rate lanes : ℕ)
    (first : ∀ s, state s 0 = start)
    (next : ∀ s j, state s (j + 1) = permute (.of fun x y z =>
      (state s j).bit x y z + if 5 * y + x < lanes then s (rate * j + 64 * (5 * y + x) + z) else 0))
    (hS : ∀ p, IsProj (S · p)) (blocks : ℕ) : HasCirc (fun a => state (S a) blocks) (blocks * blockGates) := by
  have both := IsProj.id (α := α × State)
  have step (j : ℕ) := hasCirc_permute.comp <| hasCirc_of fun x y z =>
    HasCirc.op (· + ·) ((isProj_bit both.snd x y z).hasCirc (s := 0)) ((IsProj.ite (5 * y + x < lanes)
      ((hS (rate * j + 64 * (5 * y + x) + z)).comp both.fst) (.const 0)).hasCirc (s := 0))
  exact (HasCirc.iterate (st := fun j a => state (S a) j)
    (((IsProj.const start).hasCirc (s := 0)).congr fun _ => first _)
    (fun j _ => step j) fun j _ a => next (S a) j).mono (Nat.zero_add _).le

theorem isProj_concat (n : ℕ) (hS : ∀ p, IsProj (S · p)) (hR : ∀ p, IsProj (R · p)) (p : ℕ) :
    IsProj fun a => concat n (S a) (R a) p := .ite _ (hS _) (hR _)

/-- The gates of SHAKE256 on `n` bits. -/
def shakeGates (n : ℕ) : ℕ := ((n + 5) / 1088 + 1) * blockGates

theorem hasCirc_shake256 (n : ℕ) (hS : ∀ p, IsProj (S · p)) : HasCirc (fun a => shake256 n (S a)) (shakeGates n) := by
  have padded (padding : ℕ → Bit) := hasCirc_sponge 1088 17 absorb.eq_1 absorb.eq_2
    (isProj_concat n hS fun p => .const (padding p))
  simp only [shake256]
  exact padded _ _

attribute [local irreducible] shake256

theorem isProj_output : IsProj fun A : State => (slice A.output 0 : Bits (Fin k)) :=
  isProj_slice (fun _ => isProj_bit .id _ _ _) 0

theorem hasCirc_shake : HasCirc (shake (k := k)) (shakeGates k) :=
  isProj_output.comp_circ (hasCirc_shake256 k (isProj_bitAt .id))

theorem hasCirc_sha3_384 : HasCirc (sha3_384 (k := k)) (((k + 3) / 832 + 1) * blockGates) := by
  have padded (padding : ℕ → Bit) := hasCirc_sponge 832 13 absorb384.eq_1 absorb384.eq_2
    (isProj_concat k (isProj_bitAt (IsProj.id (α := Bits (Fin k)))) fun p => .const (padding p))
  unfold sha3_384
  exact isProj_output.comp_circ (padded _ _)

/-- The gates of eight leaves and the root. -/
def treeGates (m n : ℕ) : ℕ := 8 * shakeGates (64 + 64 * ((n + 511) / 512)) + shakeGates (64 + m + 8 * 512)

theorem hasCirc_tree (domain id m n : ℕ) (hR : ∀ p, IsProj (R · p)) (hS : ∀ p, IsProj (S · p)) :
    HasCirc (fun a (i : Fin k) => tree domain id m (R a) n (S a) i) (treeGates m n) := by
  let header (node i : ℕ) : Bit := if (domain + 2 ^ 8 * id + 2 ^ 16 * node).testBit i then 1 else 0
  have leaves := HasCirc.pi_const fun l : Fin 8 => hasCirc_shake256 (64 + 64 * ((n + 511) / 512))
    (isProj_concat 64 (fun i => .const (header (l + 1) i)) fun i => hS (512 * (i / 64) + 64 * l + i % 64))
  have both := IsProj.id (α := α × (Fin 8 → State))
  have root := hasCirc_shake256 (64 + m + 8 * 512) <| isProj_concat 64 (fun i => .const (header 0 i)) <|
    isProj_concat m (fun p => (hR p).comp both.fst) fun i =>
      isProj_bit (isProj_at both.snd ⟨i / 512 % 8, by omega⟩) (i % 512 / 64) (i % 512 / 320) (i % 512)
  exact (IsProj.pi fun i : Fin k => isProj_bit .id (i / 64) (i / 320) i).comp_circ (leaves.share root)

end EitherKEM.Specified
