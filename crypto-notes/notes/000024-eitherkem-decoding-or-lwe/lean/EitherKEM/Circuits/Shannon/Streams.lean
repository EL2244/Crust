import EitherKEM.Circuits.Shannon.Basic
/-!
# What ShannonKEM reads from the hash function

Streams, rows of the matrix, the hash chain and the masks. Each block takes one call.
-/
noncomputable section
namespace EitherKEM.Circuits.Shannon
open Sum ShannonKEM.KEM
open Complexity (F2 HasCirc IsProj)
open ShannonKEM (Bit Bits)
variable {α ι : Type} [Wired α] {P : Params} {b s : ℕ} {seed : α → Seed} {link : α → Bits (Fin 256)}
  {point : α → P.Point}

theorem isProj_hashInput (use block : ℕ) (hseed : IsProj seed) (hlink : IsProj link) (hpoint : IsProj point) :
    IsProj fun x => Params.hashInput use block (seed x) (link x) (point x) :=
  (((IsProj.const _).sumElim hseed).sumElim hlink).sumElim hpoint

/-- The number of the block may come from the input. -/
theorem hasCirc_hashInput (use : ℕ) {block : α → ℕ} (hblock : HasNumber b block 0) (hseed : IsProj seed)
    (hlink : IsProj link) (hpoint : IsProj point) (byte : use < 2 ^ 8 := by decide) :
    HasCirc (fun x => Params.hashInput use (block x) (seed x) (link x) (point x)) 0 := by
  have given := IsProj.id (α := α × Bits (Fin 64))
  have front : HasCirc (fun x (i : Fin 64) => if (use + 256 * block x).testBit i then (1 : Bit) else 0) 0 :=
    (((HasNumber.const byte).concat hblock).mod_pow 64).circuit.congr fun _ => (Complexity.bin_mod 64 _).symm
  exact front.share ((((given.snd.sumElim (hseed.comp given.fst)).sumElim (hlink.comp given.fst)).sumElim
    (hpoint.comp given.fst)).hasCirc (s := 0))

theorem hashCircuit_slice (use : ℕ) (hseed : IsProj seed) (hlink : IsProj link) (hpoint : IsProj point) (start n : ℕ) :
    HashCircuit (fun H x => (slice (Params.stream H use (seed x) (link x) (point x)) start : Bits (Fin n)))
      0 (n / 1088 + 2) :=
  HashCircuit.blocks (fun b => (isProj_hashInput use b hseed hlink hpoint).hasCirc (s := 0))
    (fun i : Fin n => start + i) (start / 1088) _ fun i => by omega

/-- A row of the matrix or a slot string, whose number is computed. -/
theorem hashCircuit_row (P : Params) {i : α → ℕ} (hseed : IsProj seed) (hi : HasNumber 32 i s) :
    HashCircuit (fun (H : P.Hash) x => Params.row H (seed x) (i x)) s ((P.k + P.ℓA) / 1088 + 1) := by
  have given := IsProj.id (α := α × (Fin 32 → F2))
  have row := HashCircuit.blocks (fun b => hasCirc_hashInput (P := P) 1
    ((HasNumber.wires given.snd).concat (.const b.lt_two_pow_self)) (hseed.comp given.fst) (.const 0) (.const 0))
    (Fin.val ⧺ (P.k + ·) : Fin P.k ⊕ Fin P.ℓA → ℕ) 0 ((P.k + P.ℓA) / 1088 + 1)
    (by rintro (c | c) <;> simp only [elim_inl, elim_inr] <;> omega)
  refine (((HashCircuit.circuit hi.circuit).share row).mono (by simp) (by simp)).congr fun H x => ?_
  simp only [hi.num_bin]
  funext c
  cases c <;> simp only [Params.row, slice, elim_inl, elim_inr, Nat.zero_add]

/-- The hash chain takes one call for each link. -/
theorem hashCircuit_chainSum (hseed : IsProj seed) (hpoint : IsProj point) :
    HashCircuit (fun H x => Params.chainSum H (seed x) (point x)) (256 * P.κ) P.κ := by
  have given := IsProj.id (α := α × Bits (Fin 256) × Bits (Fin 256))
  have all := IsProj.id (α := (α × Bits (Fin 256) × Bits (Fin 256)) × Bits (Fin 1088))
  have piece (start : ℕ) : IsProj (Params.piece start) := .pi fun _ => .ite _ (isProj_bitAt .id _) (.const _)
  have step (j : ℕ) :=
    (HashCircuit.call (isProj_hashInput 6 j (hseed.comp given.fst) given.snd.fst (hpoint.comp given.fst))).andThen <|
      (((piece 0).comp all.snd).hasCirc (s := 0)).prodMk
        ((all.fst.snd.snd.hasCirc (s := 0)).add (((piece 208).comp all.snd).hasCirc (s := 0)))
  have chain := HashCircuit.iterate step 0 (state := fun n H x => (Params.link H (seed x) (point x) n,
      ∑ j ∈ Finset.range n, Params.piece 208 (H (Params.hashInput 6 j (seed x) (Params.link H (seed x) (point x) j)
        (point x)))))
    (fun _ _ => rfl) (fun _ _ _ => by rw [Finset.sum_range_succ]; rfl) P.κ
  exact (chain.select IsProj.id.snd).mono (by simp [mul_comm]) (by simp)

theorem hashCircuit_coins (hseed : IsProj seed) (hpoint : IsProj point) (start n : ℕ) :
    HashCircuit (fun H x => (slice (Params.coins H (seed x) (point x)) start : Bits (Fin n)))
      (256 * P.κ) (P.κ + (n / 1088 + 2)) :=
  have given := IsProj.id (α := α × Bits (Fin 256))
  (hashCircuit_chainSum hseed hpoint).share
    (hashCircuit_slice 5 (hseed.comp given.fst) given.snd (hpoint.comp given.fst) start n)

theorem hashCircuit_slice640 (P : Params) (use : ℕ) {v : α → Bits (Fin 640)} (h : IsProj v) (start n : ℕ) :
    HashCircuit (fun (H : P.Hash) x => (slice (Params.stream640 H use (v x)) start : Bits (Fin n))) 0 (n / 1088 + 2) :=
  hashCircuit_slice use (isProj_slice (isProj_bitAt h) 0) (.const 0)
    ((isProj_slice (isProj_bitAt h) 320).sumElim (isProj_slice (isProj_bitAt h) 576)) start n

/-- All the strings that are hashed from the tag, as a table. -/
theorem exists_masks (P : Params) : ∃ table : P.Hash → Bits (Fin 1856) → P.code.Masks,
    HashCircuit table 0 ((P.slots + P.code.n) * 2) ∧ ∀ H tag, Params.masks H tag = P.code.read (table H tag) :=
  ⟨_, (HashCircuit.pi fun _ => hashCircuit_slice640 P 2 (isProj_slice (isProj_bitAt .id) 0) _ 128).mono
    (by simp) (by simp), fun _ _ => rfl⟩

end EitherKEM.Circuits.Shannon
