import Vrf.Lattice.Proof.Streams.Rare
/-! # Prefixes of a stream, and the coins of an attempt -/
noncomputable section
namespace Vrf.Lattice.Streams
open Classical Common Vrf.Streams Finset
variable {L k : ℕ}

theorem word_one (s : Stream L) {i : ℕ} (h : i < L) : word s i 1 = (s ⟨i, h⟩).val := by simp [word, h]
def bytesSwap (L k : ℕ) : Swap (Stream L) (Fin k → Fin 256) where
  fill := overBytes
  back s u i := if h : i.val < L then s ⟨i, h⟩ else u i
  fill_fill s u := funext fun i => by by_cases h : i.val < k <;> simp [overBytes, h]
  back_back s u := funext fun i => by by_cases h : i.val < L <;> simp [overBytes, h]
/-- The byte with the given bits. -/
def byteOf (f : Fin 8 → Bool) : Fin 256 := Fin.ofNat 256 (∑ b : Fin 8, 2 ^ b.val * (f b).toNat)
def bitOf (a : Fin 256) (b : Fin 8) : Bool := a.val / 2 ^ b.val % 2 = 1
theorem toNat_bitOf : ∀ a b, (bitOf a b).toNat = a.val / 2 ^ b.val % 2 := by decide +kernel
theorem byteOf_bitOf : ∀ a, byteOf (bitOf a) = a := by decide +kernel
theorem bitOf_byteOf (f : Fin 8 → Bool) : bitOf (byteOf f) = f :=
  (Function.LeftInverse.rightInverse_of_card_le (f := byteOf) (g := bitOf) byteOf_bitOf (by simp)) f
theorem overBits_eq (s : Stream L) (c : Fin k → Bool) (i) :
    overBits s c i = byteOf fun b => if h : 8 * i.val + b < k then c ⟨_, h⟩ else bitOf (s i) b := by
  unfold overBits byteOf
  congr 1
  refine sum_congr rfl fun b _ => ?_
  dsimp only
  split_ifs
  · rfl
  · rw [toNat_bitOf]
/-- Bit number `j` of a stream. -/
def bitAt (s : Stream L) (j : ℕ) (h : j / 8 < L) : Bool := bitOf (s ⟨j / 8, h⟩) ⟨j % 8, Nat.mod_lt _ (by decide)⟩
theorem bitAt_overBits (s : Stream L) (c : Fin k → Bool) (j : Fin k) (h) : bitAt (overBits s c) j h = c j := by
  have e : 8 * (j.val / 8) + j.val % 8 = j := Nat.div_add_mod ..
  simp [bitAt, overBits_eq, bitOf_byteOf, e]
def bitsSwap (L k : ℕ) : Swap (Stream L) (Fin k → Bool) where
  fill := overBits
  back s c j := if h : j.val / 8 < L then bitAt s j h else c j
  fill_fill s c := funext fun i => by
    rw [overBits_eq, ← byteOf_bitOf (s i)]
    congr 1
    funext b
    have hb := b.isLt
    split_ifs with h h'
    · unfold bitAt; congr 2
      · exact Fin.ext (by dsimp only; omega)
      · dsimp only; omega
    · exact absurd (by have := i.isLt; dsimp only; omega) h'
    · rw [overBits_eq, bitOf_byteOf, dif_neg h]
  back_back s c := funext fun j => by
    dsimp only
    split_ifs with h
    · exact bitAt_overBits ..
    · rfl
theorem output_over {P : Params} (h : 32 ≤ P.stream) (s : P.Stream) (u : Output) : output (overBytes s u) = u :=
  funext fun i => by simp [output, word_one _ (i.isLt.trans_le h), overBytes]
theorem challenge_over {P : Params} (h : P.T ≤ 8 * P.stream) (s : P.Stream) (c : Fin P.T → Bool) (j) :
    challenge (overBits s c) j = (c j).toNat := by
  have l : j.val / 8 < P.stream := by have := j.isLt; omega
  rw [← bitAt_overBits s c j l, bitAt, toNat_bitOf, challenge, word_one _ l]
theorem prefix_fill : Prefix := fun L k =>
  ⟨(bytesSwap L k).fill_unif, (bitsSwap L k).fill_unif, fun _ => ⟨output_over, challenge_over⟩⟩
theorem read_law {S A α : Type} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A] (W : Swap S A) {draw : S → α} {read : A → α}
    (h : ∀ s a, draw (W.fill s a) = read a) : (unif S).map draw = (unif A).map read := by
  have := congrArg (PMF.map Prod.fst) (W.exact (φ := fun _ => ()) (read := fun _ => read) (fun _ _ => rfl) h fun _ => rfl)
  rwa [both_fst, PMF.map_comp] at this
theorem coins_of (h : Words) : Coins := fun P hP => by
  obtain ⟨-, -, -, hc, hT, ho, -⟩ := hP
  refine ⟨?_, read_law (bitsSwap _ _) fun s c => funext (challenge_over hT s c),
    (read_law (bytesSwap _ 32) (read := id) (output_over ho)).trans (PMF.map_id _)⟩
  rcases Nat.eq_zero_or_pos P.coin with z | z
  · have := congrArg (PMF.map Prod.fst) (h P.stream (P.draws + P.T) (fun _ => 0) (fun _ => P.coin) (fun _ => by omega)
      fun _ _ _ => .inl (by omega))
    rw [both_fst, PMF.map_comp] at this
    rw [← this]; congr 1; funext s i; simp [coin, z]
  · simpa [coin] using run_law h P.stream 0 P.coin _ ((Nat.le_div_iff_mul_le z).2 (by rw [mul_comm]; exact hc))
end Vrf.Lattice.Streams
