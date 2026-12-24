import ShannonKEM.Hashing.Dependence
import ShannonKEM.Quantum.Programs.Basic
import Shared.Probability.Basic
/-!
# Rerouting a hash chain from the middle

Add an offset to the hash value at one level of the chain of a point, and move the later values to
the new links. The chain now ends at a new sum, so the point has a new stream. Doing this twice gives
the old hash function back, and therefore a uniform function stays uniform. The only change that can
be found without knowing the later links of one of the two chains is at that one level.
-/
noncomputable section
namespace ShannonKEM.KEM.Chain
open Classical Params
variable {P : Params} (seed : Seed) (x : P.Point)

/-- One block of hash output. -/
abbrev Block : Type := Bits (Fin 1088)

theorem add_add_cancel {ι : Type} (a b : Bits ι) : a + b + b = a := by
  rw [add_assoc, ZModModule.add_self, add_zero]

theorem piece_apply {start : ℕ} (h : start ≤ 208) (a : Block) (i : Fin 256) :
    piece start a i = if i.1 < 208 then a ⟨start + i, by omega⟩ else 0 := by
  rw [piece, bitAt_of_lt]

theorem piece_add {start : ℕ} (h : start ≤ 208) (a b : Block) :
    piece start (a + b) = piece start a + piece start b := by
  funext i
  simp only [Pi.add_apply, piece_apply h]
  split_ifs <;> rfl

theorem piece_zero {start : ℕ} (h : start ≤ 208) : piece start 0 = 0 := by
  rw [← ZModModule.add_self (0 : Block), piece_add h, ZModModule.add_self]

/-- The two functions differ only in the chain and the streams of the point `x`. -/
def SameOff (H H' : P.Hash) : Prop :=
  ∀ q, ¬ (pointOf q = x ∧ (useOf q = 5 ∨ useOf q = 6)) → H q = H' q

/-- The input that the chain hashes at level `j`. -/
def cell (H : P.Hash) (j : ℕ) : Bits P.HashInput := hashInput 6 j seed (link H seed x j) x

/-- The inputs from which the stream of `x` is read. -/
def InStream (H : P.Hash) (q : Bits P.HashInput) : Prop :=
  pointOf q = x ∧ useOf q = 5 ∧ linkOf q = chainSum H seed x

/-- The input whose hash value is the last 1088 bits of the tag. -/
def tagInput (H : P.Hash) : Bits P.HashInput := hashInput 5 1 seed (chainSum H seed x) x

variable (i : ℕ) (Δ : Block)

/-- What is added to the value at level `j`. Above level `i` only the link changes. -/
def offset (j : ℕ) : Block :=
  if j < i then 0 else if j = i then Δ else fun p => if p.1 < 208 then Δ p else 0

/-- What is added to link `j`. -/
def drift (j : ℕ) : Bits (Fin 256) := if j ≤ i then 0 else piece 0 Δ

theorem link_offset (j : ℕ) : piece 0 (offset i Δ j) = drift i Δ (j + 1) := by
  unfold offset drift
  split_ifs <;> try omega
  · exact piece_zero (by omega)
  · rfl
  · funext p
    simp only [piece_apply (Nat.zero_le _), zero_add]
    split_ifs <;> rfl

theorem share_offset (j : ℕ) : piece 208 (offset i Δ j) = if j = i then piece 208 Δ else 0 := by
  unfold offset
  split_ifs <;> try omega
  · exact piece_zero le_rfl
  · rfl
  · funext p
    simp [piece_apply le_rfl]

/-- At each level, exchange the values at the old and the new link, and add the offset to both. -/
def reroute (H : P.Hash) : P.Hash := fun q =>
  if blockOf q < P.κ ∧ q = hashInput 6 (blockOf q) seed (linkOf q) x ∧
    (linkOf q = link H seed x (blockOf q) ∨
      linkOf q = link H seed x (blockOf q) + drift i Δ (blockOf q))
  then H (hashInput 6 (blockOf q) seed (linkOf q + drift i Δ (blockOf q)) x) + offset i Δ (blockOf q)
  else H q

/-- Add a block to the end of the tag of `x`. -/
def retag (g : Block) (H : P.Hash) : P.Hash := fun q => if q = tagInput seed x H then H q + g else H q

variable {seed x i Δ} {H : P.Hash} {g : Block}

theorem agree_retag : Agree 6 (retag seed x g H) H := fun q hq =>
  ite_eq_right fun h => by simp [h, tagInput] at hq

theorem tagInput_retag : tagInput seed x (retag seed x g H) = tagInput seed x H := by
  rw [tagInput, chainSum_congr agree_retag, tagInput]

theorem retag_retag : retag seed x g (retag seed x g H) = H := by
  funext q
  rw [retag, tagInput_retag, retag]
  split_ifs
  exacts [add_add_cancel .., rfl]

variable (short : P.κ ≤ 2 ^ 13)
include short

theorem blockOf_level {j : ℕ} (h : j < P.κ) (v) : blockOf (hashInput 6 j seed v x) = j :=
  blockOf_hashInput (by decide) (by omega)

theorem link_reroute : ∀ j ≤ P.κ, link (reroute seed x i Δ H) seed x j = link H seed x j + drift i Δ j
  | 0, _ => by simp [link, drift]
  | j + 1, h => by
    rw [link, link_reroute j (by omega), reroute, blockOf_level short h, linkOf_hashInput,
      ite_eq_left ⟨h, rfl, .inr rfl⟩, add_add_cancel, piece_add (by omega), link_offset, link]

theorem chainSum_reroute (hi : i < P.κ) :
    chainSum (reroute seed x i Δ H) seed x = chainSum H seed x + piece 208 Δ := by
  have : piece 208 Δ = ∑ j ∈ Finset.range P.κ, piece 208 (offset i Δ j) := by
    simp [share_offset, hi]
  rw [this, chainSum, chainSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j h => ?_
  replace h := Finset.mem_range.1 h
  rw [link_reroute short j h.le, reroute, blockOf_level short h, linkOf_hashInput,
    ite_eq_left ⟨h, rfl, .inr rfl⟩, add_add_cancel, piece_add le_rfl]

theorem reroute_reroute : reroute seed x i Δ (reroute seed x i Δ H) = H := by
  funext q
  by_cases level : blockOf q < P.κ ∧ q = hashInput 6 (blockOf q) seed (linkOf q) x
  · obtain ⟨j, v, h, rfl⟩ : ∃ j v, j < P.κ ∧ q = hashInput 6 j seed v x := ⟨_, _, level⟩
    rw [reroute, blockOf_level short h, link_reroute short j h.le, add_add_cancel]
    simp only [reroute, blockOf_level short h, linkOf_hashInput, h, true_and, add_add_cancel]
    by_cases moved : v = link H seed x j + drift i Δ j ∨ v = link H seed x j
    · rw [ite_eq_left moved, ite_eq_left (moved.imp (fun e => by rw [e, add_add_cancel]) fun e => by rw [e]),
        add_add_cancel]
    · rw [ite_eq_right moved, ite_eq_right (moved ·.symm)]
  · rw [reroute, ite_eq_right fun h => level ⟨h.1, h.2.1⟩, reroute, ite_eq_right fun h => level ⟨h.1, h.2.1⟩]

omit short

variable (P) in
/-- The choices that make a neighbor: a level, an offset, and a block that is added to the new tag. -/
abbrev Move : Type := Fin P.κ × Block × Block

variable (seed x) in
def neighbor (ω : Move P) (H : P.Hash) : P.Hash := retag seed x ω.2.2 (reroute seed x ω.1 ω.2.1 H)

variable (seed x) in
/-- The input carries a link or the sum of the chain, shifted by the offset `Δ`. -/
def Guesses (H : P.Hash) (Δ : Block) (q : Bits P.HashInput) : Prop :=
  pointOf q = x ∧ (linkOf q = link H seed x (blockOf q) + piece 0 Δ ∨
    linkOf q = chainSum H seed x + piece 208 Δ)

variable {ω : Move P} {q : Bits P.HashInput}

theorem sameOff_neighbor : SameOff x H (neighbor seed x ω H) := fun q h => by
  rw [neighbor, retag, ite_eq_right fun e => h (by simp [e, tagInput]), reroute,
    ite_eq_right fun e => h (by rw [e.2.1]; simp)]

include short

/-- A neighbor of a uniform function is uniform. -/
theorem ex_neighbor (ω : Move P) (φ : P.Hash → ℝ) :
    (unif P.Hash).ex (fun H => φ (neighbor seed x ω H)) = (unif P.Hash).ex φ :=
  ex_unif_equiv ⟨neighbor seed x ω, fun H => reroute seed x ω.1 ω.2.1 (retag seed x ω.2.2 H),
    fun _ => by simp only [neighbor, retag_retag, reroute_reroute short],
    fun _ => by simp only [neighbor, retag_retag, reroute_reroute short]⟩ φ

theorem cell_neighbor : cell seed x (neighbor seed x ω H) ω.1 = cell seed x H ω.1 := by
  rw [cell, neighbor, link_congr agree_retag, link_reroute short _ ω.1.2.le, drift, ite_eq_left le_rfl,
    add_zero, cell]

/-- Seen from the neighbor, the old stream is hidden by the offset. -/
theorem guesses_of_inStream (h : InStream seed x H q) :
    Guesses seed x (neighbor seed x ω H) ω.2.1 q :=
  ⟨h.1, .inr (by
    rw [neighbor, chainSum_congr agree_retag, chainSum_reroute short ω.1.2, add_add_cancel, h.2.2])⟩

/-- So are the old cells above the chosen level. -/
theorem guesses_cell {j : Fin P.κ} (h : ω.1.1 < j) :
    Guesses seed x (neighbor seed x ω H) ω.2.1 (cell seed x H j) :=
  ⟨rfl, .inl (by
    rw [cell, blockOf_level short j.2, neighbor, link_congr agree_retag, link_reroute short _ j.2.le,
      drift, ite_eq_right (by omega), add_add_cancel, linkOf_hashInput])⟩

/-- Where a function and its neighbor differ. -/
theorem of_neighbor_ne (h : neighbor seed x ω H q ≠ H q) : q = cell seed x H ω.1 ∨
    Guesses seed x H ω.2.1 q ∨ Guesses seed x (neighbor seed x ω H) ω.2.1 q := by
  by_cases tag : q = tagInput seed x (reroute seed x ω.1 ω.2.1 H)
  · exact .inr (.inl (tag ▸ ⟨rfl, .inr (chainSum_reroute short ω.1.2)⟩))
  rw [neighbor, retag, ite_eq_right tag, reroute] at h
  split_ifs at h with moved
  swap
  · exact (h rfl).elim
  obtain ⟨level, eq, near⟩ := moved
  rcases lt_trichotomy (blockOf q) ω.1 with below | same | above
  · rw [drift, ite_eq_left below.le, offset, ite_eq_left below, add_zero, add_zero, ← eq] at h
    exact (h rfl).elim
  · rw [drift, ite_eq_left same.le, add_zero, or_self] at near
    exact .inl (by rw [cell, ← same, ← near, ← eq])
  · rw [drift, ite_eq_right (by omega)] at near
    rcases near with old | new
    · have := guesses_cell short (seed := seed) (x := x) (H := H) (j := ⟨_, level⟩) above
      simp only [cell, ← old, ← eq] at this
      exact .inr (.inr this)
    · exact .inr (.inl ⟨congrArg pointOf eq, .inl new⟩)

end ShannonKEM.KEM.Chain
