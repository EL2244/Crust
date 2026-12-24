import KeysThatCompose.Derivations.Lines

/-!
# Random sharings, and shuffling a holding

Both parties do one thing with points. They take a pair for each share of a scheme, exchange pairs according to a random
sharing of a bit, and mask every point afresh. When Alice does this, it is the paper's commitment to that bit. When Bob
does it with the bit 0, it is his relay: what he holds becomes a random holding with the same value.
-/

noncomputable section
namespace KeysThatCompose.Derivations
open Complexity

variable {V G X : Type}

/-- The scheme of a disjunction: the shares in `T` add up to the secret. -/
def anyOf (T : Finset V) : Scheme V where
  carrier := {p | ∑ i ∈ T, p.2 i = p.1}
  zero_mem' := Finset.sum_const_zero
  add_mem' hp hq := Finset.sum_add_distrib.trans (congrArg₂ (· + ·) hp hq)
  smul_mem' b _ hp := (Finset.mul_sum ..).symm.trans (congrArg (b * ·) hp)

theorem mem_anyOf {T : Finset V} {s : F2} {c : V → F2} : (s, c) ∈ anyOf T ↔ ∑ i ∈ T, c i = s := .rfl

theorem single_mem_anyOf [DecidableEq V] {T : Finset V} {i : V} (hi : i ∈ T) (s : F2) :
    (s, Pi.single i s) ∈ anyOf T := by
  simp [mem_anyOf, hi]

variable [Finite V] {A : Scheme V} {s : F2} {c : V → F2}

/-! ## Random sharings -/

/-- A uniform sharing of the bit `s`. -/
def share (A : Scheme V) (s : F2) : Law (V → F2) := (unif (V → F2)).cond fun c => (s, c) ∈ A

theorem mem_support_share (h : ∃ c, (s, c) ∈ A) : c ∈ (share A s).support ↔ (s, c) ∈ A := by
  simp [share, Law.mem_support_cond (pr_unif_pos h)]

@[simp] theorem mem_support_share_zero : c ∈ (share A 0).support ↔ (0, c) ∈ A := mem_support_share ⟨0, A.zero_mem⟩

/-- A uniform sharing of `s` is any one sharing of `s` plus a uniform sharing of 0. -/
theorem share_eq_map (h : (s, c) ∈ A) : share A s = (share A 0).map (c + ·) := by
  have shift (z : V → F2) : (s, c + z) ∈ A ↔ (0, z) ∈ A := by simpa using A.add_mem_iff_right (y := (0, z)) h
  conv_lhs => rw [share, ← law_add_left c, law, Law.cond_map]
  simp only [shift, share]

/-- A random sharing of `s` is uniform if adding a sharing of 0 makes no difference to it. -/
theorem eq_share {ν : Law (V → F2)} (mem : ∀ c ∈ ν.support, (s, c) ∈ A)
    (invariant : ∀ z, (0, z) ∈ A → ν.map (· + z) = ν) : ν = share A s :=
  calc ν = (share A 0).bind fun z => ν.map (· + z) :=
        ((Law.bind_congr_support _ fun z hz => invariant z (mem_support_share_zero.1 hz)).trans
          (Law.bind_const ..)).symm
    _ = ν.bind fun c => (share A 0).map (c + ·) := Law.bind_comm ..
    _ = share A s := (ν.bind_congr_support fun c hc => (share_eq_map (mem c hc)).symm).trans (Law.bind_const ..)

/-! ## Shuffling -/

/-- For each share, whether to exchange its two points, and a mask for each of them. -/
abbrev Shuffle (V G : Type) : Type := (V → F2) × (V → F2 → G)

/-- Fresh masks, and exchanges that are a uniform sharing of `s`. -/
def shuffles (A : Scheme V) (mask : V → Law G) (s : F2) : Law (Shuffle V G) :=
  (share A s).prod (Law.pi fun i => (mask i).iid F2)

variable {mask : V → Law G}

theorem mem_support_shuffles {k : Shuffle V G} (h : ∃ c, (s, c) ∈ A) :
    k ∈ (shuffles A mask s).support ↔ (s, k.1) ∈ A ∧ ∀ i j, k.2 i j ∈ (mask i).support := by
  simp [shuffles, mem_support_share h]

variable [Group G] [MulAction G X] {held held' : Holding V X}

def shuffle (k : Shuffle V G) (held : Holding V X) : Holding V X := fun i j => k.2 i j • held i (k.1 i + j)

/-- The pairs after a random shuffle, which adds `s` to their value. -/
def shuffled (A : Scheme V) (mask : V → Law G) (s : F2) (held : Holding V X) : Law (Holding V X) :=
  (shuffles A mask s).map fun k => shuffle k held

theorem shuffled_eq_bind : shuffled A mask s held =
    (share A s).bind fun z => Law.pi fun i => Law.pi fun j => (mask i).map (· • held i (z i + j)) := by
  simp only [Law.pi_map]
  rfl

/-- Earlier masks leave no trace. -/
theorem shuffled_congr (isMask : ∀ i, IsMask (mask i)) (copy : ∀ i j, Masked (mask i) (held i j) (held' i j)) :
    shuffled A mask s held' = shuffled A mask s held := by
  simp only [shuffled_eq_bind, fun i j => (isMask i).remask (copy i j)]

/-- Of earlier exchanges, only the bit that they share leaves a trace. -/
theorem shuffled_exchanged (isMask : ∀ i, IsMask (mask i)) (hc : (s, c) ∈ A)
    (copy : ∀ i j, Masked (mask i) (held i (c i + j)) (held' i j)) :
    shuffled A mask 0 held' = shuffled A mask s held := by
  rw [shuffled_congr isMask copy, shuffled_eq_bind, shuffled_eq_bind, share_eq_map hc, Law.map_bind]
  simp only [Pi.add_apply, add_assoc]

/-- **Hiding.** If a sharing of 1 is supported on pairs whose two points are copies of each other, then the bit is
perfectly hidden. -/
theorem shuffled_eq_of_hiding (isMask : ∀ i, IsMask (mask i)) (hc : (1, c) ∈ A)
    (alike : ∀ i, c i = 1 → Masked (mask i) (held i 0) (held i 1)) (s : F2) :
    shuffled A mask s held = shuffled A mask 0 held := by
  rcases F2.eq_zero_or_one s with rfl | rfl
  · rfl
  refine (shuffled_exchanged isMask hc fun i j => ?_).symm
  rcases F2.eq_zero_or_one (c i) with h | h
  · simpa only [h, zero_add] using (isMask i).masked_self _
  rw [h]
  rcases F2.eq_zero_or_one j with rfl | rfl
  exacts [((isMask i).masked_iff (alike i h)).2 ((isMask i).masked_self _), alike i h]

/-! ## Random holdings of a line -/

namespace Line
variable (A : Line V G) (x : X)

abbrev masks (i : V) : Law G := (A.label i).mask

/-- The two sides of each literal, unmasked and in order. -/
def sides : Holding V X := fun i j => (A.label i).side j • x

/-- A random holding of the line with value `s`. -/
def holding (s : F2) : Law (Holding V X) := shuffled A.scheme A.masks s (A.sides x)

variable {A x}

/-- **The relay.** Whoever holds a line can make a random holding with the same value, without knowing that value. -/
theorem HeldBy.relay (h : A.HeldBy x held s) (isMask : ∀ i, IsMask (A.masks i)) :
    shuffled A.scheme A.masks 0 held = A.holding x s :=
  let ⟨_, hc, copy⟩ := h
  shuffled_exchanged isMask hc copy

end Line
end KeysThatCompose.Derivations
