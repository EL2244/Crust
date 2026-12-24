import OneHardCode.Hinting.PublicIndex

/-!
# Hiding a part of the point from the decryptor (Section 13.6)

Now the claim is `φ (Ψ y j) = e`, and the encryptor chooses `j`. The simulator does not depend on `j`.

The recursion halves the degree in `j`. A copy writes `j` as a sum of two random points, and encrypts under the claims about
*both* halves. If the whole claim is true, exactly one of the two opens, and it depends on one random summand. If it is false,
then with probability one half both are dummies. A random bit of the hidden key serves as the key bit, and the copies are sealed
as before. The paper gives each copy a whole key instead, which masks the other copies.
-/

noncomputable section
namespace OneHardCode.Hinting
open Complexity Fintype

variable {𝒦 𝔽 Var T U X Q V L : Type} [Fintype 𝒦] [Field 𝔽] [Fintype 𝔽] [Module F2 𝔽] [Fintype Var]
  [AddCommGroup V] [Module F2 V] [Finite V] [AddCommGroup L] [Module F2 L] {φ : 𝔽 →+ F2} {a c d w z : ℕ} {ε : ℝ}

/-- A lock for all polynomials of degree `d` in the input and `a` in a hidden index. Two of its ciphertexts make the paper's
**first tool** (`EncryptsIf.twoOutcomes`). -/
inductive Lock (φ : 𝔽 →+ F2) (Var V L : Type) [AddCommGroup V] [AddCommGroup L] [Module F2 L] (d a w z : ℕ) (ε : ℝ) : Prop
  | intro (T U X Q : Type) [AddCommGroup T] [Module F2 T] [Finite T] [AddCommGroup U] [Module F2 U] [Finite U]
    [Fintype X] [Fintype Q] (D : Decrypt T U X (Q → 𝔽) V L) (point : (Var → 𝔽) × U → Q → (Var → 𝔽) × (Var → 𝔽)) (dummy : Law T)
    (sized : Sized D w z) (few : card Q ≤ w) (linear : Affine point)
    (secure : ∀ Ψ : (Var → 𝔽) → (Var → 𝔽) → 𝔽, (∀ j, Poly d fun y => Ψ y j) → (∀ y, Poly a fun j => Ψ y j) →
      ∃ sim : (Var → 𝔽) → Law (Run T U X V L),
        (∀ y, ∀ r ∈ (sim y).support, r.Valid D fun q => Ψ (point (y, r.u) q).1 (point (y, r.u) q).2) ∧
        ∀ j, EncryptsIf ε (fun y => φ (Ψ y j)) sim fun _ => dummy)

/-- If the polynomial does not depend on the index, there is nothing to hide. -/
theorem PublicLock.lock (h : PublicLock φ Var V L d w z ε) : Lock φ Var V L d 0 w z ε := by
  obtain ⟨T, U, X, Q, D, point, seen, dummy, sized, few, linear, secure⟩ := h
  refine ⟨T, U, X, Q, D, fun p q => (point p q, 0), dummy, sized, few, by affine, fun Ψ input index => ?_⟩
  obtain ⟨sim, valid, -, hides⟩ := secure _ (input 0)
  refine ⟨sim, valid, fun j e f Y hf => ((hides e f Y hf).map fun _ p => p.2).congr fun y => ?_⟩
  simp only [(index y).eq_const rfl j 0]
  split_ifs
  exacts [rfl, seen.prod_map_snd dummy]

namespace Lock

/-! ## One copy

The hidden key of a copy is `(bit, s, b, u)`: its key bit, the half that opens, that half's summand, and the inner hidden key. -/

section
variable (ω : F2 → 𝔽 → 𝔽) {point : (Var → 𝔽) × U → Q → (Var → 𝔽) × (Var → 𝔽)} {D : Decrypt T U X (Q → 𝔽) V L}

/-- For each inner query, a copy asks for a line through its summand `b`. -/
def queries (point : (Var → 𝔽) × U → Q → (Var → 𝔽) × (Var → 𝔽)) (y : Var → 𝔽) (key : F2 × F2 × (Var → 𝔽) × U) (q : F2 × 𝔽 × Q) :
    (Var → 𝔽) × (Var → 𝔽) :=
  let inner := point (y, key.2.2.2) q.2.2
  (inner.1, mix q.1 q.2.1 key.2.2.1 inner.2)

/-- Decrypt the ciphertext of the half `s`. The values of that half are weighted sums along the lines. -/
def decrypt (D : Decrypt T U X (Q → 𝔽) V L) : Decrypt (F2 → T) (F2 × F2 × (Var → 𝔽) × U) X (F2 × 𝔽 × Q → 𝔽) V L := fun p =>
  let s := p.2.1.2.1
  D (p.1 s, p.2.1.2.2.2, p.2.2.1, fun q => ∑ θ, ω s θ * p.2.2.2 (s, θ, q))

/-- The simulator for one copy draws a half and a summand, and so does not depend on the index. -/
def copySim (sim : F2 → (Var → 𝔽) → (Var → 𝔽) → Law (Run T U X V L)) (dummy : Law T) (y : Var → 𝔽) :
    Law (Run (F2 → T) (F2 × F2 × (Var → 𝔽) × U) X V L) :=
  (unif F2).bind fun s => (unif _).bind fun b => (unif F2).bind fun bit =>
    (dummy.iid F2).bind fun t => (sim s b y).map fun r => r.inSlot t s (bit, s, b, r.u)

variable [AddCommGroup T] [AddCommGroup U]

theorem affine_queries (linear : Affine point) (q : F2 × 𝔽 × Q) :
    Affine fun p : (Var → 𝔽) × F2 × F2 × (Var → 𝔽) × U => queries point p.1 p.2 q :=
  .pair (by affine) (affineIn_mix _ _ (by affine) (by affine))

theorem sized_decrypt [Module F2 T] [Finite T] [Module F2 U] [Finite U] [Fintype X] [Fintype Q] (h : Setting 𝒦 𝔽 Var c ε)
    (sized : Sized D w z) (few : card Q ≤ w) (pos : 0 < w) (le : w ≤ z) :
    Sized (decrypt (Var := Var) ω D) (c ^ 3 * w) (c ^ 3 * z) ∧ card (F2 × 𝔽 × Q) ≤ c ^ 3 * w := by
  obtain ⟨hU, hX, hT, gates⟩ := sized
  have hw := room h.large w
  have hz := room h.large z
  have count : card (F2 × 𝔽 × Q) ≤ 2 * (c * w) := by simpa using Nat.mul_le_mul h.field few
  have := h.point.trans (Nat.le_mul_of_pos_right c pos)
  refine ⟨⟨by simp only [dim_prod, dim_F2]; omega, by omega, by simp only [dim_fun, ZMod.card]; omega, ?_⟩, by omega⟩
  have answers := ands_select (fun s (p : (F2 → T) × (F2 × 𝔽 × Q → 𝔽)) => (p.1 s, fun q => ∑ θ, ω s θ * p.2 (s, θ, q)))
    (fun p : (F2 → T) × (F2 × F2 × (Var → 𝔽) × U) × (X → F2) × (F2 × 𝔽 × Q → 𝔽) => p.2.1.2.1) fun p => (p.1, p.2.2.2)
  have all := answers.share (gates.pre fun p => (p.2.1, p.1.2.1.2.2.2, p.1.2.2.1, p.2.2))
  refine all.mono ?_
  have := Nat.mul_le_mul (count.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left c le))) h.bits
  simp only [dim_prod, dim_fun, ZMod.card]
  linarith [hz.1, hz.2.1, hz.2.2, Nat.zero_le z]

variable {ω} {Ψ : (Var → 𝔽) → (Var → 𝔽) → 𝔽} {sim : F2 → (Var → 𝔽) → (Var → 𝔽) → Law (Run T U X V L)} {dummy : Law T}

theorem copySim_valid (valid : ∀ s b y, ∀ r ∈ (sim s b y).support,
      r.Valid D fun q => half ω (Ψ (point (y, r.u) q).1) s b (point (y, r.u) q).2) (y : Var → 𝔽) :
    ∀ r ∈ (copySim sim dummy y).support, r.Valid (decrypt ω D) fun q => Ψ (queries point y r.u q).1 (queries point y r.u q).2 :=
  always_bind fun s _ => always_bind fun b _ => always_bind fun _ _ => always_bind fun t _ =>
    always_map fun r mem => (valid s b y r mem).inSlot t s fun _ => rfl

/-- **One copy is weakly sound.** Let `c` be the error in the guess `δ` at the first half. Under a true claim, just the half
`s = c` opens, and its summand is uniform. Under a false claim, both halves are dummies if `c = 1`. -/
theorem copy_weaklySound (splits : Splits Var a ω) {ε' : ℝ} (le : 2 * ε ≤ ε')
    (inner : ∀ s b j, EncryptsIf ε (fun y => φ (half ω (Ψ y) s b j)) (sim s b) fun _ => dummy)
    (j : Var → 𝔽) (e : F2) (f : F2 × F2 × (Var → 𝔽) × U → V) (Y : X → L) (hf : Affine f) :
    ∃ μ, WeaklySound ε' (fun y => φ (Ψ y j) = e)
      (fun y => (copySim sim dummy y).map fun r => (((0 : F2), r.ideal f Y), r.u.1)) (.pure 0) μ := by
  refine ⟨fun y => (unif F2).bind fun c => (unif _).bind fun v => (unif F2).bind fun bit =>
    (Law.pi fun s => if c = if φ (Ψ y j) = e then s else 0 then
      (sim s (v + s • j) y).map fun r => r.ideal (fun u => f (bit, s, v + s • j, u)) Y
    else dummy).map fun t => (((0 : F2), t), bit),
    ?oblivious, fun y holds => ?complete, fun y fails => ⟨_, rfl, fun d => ?sound⟩, fun y => by rearrange⟩
  case oblivious =>
    have real := Oblivious.bind (unif (Var → 𝔽)) fun v _ => .bind (unif F2) fun δ _ => .bind (unif F2) fun bit _ =>
      (Oblivious.pi fun s : F2 => inner s (v + s • j) (j + (v + s • j)) (δ + s * (e + 1)) (fun u => f (bit, s, v + s • j, u)) Y
        (AffineIn.map (by affine) hf)).map fun _ t => (((0 : F2), t), bit)
    refine (real.congr fun y => ?_).mono (by simpa using le)
    refine (Law.bind_congr _ fun v => (bind_shift (φ (half ω (Ψ y) 0 v (j + v))) _).symm).trans ((Law.bind_comm _ _ _).trans ?_)
    simp only [splits.claim_iff]
  case complete =>
    simp only [ite_eq_left holds, pi_one_slot, copySim, Law.bind_map]
    refine Law.bind_congr _ fun s => Eq.trans ?_ (bind_shift (s • j) _)
    rfl
  case sound =>
    simp only [ite_eq_right fails, one_ne_zero, ite_false, Law.bind_map]
    exact Law.bind_congr _ fun v => bind_shift d fun bit => (Law.pi fun _ : F2 => dummy).map fun t => (((0 : F2), t), bit)

end

/-! ## The recursion -/

/-- **Doubling the degree in the index:** seal many copies, each of which uses the inner lock on both halves. -/
theorem double (h : Setting 𝒦 𝔽 Var c ε) (large : 2 * a + 1 < card 𝔽) (pos : 0 < w) (le : w ≤ z) (hV : dim V ≤ z)
    (inner : Lock φ Var V L d a w z (z * ε)) :
    Lock φ Var V L d (2 * a + 1) (c ^ 3 * (c ^ 3 * w)) (c ^ 3 * (c ^ 3 * z)) ((c ^ 3 * (c ^ 3 * z) : ℕ) * ε) := by
  obtain ⟨ω, splits⟩ := exists_splits Var large
  obtain ⟨T, U, X, Q, D, point, dummy, sized, few, linear, secure⟩ := inner
  obtain ⟨sized, few⟩ := sized_decrypt ω h sized few pos le
  have grows : 2 * z ≤ c ^ 3 * z := by have := room h.large z; omega
  have twice : 2 * (z * ε) ≤ (c ^ 3 * z : ℕ) * ε :=
    (mul_assoc ..).symm.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast grows) h.nonneg)
  obtain ⟨T', _, _, C, sized, error⟩ := h.seal (fun p => p.1.1) sized (by affine) (by omega) (by omega)
  refine ⟨T', _, _, _, sealedDecrypt C (decrypt ω D) fun p => p.1.1, fun p q => queries point p.1 (p.2 q.1) q.2, C.dummy, sized,
    h.card_copies few, affine_copies (affine_queries linear), fun Ψ input index => ?_⟩
  choose sim valid inner using fun s b => secure (fun y => half ω (Ψ y) s b)
    (fun j => .sum _ fun θ => (input _).const_smul (ω s θ)) fun y => splits.degree _ (index y) s b
  let side (y u q) := Ψ (queries point y u q).1 (queries point y u q).2
  refine ⟨fun y => sealedSim C (fun p => p.1.1) (copySim sim dummy y) (side y),
    fun y => sealedSim_valid C _ (copySim_valid valid y), fun j e f Y hf => ?_⟩
  have sealed := amplify C (fun p => p.1.1) (side := side) (fun _ => (0 : F2)) (copy_weaklySound splits twice inner j e) f Y hf
  refine ((sealed.mono error).map fun _ p => p.2).congr fun y => ?_
  dsimp only
  split_ifs
  exacts [rfl, Law.prod_map_snd _ _]

end Lock

/-- **Lemma 13.10.** The lock for the degree `2 ^ i - 1` has hidden keys, and a number of queries, of size `c ^ O(i)`. -/
theorem Setting.lock [Finite L] {m i : ℕ} (h : Setting 𝒦 𝔽 Var c ε) (φ : 𝔽 →+ F2) (pos : 0 < m) (hL : dim L ≤ m) (hV : dim V ≤ m)
    (large : 2 ^ i ≤ card 𝔽) :
    Lock φ Var V L (2 ^ i - 1) (2 ^ i - 1) (c ^ (12 * i)) (c ^ (12 * i) * m) ((c ^ (12 * i) * m : ℕ) * ε) := by
  suffices ∀ k ≤ i,
      Lock φ Var V L (2 ^ i - 1) (2 ^ k - 1) (c ^ (6 * (i + k))) (c ^ (6 * (i + k)) * m) ((c ^ (6 * (i + k)) * m : ℕ) * ε) by
    simpa only [show 6 * (i + i) = 12 * i by omega] using this i le_rfl
  intro k le
  induction k with
  | zero => exact (h.publicLock φ pos hL i large V hV).lock
  | succ k ih =>
    have one := k.two_pow_pos
    have := Nat.pow_le_pow_right two_pos le
    have hc : 0 < c := by have := h.large; omega
    have next := (ih (by omega)).double h (by omega) (by positivity) (Nat.le_mul_of_pos_right _ pos)
      (hV.trans (Nat.le_mul_of_pos_left _ (by positivity)))
    rwa [show 2 * (2 ^ k - 1) + 1 = 2 ^ (k + 1) - 1 by omega,
      show c ^ 3 * (c ^ 3 * c ^ (6 * (i + k))) = c ^ (6 * (i + (k + 1))) by ring,
      show c ^ 3 * (c ^ 3 * (c ^ (6 * (i + k)) * m)) = c ^ (6 * (i + (k + 1))) * m by ring] at next

end OneHardCode.Hinting
