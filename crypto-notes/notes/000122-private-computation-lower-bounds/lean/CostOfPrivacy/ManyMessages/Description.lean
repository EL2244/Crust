import CostOfPrivacy.Counting.Compression
import CostOfPrivacy.ManyMessages.CommonEncoding

/-!
# Flipped messages describe the function (Step 2 of Lemma 11.3)

We store the referee's outputs on the tuples that differ from the common encoding `v` in `τ` of the short messages.
For an input `x` that is encoded by `v`, we write down what each party with short messages would have sent if one of
its bits were flipped. This gives the value of `f` on every input that is `τ` flips away from `x`.

Throughout, `J` is the set of parties with short messages, and party `i` of them sends at most `ℓ i` bits.
-/

noncomputable section

namespace CostOfPrivacy.ManyMessages

open Finset

variable {k n τ : ℕ} {J : Finset (Fin k)} {ℓ : Fin k → ℕ}

/-- A choice of `τ` parties in `J`, and of one input bit of each. -/
abbrev Flip (n τ : ℕ) (J : Finset (Fin k)) := Σ T : J.powersetCard τ, T.1 → Fin n

/-- The indicator vector of the chosen bits. -/
def mask (I : Flip n τ J) : Inputs k n := fun i => if h : i ∈ I.1.1 then Pi.single (I.2 ⟨i, h⟩) 1 else 0

theorem card_flip : Fintype.card (Flip n τ J) = (#J).choose τ * n ^ τ := by
  rw [Fintype.card_sigma, sum_congr rfl (g := fun _ => n ^ τ) fun T _ => by simp [(mem_powersetCard.1 T.2).2]]
  simp

theorem mask_injective : Function.Injective (mask : Flip n τ J → Inputs k n) := by
  have chosen (I : Flip n τ J) (i j) : mask I i j ≠ 0 ↔ ∃ h : i ∈ I.1.1, j = I.2 ⟨i, h⟩ := by
    by_cases h : i ∈ I.1.1 <;> simp [mask, h, Pi.single_apply]
  have same {I I' : Flip n τ J} (e : mask I = mask I') (i : I.1.1) : ∃ h : i.1 ∈ I'.1.1, I.2 i = I'.2 ⟨i, h⟩ :=
    (chosen I' _ _).1 (e ▸ (chosen I _ _).2 ⟨i.2, rfl⟩)
  rintro ⟨T, p⟩ ⟨T', p'⟩ e
  obtain rfl : T = T' := Subtype.ext (Subset.antisymm (fun i h => (same e ⟨i, h⟩).1) fun i h => (same e.symm ⟨i, h⟩).1)
  exact congrArg _ (funext fun i => (same e i).2)

/-- Any set has a large subset whose points have disjoint neighbourhoods: a maximal such subset will do. -/
theorem exists_far_apart {G ι : Type} [AddCommGroup G] [Fintype ι] [Nonempty ι] (e : ι → G) (U₀ : Finset G) :
    ∃ U ⊆ U₀, (∀ x ∈ U, ∀ y ∈ U, ∀ I I', x + e I = y + e I' → x = y) ∧ #U₀ ≤ #U * Fintype.card ι ^ 2 := by
  classical
  obtain ⟨U, hU, maximal⟩ := exists_max_image
    {U ∈ U₀.powerset | ∀ x ∈ U, ∀ y ∈ U, ∀ I I', x + e I = y + e I' → x = y} card ⟨∅, by simp⟩
  simp only [mem_filter, mem_powerset] at hU maximal
  have near (x) (hx : x ∈ U₀) : ∃ y ∈ U, ∃ I I', x + e I = y + e I' := by
    by_contra! far
    have new : x ∉ U := fun h => ‹Nonempty ι›.elim fun I => far x h I I rfl
    have := maximal (insert x U) ⟨insert_subset hx hU.1, by
      simp only [forall_mem_insert]
      exact ⟨⟨fun _ _ _ => trivial, fun y hy I I' h => (far y hy I I' h).elim⟩,
        fun y hy => ⟨fun I I' h => (far y hy I' I h.symm).elim, hU.2 y hy⟩⟩⟩
    rw [card_insert_of_notMem new] at this
    omega
  refine ⟨U, hU.1, hU.2, ?_⟩
  calc #U₀ ≤ #((U ×ˢ (univ : Finset (ι × ι))).image fun p => p.1 + e p.2.2 - e p.2.1) := card_le_card fun x hx =>
        let ⟨y, hy, I, I', h⟩ := near x hx
        mem_image.2 ⟨(y, I, I'), mem_product.2 ⟨hy, mem_univ _⟩, sub_eq_of_eq_add h.symm⟩
    _ ≤ _ := card_image_le.trans_eq (by rw [card_product, card_univ, Fintype.card_prod, sq])

/-- The stored cells of the referee's table: `τ` parties in `J`, and a message for each. -/
abbrev Cell (τ : ℕ) (J : Finset (Fin k)) (ℓ : Fin k → ℕ) := Σ T : J.powersetCard τ, ∀ i : T.1, Str (ℓ i)

/-- An input, with the message of each party in `J` for each bit that it might have flipped. -/
abbrev Centre (n : ℕ) (J : Finset (Fin k)) (ℓ : Fin k → ℕ) := Inputs k n × ∀ i : J, Fin n → Str (ℓ i)

/-- A description consists of the store and a set of centres. -/
abbrev Description (n τ : ℕ) (J : Finset (Fin k)) (ℓ : Fin k → ℕ) := (Cell τ J ℓ → Bit) × Finset (Centre n J ℓ)

/-- The cell that the referee reads when the bits `I` of a centre are flipped. -/
def cell (c : Centre n J ℓ) (I : Flip n τ J) : Cell τ J ℓ :=
  ⟨I.1, fun i => c.2 ⟨i, (mem_powersetCard.1 I.1.2).1 i.2⟩ (I.2 i)⟩

/-- The decoder looks up every flip of every centre in the store. -/
def decode (d : Description n τ J ℓ) : Table (Inputs k n) :=
  fun y b => ∃ c ∈ d.2, ∃ I, c.1 + mask I = y ∧ d.1 (cell c I) = b

/-- The number of bits in a centre. -/
def centreBits (n : ℕ) (J : Finset (Fin k)) (ℓ : Fin k → ℕ) : ℕ := k * n + n * ∑ i ∈ J, ℓ i

theorem isCode_description :
    IsCode fun d : Description n τ J ℓ => Fintype.card (Cell τ J ℓ) + (1 + #d.2 * (centreBits n J ℓ + 1)) := by
  have store : Nat.card (Cell τ J ℓ → Bit) ≤ 2 ^ Fintype.card (Cell τ J ℓ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]
  have centre : Nat.card (Centre n J ℓ) ≤ 2 ^ centreBits n J ℓ := by
    have table (a b : ℕ) : Fintype.card (Inputs a b) = 2 ^ (a * b) := by rw [card_inputs, pow_mul']
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, table, Fintype.card_pi, centreBits, pow_add, mul_sum,
      ← prod_pow_eq_pow_sum, ← prod_coe_sort J, prod_congr rfl fun (i : J) _ => table n (ℓ i)]
  exact ((isCode_bits store).prod (isCode_bits centre).finset_const :)

/-- Inputs that share an encoding and are far apart give a description, with one entry for each flip of each. -/
theorem exists_description {π : PSM k n} {f : Fn k n} {ρ : ℝ} (short : ∀ i ∈ J, Nat.card (π.Msg i) ≤ 2 ^ ℓ i)
    (v : ∀ i, π.Msg i) (U : Finset (Inputs k n))
    (far : ∀ x ∈ U, ∀ y ∈ U, ∀ I I' : Flip n τ J, x + mask I = y + mask I' → x = y)
    (common : ∀ x ∈ U, ∃ r, encode π x r = v ∧
      #(mistakes π f (fun I : Flip n τ J => x + mask I) r) ≤ ρ * Fintype.card (Flip n τ J)) :
    ∃ d : Description n τ J ℓ, #d.2 ≤ #U ∧ #(filled (decode d)) = #U * Fintype.card (Flip n τ J) ∧
      #(wrong (decode d) f) ≤ ρ * #(filled (decode d)) := by
  classical
  have := π.rand.nonempty
  choose! r encodes few using common
  have writing (i) : ∃ (write : π.Msg i → Str (ℓ i)) (read : Str (ℓ i) → π.Msg i), i ∈ J → ∀ m, read (write m) = m := by
    by_cases h : i ∈ J
    · have := Fintype.ofFinite (π.Msg i)
      have : Nonempty (π.Msg i) := ⟨v i⟩
      obtain ⟨w⟩ := Function.Embedding.nonempty_of_card_le (α := π.Msg i) (β := Str (ℓ i))
        (by rw [card_str, ← Nat.card_eq_fintype_card]; exact short i h)
      exact ⟨w, Function.invFun w, fun _ => Function.leftInverse_invFun w.injective⟩
    · exact ⟨fun _ => 0, fun _ => v i, (absurd · h)⟩
  choose write read read_write using writing
  let store (a : Cell τ J ℓ) : Bit := π.dec fun i => if h : i ∈ a.1.1 then read i (a.2 ⟨i, h⟩) else v i
  let centre (x : Inputs k n) : Centre n J ℓ := (x, fun i j => write i (π.enc i (x i + Pi.single j 1) (r x)))
  -- The parties whose bits are not flipped send their parts of `v`, so the store has the referee's answer.
  have lookup (x) (hx : x ∈ U) (I) : store (cell (centre x) I) = π.dec (encode π (x + mask I) (r x)) := by
    refine congrArg π.dec (funext fun i => ?_)
    by_cases h : i ∈ I.1.1
    · refine (dite_eq_left h).trans <| (read_write i ((mem_powersetCard.1 I.1.2).1 h) _).trans ?_
      rw [encode, Pi.add_apply, mask, dite_eq_left h]; rfl
    · exact (dite_eq_right h).trans <| (congrFun (encodes x hx) i).symm.trans (by simp [encode, mask, h])
  let d : Description n τ J ℓ := (store, U.image centre)
  have declared (y b) : decode d y b ↔ ∃ x ∈ U, ∃ I, x + mask I = y ∧ store (cell (centre x) I) = b :=
    exists_mem_image
  have size : #(filled (decode d)) = #U * Fintype.card (Flip n τ J) := by
    rw [← card_univ, ← card_product]
    refine (card_bij (fun p _ => p.1 + mask p.2) (fun p hp => ?_) ?_ fun y hy => ?_).symm
    · exact mem_filled.2 ⟨_, (declared _ _).2 ⟨p.1, (mem_product.1 hp).1, p.2, rfl, rfl⟩⟩
    · intro p hp q hq (e : p.1 + mask p.2 = q.1 + mask q.2)
      have same := far _ (mem_product.1 hp).1 _ (mem_product.1 hq).1 _ _ e
      rw [same] at e
      exact Prod.ext same (mask_injective (add_left_cancel e))
    · obtain ⟨b, hb⟩ := mem_filled.1 hy
      obtain ⟨x, hx, I, e, -⟩ := (declared _ _).1 hb
      exact ⟨(x, I), mem_product.2 ⟨hx, mem_univ _⟩, e⟩
  have errors : #(wrong (decode d) f) ≤ ∑ x ∈ U, #(mistakes π f (fun I : Flip n τ J => x + mask I) (r x)) := by
    rw [← card_sigma]
    refine (card_le_card fun y hy => ?_).trans (card_image_le (f := fun p => p.1 + mask p.2))
    obtain ⟨b, hb, ne⟩ := mem_wrong.1 hy
    obtain ⟨x, hx, I, rfl, rfl⟩ := (declared _ _).1 hb
    exact mem_image.2 ⟨⟨x, I⟩, mem_sigma.2 ⟨hx, mem_filter.2 ⟨mem_univ _, lookup x hx I ▸ ne⟩⟩, rfl⟩
  refine ⟨d, card_image_le, size, (Nat.cast_le.2 errors).trans ?_⟩
  rw [size, Nat.cast_sum, Nat.cast_mul, mul_left_comm, ← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ few

end CostOfPrivacy.ManyMessages
