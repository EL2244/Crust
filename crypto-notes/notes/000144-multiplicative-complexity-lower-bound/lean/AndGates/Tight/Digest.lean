import AndGates.Background.Fields
import AndGates.Tight.Arithmetic
import AndGates.Tight.Tests
import Shared.Algebra.Codes.Volume
import Shared.LinearAlgebra.Vandermonde

/-!
# The digest (Lemma 4.4)

The input is cut into `m` pairs of bits. Each pair is masked, and its two bits are multiplied. The digest is the key,
together with a linear checksum of the pairs and the products. The mask is a random linear function of the powers of
the key, so that any `p` different keys have independent masks.

We treat a pair and its product as one symbol of three bits, and ask the checksum to detect changes in `j` symbols. The
paper asks it to detect changes in `3 j` bits.
-/

noncomputable section

namespace AndGates.Tight

open Complexity Finset Module

variable {n s l m j c p A : ℕ}

/-- A string of `m` pairs of bits. -/
abbrev Pairs (m : ℕ) : Type := Fin m → 𝔽₂ × 𝔽₂

/-- A string of `m` symbols, each a pair of bits and one more bit. -/
abbrev Symbols (m : ℕ) : Type := Fin m → (𝔽₂ × 𝔽₂) × 𝔽₂

/-- Each pair of `y`, together with the product of its bits under the mask `w`. -/
def withProducts (w y : Pairs m) : Symbols m := fun i => (y i, (y i + w i).1 * (y i + w i).2)

theorem hasAnds_withProducts : HasAnds (fun p : Pairs m × Pairs m => withProducts p.1 p.2) m := by
  have product : HasAnds (fun a : 𝔽₂ × 𝔽₂ => a.1 * a.2) 1 := (HasAnds.linear (.fst 𝔽₂ 𝔽₂ 𝔽₂)).mul (.linear (.snd 𝔽₂ 𝔽₂ 𝔽₂))
  have w (i) := (HasAnds.linear (.fst 𝔽₂ (Pairs m) (Pairs m))).map (LinearMap.proj i)
  have y (i) := (HasAnds.linear (.snd 𝔽₂ (Pairs m) (Pairs m))).map (LinearMap.proj i)
  exact (HasAnds.pi fun i => (y i).pair (product.comp ((y i).add (w i)))).mono (by simp)

/-! ## The checksum -/

/-- The checksum `S` tells apart any two strings that differ in at most `j` symbols. -/
def Detects (j : ℕ) (S : Symbols m →ₗ[𝔽₂] Vec c) : Prop :=
  ∀ J : Finset (Fin m), #J ≤ j → ∀ v v', (∀ i ∉ J, v i = v' i) → S v = S v' → v = v'

/-- A random checksum of `O(j log m)` bits does so. -/
theorem exists_checksum (long : (m * 7 + 1) ^ j < 2 ^ c) : ∃ S : Symbols m →ₗ[𝔽₂] Vec c, Detects j S := by
  have few : Nat.card {v : Symbols m // v ≠ 0 ∧ hammingNorm v ≤ j} ≤ (m * 7 + 1) ^ j := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine (card_le_card (monotone_filter_right _ fun _ _ => And.right)).trans ?_
    simpa [Code.card_hammingNorm_le] using Code.ballVolume_le_pow 8 m j
  have rare (v : {v : Symbols m // v ≠ 0 ∧ hammingNorm v ≤ j}) :
      ((unif (Symbols m →ₗ[𝔽₂] Vec c)).pr fun S => S v = 0) ≤ 2 ^ 0 / 2 ^ c := by
    have independent : LinearIndependent 𝔽₂ fun _ : Unit => v.1 := linearIndependent_unique_iff.2 v.2.1
    simpa [pr_unif_eq] using (pr_forall_linearMap independent fun _ (y : Vec c) => y = 0).le
  obtain ⟨S, hS⟩ := avoid_all _ (by omega) rare
  refine ⟨S, fun J card v v' agree same => ?_⟩
  by_contra ne
  refine hS ⟨v - v', sub_ne_zero.2 ne, le_trans (card_le_card fun i hi => ?_) card⟩ (by simp [same])
  by_contra out
  simp [agree i out] at hi

/-- Under the mask `w`, the checksum misses the difference `d` at the input `y`. -/
def Misses (S : Symbols m →ₗ[𝔽₂] Vec c) (y d w : Pairs m) : Prop := S (withProducts w y) = S (withProducts w (y + d))

/-- Under a random mask, the checksum rarely misses a given difference `d`. -/
theorem Detects.pr_miss {S : Symbols m →ₗ[𝔽₂] Vec c} (hS : Detects j S) (y : Pairs m) {d : Pairs m} (hd : d ≠ 0) :
    (unif (Pairs m)).pr (Misses S y d) ≤ 1 / 2 ^ j := by
  obtain few | many := le_total #{i | d i ≠ 0} j
  · -- A difference that touches few products is caught under every mask.
    have caught (w) : ¬Misses S y d w := fun same => hd <| funext fun i => by
      have := hS _ few _ _ (fun i hi => by simp_all [withProducts]) same
      simpa [withProducts] using congrArg (fun v => (v i).1) this
    simp [Law.pr, caught]
  -- Otherwise take `j` touched products. The part of their change that depends on the mask can have any value.
  obtain ⟨J, touched, rfl⟩ := exists_subset_card_eq many
  let change : Pairs m →ₗ[𝔽₂] Symbols m := F2.linearMap <|
    .mk' (fun w i => (0, (d i).1 * (w i).2 + (d i).2 * (w i).1)) fun w w' => funext fun i => by simp; ring
  have split (w) : withProducts w y - withProducts w (y + d) = withProducts 0 y - withProducts 0 (y + d) - change w :=
    funext fun i => by simp [withProducts, change]; ring
  let pattern (t : J → 𝔽₂) : Symbols m := fun i => (0, if h : i ∈ J then t ⟨i, h⟩ else 0)
  have reached (t) : S (pattern t) ∈ LinearMap.range (S ∘ₗ change) := by
    choose w hw using fun i => (by decide : ∀ (d : 𝔽₂ × 𝔽₂) (b : 𝔽₂), (d = 0 → b = 0) → ∃ w : 𝔽₂ × 𝔽₂,
      d.1 * w.2 + d.2 * w.1 = b) (d i) (pattern t i).2 fun zero => dite_eq_right fun h => (mem_filter.1 (touched h)).2 zero
    exact ⟨w, congrArg S (funext fun i => Prod.ext rfl (hw i))⟩
  -- The checksum tells these `2 ^ j` values apart.
  have large : Nat.card (J → 𝔽₂) ≤ Nat.card (LinearMap.range (S ∘ₗ change)) := by
    refine Nat.card_le_card_of_injective (fun t => ⟨_, reached t⟩) fun t t' same => funext fun i => ?_
    have := hS J le_rfl (pattern t) (pattern t') (fun i hi => by simp [pattern, hi]) (congrArg Subtype.val same)
    simpa [pattern] using congrFun this i
  refine (Law.pr_mono _ fun w same => ?_).trans
    ((pr_linear_eq_le (S ∘ₗ change) (S (withProducts 0 y - withProducts 0 (y + d)))).trans ?_)
  · rw [Misses, ← sub_eq_zero, ← map_sub, split, map_sub, sub_eq_zero] at same
    exact same.symm
  · rw [Nat.card_eq_fintype_card (α := J → 𝔽₂), Fintype.card_fun, ZMod.card, Fintype.card_coe] at large
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast large)

/-! ## The mask -/

/-- The powers `1, κ, …, κ^(p-1)` of a key, which is read as an element of the field `K`. -/
def powers (K : BinaryField s) (p : ℕ) (κ : Vec s) : Fin p → K := fun i => K.ofBits κ ^ i.val

/-- By Vandermonde's determinant, the powers of `p` different keys are linearly independent. -/
theorem linearIndependent_powers (K : BinaryField s) {ι : Type} [Fintype ι] {κ : ι → Vec s} (distinct : κ.Injective)
    (card : Fintype.card ι ≤ p) : LinearIndependent 𝔽₂ fun i => powers K p (κ i) :=
  (Matrix.linearIndependent_momentCurve (K.ofBits.injective.comp distinct) card).restrict_scalars
    (smul_left_injective 𝔽₂ one_ne_zero)

open Classical in
/-- For some rule `L` that turns powers into masks, the checksum misses fewer than `p` pairs of every test. -/
theorem Detects.exists_masks {S : Symbols m →ₗ[𝔽₂] Vec c} (hS : Detects j S) (K : BinaryField s) (H : Vec n → Vec s)
    {cut : Vec n →ₗ[𝔽₂] Pairs m} (injective : Function.Injective cut) (enough : n * (l + 2) + l * p < j * p) :
    ∃ L : (Fin p → K) →ₗ[𝔽₂] Pairs m, ∀ T : Test H l,
      #{z | Misses S (cut (pointAt T.E z)) (cut T.d) (L (powers K p (H (pointAt T.E z))))} < p := by
  let missed (T : Test H l) (z : Vec l) := Misses S (cut (pointAt T.E z)) (cut T.d)
  have few : Nat.card (Test H l × powersetCard p (univ : Finset (Vec l))) ≤ 2 ^ (n * (l + 2) + l * p) := by
    rw [Nat.card_prod, pow_add, pow_mul 2 l, Nat.card_eq_finsetCard, card_powersetCard]
    exact Nat.mul_le_mul card_tests_le (by simpa using Nat.choose_le_pow (2 ^ l) p)
  -- Any `p` points of a test have different keys, and hence independent masks.
  have rare (T : Test H l) (Z : Finset (Vec l)) (card : #Z = p) : ((unif ((Fin p → K) →ₗ[𝔽₂] Pairs m)).pr fun L =>
      ∀ z : Z, missed T z (L (powers K p (H (pointAt T.E z))))) ≤ 2 ^ 0 / 2 ^ (j * p) := by
    have distinct : Function.Injective fun z : Z => H (pointAt T.E z) := fun z z' same =>
      Subtype.ext (T.keys z z' 0 0 (by simpa using same))
    rw [pr_forall_linearMap (linearIndependent_powers K distinct (by simp [card])) fun z : Z => missed T z]
    calc _ ≤ ∏ _ : Z, (1 / 2 ^ j : ℝ) := prod_le_prod₀ (fun _ _ => Law.pr_nonneg ..) fun z _ =>
          hS.pr_miss _ ((map_ne_zero_iff cut injective).2 T.ne_zero)
      _ = _ := by simp [card, pow_mul]
  obtain ⟨L, hL⟩ := avoid_all _ (mul_two_pow_lt few enough) fun i : Test H l × powersetCard p (univ : Finset (Vec l)) =>
    rare i.1 i.2 (mem_powersetCard.1 i.2.2).2
  refine ⟨L, fun T => not_le.1 fun many => ?_⟩
  obtain ⟨Z, all, card⟩ := exists_subset_card_eq many
  exact hL (T, ⟨Z, mem_powersetCard.2 ⟨subset_univ Z, card⟩⟩) fun z => (mem_filter.1 (all z.2)).2

/-! ## The digest -/

/-- The digest `D` determines the key, and in each test fewer than `p` of the pairs `x, x + d` have equal digests. -/
structure IsDigest {Y : Type} (H : Vec n → Vec s) (l p : ℕ) (D : Vec n → Y) : Prop where
  key : ∀ {x y}, D x = D y → H x = H y
  separates : ∀ T : Test H l, Nat.card {z // D (pointAt T.E z) = D (pointAt T.E z + T.d)} < p

/-- **Lemma 4.4**, for general parameters. A digest of `s + c` bits takes `p s² + m` gates beyond those of the key. -/
theorem exists_digest {H : Vec n → Vec s} (cost : HasAnds H A) (pos : 0 < s) (half : n ≤ 2 * m)
    (long : (m * 7 + 1) ^ j < 2 ^ c) (enough : n * (l + 2) + l * p < j * p) :
    ∃ D : Vec n → Vec s × Vec c, HasAnds D (A + p * s ^ 2 + m) ∧ IsDigest H l p D := by
  obtain ⟨K⟩ := BinaryField.nonempty pos
  obtain ⟨cut, injective⟩ : ∃ cut : Vec n →ₗ[𝔽₂] Pairs m, Function.Injective cut :=
    finrank_le_iff_exists_linearMap.1 (by simp [finrank_pi_fintype]; omega)
  obtain ⟨S, hS⟩ := exists_checksum long
  obtain ⟨L, hL⟩ := hS.exists_masks K H injective enough
  refine ⟨fun x => (H x, S (withProducts (L (powers K p (H x))) (cut x))), ?_, congrArg Prod.fst, fun T => ?_⟩
  · have mask : HasAnds (fun a : Vec s × Vec n => L (powers K p a.1)) (p * s ^ 2) :=
      ((hasAnds_powers K p).comp_linear (K.ofBits.toLinearMap ∘ₗ .fst 𝔽₂ (Vec s) (Vec n))).map L
    have checksum := (hasAnds_withProducts.comp (mask.pair (.linear (cut ∘ₗ .snd ..)))).map S
    simpa [add_assoc] using ((HasAnds.linear (.fst ..)).pair checksum).comp (cost.pair (.linear .id))
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine (card_le_card fun z same => ?_).trans_lt (hL T)
    obtain ⟨key, checksum⟩ := Prod.mk.inj (mem_filter.1 same).2
    rw [← key, map_add] at checksum
    simp only [mem_filter]
    exact ⟨mem_univ z, checksum⟩

end AndGates.Tight
