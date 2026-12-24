import NearLinearGoldreich.Identity.Sharing
import NearLinearGoldreich.Rounds.SplittingProducts
import ThreeXors.Pads.FewerFactors.ManyFactorsToFew
import ThreeXors.Pads.Splitting.SplittingWithMovingWindows

/-! # From k factors to O(log k) (Lemma 18.1)

The sets H are arranged in four rounds. Up to tables that are blind to one of them, the value of a factor at a point is a
sum of its values at points that are moved on a collection of sets that identifies the factor. `vals G H R φ q` is the
paper's space 𝓜_q of the values that are moved in a round before q.

The translations (Lemma 18.2) and the rule (Lemma 18.4) are those of Three XORs. The part proved here is the protocol, whose three
steps keep the degree, and hence the number of columns, polynomial. -/
open scoped Classical

noncomputable section
namespace NearLinearGoldreich.Players
open Finset Pke Pke.Keys Pke.BiasedNoise Pke.BiasedNoise.Node Pke.Halving.Bx

variable {X A J L : Type}

/-- Alice's cost is the degree in the values that are moved before round q. -/
def degreeInValues (G : Finset X) (H : Fin 4 × A → Finset X) (R : L → Finset A) (φ : L → Table X) (q : ℕ) : Filtration (X → F2) where
  At a g := g ∈ vals G H R φ q ^ a
  one := (graded q).const 0 1
  mono := (graded q).mono
  mul := (graded q).mul
  sum _ h := (graded q).mono (sum_mem fun i _ => h i) (Nat.le_add_right ..)

/-- Bob's cost is the logarithm of the number of products of tables that are blind to the sets H. -/
def blindProducts [Fintype J] (H : J → Finset X) : Filtration (X → F2) where
  At a := ProdSum H (2 ^ a)
  one := .one
  mono h le := h.mono (Nat.pow_le_pow_right two_pos le)
  mul h h' := (h.mul h').mono (pow_add ..).ge
  sum few h := (ProdSum.sum univ fun i _ => h i).mono (by rw [pow_add, mul_comm]; exact Nat.mul_le_mul_left _ few)

variable [Fintype X] [DecidableEq X] [Fintype L]

/-- **Lemma 18.3.** A product of at most B tables is a polynomial in their moved values plus a short sum of blind products. -/
theorem product_is_polynomial [Fintype A] {B : ℕ} (large : 10 ≤ B) (few : Fintype.card L ≤ B) {G : Finset X}
    {H : Fin 4 × A → Finset X} (hG : ∀ j, H j ⊆ G) (hH : ∀ j j', j ≠ j' → Disjoint (H j) (H j')) (R : L → Finset A) (φ : L → Table X) :
    ∃ z ∈ vals G H R φ 4 ^ B ^ 16, ProdSum H (2 ^ (B ^ 16 * (Fintype.card A + 1))) (z + ∏ l, φ l) := by
  have blind (q l g a) : (blindProducts H).At (a + Fintype.card A) (away H q (R l) g + g) :=
    (prodSum_away_add hH q (R l) g).mono ((Nat.le_add_left ..).trans Nat.lt_two_pow_self.le)
  have start (l) : away H 0 (R l) (φ l) ∈ vals G H R φ 1 := by
    simpa using away_mul_mem hG hH (R := R) (q := 0) (e := 0) (σ := 1) (h := φ) (Submodule.one_le.1 le_rfl) (zero_mem _) l
  have step (q : Fin 4) (pos : 0 < q.1) : Step (blindProducts H) (fun l => away H 0 (R l) (φ l) + φ l) B (Fintype.card A)
      (degreeInValues G H R φ q) (degreeInValues G H R φ (q + 1)) :=
    ⟨fun a g h => vals_pow_mono (Nat.le_succ _) le_rfl h, fun a g l h => ⟨_, vals_pow_mono le_rfl (Nat.le_mul_of_pos_left _ (by omega))
      (away_mul_mem hG hH h (vals_mono pos (start l)) l), blind q l _ a⟩⟩
  obtain ⟨z, alice, bob⟩ := share_in_three_steps (v := fun l => away H 0 (R l) (φ l)) large few
    (fun l => (pow_one (vals G H R φ 1)).ge (start l)) (fun l => by simpa using blind 0 l (φ l) 0)
    (step 1 (by decide)) (step 2 (by decide)) (step 3 (by decide)) fun x => ∏ l, x l
  refine ⟨z, alice, Eq.subst (motive := ProdSum H _) (funext fun x => ?_) bob⟩
  simp only [Pi.add_apply, Finset.prod_apply, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- The new factors, for 2^q old ones: four rounds of 32 ν sets, with ν = 9 q. -/
abbrev Few (q : ℕ) : Type := Fin 4 × Fin (2 * (9 * q)) × Fin 16

theorem card_few (q : ℕ) : Fintype.card (Few q) = 1152 * q := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  omega

/-- The numbers of columns and of products are polynomial in B = 2^q. -/
theorem exists_exponent : ∃ c, ∀ q k n, 4 ≤ q → k ≤ 2 ^ q → (2 ^ q) ^ 16 * (288 * q + 1) ≤ (2 ^ q) ^ c ∧
    2 ^ (4 * (4 * (288 * q)) + 2) * (n + (2 ^ q) ^ 16 * (n + k + 1) + 1 + 1) ≤ (2 ^ q) ^ c * (n + 1) := by
  obtain ⟨c, hc⟩ : ∃ c, ∀ q, 4 * (4 * (288 * q)) = q * c := ⟨4608, fun q => by omega⟩
  refine ⟨c + 32, fun q k n hq hk => ?_⟩
  have two : 2 ≤ 2 ^ q := Nat.le_self_pow (by omega) 2
  have small : q ≤ 2 ^ q := q.lt_two_pow_self.le
  rw [hc, pow_add 2, pow_mul, pow_add]
  generalize 2 ^ q = B at *
  constructor
  · exact le_trans (by monomial_bound two) (Nat.le_mul_of_pos_left (B ^ 32) (Nat.pow_pos (by omega)))
  · rw [mul_assoc, mul_assoc]
    exact Nat.mul_le_mul_left _ (by monomial_bound two)

omit [Fintype X] [DecidableEq X] [Fintype L] in
/-- **Lemma 18.1.** Given a rule H with O(q) sets and a further partitioned set P, there is a rule D with 2^q sets whose
blind products are sums of blind products for H, modulo `Thin P`. -/
theorem fewer_factors : ∃ c, ∀ {X : Type} [Fintype X] [DecidableEq X] (L : Type) [Fintype L] {q : ℕ} {R G : Finset X}
    {H : Few q → (X → F2) → Finset X} (P : Partitioned X), 4 ≤ q → Fintype.card L ≤ 2 ^ q → IsRule R G H → Disjoint R G →
    Disjoint (R ∪ G) P.set → (2 ^ q) ^ c * (#G + 1) ≤ P.columns →
    ∃ D : L → (X → F2) → Finset X, IsRule (R ∪ G) P.set D ∧ ∀ Λ g, SumOf (IsBlindProduct D) (2 ^ Λ) g →
      ∃ θ ∈ Thin P, SumOf (IsBlindProduct H) (2 ^ (Λ + (2 ^ q) ^ c)) (θ + g) := by
  obtain ⟨c, numbers⟩ := exists_exponent
  refine ⟨c, fun {X} _ _ L _ q R G H P hq few hH hRG apart many => ?_⟩
  obtain ⟨products, columns⟩ := numbers q _ #G hq few
  obtain ⟨hRP, hGP⟩ := disjoint_union_left.1 apart
  have : NeZero (2 * (9 * q)) := ⟨by omega⟩
  have round : Fintype.card (Fin (2 * (9 * q)) × Fin 16) = 288 * q := by simp only [Fintype.card_prod, Fintype.card_fin]; omega
  have four {i : ℕ} (h : i ≤ 18 * q) : 2 ^ i ≤ 4 ^ (9 * q) := (Nat.pow_le_pow_right two_pos (by omega)).trans (pow_mul 2 2 _).le
  obtain ⟨I, size, far⟩ := exists_sets_inter_lt (L := L) (u := 9 * q) (few.trans (four (by omega)))
  -- For each value w of the coordinates that H reads, its sets are fixed, and Lemma 18.4 gives a rule.
  choose D hD thin using fun w : R → F2 => exists_rule (H := fun j => H j (Node.overwrite R w 0)) (δ := (2 ^ q) ^ 16) (t₀ := 1)
    (fun j => hH.subset j _) (by omega) size far (by rw [← pow_mul, ← pow_succ']; exact four (by omega)) P.column hGP
    (by rw [round]; exact columns.trans many)
  refine ⟨_, .glue hD, ?_⟩
  have one (g) (h : IsBlindProduct (fun l x => D (R.restrict x) l x) g) :
      ∃ θ ∈ Thin P, SumOf (IsBlindProduct H) (2 ^ (2 ^ q) ^ c) (θ + g) := by
    obtain ⟨φ, blind, rfl⟩ := h
    choose z alice bob using fun w : R → F2 => product_is_polynomial (H := fun j => H j (Node.overwrite R w 0))
      (le_trans (by decide) (Nat.pow_le_pow_right two_pos hq)) few (fun j => hH.subset j _) (hH.disjoint _) I
      fun l x => φ l (Node.overwrite R w x)
    choose γ hγ eq using fun w => ((bob w).mono (Nat.pow_le_pow_right two_pos (round ▸ products))).exists_fin
    refine ⟨fun x => z (R.restrict x) x, ?_, _, inferInstance, fun i => ∏ j, fun x => γ (R.restrict x) i j x, (Fintype.card_fin _).le,
      fun i => ⟨_, fun j => hH.free_glue hRG (g := (γ · i j)) fun w => hγ w i j, rfl⟩, funext fun x => ?_⟩
    · exact ((thin_le_iSup_thin fun _ : Unit => P).trans (iSup_le fun _ => le_rfl)) (LocalGenerators.Nd.glue_mem_thin hRP fun w =>
        thin w _ (fun l => (blind l).overwrite (D := (D · l)) (fun w => (hD w).reads l) hRG w) 4 (alice w))
    · simpa only [Pi.add_apply, Finset.sum_apply, Finset.prod_apply, overwrite_restrict] using congrFun (eq (R.restrict x)) x
  rintro Λ _ ⟨ι, _, g, count, blind, rfl⟩
  choose θ hθ sum using fun i => one _ (blind i)
  refine ⟨∑ i, θ i, sum_mem fun i _ => hθ i, ?_⟩
  rw [← sum_add_distrib, pow_add]
  exact (SumOf.sum sum).mono (Nat.mul_le_mul_right _ count)

end NearLinearGoldreich.Players
