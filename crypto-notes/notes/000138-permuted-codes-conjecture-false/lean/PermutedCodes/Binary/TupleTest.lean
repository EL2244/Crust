import PermutedCodes.Interpolation.CommonZeros
import PermutedCodes.Interpolation.Computing
import PermutedCodes.Interpolation.Curve
import PermutedCodes.Interpolation.Errors

/-!
# The test for codes written in bits (Sections 8 and 11)

Each symbol is written as `b` bits, and the shuffle scatters them. Which columns belong together is one more thing to guess:
every `b`-tuple of columns gets a list of candidates, and is tested against all the tuples that are disjoint from it.
-/

noncomputable section

namespace PermutedCodes

open Complexity Finset Equiv Function
open scoped Classical

/-- Resampling a bit with probability `η` flips it with probability `η / 2`. -/
theorem resample_bit {η : ℝ} (η0 : 0 ≤ η) (η1 : η ≤ 1) (a : ZMod 2) : resample η a = (bernoulliBit (η / 2)).map (a + ·) :=
  Law.ext' fun φ => by
    rw [resample, Law.ex_bind, ex_coin η0 η1, Law.ex_map, ex_bernoulliBit (by linarith) (by linarith), ite_eq_left rfl,
      ← ex_unif_comp (law_add_left a), ex_unif_F2]
    simp
    ring

/-- A permutation of the bits adds a fixed bit. -/
theorem perm_bit (π : Perm (ZMod 2)) (a : ZMod 2) : π a - π 0 = a :=
  (by decide : ∀ a x y : ZMod 2, (x = y ↔ a = 0) → x - y = a) _ _ _ π.injective.eq_iff

theorem lt_natCast_div_add_one (a n : ℕ) : (a / n : ℝ) < (a / n : ℕ) + 1 :=
  Nat.floor_div_eq_div (K := ℝ) a n ▸ Nat.lt_floor_add_one _

variable {K : Type} [Field K] {M N T b m j R : ℕ} {W : Submodule K (MvPolynomial (Fin T) K)} {η δ ε z Λ : ℝ}

/-- The symbol with the coordinates `x` in the basis `ζ`. -/
def fromBits (ζ : Fin b → K) (x : Fin b → ZMod 2) : K := ∑ u, if x u = 1 then ζ u else 0

/-- `bits` is the word `c` with its `i`-th symbol written in the basis `ζ i`. -/
def Spells (ζ : Fin N → Fin b → K) (bits : Fin (N * b) → ZMod 2) (c : Fin N → K) : Prop :=
  ∀ i, fromBits (ζ i) (fun u => bits (finProdFinEquiv (i, u))) = c i

theorem fromBits_basis [Algebra (ZMod 2) K] (B : Module.Basis (Fin b) (ZMod 2) K) : fromBits B = B.equivFun.symm :=
  funext fun x => (B.equivFun_symm_apply x).symm ▸ sum_congr rfl fun u _ => by
    obtain h | h := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (x u) <;> simp [h]

theorem toBits_apply [Algebra (ZMod 2) K] (B : Fin N → Module.Basis (Fin b) (ZMod 2) K) (c : Fin N → K) (p : Fin N × Fin b) :
    toBits B c (finProdFinEquiv p) = (B p.1).equivFun (c p.1) p.2 :=
  congrArg (fun p : Fin N × Fin b => (B p.1).equivFun (c p.1) p.2) (finProdFinEquiv.symm_apply_apply p)

theorem spells_toBits [Algebra (ZMod 2) K] (B : Fin N → Module.Basis (Fin b) (ZMod 2) K) (c : Fin N → K) :
    Spells (fun i => B i) (toBits B c) c := fun i => by
  simp only [fromBits_basis, toBits_apply]
  exact (B i).equivFun.symm_apply_apply _

namespace TupleTest

variable [Fintype K]

variable (K) in
/-- A guess is a basis, a relabeling of each of the `b` columns, and a pattern of at most `R` errors in them. -/
def guesses (b T R : ℕ) : Finset ((Fin b → K) × (Fin b → ZMod 2) × (Fin b × Fin T → ZMod 2)) :=
  ({ζ | Bijective (fromBits ζ)} : Finset (Fin b → K)) ×ˢ univ ×ˢ errors (ZMod 2) (Fin b × Fin T) R

/-- The point that the columns `y` came from, if the guess is right. -/
def undo (g : (Fin b → K) × (Fin b → ZMod 2) × (Fin b × Fin T → ZMod 2)) (y : Fin b → Fin T → ZMod 2) : Fin T → K :=
  fun t => fromBits g.1 fun u => y u t - g.2.2 (u, t) - g.2.1 u

variable (K) in
/-- The list `L(I)` of a tuple of columns. -/
def candidates (R : ℕ) (y : Fin b → Fin T → ZMod 2) : Finset (Fin T → K) := (guesses K b T R).image fun g => undo g y

/-- The space `V(I)`: the members of `W` that vanish to order `m` at every candidate for every tuple disjoint from `I`. -/
def interpolants (W : Submodule K (MvPolynomial (Fin T) K)) (m R : ℕ) (y : Fin M → Fin T → ZMod 2) (I : Fin b → Fin M) :
    Submodule K (MvPolynomial (Fin T) K) :=
  W ⊓ vanishing m (({J | ∀ u v, I v ≠ J u} : Finset (Fin b → Fin M)).biUnion fun J => candidates K R fun u => y (J u))

/-- **The test.** For some tuple `I` of distinct columns, some candidate is a common zero of `V(I)`. -/
def Accepts (W : Submodule K (MvPolynomial (Fin T) K)) (b m j R : ℕ) (y : Fin M → Fin T → ZMod 2) : Prop :=
  ∃ I : Fin b → Fin M, Injective I ∧ ∃ a ∈ candidates K R fun u => y (I u), a ∈ commonZeros j (interpolants W m R y I)

theorem card_guesses_le : (#(guesses K b T R) : ℝ) ≤ (2 * Fintype.card K) ^ b * #(errors (ZMod 2) (Fin b × Fin T) R) := by
  norm_cast
  rw [guesses, card_product, card_product, ← mul_assoc]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ (card_le_univ _)).trans_eq (by simp [mul_pow, mul_comm]))

/-- The candidates of all the tuples together. -/
theorem candidates_le {X E : ℝ} (card : Fintype.card K = 2 ^ b) (columns : M ≤ X)
    (patterns : #(errors (ZMod 2) (Fin b × Fin T) R) ≤ E) : M ^ b * #(guesses K b T R) ≤ X ^ b * ((2 * 2 ^ b) ^ b * E) := by
  refine mul_le_mul (pow_le_pow_left₀ M.cast_nonneg columns b) (card_guesses_le.trans ?_) (Nat.cast_nonneg _)
    (pow_nonneg (M.cast_nonneg.trans columns) b)
  rw [card, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left patterns (by positivity)

/-- **The uniform case.** There are at most `Λ` candidates in all, and each is both interpolated and tested. -/
theorem pr_uniform_le (few : FewZeros W m j z) (one : 1 ≤ Λ) (all : M ^ b * #(guesses K b T R) ≤ Λ) :
    (unif (Fin M → Fin T → ZMod 2)).pr (Accepts W b m j R) ≤ Λ * (z * Λ) := by
  have nonneg := mul_nonneg few.nonneg (zero_le_one.trans one)
  refine (Law.pr_exists_le_card_mul_const _ (p := #(guesses K b T R) * (z * Λ)) fun I => ?_).trans <| by
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right all nonneg
  by_cases hI : Injective I
  swap
  · simpa [hI] using mul_nonneg (Nat.cast_nonneg _) nonneg
  refine le_trans (Law.pr_mono _ fun y h => by simpa only [candidates, mem_image, exists_exists_and_eq_and] using h.2) <|
    pr_heldBack_le hI (fun y => commonZeros j (interpolants W m R y I)) (fun y y' h => ?blind)
      (fun y => few _ _ one (le_trans ?count all)) (guesses K b T R) undo fun g hg => ?bijective
  case blind =>
    refine congrArg (fun S => commonZeros j (W ⊓ vanishing m S)) (biUnion_congr rfl fun J hJ => ?_)
    exact congrArg _ (funext fun u => h _ fun ⟨v, hv⟩ => (mem_filter.1 hJ).2 u v hv)
  case count =>
    exact_mod_cast card_biUnion_le.trans <| (sum_le_card_nsmul _ _ _ fun _ _ => card_image_le).trans <|
      Nat.mul_le_mul_right _ ((card_le_univ _).trans_eq (by simp))
  case bijective =>
    obtain ⟨inv, left, right⟩ := bijective_iff_has_inverse.1 (mem_filter.1 (mem_product.1 hg).1).2
    exact bijective_iff_has_inverse.2 ⟨fun a u t => inv (a t) u + g.2.1 u + g.2.2 (u, t),
      fun y => by simp only [undo, left _, sub_add_cancel], fun a => funext fun t => by
        simpa only [undo, add_sub_cancel_right] using right (a t)⟩

/-- The list of the `b` columns of one point rarely misses that point. -/
theorem pr_missed_le (η0 : 0 ≤ η) (η1 : η ≤ 1) (hε : 0 < ε) (hR : (η / 2 + ε) * (b * T) < R + 1) {ζ : Fin b → K}
    (basis : Bijective (fromBits ζ)) (π : Fin b → Perm (ZMod 2)) (x : Fin T → Fin b → ZMod 2) :
    (Law.pi fun u => Law.pi fun t => resample η (π u (x t u))).pr (fun y => (fun t => fromBits ζ (x t)) ∉ candidates K R y) ≤
      1 / (4 * ε ^ 2 * (b * T)) := by
  have tail := pr_many_independent_le (fun p : Fin b × Fin T => resample η (π p.1 (x p.2 p.1)))
    (fun p a => a ≠ π p.1 (x p.2 p.1)) (p := η / 2)
    (fun p => by simp [resample_bit η0 η1, Law.pr, ex_bernoulliBit (p := η / 2) (by linarith) (by linarith)]) hε
  rw [Law.pi_uncurry, Law.pr_map, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul] at tail
  refine le_trans (Law.pr_mono _ fun y missed => not_le.1 fun light => missed ?_) tail
  refine mem_image.2 ⟨(ζ, fun u => π u 0, fun p => y p.1 p.2 - π p.1 (x p.2 p.1)), ?_, by
    ext; simp only [undo, sub_sub_cancel, perm_bit]⟩
  exact mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, basis⟩,
    mem_product.2 ⟨mem_univ _, sub_mem_errors.2 (Nat.le_of_lt_succ (mod_cast light.trans_lt hR))⟩⟩

/-- Let `I i` be the columns of the `i`-th point. If most of their lists contain their points, the test accepts. -/
theorem accepts_of_few_missed {c : Fin T → Fin N → K} (forces : Forces W m j c (N - δ * N - 1)) (hδ : δ * N < N)
    {I : Fin N → Fin b → Fin M} (distinct : ∀ i u i' u', I i u = I i' u' → i = i' ∧ u = u') {y : Fin M → Fin T → ZMod 2}
    (few : #{i | (fun t => c t i) ∉ candidates K R fun u => y (I i u)} ≤ δ * N) : Accepts W b m j R y := by
  let good : Finset (Fin N) := {i | (fun t => c t i) ∈ candidates K R fun u => y (I i u)}
  have many : N - δ * N ≤ #good := by
    have := card_filter_add_card_filter_not (s := univ) fun i => (fun t => c t i) ∈ candidates K R fun u => y (I i u)
    rw [card_univ, Fintype.card_fin, ← Nat.cast_inj (R := ℝ), Nat.cast_add] at this
    linarith
  obtain ⟨p, hp⟩ := card_pos.1 (Nat.cast_pos.1 ((sub_pos.2 hδ).trans_le many))
  refine ⟨I p, fun u v h => (distinct _ _ _ _ h).2, _, (mem_filter.1 hp).2,
    fun Ψ hΨ => forces Ψ hΨ.1 (good.erase p) ?_ (fun i hi => ?_) p⟩
  · rw [← card_erase_add_one hp, Nat.cast_succ] at many
    linarith
  · exact mem_vanishing.1 hΨ.2 _ (mem_biUnion.2 ⟨I i,
      mem_filter.2 ⟨mem_univ _, fun u v h => ne_of_mem_erase hi (distinct _ _ _ _ h).1.symm⟩,
      (mem_filter.1 (mem_of_mem_erase hi)).2⟩)

/-- **The structured case.** -/
theorem le_pr_structured {c : Fin T → Fin N → K} {bits : Fin T → Fin (N * b) → ZMod 2} {ζ : Fin N → Fin b → K}
    (bases : ∀ i, Bijective (fromBits (ζ i))) (spells : ∀ t, Spells ζ (bits t) (c t))
    (forces : Forces W m j c (N - δ * N - 1))
    (hN : 0 < N) (δ0 : 0 < δ) (δ1 : δ < 1) (η0 : 0 ≤ η) (η1 : η ≤ 1) (hε : 0 < ε) (hR : (η / 2 + ε) * (b * T) < R + 1)
    (σ : Perm (Fin (N * b))) (π : Fin (N * b) → Perm (ZMod 2)) : 1 - 1 / (4 * ε ^ 2 * (b * T)) / δ ≤
      (Law.pi fun p => Law.pi fun t => resample η (π p (bits t (σ p)))).pr (Accepts W b m j R) := by
  set μ := Law.pi fun p => Law.pi fun t => resample η (π p (bits t (σ p)))
  let I (i : Fin N) (u : Fin b) := σ.symm (finProdFinEquiv (i, u))
  have distinct (i u i' u') (h : I i u = I i' u') : i = i' ∧ u = u' :=
    Prod.mk.inj (finProdFinEquiv.injective (σ.symm.injective h))
  have each (i) : μ.pr (fun y => (fun t => c t i) ∉ candidates K R fun u => y (I i u)) ≤ 1 / (4 * ε ^ 2 * (b * T)) := by
    refine (Law.pr_map μ (fun y u => y (I i u)) ((fun t => c t i) ∉ candidates K R ·)).ge.trans ?_
    rw [Law.pi_map_comp _ fun u v h => (distinct i u i v h).2]
    simpa only [spells _ i, I, σ.apply_symm_apply] using
      pr_missed_le η0 η1 hε hR (bases i) (fun u => π (I i u)) fun t u => bits t (finProdFinEquiv (i, u))
  have rejects := (μ.pr_mono (E := (¬ Accepts W b m j R ·)) fun y h => not_le.1 fun few =>
    h (accepts_of_few_missed forces (mul_lt_of_lt_one_left (Nat.cast_pos.2 hN) δ1) distinct (by simpa using few))).trans
      (pr_many_le μ _ (by positivity) each δ0)
  linarith [μ.pr_not (Accepts W b m j R)]

/-- The test takes time polynomial in the numbers of bases, of tuples and of error patterns, given a way to find the common
zeros in `W`. -/
theorem pdec_accepts {α : Type} {e : α → Tree} {K : α → Type} [∀ x, Field (K x)] [∀ x, Fintype (K x)] [∀ x, Coded (K x)]
    {M T b m j R : α → ℕ} {W : ∀ x, Submodule (K x) (MvPolynomial (Fin (T x)) (K x))}
    {y : ∀ x, Fin (M x) → Fin (T x) → ZMod 2}
    (hK : PField e K) (listed : Listed e K) (card : ∀ x, Fintype.card (K x) = 2 ^ b x) (hb : PTime e b) (hT : PTime e T)
    (hR : PTime e R) (hy : PTime e y) (bases : PBound e fun x => 2 ^ (b x * b x)) (tuples : PBound e fun x => M x ^ b x)
    (short : PBound e fun x => 2 ^ (b x * T x))
    (zeros : PDec (ext e fun x => Finset (Fin (T x) → K x) × (Fin (T x) → K x))
      fun p => p.2.2 ∈ commonZeros (j p.1) (W p.1 ⊓ vanishing (m p.1) p.2.1)) :
    PDec e fun x => Accepts (W x) (b x) (m x) (j x) (R x) (y x) := by
  have ⟨_, _, _, _⟩ := hK
  have hM := hy.listed
  have : Listed e fun x => Fin (b x) → ZMod 2 := .words hb (by simpa [card] using listed.pbound_card)
  have : Listed e fun x => Fin (b x) → K x := .pi (.fin hb) (by polytime) (by simpa [card, ← pow_mul] using bases)
  have : Listed e fun x => Fin (T x) → K x := .pi (.fin hT) (by polytime) (by simpa [card, ← pow_mul] using short)
  have : Listed e fun x => Fin (b x) → Fin (M x) := .pi (.fin hb) (by polytime) (by simpa using tuples)
  have := ptime_errors (ZMod 2) (ι := fun x => Fin (b x) × Fin (T x)) (by polytime) (by simpa using short) hR
  have : PTime e fun x => guesses (K x) (b x) (T x) (R x) := by
    unfold guesses Bijective Injective Surjective
    polytime
  have call {α' : Type} {e' : α' → Tree} (x : α' → α) {S : ∀ p, Finset (Fin (T (x p)) → K (x p))}
      {a : ∀ p, Fin (T (x p)) → K (x p)} (hx : PTree e' fun p => e (x p)) (h : PTime e' fun p => (S p, a p)) :
      PDec e' fun p => a p ∈ commonZeros (j (x p)) (W (x p) ⊓ vanishing (m (x p)) (S p)) :=
    zeros.pull (fun p => ⟨x p, S p, a p⟩) (hx.node h)
  have : PDec (ext (ext e fun x => Fin (b x) → Fin (M x)) fun p => Fin (T p.1) → K p.1) fun p =>
      p.2 ∈ commonZeros (j p.1.1) (interpolants (W p.1.1) (m p.1.1) (R p.1.1) (y p.1.1) p.1.2) :=
    call (α' := Σ p : Σ x, Fin (b x) → Fin (M x), Fin (T p.1) → K p.1) (·.1.1) PTree.self.fst.fst (by polytime)
  unfold Accepts Injective
  polytime

end TupleTest

end PermutedCodes
