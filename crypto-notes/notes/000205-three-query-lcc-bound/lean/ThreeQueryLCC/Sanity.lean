import Shared.Probability.Basic
import ThreeQueryLCC.Basic
import ThreeQueryLCC.Coins
import ThreeQueryLCC.Constructions.Grid
import ThreeQueryLCC.Constructions.ReedMuller
import ThreeQueryLCC.Linear.NormalForm
import ThreeQueryLCC.Quadratic.Basic

/-!
# Tests of the definitions

The constructions show that locally correctable codes exist. Here we check what else one expects of the definition: a
correctable code has large distance, so that the code of all words is not one; the number of queries matters; and a
corrector that merely guesses proves nothing. We also test the normal form and the quadratic families of the proofs on
examples.
-/

namespace ThreeQueryLCC

open Cryptography (QueryAlg)
open Fintype (card)
open Matrix

variable {ι A : Type} [Fintype ι] [DecidableEq A] {q : ℕ} {ρ ε : ℝ} {C : Set (ι → A)}

/-- If the corrector is right more often than not, then distinct codewords are far apart. -/
theorem IsLCC.eq_of_close (h : IsLCC q ρ ε C) (hε : ε < 1 / 2) {x y : ι → A} (hx : x ∈ C) (hy : y ∈ C)
    (close : hammingDist x y ≤ ρ * card ι) : x = y := by
  funext i
  by_contra differ
  obtain ⟨corrector, -, correct⟩ := h i
  have exclusive :=
    corrector.pr_mono (E := fun T => T.run y = x i) (E' := fun T => ¬T.run y = y i) fun _ h => h ▸ differ
  rw [Law.pr_not] at exclusive
  linarith [correct x hx y close, correct y hy y (le_trans (by simp) close)]

/-- Every code can be corrected as well as by guessing, with no queries. So the hypothesis `BeatsGuessing` of Theorem
1.3 is the weakest possible. -/
theorem isLCC_guessing [Finite A] [Nonempty A] (C : Set (ι → A)) : IsLCC q ρ (1 - 1 / Nat.card A) C := fun i => by
  refine ⟨law QueryAlg.ret, fun T hT => ?_, fun x _ y _ => ?_⟩
  · obtain ⟨a, rfl⟩ := mem_support_law.1 hT
    trivial
  · rw [sub_sub_cancel, pr_law]
    exact (mass_unif' (x i)).ge

/-- Once an adversary may change a symbol, the code of all words cannot be corrected, with any number of queries. -/
theorem not_isLCC_univ [Nontrivial A] [Nonempty ι] (hε : ε < 1 / 2) (hρ : 1 ≤ ρ * card ι) :
    ¬IsLCC q ρ ε (Set.univ : Set (ι → A)) := fun h => by
  classical
  obtain ⟨a, b, ne⟩ := exists_pair_ne A
  let i := Classical.arbitrary ι
  have close : hammingDist (fun _ : ι => a) (Function.update (fun _ => a) i b) ≤ 1 :=
    (Finset.card_le_card (t := {i}) fun j => by by_cases e : j = i <;> simp [e]).trans_eq (Finset.card_singleton i)
  simpa [ne] using congrFun (h.eq_of_close hε trivial trivial ((Nat.cast_le_one.2 close).trans hρ)) i

/-- A corrector that reads nothing, and is right more often than not, serves only one codeword. -/
theorem IsLCC.subsingleton (h : IsLCC 0 ρ ε C) (hρ : 0 ≤ ρ) (hε : ε < 1 / 2) : C.Subsingleton := fun x hx y hy => by
  funext i
  by_contra differ
  obtain ⟨corrector, queries, correct⟩ := h i
  have exclusive := corrector.pr_mono_support (E := fun T => T.run x = x i) (F := fun T => ¬T.run y = y i) <| by
    rintro (_ | _) hT right
    exacts [right ▸ differ, (queries _ hT).elim]
  rw [Law.pr_not] at exclusive
  linarith [correct x hx x (by simpa using by positivity), correct y hy y (by simpa using by positivity)]

/-- The code of all words stores `n log |A|` bits. -/
theorem bits_univ [Fintype A] : bits (Set.univ : Set (ι → A)) = card ι * log₂ (card A) := by
  classical
  simp [bits, Real.logb_pow]

/-- Over the reals, any positive success probability beats guessing. -/
theorem beatsGuessing_real : BeatsGuessing ℝ ε ↔ ε < 1 := by simp [BeatsGuessing]

/-- Three cannot be replaced by four: cubic polynomials are corrected with four queries, and their dimension is not
`O(log² n)`. -/
theorem four_queries_store_more (F : Type) [Field F] [Fintype F] [DecidableEq F] (five : 5 ≤ card F) (B : ℝ) :
    ∃ r ≥ 1, let cubic := LinearCode.reedMuller (Fin r) F 3
      IsLCC 4 (1 / 16) (1 / 4) (cubic : Set ((Fin r → F) → F)) ∧ B * log₂ (card (Fin r → F)) ^ 2 < cubic.dim := by
  obtain ⟨r, hr⟩ := exists_nat_gt (max 0 (6 * B * log₂ (card F) ^ 2))
  obtain ⟨pos, large⟩ := max_lt_iff.1 hr
  obtain ⟨dim, correctable⟩ := reedMullerIsCorrectable F r 3 five
  refine ⟨r, Nat.cast_pos.1 pos, (correctable _).mono (by norm_num), ?_⟩
  have coefficients : r ^ 3 ≤ 6 * (r + 3).choose 3 :=
    (Nat.pow_le_pow_left (by omega) 3).trans ((Nat.pow_sub_le_descFactorial (r + 3) 3).trans_eq
      (Nat.descFactorial_eq_factorial_mul_choose _ 3))
  rw [dim, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.logb_pow]
  rify at coefficients
  nlinarith [mul_lt_mul_of_pos_right large (pow_pos pos 2)]

/-- Over the reals, codes of every dimension meet the hypotheses of Theorem 1.4. -/
theorem exists_real_code {k : ℕ} (hk : 1 ≤ k) : ∃ n ≥ 4, ∃ C : LinearCode ℝ (Fin n),
    BeatsGuessing ℝ (1 / 4) ∧ IsLCCWithAnyCoins 3 (1 / 24) (1 / 4) (C : Set (Fin n → ℝ)) ∧ C.dim = k := by
  obtain ⟨C, dim, correctable⟩ := codesOverEveryField ℝ k hk
  exact ⟨_, (Nat.pow_le_pow_left (by omega : 2 ≤ 2 * k) 2).trans (Nat.pow_le_pow_right (by omega) (by omega)), C,
    beatsGuessing_real.2 (by norm_num), ((correctable _).mono (by norm_num)).withAnyCoins, dim⟩

/-- The four points of the binary affine plane: each is the sum of the other three. -/
theorem hasTriples_plane : HasTriples (⊥ : Subgroup (ZMod 2)ˣ)
    (![![1, 0, 0], ![1, 1, 0], ![1, 0, 1], ![1, 1, 1]] : Fin 4 → Fin 3 → ZMod 2) 1 := fun i _ =>
  ⟨⟨fun p => i.succAbove p.2, fun _ _ eq => Prod.ext (Subsingleton.elim _ _) (i.succAbove_right_injective eq)⟩,
    1, fun _ => one_mem _, by revert i; decide⟩

omit [Fintype ι] in
/-- A basis has no triples. -/
theorem not_hasTriples_basis {F : Type} [Field F] [DecidableEq ι] [Nonempty ι] {Λ : Subgroup Fˣ} :
    ¬HasTriples Λ (fun i : ι => (Pi.single i 1 : ι → F)) 1 := fun h => by
  let i := Classical.arbitrary ι
  obtain ⟨triple, c, -, sum⟩ := h i (by simp)
  obtain ⟨k, other⟩ : ∃ k, triple (0, k) ≠ i := by
    by_contra! same
    simpa using triple.injective ((same 0).trans (same 1).symm)
  have := congrFun (sum 0) (triple (0, k))
  simp [Finset.sum_apply, Pi.single_apply, other] at this
  exact (c (0, k)).ne_zero this.symm

/-- With one dimension for each member, every family is quadratic, with no noise. So the content of Definition 7.1 is
the bound on the dimension. -/
theorem isQuadratic_of_card {X m m' : Type} [Fintype X] [Fintype m] [Fintype m'] (M : X → Matrix m m' ℝ) :
    IsQuadratic M (Real.log (card X)) 0 := by
  classical
  refine ⟨X, _, ⟨fun x => Pi.single x 1, fun i j => diagonal fun x => M x i j, by simp, fun _ _ => isSymm_diagonal _,
    by simp⟩, le_rfl, fun x v => ?_⟩
  have image (i) : ∑ j, v j • (diagonal fun x => M x i j) *ᵥ Pi.single x 1 = Pi.single x ((M x *ᵥ v) i) := by
    ext y
    by_cases e : y = x <;> simp [e, mulVec, dotProduct, diagonal, Pi.single_apply, mul_comm]
  simp only [Realization.noise, Realization.image, image]
  simp [dotProduct, Pi.single_apply]

/-- With a single dimension in all, only a constant family is quadratic, however much noise is allowed. -/
theorem IsQuadratic.eq_of_zero {X m m' : Type} [Fintype m] [Fintype m'] {M : X → Matrix m m' ℝ} {ω : ℝ}
    (h : IsQuadratic M 0 ω) (x y : X) : M x = M y := by
  obtain ⟨U, _, G, size, -⟩ := h
  have : Subsingleton U :=
    Fintype.card_le_one_iff_subsingleton.1 (mod_cast (Real.log_nonpos_iff (by positivity)).1 size)
  obtain ⟨u⟩ : Nonempty U := not_isEmpty_iff.1 fun _ => by simpa [dotProduct] using G.unit x
  have entry (x i j) : M x i j = G.block i j u u := by
    have unit := G.unit x
    rw [← G.entry]
    simp only [dotProduct, mulVec, Fintype.sum_subsingleton _ u] at unit ⊢
    linear_combination G.block i j u u * unit
  ext i j
  rw [entry, entry]

end ThreeQueryLCC
