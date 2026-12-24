import TestableCodes.Heavy.Pairing
import TestableCodes.Heavy.RandomHash

/-!
# A window is heavy if and only if a matrix has large rank (Lemma 5.2)

In a light window the rank is at most `D`. In a heavy window some hash has more than `D` odd buckets, and splitting
these by one bit after another gives a triangular matrix of size `D + 1`.
-/

namespace TestableCodes
open Finset Matrix

/-! ## Errors on a cube of dimension `a + b`

The induction removes one bit at a time. We keep the cube fixed, and record the set `T` of the bits that are left. -/

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {w : (ι → F₂) → F₂} {T : Finset ι} {a b : ℕ}

/-- The bits in `T` tell the errors of `w` apart. -/
def TellsApart (T : Finset ι) (w : (ι → F₂) → F₂) : Prop :=
  ∀ y y', w y ≠ 0 → w y' ≠ 0 → (∀ i ∈ T, y i = y' i) → y = y'

/-- The errors whose bit `i` has the value `s`. -/
def withBit (w : (ι → F₂) → F₂) (i : ι) (s : F₂) (y : ι → F₂) : F₂ := if y i = s then w y else 0

theorem withBit_ne_zero_iff {i : ι} {s : F₂} {y : ι → F₂} : withBit w i s y ≠ 0 ↔ y i = s ∧ w y ≠ 0 := by
  simp [withBit]

theorem withBit_one (i : ι) : withBit w i 1 = fun y => y i * w y :=
  funext fun y => (by decide : ∀ s c : F₂, (if s = 1 then c else 0) = s * c) (y i) (w y)

theorem withBit_zero (i : ι) : withBit w i 0 = fun y => (1 - y i) * w y :=
  funext fun y => (by decide : ∀ s c : F₂, (if s = 0 then c else 0) = (1 - s) * c) (y i) (w y)

namespace TellsApart

theorem erase (apart : TellsApart T w) (i : ι) (s : F₂) : TellsApart (T.erase i) (withBit w i s) := by
  intro y y' hy hy' same
  rw [withBit_ne_zero_iff] at hy hy'
  refine apart y y' hy.2 hy'.2 fun j hj => ?_
  obtain rfl | ne := eq_or_ne j i
  · rw [hy.1, hy'.1]
  · exact same j (mem_erase.2 ⟨ne, hj⟩)

/-- If there are several errors, then some bit splits them into two nonempty sets. -/
theorem exists_split (apart : TellsApart T w) (several : 1 < hammingNorm w) :
    ∃ i ∈ T, ∀ s, 0 < hammingNorm (withBit w i s) := by
  obtain ⟨y, hy, y', hy', ne⟩ := one_lt_card.1 several
  simp only [mem_filter, mem_univ, true_and] at hy hy'
  obtain ⟨i, hi, differ⟩ : ∃ i ∈ T, y i ≠ y' i := by simpa using mt (apart y y' hy hy') ne
  refine ⟨i, hi, fun s => hammingNorm_pos_iff.2 (Function.ne_iff.2 ?_)⟩
  obtain bit | bit := (by decide : ∀ s t t' : F₂, t ≠ t' → t = s ∨ t' = s) s _ _ differ
  · exact ⟨y, withBit_ne_zero_iff.2 ⟨bit, hy⟩⟩
  · exact ⟨y', withBit_ne_zero_iff.2 ⟨bit, hy'⟩⟩

/-- If `a + b` bits tell the errors apart, then a product of two polynomials of the degrees `a` and `b` picks out one of
them. This is a nonzero entry of the pairing. -/
theorem pairingRank_pos (apart : TellsApart T w) (few : #T ≤ a + b) (nonzero : w ≠ 0) : 0 < pairingRank w id a b := by
  obtain ⟨y₀, error⟩ := Function.ne_iff.1 nonzero
  obtain ⟨T', sub, size⟩ := exists_subset_card_eq (min_le_right b #T)
  have sizes := card_sdiff_add_card_eq_card sub
  let agrees (S : Finset ι) (y : ι → F₂) := ∏ i ∈ S, (y i + (y₀ i + 1))
  have degree {S d} (le : #S ≤ d) : HasDegreeLEIn id (agrees S) d :=
    (HasDegreeLEIn.prod fun i _ => (HasDegreeLEIn.coord i).add (.const _)).mono (by simpa using le)
  have product (y) : agrees (T \ T') y * agrees T' y = if ∀ i ∈ T, y i = y₀ i then 1 else 0 := by
    simp only [agrees, prod_sdiff sub]
    simp only [F₂.add_add_one, prod_boole]
    congr
  have entry : ∑ y, agrees (T \ T') y * agrees T' y * w y = w y₀ := by
    simp only [product, ite_mul, one_mul, zero_mul]
    rw [Fintype.sum_eq_single y₀, ite_eq_left fun _ _ => rfl]
    exact fun y ne => ite_eq_right_iff.2 fun same => by_contra fun hy => ne (apart y y₀ hy error same)
  calc 0 < (pairing w (fun _ : Unit => agrees (T \ T')) fun _ : Unit => agrees T').rank :=
        rank_pos_iff.2 fun zero => error (entry ▸ congrFun₂ zero () ())
    _ ≤ pairingRank w id a b := rank_le_pairingRank (fun _ => degree (by omega)) fun _ => degree (by omega)

/-- The rank counts the errors, up to `min a b + 1` of them. -/
theorem le_pairingRank (apart : TellsApart T w) (few : #T ≤ a + b) :
    min (hammingNorm w) (min a b + 1) ≤ pairingRank w id a b := by
  induction T using Finset.strongInduction generalizing w a b with | H T ih => ?_
  obtain rfl | nonzero := eq_or_ne w 0
  · simp
  by_cases small : min (hammingNorm w) (min a b + 1) ≤ 1
  · exact small.trans (apart.pairingRank_pos few nonzero)
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  -- Split the errors by a bit. Each part loses one degree, and their ranks add up.
  obtain ⟨i, hi, nonempty⟩ := apart.exists_split (by omega)
  have fewer := card_erase_of_mem hi
  have ones := ih _ (erase_ssubset hi) (a := a) (b := b + 1) (apart.erase i 1) (by omega)
  have zeros := ih _ (erase_ssubset hi) (a := a + 1) (b := b) (apart.erase i 0) (by omega)
  have total : hammingNorm w ≤ hammingNorm (withBit w i 1) + hammingNorm (withBit w i 0) := by
    have sum : withBit w i 1 + withBit w i 0 = w := by ext y; simp [withBit_one, withBit_zero, sub_mul]
    simpa only [sum] using hammingNorm_add_le (withBit w i 1) (withBit w i 0)
  have ranks : pairingRank (withBit w i 1) id a (b + 1) + pairingRank (withBit w i 0) id (a + 1) b ≤
      pairingRank w id (a + 1) (b + 1) := by
    rw [withBit_one, withBit_zero]
    exact pairingRank_split (.coord i) fun y => (by decide : ∀ s : F₂, s * (1 - s) = 0) (y i)
  have := nonempty 0
  have := nonempty 1
  omega

end TellsApart

end

/-! ## Errors in a window -/

/-- **Lemma 5.2.** No `D` errors explain a word if and only if the pairing `(p, p') ↦ w (p p')` has rank greater than
`D`. The paper takes `a = b = K / 2`. -/
theorem lt_weight_iff_lt_pairingRank {n a b D : ℕ} {R : Submodule F₂ (Fin n → F₂)} [Fintype R] {w : Word n}
    (large : leastDegree D ≤ a + b) (ha : D ≤ a) (hb : D ≤ b) :
    D < weight (reedMuller R (a + b)) w ↔ D < pairingRank w (fun z (ℓ : R) => ℓ.1 ⬝ᵥ z) a b := by
  constructor
  · intro heavy
    obtain ⟨ψ, many⟩ := Law.exists_of_pr_pos _ (lt_of_lt_of_le (by norm_num) (pr_many_odd large heavy))
    have apart : TellsApart univ (push (hash ψ) w) := fun _ _ _ _ same => funext fun i => same i (mem_univ i)
    calc D < min (numOdd ψ w) (min a b + 1) := by omega
      _ ≤ pairingRank (push (hash ψ) w) id a b := apart.le_pairingRank (by simp)
      _ = pairingRank w (hash ψ) a b := congrArg rank (ext fun i j => dotProduct_push (hash ψ) w _)
      _ ≤ _ := pairingRank_mono fun i => form_mem_reedMuller (ψ i)
  · refine lt_imp_lt_of_le_imp_le fun light => ?_
    obtain ⟨x, few, explains⟩ := weight_le_iff.1 light
    calc _ = pairingRank x (fun z (ℓ : R) => ℓ.1 ⬝ᵥ z) a b :=
          congrArg rank (ext fun i j => (explains _ (HasDegreeLEIn.mul (monomial_mem _ i) (monomial_mem _ j))).symm)
      _ ≤ D := pairingRank_le_hammingNorm.trans few

end TestableCodes
