import ThreeXors.Background.Circuits.AffineMapsOfGroups
import ThreeXors.Background.RandomizedEncodings.PolynomialTimeLocalEncoding
import ThreeXors.Pads.TwoPartDecomposition.DecompositionAndItsSteps
import ThreeXors.Pads.TwoPartDecomposition.MergingOneLevel

/-! # One digest for many pointers

A form of Proposition 17.16 (`mergeSt`). The digests of small groups of lists become the lists of the next level, and
all the groups at one level use the same teams. So one short digest serves many pointers with few blocks. -/

open scoped Classical

noncomputable section
namespace Pke.Halving.Mg
open Filter Finset Function Pke.NormalForm Pke.LookupMatrices

/-- Composing `i` levels, each for groups of `2 ^ j` lists, gives a digest for `2 ^ (j i)` lists. Each level adds
`2 ^ j` teams of `k` blocks, and stretches the length by the factor `U (1 + k (j + 1))`. -/
theorem exists_digest_of_levels {k U j f lo N R : ℕ} (hU : 1 ≤ U)
    (ref : ∀ lam, lo ≤ lam → lam ≤ N → Pke.Halving.Ref k lam f U R) (i : ℕ) :
    ∀ lam, lo ≤ lam → lam * (U * (1 + k * (j + 1))) ^ i ≤ N →
      ∃ (A T C : Type) (_ : Fintype A) (_ : Fintype T) (_ : Fintype C),
        Fintype.card A = 2 ^ (j * i) ∧ Fintype.card T = i * (2 ^ j * k) ∧ Fintype.card C ≤ (2 ^ (j * i) * R) ^ i ∧
        FMT A (Fin lam) T (Fin f) (Fin (lam * (U * (1 + k * (j + 1))) ^ i)) C (Fin R) := by
  have pos : 0 < U * (1 + k * (j + 1)) := Nat.mul_pos hU (by omega)
  induction i with
  | zero =>
    intro lam _ _
    exact ⟨Unit, Empty, Unit, inferInstance, inferInstance, inferInstance, by simp, by simp, by simp,
      (FMT.single_list (I := Fin lam) (J := Fin f)).pad injective_id injective_id injective_id
        (Fin.castLE_injective (by simp))⟩
  | succ i ih =>
    intro lam one top
    have up : lam ≤ lam * (U * (1 + k * (j + 1))) := Nat.le_mul_of_pos_right _ pos
    have e : lam * (U * (1 + k * (j + 1))) * (U * (1 + k * (j + 1))) ^ i = lam * (U * (1 + k * (j + 1))) ^ (i + 1) := by
      rw [pow_succ]; ring
    -- The first level uses the maps for lists of this length. By induction, the other levels serve its digests.
    obtain ⟨l, hl, B, B', ρ, hB, few, fewJ⟩ := ref lam one ((Nat.le_mul_of_pos_right _ (Nat.pow_pos pos)).trans top)
    obtain ⟨A, T, C, _, _, _, cA, cT, cC, h⟩ := ih _ (one.trans up) (e.trans_le top)
    obtain ⟨em⟩ : Nonempty (Fin l ⊕ Fin k × Option (Fin j) × Fin (lam * U) ↪ Fin (lam * (U * (1 + k * (j + 1))))) :=
      Function.Embedding.nonempty_of_card_le (by
        simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
        calc _ ≤ lam * U + k * ((j + 1) * (lam * U)) := Nat.add_le_add_right hl _
          _ = _ := by ring)
    generalize hsm : (univ.filter fun E : Finset (Fin lam) => #E ≤ ρ) = sm at few
    generalize hsn : (univ.filter fun E : Finset (Fin f) => #E ≤ ρ) = sn at fewJ
    have hs (E : Finset (Fin lam)) (hE : #E ≤ ρ) : E ∈ sm := hsm ▸ mem_filter.2 ⟨mem_univ _, hE⟩
    have hn (E : Finset (Fin f)) (hE : #E ≤ ρ) : E ∈ sn := hsn ▸ mem_filter.2 ⟨mem_univ _, hE⟩
    have few' : Fintype.card sm ≤ R := by rw [Fintype.card_coe]; exact few
    have fewJ' : Fintype.card sn ≤ R := by rw [Fintype.card_coe]; exact fewJ
    obtain ⟨eD⟩ : Nonempty (sn ↪ Fin R) :=
      Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact fewJ')
    -- Lemma 17.14 gives the first level, and Lemma 17.15 composes it with the others.
    have first := ((level hB sm hs sn hn j).pad injective_id injective_id injective_id em.injective).more_coefficients
      injective_id eD.injective
    refine ⟨_, _, _, inferInstance, inferInstance, inferInstance, ?_, ?_, ?_,
      (first.comp h).pad injective_id injective_id injective_id (Fin.castLE_injective e.le)⟩
    -- Count the lists, the blocks and the coefficients.
    · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, cA]
      rw [← pow_add, mul_add, mul_one]
    · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, cT]
      ring
    · have cV : Fintype.card (V j) = 2 ^ j := by simp
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, cA, cV]
      have m : 2 ^ (j * i) * R ≤ 2 ^ (j * (i + 1)) * R :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ i.le_succ))
      calc _ ≤ 2 ^ (j * i) * (2 ^ j * R * (2 ^ (j * (i + 1)) * R) ^ i) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ few') (cC.trans (Nat.pow_le_pow_left m i)))
        _ = _ := by rw [pow_succ (2 ^ (j * (i + 1)) * R) i, mul_add j, mul_one, pow_add]; ring

/-- The digest of `i` levels for pointers of `f` bits, which are first padded to the length `r k f`. If the total
stretch is small compared with `2 ^ l`, then the dimension bounds are at most `2 ^ (f / 2 ^ l)`. -/
theorem whole {k U lo j i r l K f : ℕ} (hk : 1 ≤ k) (hU : 1 ≤ U) (hr : 1 ≤ r) (hi : 1 ≤ i)
    (ref : ∀ f lam, lo ≤ lam → r * (k * f) ≤ lam → Pke.Halving.Ref k lam f U (2 ^ (lam / 2 ^ (2 * l))))
    (small : 2 * i * (r * k * (U * (1 + k * (j + 1))) ^ i) ≤ 2 ^ l) (hK : K ≤ 2 ^ (j * i))
    (hf : lo + 2 * (j * i * i) * 2 ^ l ≤ f) :
    FMerge K f (i * (2 ^ j * k)) (f * (r * k * (U * (1 + k * (j + 1))) ^ i)) (2 ^ (f / 2 ^ l)) (2 ^ (f / 2 ^ l)) := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  have comm (v : ℕ) : r * (k * f) * v = f * (r * k * v) := by ring
  have len := (comm ((U * (1 + k * (j + 1))) ^ i)).le
  clear comm
  have f0 : f ≤ r * (k * f) := (Nat.le_mul_of_pos_left _ hk).trans (Nat.le_mul_of_pos_left _ hr)
  have lof : lo ≤ f := (Nat.le_add_right _ _).trans hf
  -- With the total stretch τ, every level has at most 2 ^ X monomials, and 2 i X is at most f / 2 ^ l.
  generalize r * k * (U * (1 + k * (j + 1))) ^ i = τ at *
  obtain ⟨X, hX⟩ : ∃ X, X = f * τ / 2 ^ (2 * l) := ⟨_, rfl⟩
  have L0 := Nat.two_pow_pos l
  have X1 : X * (2 ^ l * 2 ^ l) ≤ f * τ := by rw [← pow_add, ← two_mul, hX]; exact Nat.div_mul_le_self ..
  have div {x : ℕ} (h : x * τ ≤ 2 ^ l) : x * X ≤ f / 2 ^ l := by
    refine (Nat.le_div_iff_mul_le L0).2 (Nat.le_of_mul_le_mul_right ?_ L0)
    calc _ = x * (X * (2 ^ l * 2 ^ l)) := by ring
      _ ≤ x * (f * τ) := Nat.mul_le_mul_left _ X1
      _ = f * (x * τ) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h
  have d1 := div small
  have d2 : X ≤ f / 2 ^ l := (Nat.le_mul_of_pos_left _ (Nat.mul_pos two_pos hi)).trans d1
  have d3 : 2 * (j * i * i) ≤ f / 2 ^ l := (Nat.le_div_iff_mul_le L0).2 ((Nat.le_add_left _ _).trans hf)
  -- Compose the levels.
  obtain ⟨A, T, C, _, _, _, cA, cT, cC, h⟩ :=
    exists_digest_of_levels (k := k) (j := j) (f := f) (lo := r * (k * f)) (N := f * τ) (R := 2 ^ X) hU
    (fun lam a b => by
      obtain ⟨l', hl, B, B', ρ, hB, few, fewJ⟩ := ref f lam (lof.trans (f0.trans a)) a
      have le : 2 ^ (lam / 2 ^ (2 * l)) ≤ 2 ^ X := pow (hX ▸ Nat.div_le_div_right b)
      exact ⟨l', hl, B, B', ρ, hB, few.trans le, fewJ.trans le⟩) i (r * (k * f)) le_rfl len
  -- Adjust the index sets to those of the statement.
  obtain ⟨eA⟩ : Nonempty (Fin K ↪ A) := Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, cA]; exact hK)
  obtain ⟨eC⟩ : Nonempty (C ↪ Fin (2 ^ (f / 2 ^ l))) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin]
    refine cC.trans ?_
    rw [← pow_add, ← pow_mul]
    refine pow ?_
    have e : 2 * i * X = 2 * (X * i) := by ring
    rw [add_mul]; omega)
  exact ((h.pad eA.injective (Fin.castLE_injective f0) injective_id (Fin.castLE_injective len)).more_coefficients
    eC.injective (Fin.castLE_injective (pow d2))).rename_blocks (Fintype.equivFinOfCardEq cT)

/-- The linear inequalities between the exponents in `nums`. -/
theorem digest_exponent_bounds {w y a b c d e p : ℕ} (w2 : 2 ≤ w) (hw : 64 * w ≤ y) (h1 : y ≤ a) (h2 : a * 2 ≤ b)
    (h3 : a ≤ c) (h4 : c * 4 ≤ d) (h5 : d ≤ p) (h6 : 64 * p ≤ e) :
    17 * w + (b + a) ≤ b * 2 ∧ b + 2 ≤ b * 2 ∧ a + (6 * w + 1) ≤ 2 * a ∧ 22 * p + a + 2 * c ≤ 23 * p ∧
    1 + 17 * w + 23 * p ≤ e := by
  omega

/-- A simpler bound on the stretch of one level. -/
theorem level_stretch_le {k U a : ℕ} (hk : 1 ≤ k) : U * (1 + k * (a + 1)) ≤ k * U * (a + 2) :=
  calc _ ≤ U * (k + k * (a + 1)) := Nat.mul_le_mul_left _ (Nat.add_le_add_right hk _)
    _ = _ := by ring

/-- For `2 ^ (17 w)` levels with `j = 2 ^ (6 w)`, these are the bounds on the number of blocks and on the total stretch,
which is small compared with the number of pointers. -/
theorem nums {w k U : ℕ} (w2 : 2 ≤ w) (hw : 64 * w ≤ 2 ^ w) (hk : 1 ≤ k) (hU : 1 ≤ U) (h : k * U ≤ 2 ^ 2 ^ (4 * w)) :
    2 ^ (17 * w) * (2 ^ 2 ^ (6 * w) * k) ≤ 2 ^ 2 ^ (6 * w + 1) ∧
    2 ^ (22 * w * 2 ^ (22 * w)) * k * (U * (1 + k * (2 ^ (6 * w) + 1))) ^ 2 ^ (17 * w) ≤ 2 ^ (23 * w * 2 ^ (22 * w)) ∧
    2 * 2 ^ (17 * w) * 2 ^ (23 * w * 2 ^ (22 * w)) ≤ 2 ^ 2 ^ (23 * w) := by
  -- Compare the powers of two that occur in the exponents.
  have n1 : w ≤ 4 * w ∧ 4 * w + 1 ≤ 6 * w ∧ 4 * w ≤ 21 * w ∧ 21 * w + 2 ≤ 22 * w ∧ 4 * w + 17 * w = 21 * w ∧
      w + 22 * w = 23 * w ∧ 0 < w := by
    clear hw h
    omega
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := n1
  have pw {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  have k1 : k ≤ 2 ^ 2 ^ (4 * w) := (Nat.le_mul_of_pos_right _ hU).trans h
  have a2 : 2 ^ (4 * w) * 2 ≤ 2 ^ (6 * w) := (pow_succ 2 (4 * w)).ge.trans (pw n2)
  have a3 : 2 ^ (6 * w + 1) = 2 ^ (6 * w) * 2 := pow_succ 2 (6 * w)
  have a5 : 2 ^ (21 * w) * 4 ≤ 2 ^ (22 * w) := (pow_add 2 (21 * w) 2).ge.trans (pw n4)
  have a6 : 2 ^ (4 * w) * 2 ^ (17 * w) ≤ 2 ^ (21 * w) := (pow_add 2 (4 * w) (17 * w)).ge.trans (pw n5.le)
  have a8 : 64 * (w * 2 ^ (22 * w)) ≤ 2 ^ (23 * w) :=
    ((mul_assoc 64 w _).ge.trans (Nat.mul_le_mul_right _ hw)).trans ((pow_add 2 w (22 * w)).ge.trans (pw n6.le))
  obtain ⟨e1, e2, e3, e4, e5⟩ := digest_exponent_bounds w2 hw (pw n1) a2 (pw n3) a5 (Nat.le_mul_of_pos_left _ n7) a8
  refine ⟨?_, ?_, ?_⟩
  -- The number of blocks.
  · refine (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ k1).trans (pow_add 2 _ _).ge)).trans
      ((pow_add 2 _ _).ge.trans (pw ?_))
    exact e1.trans a3.ge
  -- The total stretch.
  · have v1 : U * (1 + k * (2 ^ (6 * w) + 1)) ≤ 2 ^ (2 * 2 ^ (4 * w)) :=
      (level_stretch_le hk).trans ((Nat.mul_le_mul h (e2.trans a3.ge)).trans ((pow_add 2 _ _).ge.trans (pw e3)))
    have v2 : (U * (1 + k * (2 ^ (6 * w) + 1))) ^ 2 ^ (17 * w) ≤ 2 ^ (2 * 2 ^ (21 * w)) :=
      (Nat.pow_le_pow_left v1 _).trans
      ((pow_mul 2 _ _).ge.trans (pw ((mul_assoc 2 _ _).le.trans (Nat.mul_le_mul_left 2 a6))))
    refine (Nat.mul_le_mul ((Nat.mul_le_mul_left _ k1).trans (pow_add 2 _ _).ge) v2).trans
      ((pow_add 2 _ _).ge.trans (pw ?_))
    rw [mul_assoc 22, mul_assoc 23]
    exact e4
  -- The stretch times the number of levels is below the number of pointers.
  · have t : 2 * 2 ^ (17 * w) ≤ 2 ^ (1 + 17 * w) := (pow_add 2 1 (17 * w)).ge
    refine (Nat.mul_le_mul_right _ t).trans ((pow_add 2 _ _).ge.trans (pw ?_))
    rw [mul_assoc 23]
    exact e5

end Pke.Halving.Mg

namespace Pke.Halving
open Filter Mg

/-- Take `2 ^ (17 w)` levels, each for groups of `2 ^ 2 ^ (6 w)` lists. -/
theorem mergeSt (Re : RefereeMapsExist) : OneLookup := by
  have ev : ∀ᶠ w : ℕ in atTop, 64 * w ≤ 2 ^ w := by growth
  obtain ⟨w₀, Re⟩ := eventually_atTop.1 Re
  obtain ⟨w₁, ev⟩ := eventually_atTop.1 ev
  refine eventually_atTop.2 ⟨w₀ + w₁ + 2, fun w hw => ?_⟩
  have b : w₀ ≤ w ∧ w₁ ≤ w ∧ 2 ≤ w ∧ 23 * w ≤ 6 * w + 17 * w := by
    clear Re ev
    omega
  obtain ⟨k, U, lo, hk, hU, size, ref⟩ := Re w b.1
  obtain ⟨n1, n2, n3⟩ := nums b.2.2.1 (ev w b.2.1) hk hU size
  have ji : 2 ^ (23 * w) ≤ 2 ^ (6 * w) * 2 ^ (17 * w) :=
    (Nat.pow_le_pow_right two_pos b.2.2.2).trans (pow_add 2 (6 * w) (17 * w)).le
  exact ⟨_, _, _, Nat.mul_pos (Nat.two_pow_pos _) (Nat.mul_pos (Nat.two_pow_pos _) hk), n1, n2, fun K hK f hf =>
    whole (j := 2 ^ (6 * w)) (i := 2 ^ (17 * w)) (l := 2 ^ (23 * w)) hk hU (Nat.two_pow_pos _) (Nat.two_pow_pos _) ref
      ((Nat.mul_le_mul_left _ n2).trans n3) (le_trans hK (Nat.pow_le_pow_right two_pos ji)) hf⟩

end Pke.Halving
