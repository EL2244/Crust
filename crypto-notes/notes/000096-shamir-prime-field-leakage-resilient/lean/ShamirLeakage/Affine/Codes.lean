import ShamirLeakage.Affine.Spread
import ShamirLeakage.Relations.Few

/-!
# The two codes

The directions form a code with independent entries, and the linear relations with a fixed modulus form a code that is
list recoverable. This is all that Lemma 15.3 uses about Reed–Solomon codes.
-/

noncomputable section

namespace ShamirLeakage.Affine

open Finset Polynomial

variable {p : ℕ} [Fact p.Prime] {I J : Finset (ZMod p)} {Z Q : (ZMod p)[X]} {k r s ℓ : ℕ}

/-- The values of the direction `Z g`, for `g` of degree less than `r`. -/
def direction (Z : (ZMod p)[X]) (r : ℕ) : degreeLT (ZMod p) r →ₗ[ZMod p] ZMod p → ZMod p where
  toFun g z := (Z * g.val).eval z
  map_add' f g := by ext; simp [mul_add]
  map_smul' c g := by ext; simp [mul_left_comm]

theorem independent_direction (hZ : ∀ z ∈ J, Z.eval z ≠ 0) (le : s ≤ r) : IndependentEntries (direction Z r) J s := by
  intro T sub size y
  obtain ⟨g, hg, values⟩ := exists_mem_degreeLT_eval_eq (s := T) Function.injective_id.injOn fun z => y z / Z.eval z
  refine ⟨⟨g, degreeLT_mono (size.trans_le le) hg⟩, fun z hz => ?_⟩
  show (Z * g).eval z = y z
  rw [eval_mul, show g.eval z = _ from values z hz, mul_div_cancel₀ _ (hZ z (sub hz))]

/-- The probability of a set of directions, as a count. -/
theorem pr_randomMultiple_iff {E : ℕ} (G : (ZMod p)[X] → Prop) [DecidablePred G] :
    2⁻¹ ^ (E * k) ≤ (randomMultiple Z r).pr G ↔
      Fintype.card (degreeLT (ZMod p) r) ≤ (2 ^ E) ^ k * #{g : degreeLT (ZMod p) r | G (Z * g.val)} := by
  rw [randomMultiple, randomPoly_eq, law_map, law, Law.pr_map, pr_unif, inv_pow, ← one_div,
    div_le_div_iff₀ (by positivity) (Nat.cast_pos.2 Fintype.card_pos), one_mul, pow_mul, mul_comm]
  norm_cast

/-- The linear relations with modulus `Q` that involve only the parties in `J`. -/
def linearRelations (I J : Finset (ZMod p)) (Q : (ZMod p)[X]) (k : ℕ) : Submodule (ZMod p) (ZMod p → ZMod p) where
  carrier := {v | Orthogonal I v Q (k - k / 100) ∧ ∀ z ∉ J, v z = 0}
  zero_mem' := ⟨.zero, fun _ _ => rfl⟩
  add_mem' hv hw := ⟨hv.1.add hw.1, fun z hz => by simp [hv.2 z hz, hw.2 z hz]⟩
  smul_mem' c _ hv := ⟨hv.1.const_mul c, fun z hz => by simp [hv.2 z hz]⟩

/-- If the modulus has no root in `J`, distinct relations are far apart, so few take their entries from short lists. -/
theorem listRecoverable_linearRelations (lists : ListsGiveFew I k (ℓ + 1)) (hk : 8 ≤ k) (hs : s ≤ k / 4) (hQ : Q ≠ 0)
    (deg : Q.natDegree ≤ k / 100) (hJ : ∀ z ∈ J, z ∈ I ∧ Q.eval z ≠ 0) :
    ListRecoverable (linearRelations I J Q k) J s ℓ (2 ^ k) := by
  intro S short 𝓕 h𝓕
  have dual (v) (hv : v ∈ 𝓕) : NearlyDual I k v Q := ⟨hQ, deg, (h𝓕 v hv).1.1⟩
  suffices (#𝓕 : ℝ) ≤ few k by exact_mod_cast this.trans (by simpa using few_pow_le (B := 1) hk : few k ≤ 2 ^ k)
  refine lists _ Unit 𝓕 univ (fun v _ => v) (fun _ z => if z ∈ J ∧ #(S z) ≤ ℓ then S z else {0}) (by simp)
    (fun _ _ z => ?short) (fun v hv _ _ => ⟨⟨Q, dual v hv⟩, ?listed⟩) fun v hv w hw near => ?distinct
  case short =>
    split_ifs with h
    exacts [h.2.trans ℓ.le_succ, by simp]
  case listed =>
    refine (card_le_card fun z hz => ?_).trans (short.trans hs)
    have inside := (h𝓕 v hv).2 z
    have outside := (h𝓕 v hv).1.2 z
    simp only [mem_filter, apply_ite (v z ∈ ·), mem_singleton] at hz ⊢
    grind
  case distinct =>
    ext z
    by_cases hz : z ∈ J
    · exact (dual v hv).eq_of_not_far (dual w hw) (by have := near () (mem_univ _); omega) (hJ z hz).1 (hJ z hz).2
        (hJ z hz).2
    · rw [(h𝓕 v hv).1.2 z hz, (h𝓕 w hw).1.2 z hz]

end ShamirLeakage.Affine
