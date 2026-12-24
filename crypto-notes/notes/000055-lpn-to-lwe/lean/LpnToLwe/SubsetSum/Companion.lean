import DecodingToLWE.Statements
import LpnToLwe.Statements
import LpnToLwe.SubsetSum.Main
import Shared.Cryptography.Noise.LPN

/-!
# Translating to and from the companion paper (note 000056)

We restate our results on subset sum as the three hypotheses of *Hard decoding implies high-noise LWE*, and its
conclusions as those of Theorem 1.3. That paper writes the lists side by side as one matrix, and the choices as a
uniform *regular* vector, which has exactly one 1 in each list.
-/

namespace LpnToLwe
open Complexity Cryptography Filter Finset Matrix

variable {q u w B S T a : ℕ} [NeZero q] [NeZero B] {ε δ : ℝ}

/-- Column `j` is entry `j / w` of list `j % w`. -/
def placeOf (w B : ℕ) : Fin (w * B) ≃ Fin w × Fin B :=
  ((finCongr (mul_comm w B)).trans finProdFinEquiv.symm).trans (.prodComm _ _)

theorem onePerBlock_iff (x : Str (w * B)) :
    DecodingToLWE.OnePerBlock w x ↔ ∃ key : Fin w → Fin B, selection key ∘ placeOf w B = x := by
  have list (j) (l : Fin w) : j.val % w = l ↔ (placeOf w B j).1 = l := (Fin.ext_iff (a := (placeOf w B j).1)).symm
  refine ⟨fun h => ?_, ?_⟩
  · choose pick chosen unique using fun l : Fin w => h l l.2
    refine ⟨fun l => (placeOf w B (pick l)).2, funext fun j => ?_⟩
    have : (placeOf w B (pick (placeOf w B j).1)).2 = (placeOf w B j).2 ↔ x j = 1 :=
      ⟨fun e => (placeOf w B).injective (Prod.ext ((list _ _).1 (chosen _).1) e) ▸ (chosen _).2,
        fun one => by rw [← unique _ j ⟨rfl, one⟩]⟩
    simp only [Function.comp, selection, this]
    rcases F2.eq_zero_or_one (x j) with e | e <;> simp [e]
  · rintro ⟨key, rfl⟩ l hl
    refine ⟨(placeOf w B).symm (⟨l, hl⟩, key ⟨l, hl⟩), ⟨(list _ ⟨l, hl⟩).2 (by simp), by simp [selection]⟩,
      fun j ⟨block, one⟩ => (Equiv.eq_symm_apply _).2 ?_⟩
    rw [← (list j ⟨l, hl⟩).1 block]
    exact Prod.ext rfl (Eq.symm (by simpa [selection] using one))

/-- A uniform regular vector is the selection of uniform choices. -/
theorem regular_eq (R : Type) [CommRing R] :
    DecodingToLWE.regular R (w * B) w = law fun key : Fin w → Fin B => selection key ∘ placeOf w B := by
  classical
  have some : (univ.filter (DecodingToLWE.OnePerBlock (n := w * B) w)).Nonempty :=
    ⟨_, mem_filter.2 ⟨mem_univ _, (onePerBlock_iff _).2 ⟨0, rfl⟩⟩⟩
  have inj : Function.Injective fun key : Fin w → Fin B => selection (R := F2) key ∘ placeOf w B := fun key key' e =>
    funext fun l => by simpa [selection] using congrFun e ((placeOf w B).symm (l, key' l))
  rw [DecodingToLWE.regular, unif_cond _ some, ← law_eq_unifOn_of_injective inj some fun x => by simp [onePerBlock_iff],
    law_map]
  refine law_congr fun key => funext fun j => ?_
  simp only [Function.comp, selection]
  split_ifs
  exacts [Nat.cast_one, Nat.cast_zero]

/-- Our form of subset sum gives the companion paper's, against ordinary circuits. -/
theorem decisionHard_of_subsetSum [Bits (ZMod q)] (h : subsetSum (Fin u → ZMod q) (Fin w) (Fin B) ≋[T, ε] unif _)
    (add : AddsIn (ZMod q) a) (size : S + (u * (w * B * a) + u * a) ≤ T) (small : ε ≤ δ) :
    (DecodingToLWE.subsetSum q u w B).DecisionHard S δ := by
  have matrix := h.planted_map (rhs' := fun key (A : Matrix (Fin u) (Fin (w * B)) (ZMod q)) =>
    A *ᵥ (selection key ∘ placeOf w B) + 0) (fun P i j => P (placeOf w B j) i) id
    (fun A => ⟨fun c i => A i ((placeOf w B).symm c), by ext; simp⟩) Function.surjective_id
    fun key _ P => funext fun i => by
      rw [add_zero, id, Finset.sum_apply, ← dotProduct_selection (P · i)]
      exact (placeOf w B).sum_comp fun c => P c i * selection key c
  refine ((matrix.congr ?_ unif_prod_unif.symm).indist
    (HasCirc.mono (((add.vector _).vector u).prod (add.vector u)) (by omega))).mono (by omega) small
  ext φ
  simp only [NoisyEquations.ex_sample, DecodingToLWE.regularSum, regular_eq, planted, Law.ex_bind, ex_law]
  exact Law.ex_comm _ _ _

/-! ## Its hypotheses -/

/-- The first half of (18.1). -/
theorem allRatesLPN (hard : LPNHardAtEveryRate) : DecodingToLWE.AllRatesLPN .classical := fun φ range =>
  decisionLPN_polynomially_iff.1 (hard φ range.1 range.2)

/-- The second half of (18.1). -/
theorem binaryLists (hard : LPNHardAtEveryRate) : DecodingToLWE.BinaryLists .classical := fun ζ ⟨ζ0, ζ1⟩ c => by
  have large : ∀ᶠ n : ℕ in atTop, n ^ c + (n * (⌈(n : ℝ) ^ ζ⌉₊ * n * 1) + n * 1) ≤ n ^ (c + 4) ∧
    1 / (n : ℝ) ^ (c + 4) ≤ 1 / (n ^ c : ℕ) := by growth
  filter_upwards [binary_subsetSum_hard hard ζ0 ζ1 (c + 4), large, eventually_gt_atTop 0] with n h large hn
  have : NeZero n := .of_pos hn
  exact decisionHard_of_subsetSum (h _ (Nat.le_ceil _) (Fin n) (by simp) n le_rfl)
    (IsProj.op (· + ·) (by fun_prop) (by fun_prop)) large.1 large.2

/-- Proposition 18.3. -/
theorem longLists (hard : LPNHardAtEveryRate) (oneWay : WeakLinearSpaceOneWay) :
    DecodingToLWE.LongLists .classical 28 := fun ζ ⟨ζ0, ζ1⟩ e c => by
  have large : ∀ᶠ n : ℕ in atTop,
    n ^ c + (n * (⌈(n : ℝ) ^ ζ⌉₊ * n ^ 28 * (4 * (n ^ e) ^ 3)) + n * (4 * (n ^ e) ^ 3)) ≤ n ^ (c + 3 * e + 31) ∧
    1 / (n : ℝ) ^ (c + 3 * e + 31) ≤ 1 / (n ^ c : ℕ) := by growth
  filter_upwards [subsetSum_hard hard oneWay ζ0 ζ1 (c + 3 * e + 31), large, eventually_gt_atTop 0]
    with n h large hn J hQ
  have : NeZero n := .of_pos hn
  exact decisionHard_of_subsetSum (h J (hQ.trans (Nat.pow_le_pow_right hn (by omega))) (Fin (n ^ 28)) (by simp))
    (addsIn_zmod hQ) large.1 large.2

/-! ## Its conclusions -/

theorem lweHardUpTo_of_powersOfTwo (h : DecodingToLWE.LWEModuloPowersOfTwo .classical) (ε0 : 0 < ε) :
    LWEHardUpTo fun n => n ^ (1 / 2 - ε) := fun J s range c => by
  filter_upwards [h ε ε0 c c, range] with n h range m hm using (h (J n) m (s n) range.1 hm range.2).1

theorem lweHardForEveryModulus_of_anyModulus (h : DecodingToLWE.LWEWithAnyModulus .classical) (ε0 : 0 < ε) :
    LWEHardForEveryModulus ε := fun q _ s C range c => by
  filter_upwards [h ε ε0 (C + c) c, range, eventually_gt_atTop 0] with n h ⟨hq, wide⟩ hn m hm
  rw [max_le_iff] at wide
  exact h (q n) m (s n) (hq.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right hn (by omega))))
    (hm.trans (Nat.pow_le_pow_right hn (by omega)))
    ((div_le_comm₀ (by positivity) (lt_of_lt_of_le (by positivity) wide.1)).1 wide.2) wide.1

end LpnToLwe
