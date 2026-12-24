import Mathlib
import BlockCiphers.Definitions.PseudorandomFunctions
import ThreeXors.Background.Circuits.LayersOfQuadraticPolynomials
import ThreeXors.Background.Translation.SumsAndAffineForms
import ThreeXors.IndependentFactors.ShallowCircuit.LabelAndFunctionCircuits
import Foundations.PolyTime.Search.Field
import Foundations.Prob.Bernoulli
import Foundations.Prob.Bias
import Foundations.Prob.Given
import Foundations.Prob.ParityGap

/-! A function on π bits with a pseudorandom truth table is a weak pseudorandom function for q samples, where
collisions add q²/2^π to the advantage (`Pseudorandom.weakPRF`). So a subexponentially secure family, at a suitable
length n^e, has both properties against size 2^(n^j) with advantage 2^(-n^j) for all large n (`keys`). -/

open scoped Classical

section
noncomputable section

namespace Pke

/-- Treat the points as advice; when they are distinct, the values form a restriction of the table. -/
theorem Pseudorandom.weakPRF {κ π s : ℕ} {ε : ℝ} {f : V κ → V π → F2} (h : Pseudorandom s ε f) (q : ℕ) :
    BiasedNoise.WeakPRF f q s (ε + q ^ 2 / 2 ^ π) := by
  have rare : ((unif (Fin q → V π)).pr fun x => ¬Function.Injective x) ≤ q ^ 2 / 2 ^ π := by
    simpa using pr_not_injective (ι := Fin q) (A := V π)
  rw [BiasedNoise.WeakPRF, Pseudorandom, ← law_equiv (Equiv.prodComm ..), ← law_id (Ω := _ × _)]
  exact Indist.law_prod_bad (Indist.nonneg h) rare fun x distinct =>
    Indist.map_proj (h.restrict (not_not.1 distinct)) (f := fun y => (x, y)) (by fun_prop)

end Pke
end
end

noncomputable section
namespace ThreeXors.Split
open ThreeXors ThreeXors.Bridge Filter Pke Pke.Keys Pke.Split

theorem exists_aff {m : Nat} {g : V m → F2} (h : IsAffine g) : ∃ c : V (m + 1), ∀ x, g x = aff c x := by
  obtain ⟨c, a, e⟩ := isAffine_iff.1 h
  refine ⟨Fin.lastCases c fun j => a ⟨j, ()⟩, fun x => ?_⟩
  rw [aff_eq, e, add_comm]
  simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
  exact congrArg (· + c) (Fintype.sum_bijective (κ := Idx (V m)) (fun i : Fin m => ⟨i, ()⟩)
    ⟨fun _ _ h => congrArg Sigma.fst h, fun i => ⟨i.1, rfl⟩⟩ _ (fun i => a i * bit i x) fun _ => rfl).symm

theorem program' {m S : Nat} {f : V m → F2} (h : HasProg f S) : ThreeXors.HasProgram f S := by
  obtain ⟨A, hA, e⟩ := hasProg_iff_pathSum.1 h
  choose c hc using fun u v => exists_aff (hA u v)
  let c' (u s : Nat) : V (m + 1) := if h : u < S + 1 ∧ s + 1 < S + 1 then c ⟨u, h.1⟩ ⟨s + 1, h.2⟩ else 0
  have key (x) (s) (hs : s ≤ S) (u : Fin (s + 1)) :
      nod c' s u x = nodeSum (fun u v => A u v x) (u.castLE (Nat.succ_le_succ hs)) := by
    induction s with
    | zero => obtain rfl : u = 0 := Fin.ext (by omega); exact (nodeSum_zero _).symm
    | succ s ih =>
      refine Fin.lastCases ?_ (fun j => ?_) u
      · rw [nod_last, nodeSum_of_ne _ (fun h => by simpa using congrArg Fin.val h)]
        refine Finset.sum_bij (fun u _ => u.castLE (by omega)) (fun u _ => Finset.mem_Iio.2 u.2)
          (fun _ _ _ _ h => Fin.castLE_injective _ h) (fun v hv => ⟨⟨v, Fin.lt_def.1 (Finset.mem_Iio.1 hv)⟩, Finset.mem_univ _, rfl⟩)
          fun u _ => ?_
        rw [ih (by omega), hc]
        simp only [c', dite_eq_left (show u.1 < S + 1 ∧ s + 1 < S + 1 by omega)]
        rfl
      · rw [nod_cast, ih (by omega)]
        rfl
  exact ⟨c', fun x => (e x).trans (key x S le_rfl (Fin.last S)).symm⟩

theorem formula_tower {m : Nat} (φ : Formula (Fin m)) :
    Pke.Split.HasTower (fun x : V m => (φ.val x : F2)) (6 * φ.depth) (2 ^ (10 * φ.depth)) := by
  induction φ with
  | var i => exact Split.IsAffine.hasTower (IsProj.apply i).isAffine
  | const c => exact Split.IsAffine.hasTower (IsAffine.const (β := F2) c)
  | gate op l r hl hr =>
    have top : HasProg (fun y : F2 × F2 => (op y.1 y.2 : F2)) 21 :=
      (HasProg.cases (T := 1) (S := 1) (a := fun y : F2 × F2 => y) (f := fun a _ => (op a.1 a.2 : F2))
        IsAffine.id.hasProgs fun a => (IsAffine.const (β := F2) _).hasProg).mono (by simp)
    have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
    have args : HasTowers (β := F2 × F2) (fun x : V m => (l.val x, r.val x)) (6 * max l.depth r.depth)
        (2 ^ (10 * max l.depth r.depth)) := fun j => match j with
      | .inl _ => hl.mono (by omega) (pow (by omega))
      | .inr _ => hr.mono (by omega) (pow (by omega))
    refine ((Split.HasProg.hasTower top (j := 5) (by decide)).subst args).mono (by simp only [Formula.depth]; omega) ?_
    have := Nat.two_pow_pos (10 * max l.depth r.depth)
    simp only [Formula.depth, len_prod, len_F2, mul_add, pow_add]
    omega

/-- Security of the curried family: if F is subexponentially secure, then for some e ≥ 2 and all large n
the curried family at n^e is pseudorandom and a weak PRF at bound 2^(n^j). -/
theorem keys {F : Family} (secure : Notions.SubexponentiallySecure F) (j : ℕ) : ∃ e, 2 ≤ e ∧ ∀ᶠ n : ℕ in atTop,
    Pseudorandom (2 ^ n ^ j) (1 / 2 ^ n ^ j) (curryFamily F (n ^ e)) ∧
      BiasedNoise.WeakPRF (curryFamily F (n ^ e)) (2 ^ n ^ j) (2 ^ n ^ j) (1 / 2 ^ n ^ j) := by
  obtain ⟨q, secure⟩ := secure
  obtain ⟨l₀, large⟩ := eventually_atTop.1 secure
  refine ⟨(j + 2) * (q + 1), by nlinarith, ?_⟩
  filter_upwards [eventually_ge_atTop l₀, eventually_ge_atTop 2] with n hn two
  generalize hl : n ^ ((j + 2) * (q + 1)) = l
  have low := hl.le
  have one : 1 ≤ n ^ j := Nat.one_le_pow _ _ (by omega)
  have four : 4 * n ^ j ≤ n ^ (j + 2) := by
    rw [pow_add, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left two 2)
  have pow {i : ℕ} (hi : i ≤ (j + 2) * (q + 1)) : n ^ i ≤ l := (Nat.pow_le_pow_right (by omega) hi).trans low
  have long := four.trans (pow (Nat.le_mul_of_pos_right _ q.succ_pos))
  have secure := large l (hn.trans ((pow_one n).ge.trans (pow (Nat.mul_pos (by omega) q.succ_pos))))
  have prf := indistinguishable_iff.1 (secure (n ^ j + 1)
    ((pow_le_pow_mul (show _ ≤ n ^ (j + 2) by omega) q).trans (pow (Nat.mul_le_mul_left _ q.le_succ))))
  replace prf : Pseudorandom (2 ^ n ^ j) (1 / 2 ^ (n ^ j + 1)) (curryFamily F l) :=
    Indist.mono prf (Nat.pow_le_pow_right two_pos (Nat.le_succ _)) (by simp)
  have rare : ((2 ^ n ^ j : ℕ) : ℝ) ^ 2 / 2 ^ l ≤ 1 / 2 ^ (n ^ j + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, Nat.cast_pow, Nat.cast_two, ← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ one_le_two (by omega)
  have half : (1 : ℝ) / 2 ^ (n ^ j + 1) + 1 / 2 ^ (n ^ j + 1) = 1 / 2 ^ n ^ j := by
    rw [pow_succ, ← div_div, add_halves]
  exact ⟨prf.mono le_rfl (half ▸ le_add_of_nonneg_left (by positivity)),
    (prf.weakPRF _).mono le_rfl le_rfl (half ▸ add_le_add le_rfl rare)⟩

end ThreeXors.Split
