import EKEM.ChosenCiphertexts.Aborts
import EKEM.ChosenCiphertexts.Games
import EKEM.Correctness
import EKEM.Hashing.Identifiers

/-! # Inequality (13.1), averaged over the keys -/

noncomputable section
namespace EKEM

set_option exponentiation.threshold 2200

variable {A : Program Query} {U T Q q m : ℕ} {l : ℝ}

variable (A T m) in
/-- The chance of an interruption at key `i`, when all keys are generated honestly. -/
def honestlyInterrupted (i : Fin U) (seed : Fin U → List Bool) (mask : Fin U → Mask n) (H : Hash) : ℝ :=
  (allSome fun j => honestSource H (seed j) (mask j)).elim 0 fun keys =>
    interrupted A T m i (simulations uniformHalf keys H)

variable (A) in
/-- The probability of the output 1, given the random choices of the key generations. -/
def acceptanceGiven (seed : Fin U → List Bool) (mask : Fin U → Mask n) (b : Bool) (H : Hash) : ℝ :=
  (allSome fun j => keyGenWith H (seed j) (mask j)).elim 0 fun sk =>
    A.probIn H (realGame H sk b) [] ((List.ofFn fun i => (sk i).pk).flatMap PublicKey.encode) (· 0 = true)

theorem acceptanceGiven_mem (steps : A.CostsAtMost (fun _ => 1) T) (asks : A.CostsAtMost queries Q)
    (seed : Fin U → List Bool) (mask b H) : acceptanceGiven A seed mask b H ∈ Set.Icc (0 : ℝ) 1 :=
  elim_mem_unit _ fun sk => by
    rw [probIn_eq_plays asks steps]
    exact (Process.plays_mem ..).imp_right (·.trans_eq (Attacker.normSq_start _))

theorem HashedKEM.acceptance_eq (E : HashedKEM) (gen : Hash → List Bool → Mask n → Option E.Secret)
    (pk : E.Secret → List Bool)
    (h : ∀ H, E.keyGen H = (randomString 512).bind fun seed => law fun g => (gen H seed g).map fun sk => (pk sk, sk))
    (b : Bool) : E.acceptance A U b = ((randomString 512).iid (Fin U)).ex fun seed =>
      (unif (Fin U → Mask n)).ex fun mask => (randomOracle maxQuery).ex fun H =>
        (allSome fun j => gen H (seed j) (mask j)).elim 0 fun sk =>
          A.probIn H (E.game H (.ofFn fun i => (pk (sk i), sk i)) b) [] (List.ofFn fun i =>
            pk (sk i)).flatten (· 0 = true) := by
  simp only [Law.ex_comm _ (randomOracle maxQuery)]
  refine Law.ex_congr _ fun H => ?_
  simp only [h, Law.iid, Law.pi_bind, ← law_pi_eq_pi, Law.ex_bind, ex_law, mapM_ofFn, allSome_map]
  refine Law.ex_congr _ fun seed => Law.ex_congr _ fun mask => ?_
  cases allSome fun j => gen H (seed j) (mask j) <;>
    simp only [Option.map, Option.elim, List.flatMap_def, List.map_ofFn, Function.comp_def]

theorem acceptance_eq (b : Bool) : eKEM.acceptance A U b = ((randomString 512).iid (Fin U)).ex fun seed =>
    (unif (Fin U → Mask n)).ex fun mask => (randomOracle maxQuery).ex fun H => acceptanceGiven A seed mask b H := by
  simp only [acceptanceGiven, List.flatMap_def, List.map_ofFn, Function.comp_def]
  exact eKEM.acceptance_eq keyGenWith (fun sk : SecretKey => sk.pk.encode) (fun _ => rfl) b

/-- Two of the keys have the same identifier. -/
def Collide (seed : Fin U → List Bool) (mask : Fin U → Mask n) (H : Hash) : Prop :=
  ∃ p : Fin U × Fin U, p.1 ≠ p.2 ∧ ∃ sk sk', keyGenWith H (seed p.1) (mask p.1) = some sk ∧
    keyGenWith H (seed p.2) (mask p.2) = some sk' ∧ keyId H sk.pk = keyId H sk'.pk

theorem pr_collide_le (hU : U ≤ 2 ^ 32) {seed : Fin U → List Bool} (distinct : seed.Injective) (mask : Fin U → Mask n) :
    (randomOracle maxQuery).pr (Collide seed mask) ≤ 1 / 2 ^ 191 := by
  refine (Law.pr_exists_le_card_mul_const _ (p := 1 / 2 ^ 255) fun p => ?_).trans ?_
  · rw [Law.pr, ex_split (domain · ∈ [7, 8])]
    refine Law.ex_le_const _ fun H => ?_
    have keys (H' : Hash) : keyGenWith (fun x => if domain x ∈ [7, 8] then H' x else H x) = keyGenWith H := by
      funext seed g
      rw [keyGenWith, expand_congr (H' := H) fun x hx => ite_eq_right (by simp [hx]), keyGenWith]
    have ids (H' : Hash) : keyId (fun x => if domain x ∈ [7, 8] then H' x else H x) = keyId H' :=
      keyId_congr fun x hx => ite_eq_left hx
    change Law.pr _ _ ≤ _
    simp only [keys, ids]
    by_cases h : p.1 ≠ p.2 ∧ ∃ sk sk', keyGenWith H (seed p.1) (mask p.1) = some sk ∧
      keyGenWith H (seed p.2) (mask p.2) = some sk'
    · obtain ⟨ne, sk, sk', h, h'⟩ := h
      obtain ⟨⟨valid, -⟩, eq⟩ := honest_of_keyGenWith h
      obtain ⟨⟨valid', -⟩, eq'⟩ := honest_of_keyGenWith h'
      exact le_trans (Law.pr_mono _ fun H' => by simp [h, h'])
        ((pr_keyId_eq valid valid' (PublicKey.length_encode valid)
        (PublicKey.length_encode valid') (by rw [eq, eq']; exact distinct.ne ne)).trans (by norm_num))
    · rw [Law.pr_eq_zero _ fun _ ⟨ne, sk, sk', eq, eq', _⟩ => h ⟨ne, sk, sk', eq, eq'⟩]
      positivity
  · have : (U : ℝ) ≤ 2 ^ 32 := by exact_mod_cast hU
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    linarith [mul_le_mul this this U.cast_nonneg (by positivity)]

variable (hU : U ≤ 2 ^ 32) (steps : A.CostsAtMost (fun _ => 1) T) (asks : A.CostsAtMost queries Q)
  (superposed : A.CostsAtMost superposedQueries q) (hm : 1 ≤ m) (hl : 0 < l)
include hU steps asks superposed hm hl

/-- The bound for a hash function that is fixed apart from its pages. -/
theorem difference_le_of_base {seed : Fin U → List Bool} {mask : Fin U → Mask n} {base : Hash}
    (h : ¬ Collide seed mask base) :
    |(unif _).ex (fun P => acceptanceGiven A seed mask true (withPages base P)) -
      (unif _).ex fun P => acceptanceGiven A seed mask false (withPages base P)| ≤
        Q * (2.1 / 2 ^ 168 + 8.1 * 2 ^ 168 * ∑ i, failure base (seed i) (mask i)) + 1 / 2 ^ 274 + q * l +
          (1 + 1 / (m * l)) *
          ∑ i, (1 - 1 / 2 ^ 275) * (unif _).ex fun P => honestlyInterrupted A T m i seed mask (withPages base P) := by
  have same (P) : honestSource (withPages base P) = honestSource base := by
    funext seed g
    rw [honestSource, expand_withPages, honestSource]
  simp only [acceptanceGiven, honestlyInterrupted, keyGenWith_withPages, same]
  simp only [honestSource_eq, allSome_map]
  cases keys : allSome fun j => keyGenWith base (seed j) (mask j) with
  | none =>
    have : 0 ≤ ∑ i, failure base (seed i) (mask i) := Finset.sum_nonneg fun _ _ => Law.pr_nonneg ..
    simp only [Option.map_none, Option.elim_none, Law.ex_const, sub_self, abs_zero, mul_zero, Finset.sum_const_zero]
    positivity
  | some sk =>
    rw [allSome_eq_some] at keys
    let k : Keys U := ⟨base, sk, fun i => (honest_of_keyGenWith (keys i)).1,
      fun i j eq => by_contra fun ne => h ⟨(i, j), ne, _, _, keys i, keys j, eq⟩⟩
    have bad : (unif Coins).pr (¬ k.Good ·) ≤ ∑ i, failure base (seed i) (mask i) :=
      (Law.pr_mono _ fun c => by simp [Keys.Good, keys, k]).trans (Law.pr_exists_le ..)
    refine (k.real_sub_real_le hU steps asks superposed hm hl).trans (add_le_add ?_ le_rfl)
    gcongr

theorem advantage_le_honest : eKEM.advantage A U ≤ Q / 2 ^ 166 + 3 / 2 ^ 192 + q * l + (1 + 1 / (m * l)) *
    ∑ i : Fin U, (1 - 1 / 2 ^ 275) * ((randomString 512).iid (Fin U)).ex fun seed => (unif _).ex fun mask =>
      (randomOracle maxQuery).ex (honestlyInterrupted A T m i seed mask) := by
  let μ := ((randomString 512).iid (Fin U)).prod ((unif (Fin U → Mask n)).prod (randomOracle maxQuery))
  have few : (U : ℝ) ≤ 2 ^ 32 := by exact_mod_cast hU
  have seeds : ((randomString 512).iid (Fin U)).pr (¬ Function.Injective ·) ≤ 1 / 2 ^ 448 := by
    rw [Law.iid, randomString, ← law_pi_eq_pi, pr_law]
    refine le_trans (Law.pr_mono _ fun c => mt fun inj i j h => inj (List.ofFn_inj.1 h))
      ((pr_not_injective (ι := Fin U) (α := Chunk 512)).trans ?_)
    rw [Chunk.card, Fintype.card_fin]
    linarith [pow_le_pow_left₀ U.cast_nonneg few 2]
  have collisions : μ.pr (fun ω => Collide ω.1 ω.2.1 ω.2.2) ≤ 1 / 2 ^ 191 + 1 / 2 ^ 448 :=
    (Law.ex_le_add_pr ((randomString 512).iid (Fin U)) (by positivity)
      (fun seed => (unif _).ex_le_const fun mask => (randomOracle maxQuery).pr_le_one (Collide seed mask))
      fun seed h => Law.ex_le_const _ (pr_collide_le hU (not_not.1 h))).trans (add_le_add le_rfl seeds)
  have failures : ∑ i, μ.ex (fun ω => failure ω.2.2 (ω.1 i) (ω.2.1 i)) ≤ 2 ^ 32 * (0.54 / 2 ^ 370) := by
    refine (Finset.sum_le_sum fun i _ => ((randomString 512).iid (Fin U)).ex_le_const_support fun seed h =>
      (unif (Fin U → Mask n)).ex_le_const fun mask =>
        ex_failure (length_of_mem_randomString (Law.mem_support_pi.1 h i)) (mask i)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    gcongr
  have mem := acceptanceGiven_mem (U := U) steps asks
  have close (ω : (Fin U → List Bool) × (Fin U → Mask n) × Hash) :=
    difference_le_of_base hU steps asks superposed hm hl (seed := ω.1) (mask := ω.2.1) (base := ω.2.2)
  have bound (h₁ h₀) := abs_ex_sub_le_ex_add_pr μ h₁ h₀ close
  specialize bound (fun ω => ex_mem_unit _ fun _ => mem ..) (fun ω => ex_mem_unit _ fun _ => mem ..) fun ω => by
      have : 0 ≤ ∑ i, failure ω.2.2 (ω.1 i) (ω.2.1 i) := Finset.sum_nonneg fun _ _ => Law.pr_nonneg ..
      exact add_nonneg (by positivity) (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun i _ => mul_nonneg (by norm_num)
        (Law.ex_nonneg _ _ fun _ => (elim_mem_unit _ fun _ => interrupted_mem asks ..).1)))
  have real (b) : μ.ex (fun ω => (unif _).ex fun P => acceptanceGiven A ω.1 ω.2.1 b (withPages ω.2.2 P)) =
      eKEM.acceptance A U b := by
    simp only [acceptance_eq, μ, Law.ex_prod, ← ex_withPages]
  have honest (i) : μ.ex (fun ω => (unif _).ex fun P => honestlyInterrupted A T m i ω.1 ω.2.1 (withPages ω.2.2 P)) =
      ((randomString 512).iid (Fin U)).ex fun seed => (unif _).ex fun mask =>
        (randomOracle maxQuery).ex (honestlyInterrupted A T m i seed mask) := by
    simp only [μ, Law.ex_prod, ← ex_withPages]
  simp only [Law.ex_add, Law.ex_const, Law.ex_const_mul, Law.ex_sum, real, honest] at bound
  have nonneg : (0 : ℝ) ≤ Q := Q.cast_nonneg
  rw [HashedKEM.advantage]
  linarith [mul_le_mul_of_nonneg_left failures nonneg]

end EKEM
