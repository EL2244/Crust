import ThreeXors.AnyPredicate.ToParities.SearchAndDecisionProblems
import ThreeXors.Background.Circuits.AffineMapsOfGroups
import ThreeXors.Background.Circuits.UniversalTopology
import ThreeXors.Background.RandomizedEncodings.PolynomialTimeLocalEncoding
import ThreeXors.IndependentFactors.RunningTime.RelabeledSetSystems
import ThreeXors.PublicKeys.KeyEncapsulation.RunningTimeOfChain
import ThreeXors.ThinTables.RunningTime.ListingTreePaths
import ThreeXors.ThreeObjects.InvertingToDistinguishing.VotingForKeyBits

/-! # A sum of noisy parities is a noisy parity

The noise rate of the sum stays below 1/2 because biases multiply (`lf_pile`). So if sums of c noisy parities of k
positions are pseudorandom, then so are noisy parities of c k positions, at some rational rate below 1/2
(`sums_are_parities`).

The main theorem does not need this file. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace NoisyPredicate
open Pke KeySearch Finset Classical
open AnyPredicate (Hyperedge)
open Prediction (sg sg_add)

/-- Exactly a of the numbers below n are below a. -/
theorem lf_count : ∀ n a : ℕ, a ≤ n → (∑ t : Fin n, if t.1 < a then 1 else 0) = a := fun n a h => by
  rw [← card_filter, Fin.card_filter_val_lt, min_eq_right h]

/-- A distribution on one bit is determined by the probability of 1. -/
theorem lf_lawF2 {μ μ' : Law F2} (h : μ.pr (· = 1) = μ'.pr (· = 1)) : μ = μ' := Law.ext_pr fun a => by
  rcases F2.eq_zero_or_one a with r | r
  · have e : (fun b : F2 => b = 0) = fun b => ¬b = 1 :=
      funext fun b => propext ((show ∀ b : F2, b = 0 ↔ ¬b = 1 by decide) b)
    rw [r, e, Law.pr_not, Law.pr_not]
    exact congrArg (1 - ·) h
  · rw [r]; exact h

/-- Every noise bit of rate below 1/2 that is computed from finitely many coins has the distribution of the standard
noise bit of some rate a/(b + 1) < 1/2. -/
theorem lf_coin (Ω : Type) [Finite Ω] [Nonempty Ω] (f : Ω → F2) (h : ((unif Ω).pr fun ω => f ω = 1) < 1 / 2) :
    ∃ a b : ℕ, 2 * a ≤ b ∧ law (nz a b) = law f := by
  -- Let b + 1 be the number of outcomes, and a the number on which the noise is 1.
  have := Fintype.ofFinite Ω
  have p := pr_unif Ω fun ω => f ω = 1
  have c0 : 0 < Fintype.card Ω := Fintype.card_pos
  obtain ⟨b, hb⟩ : ∃ b, Fintype.card Ω = b + 1 := ⟨Fintype.card Ω - 1, by omega⟩
  generalize (univ.filter fun ω => f ω = 1).card = a at p
  rw [hb] at p
  have b0 : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos b)
  have lt : 2 * a < b + 1 := by
    rw [p, div_lt_iff₀ b0] at h
    have : ((2 * a : ℕ) : ℝ) < ((b + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]; linarith
    exact Nat.cast_lt.1 this
  -- The standard noise bit is 1 with the same probability.
  refine ⟨a, b, by omega, lf_lawF2 (Eq.trans ?_ p.symm)⟩
  have e : (fun t => nz a b t = 1) = fun t : Fin (b + 1) => t.1 < a := funext fun t => propext (by
    unfold nz
    by_cases c : t.1 < a
    · rw [ite_eq_left c]; exact ⟨fun _ => c, fun _ => rfl⟩
    · rw [ite_eq_right c]; exact ⟨fun x => absurd x (by decide), fun x => absurd x c⟩)
  have q := pr_unif (Fin (b + 1)) fun t => t.1 < a
  rw [card_filter, lf_count _ a (by omega), Fintype.card_fin] at q
  exact (congrArg (unif (Fin (b + 1))).pr e).trans q

/-- The bias of a random bit is 1 - 2 Pr[1]. -/
theorem ex_sign_eq_one_sub_two_mul_pr {Ω : Type} (μ : Law Ω) (f : Ω → F2) :
    (μ.ex fun w => sg (f w)) = 1 - 2 * μ.pr fun w => f w = 1 := by
  have e : (fun w => sg (f w)) = fun w => 1 - 2 * if f w = 1 then (1 : ℝ) else 0 := funext fun w => by
    unfold sg
    rcases F2.eq_zero_or_one (f w) with r | r
    · rw [r, ite_eq_left rfl, ite_eq_right (by decide)]; norm_num
    · rw [r, ite_eq_right (by decide), ite_eq_left rfl]; norm_num
  rw [e, Law.ex_sub, Law.ex_const, Law.ex_const_mul, ← Law.pr_eq]

theorem sign_of_sum_eq_prod : ∀ (c : ℕ) (v : Fin c → F2), sg (∑ a, v a) = ∏ a, sg (v a)
  | 0, v => by rw [Fin.sum_univ_zero, Fin.prod_univ_zero]; exact ite_eq_left rfl
  | c + 1, v => by rw [Fin.sum_univ_succ, Fin.prod_univ_succ, sg_add, sign_of_sum_eq_prod c]

/-- The sum of c independent noise bits of rate below 1/2 has rate below 1/2, because biases multiply. -/
theorem lf_pile (c : ℕ) (N : Type) [Finite N] [Nonempty N] (ν : N → F2) (h : ((unif N).pr fun n => ν n = 1) < 1 / 2) :
    ((unif (Fin c → N)).pr fun w => ∑ a, ν (w a) = 1) < 1 / 2 := by
  have a := ex_sign_eq_one_sub_two_mul_pr (unif (Fin c → N)) fun w => ∑ a, ν (w a)
  have b := ex_sign_eq_one_sub_two_mul_pr (unif N) ν
  have e : (fun w : Fin c → N => sg (∑ a, ν (w a))) = fun w => ∏ a, sg (ν (w a)) :=
    funext fun w => sign_of_sum_eq_prod c _
  have p := ex_unif_prod (ι := Fin c) (Ω := fun _ => N) fun _ n => sg (ν n)
  rw [prod_const] at p
  have q : 0 < ((unif N).ex fun n => sg (ν n)) ^ (univ : Finset (Fin c)).card := pow_pos (by linarith) _
  rw [e] at a
  have := a.symm.trans p
  linarith

/-- Joins c tuples of k positions into one tuple of c k positions. -/
def concatTuples {u k c : ℕ} (W : Fin c → Hyperedge u k) : Hyperedge u (c * k) :=
  fun p => W (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2

/-- Joining tuples is a bijection. -/
def concatTuplesEquiv (u k c : ℕ) : (Fin c → Hyperedge u k) ≃ Hyperedge u (c * k) :=
  ⟨concatTuples, fun w a l => w (finProdFinEquiv (a, l)),
    fun W => funext fun a => funext fun l =>
      congrArg (fun p : Fin c × Fin k => W p.1 p.2) (finProdFinEquiv.symm_apply_apply (a, l)),
    fun w => funext fun p => congrArg w (finProdFinEquiv.apply_symm_apply p)⟩

/-- The parity on the joined tuple is the sum of the parities on its parts. -/
theorem sum_concatTuples {u k c : ℕ} (x : Key u) (W : Fin c → Hyperedge u k) :
    ∑ p, x (concatTuples W p) = ∑ a, ∑ l, x (W a l) := by
  have e := Equiv.sum_comp (finProdFinEquiv (m := c) (n := k)).symm fun p : Fin c × Fin k => x (W p.1 p.2)
  exact e.trans (Fintype.sum_prod_type _)

/-- Join the tuples of the c summands, and take the sum of their noise bits as the new noise. -/
theorem sums_are_parities : SumsAreParities := fun k c N _ _ ν hν => by
  -- The sum of c noise bits is a standard noise bit.
  obtain ⟨a, b, hab, hl⟩ := lf_coin (Fin c → N) (fun w => ∑ a, ν (w a)) (lf_pile c N ν hν)
  refine ⟨a, b, hab, fun u m s ε H => ?_⟩
  -- So a long tuple with its noise is distributed as c joined tuples with the sum of their noise.
  let G : (Fin c → Hyperedge u k × N) ≃ (Hyperedge u (c * k) × (Fin c → N)) :=
    ⟨fun w => (concatTuplesEquiv u k c fun a => (w a).1, fun a => (w a).2),
      fun v a => ((concatTuplesEquiv u k c).symm v.1 a, v.2 a),
      fun w => funext fun a => Prod.ext (congrFun ((concatTuplesEquiv u k c).symm_apply_apply fun a => (w a).1) a) rfl,
      fun v => Prod.ext ((concatTuplesEquiv u k c).apply_symm_apply v.1) rfl⟩
  have r1 : (law fun w : Hyperedge u (c * k) × Fin (b + 1) => ((w.1, nz a b w.2) : Hyperedge u (c * k) × F2)) =
      law fun w : Hyperedge u (c * k) × (Fin c → N) => ((w.1, ∑ a, ν (w.2 a)) : Hyperedge u (c * k) × F2) :=
    law_prod_congr fun ξ => law_comp_congr hl fun t => ((ξ, t) : Hyperedge u (c * k) × F2)
  have r2 : (law fun w : Hyperedge u (c * k) × Fin (b + 1) => ((w.1, nz a b w.2) : Hyperedge u (c * k) × F2)) =
      law fun w : Fin c → Hyperedge u k × N =>
      ((concatTuples fun a => (w a).1, ∑ a, ν (w a).2) : Hyperedge u (c * k) × F2) :=
    r1.trans (law_equiv G fun w : Hyperedge u (c * k) × (Fin c → N) =>
      ((w.1, ∑ a, ν (w.2 a)) : Hyperedge u (c * k) × F2)).symm
  have r3 := law_pi_congr (ι := Fin m) (K := fun _ => Hyperedge u (c * k) × Fin (b + 1))
    (K' := fun _ => Fin c → Hyperedge u k × N) (A := fun _ => Hyperedge u (c * k) × F2) fun _ => r2
  -- Joining the tuples costs no gates and preserves the uniform distribution, so the result is pseudorandom.
  have l0 : (law fun (W : Fin m → Fin c → Hyperedge u k) i => concatTuples (W i)) =
      unif (Fin m → Hyperedge u (c * k)) :=
    law_pi_unif (ι := Fin m) (K := fun _ => Fin c → Hyperedge u k) (K' := fun _ => Hyperedge u (c * k))
      (X := fun _ => concatTuples) fun _ => law_bijective (concatTuplesEquiv u k c).bijective
  have l1 : (law fun p : (Fin m → Fin c → Hyperedge u k) × V m =>
      ((fun i => concatTuples (p.1 i), p.2) : View u (c * k) m)) = unif _ :=
    law_pair_unif (Y := fun _ (y : V m) => y) l0 fun _ => law_id
  have p0 (i : Fin m) (a : Fin c) (l : Fin k) : IsProj fun p : (Fin m → Fin c → Hyperedge u k) × V m => p.1 i a l := by
    fun_prop
  have p1 : IsProj fun p : (Fin m → Fin c → Hyperedge u k) × V m =>
      (fun i => concatTuples (p.1 i) : Fin m → Hyperedge u (c * k)) :=
    IsProj.pi (δ := fun _ => Hyperedge u (c * k)) fun i => IsProj.pi (δ := fun _ => V u) fun q => p0 i _ _
  have pj : IsProj fun p : (Fin m → Fin c → Hyperedge u k) × V m =>
      ((fun i => concatTuples (p.1 i), p.2) : View u (c * k) m) :=
    IsProj.prodMk p1 IsProj.id.snd
  have s2 := Pseudorandom.map_proj H pj l1
  -- It has the distribution of the long noisy parities.
  have e : (law fun ω : (Fin m → Hyperedge u (c * k) × Fin (b + 1)) × Key u => view (par (c * k) (nz a b)) ω.2 ω.1) =
      law fun ω : (Fin m → Fin c → Hyperedge u k × N) × Key u =>
        ((fun i => concatTuples fun a => (ω.1 i a).1,
          fun i => ∑ a, par k ν (fun l => ω.2 ((ω.1 i a).1 l)) (ω.1 i a).2) : View u (c * k) m) := by
    refine (law_prod' _).trans (Eq.trans (Law.bind_congr _ fun x => ?_) (law_prod' _).symm)
    refine (law_comp_congr r3 fun g =>
      ((fun i => (g i).1, fun i => ∑ p, x ((g i).1 p) + (g i).2) : View u (c * k) m)).trans
      (law_congr fun ω => Prod.ext rfl (funext fun i => ?_))
    show ∑ p, x (concatTuples (fun a => (ω i a).1) p) + ∑ a, ν (ω i a).2 = ∑ a, (∑ l, x ((ω i a).1 l) + ν (ω i a).2)
    rw [sum_concatTuples, sum_add_distrib]
  unfold SamplesPseudorandom Pseudorandom
  rw [e]
  exact s2

end NoisyPredicate
