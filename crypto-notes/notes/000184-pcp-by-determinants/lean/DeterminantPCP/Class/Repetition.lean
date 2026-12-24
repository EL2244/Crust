import DeterminantPCP.Class.Gap
import Shared.Complexity.Circuit.CookLevin
import Shared.Complexity.Classes.Amplification

/-!
# From a constant gap to a verifier

Every language in NP reduces to the satisfiability of circuits, and so, by Theorem 1.1, to a list of constraints with a
constant gap. The verifier checks a constant number of them, chosen at random.
-/

noncomputable section

namespace DeterminantPCP

open Complexity

/-- The coins for round `i`, if each of `T` rounds uses `m` of the coins `r`. -/
def roundCoins {T : ℕ} (m : ℕ) (r : List Bool) (i : Fin T) (j : Fin m) : Bool := r.getD (finProdFinEquiv (i, j)) false

/-- The rounds are independent. -/
theorem coinProb_all_rounds {T m N : ℕ} (enough : T * m ≤ N) (E : (Fin m → Bool) → Prop) :
    coinProb N (fun r => ∀ i : Fin T, E (roundCoins m r i)) = (unif (Fin m → Bool)).pr E ^ T :=
  calc _ = (unif (Fin T × Fin m → Bool)).pr fun r => ∀ i, E fun j => r (i, j) :=
        coinProb_select (fun p => (finProdFinEquiv p).val) (Fin.val_injective.comp finProdFinEquiv.injective)
          (fun p => (finProdFinEquiv p).2.trans_le enough) fun r => ∀ i, E fun j => r (i, j)
    _ = (unif (Fin T → Fin m → Bool)).pr fun r => ∀ i, E (r i) :=
        pr_unif_equiv (Equiv.curry (Fin T) (Fin m) Bool) fun r => ∀ i, E (r i)
    _ = _ := by rw [pr_unif_forall, Fintype.card_fin]

/-- Coins that have polynomially many outcomes are logarithmically many. -/
theorem exists_le_log {m : List Bool → ℕ} (few : PBound enc fun x => 2 ^ m x) :
    ∃ c, ∀ x, m x ≤ c * (x.length.log2 + 1) := by
  obtain ⟨c, hc⟩ := PBound.le_poly_length (x := fun x => x) few
  refine ⟨2 * c, fun x => (Nat.pow_le_pow_iff_right Nat.one_lt_two).1 ?_⟩
  set l := x.length.log2 + 1
  have power : x.length ^ c ≤ (2 ^ l) ^ c := Nat.pow_le_pow_left Nat.lt_log2_self.le c
  have constant : c < (2 ^ l) ^ c := Nat.lt_pow_self (Nat.one_lt_two_pow (Nat.succ_ne_zero _))
  calc 2 ^ m x ≤ x.length ^ c + c := hc x
    _ ≤ (2 ^ l) ^ c * (2 ^ l) ^ c := by nlinarith only [power, constant]
    _ = 2 ^ (2 * c * l) := by ring

/-- **Repetition.** Suppose that a test reads a constant number of bits, one for each element of `Q`, and catches a false
proof with probability `γ > 0`. A constant number of rounds then catch it with probability `1 / 2`. -/
theorem mem_PCP_of_test {L : Lang} {Q : Type} [Fintype Q] [Coded Q] {m : List Bool → ℕ} {γ : ℝ} (gap : 0 < γ)
    (place : ∀ x, (Fin (m x) → Bool) → Q → ℕ) (allows : ∀ x, (Fin (m x) → Bool) → (Q → Bool) → Bool)
    (few : PBound enc fun x => 2 ^ m x) (m_time : PolyTime m)
    (place_time : PolyTime fun p : Σ x, (Fin (m x) → Bool) × Q => place p.1 p.2.1 p.2.2)
    (allows_time : PolyTime fun p : Σ x, (Fin (m x) → Bool) × (Q → Bool) => allows p.1 p.2.1 p.2.2)
    (complete : ∀ x ∈ L, ∃ π : ℕ → Bool, ∀ r, allows x r (fun q => π (place x r q)))
    (sound : ∀ x ∉ L, ∀ π : ℕ → Bool, γ ≤ (unif _).pr fun r => ¬ allows x r (fun q => π (place x r q))) : L ∈ PCP := by
  obtain ⟨T, rounds⟩ := exists_pow_lt_of_lt_one (x := (1 / 2 : ℝ)) (y := 1 - γ) (by norm_num) (by linarith)
  obtain ⟨c, coins⟩ := exists_le_log few
  obtain ⟨n, ⟨number⟩⟩ := Finite.exists_equiv_fin (Fin T × Q)
  let places (p : List Bool × List Bool) : List ℕ :=
    List.ofFn fun k => place p.1 (roundCoins (m p.1) p.2 (number.symm k).1) (number.symm k).2
  let accepts (p : List Bool × List Bool × List Bool) : Bool :=
    decide (∀ i : Fin T, allows p.1 (roundCoins (m p.1) p.2.1 i) fun q => p.2.2.getD (number (i, q)) false)
  refine ⟨places, accepts, T * c + n, by unfold places; polytime, by unfold accepts; polytime, by simp [places],
    fun x => ?_⟩
  have acceptance (π : ℕ → Bool) :
      coinProb ((T * c + n) * x.length.log2 + (T * c + n)) (fun r => accepts (x, r, (places (x, r)).map π) = true) =
        (unif _).pr (fun r => allows x r fun q => π (place x r q)) ^ T := by
    have enough := calc T * m x ≤ T * c * (x.length.log2 + 1) := mul_assoc T _ _ ▸ Nat.mul_le_mul_left T (coins x)
      _ ≤ (T * c + n) * (x.length.log2 + 1) := Nat.mul_le_mul_right _ (Nat.le_add_right ..)
    rw [← coinProb_all_rounds enough]
    simp [accepts, places, Nat.mul_succ]
  simp only [acceptance]
  refine ⟨fun yes => (complete x yes).imp fun π passes => by rw [Law.pr_eq_one _ passes, one_pow], fun no π => ?_⟩
  have caught := sound x no π
  rw [Law.pr_not] at caught
  exact (pow_le_pow_left₀ (Law.pr_nonneg ..) (by linarith) T).trans rounds.le

/-- Fair coins cannot choose uniformly from a list of any length, but they can give every item half of its share. -/
theorem pr_le_two_mul_pr_comp {Ω ι : Type} [Fintype Ω] [Nonempty Ω] [Fintype ι] [Nonempty ι] {pick : Ω → ι}
    (onto : Function.Surjective pick) (size : Fintype.card Ω ≤ 2 * Fintype.card ι) (E : ι → Prop) :
    (unif ι).pr E ≤ 2 * (unif Ω).pr fun r => E (pick r) := by
  classical
  have count : (Finset.univ.filter E).card ≤ (Finset.univ.filter fun r => E (pick r)).card :=
    Finset.card_le_card_of_surjOn pick fun i hi => by
      obtain ⟨r, rfl⟩ := onto i
      exact ⟨r, by simpa using hi, rfl⟩
  rw [pr_unif, pr_unif, ← mul_div_assoc,
    div_le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos) (Nat.cast_pos.2 Fintype.card_pos), mul_comm 2, mul_assoc]
  exact_mod_cast Nat.mul_le_mul count size

/-- A list of constraints with a constant gap gives a test: choose a constraint, and read the bits of its symbols. -/
theorem HasGap.mem_PCP {L : Lang} {b k : ℕ} {γ : ℝ} (h : HasGap L (Fin b → Bool) k γ) (gap : 0 < γ) : L ∈ PCP := by
  obtain ⟨S, time, spec⟩ := h
  let N (x : List Bool) := (S x).constraints.last + 1
  let m (x : List Bool) := (N x).log2 + 1
  have N_time : PTime enc N := by unfold N; polytime
  have m_time : PTime enc m := by unfold m; polytime
  have size (x) : 2 ^ m x ≤ 2 * N x := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.log2_self_le (Nat.succ_ne_zero _))
  have few : PBound enc fun x => 2 ^ m x := ((PBound.const 2).mul N_time.pbound).of_le size
  have outcomes : Listed enc fun x => Fin (m x) → Bool := .words m_time few
  obtain ⟨name, pick, -, pick_time, pick_name⟩ :=
    Listed.exists_retraction (ι := fun x => Fin ((S x).constraints.last + 1)) (κ := fun x => Fin (m x) → Bool)
      (.fin N_time) outcomes fun x => by simpa [N, m] using (@Nat.lt_log2_self (N x)).le
  have chosen_time : PolyTime fun p : Σ x, Fin (m x) → Bool => (S p.1).constraints.item (pick p.1 p.2) :=
    PTime.polyTime (PTime.unlam (e := enc) (f := fun x r => (S x).constraints.item (pick x r)) (by polytime))
  refine mem_PCP_of_test (Q := Fin k × Fin b) (half_pos gap)
    (fun x r q => finProdFinEquiv (((S x).constraints.item (pick x r)).place q.1, q.2))
    (fun x r bits => ((S x).constraints.item (pick x r)).allows fun i j => bits (i, j))
    few m_time.polyTime (by polytime) (by polytime) (fun x yes => ?_) fun x no π => ?_
  · obtain ⟨π, holds⟩ := (spec x).1 yes
    have distinct := Fin.val_injective.comp (finProdFinEquiv (m := (S x).length) (n := b)).injective
    have stored := distinct.extend_apply (fun p => π p.1 p.2) fun _ => false
    exact ⟨_, fun r => Eq.trans (congrArg _ (funext₂ fun i j => stored (_, j))) (holds (pick x r))⟩
  · rw [div_le_iff₀' two_pos]
    exact ((spec x).2 no fun p j => π (finProdFinEquiv (p, j))).trans <|
      pr_le_two_mul_pr_comp (fun i => ⟨name x i, pick_name x i⟩) (by simpa using size x) _

/-- **NP ⊆ PCP(log n, 1)**, by the Cook–Levin theorem and Theorem 1.1. -/
theorem NP_subset_PCP (h : GapTheorem) : NP ⊆ PCP := fun L hL => by
  obtain ⟨S, time, spec⟩ := h
  obtain ⟨circuit, circuit_time, same⟩ := hardFor_NP_circuitSAT L hL
  refine HasGap.mem_PCP (γ := 1 / 2 ^ 52) ⟨fun x => S (circuit x), (time.call circuit_time.ptime).polyTime, fun x => ?_⟩
    (by positivity)
  rw [same]
  exact spec (circuit x)

end DeterminantPCP
