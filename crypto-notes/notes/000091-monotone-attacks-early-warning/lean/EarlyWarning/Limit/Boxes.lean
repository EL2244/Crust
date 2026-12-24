import EarlyWarning.Limit.Weights

/-!
# Decoders that find just the error vectors they want to

A black-box test has to cope with any function. These ones solve every instance, and then decide whether to say so.
-/

noncomputable section
namespace EarlyWarning.Limit
open Matrix

variable {Coins : Type} {coins : Law Coins} {wanted : ErrorVector → Prop}

/-- A vector of weight at most `t` with the syndrome `y`, if there is one. -/
def lightSolution (H : ParityCheck) (y : Syndrome) : ErrorVector := Function.invFunOn H.mulVec {e | hammingNorm e ≤ t} y

open Classical in
/-- The decoder that returns the error vector if it is `wanted`, and otherwise gives up. -/
def finding (wanted : ErrorVector → Prop) : Decoder Coins := fun x =>
  if wanted (lightSolution x.1 x.2.1) then some (lightSolution x.1 x.2.1) else none

theorem finding_eq_some {x : ParityCheck × Syndrome × Coins} {e : ErrorVector} :
    finding wanted x = some e ↔ lightSolution x.1 x.2.1 = e ∧ wanted e := by
  rw [finding, Option.ite_none_right_eq_some, Option.some_inj, and_comm]
  exact and_congr_right fun h => by rw [h]

theorem success_finding_le (v : ℕ) : (decoding coins).success (finding wanted) v ≤ (χ v).pr wanted := by
  rw [success_decoding]
  exact Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ => Law.pr_mono _ fun _ h => (finding_eq_some.1 h).2

/-- A decoder that finds all the error vectors inside a fraction `β` of the positions is monotone, with success probability `β ^ t`. -/
theorem finding_monotone {V : Finset Position} (inside : ∀ e, supp e ⊆ V → wanted e) {g c : ℝ}
    (level : 2 ^ (g + 0.001 - c) ≤ (V.card / 65536 : ℝ) ^ t) : (decoding coins).MonotoneWorkFactorLE (finding wanted) g c := by
  rw [Problem.MonotoneWorkFactorLE, show c - g = -(g + 0.001 - c) + 0.001 by ring]
  exact isMonotone_of_finds_inside (fun H _ => UniquelyDecodable H) (fun _ => V) (fun _ => rfl)
    (fun H _ unique e light h => finding_eq_some.2 ⟨unique.leftInvOn_invFunOn light, inside e h⟩) (by rwa [neg_neg])
    fun _ => le_trans (by numerical) pr_uniquelyDecodable

/-- The decoder `A₀`, which finds the error vectors of weight at most `g`, is within the baseline. -/
theorem light_within_baseline {g : ℝ} (nonneg : 0 ≤ g) (small : g ≤ 60) :
    (decoding coins).WithinBaseline (finding fun e => hammingNorm e ≤ ⌊g⌋₊) g := fun v hv => by
  refine (success_finding_le v).trans ((pr_light_le (Nat.floor_le_of_le (by exact_mod_cast small)) hv).trans ?_)
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_sub two_pos]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (sub_le_sub_right (Nat.floor_le nonneg) _)

/-- If each call is unlikely to tell a random box `B i` from `A`, then so is the whole test. -/
theorem ex_warns_le {Q R ι : Type} {test : Test Q R} {n : ℕ} (calls : test.CallsAtMost n) {ν : Law ι} {A : Q → R} {B : ι → Q → R}
    {ε : ℝ} (nonneg : 0 ≤ ε) (differ : ∀ x, ν.pr (B · x ≠ A x) ≤ ε) : (ν.ex fun i => warns test (B i)) ≤ warns test A + n * ε := by
  induction test generalizing n with
  | ret a => exact (ν.ex_const (warns (.ret a) A)).trans_le (le_add_of_nonneg_right (by positivity))
  | sample μ next ih =>
    refine (ν.ex_comm μ fun i b => warns (next b) (B i)).trans_le ((μ.ex_mono_support fun b hb => ih b (calls b hb)).trans_eq ?_)
    rw [Law.ex_add, Law.ex_const]
    rfl
  | call x next ih =>
    obtain _ | n := n
    · exact calls.elim
    classical
    have step (i) : warns (.call x next) (B i) ≤ warns (next (A x)) (B i) + if B i x ≠ A x then 1 else 0 := by
      split_ifs with h
      · exact (Law.pr_le_one _ _).trans (le_add_of_nonneg_left (Law.pr_nonneg _ _))
      · rw [← not_not.1 h, add_zero]
        rfl
    have := ν.ex_mono step
    rw [Law.ex_add, ← Law.pr_eq] at this
    rw [show warns (.call x next) A = warns (next (A x)) A from rfl, Nat.cast_succ]
    linarith [ih (A x) (calls (A x)), differ x]

end EarlyWarning.Limit
