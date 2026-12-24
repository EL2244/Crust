import Support.SeededPinDefs

/-! Public-coin protocols as trees, round-by-round soundness with one error per round. -/
open Finset
namespace SampledLists
open UniformProbability (Pr Pr_mono Pr_false Pr_nonneg)

/-- a round: prover message in M, then a uniform challenge in C; ε is the claimed error of the round -/
inductive Pt (α : Type) : Type 1
  | ret (a : α)
  | round (ε : ℚ) (M C : Type) (fin : Fintype C) (k : M → C → Pt α)

namespace Pt
variable {α β : Type}
def bind : Pt α → (α → Pt β) → Pt β
  | ret a, f => f a
  | round ε M C fin k, f => round ε M C fin fun m c => (k m c).bind f

/-- Round-by-round: every prefix defines a bad set of challenges of density ≤ ε, and every
transcript that avoids all bad sets ends in P. -/
inductive Holds (P : α → Prop) : Pt α → Prop
  | ret {a} : P a → Holds P (ret a)
  | round {ε M C fin k} (bad : M → C → Prop) : (∀ m, @Pr C fin (bad m) ≤ ε) →
      (∀ m c, ¬ bad m c → Holds P (k m c)) → Holds P (round ε M C fin k)

/-- perfect completeness: some message works for all challenges -/
inductive Wins (P : α → Prop) : Pt α → Prop
  | ret {a} : P a → Wins P (ret a)
  | round {ε M C fin k} (m : M) : (∀ c, Wins P (k m c)) → Wins P (round ε M C fin k)

theorem Holds.bind {P : α → Prop} {Q : β → Prop} {t : Pt α} {f : α → Pt β} (h : Holds P t)
    (hf : ∀ a, P a → Holds Q (f a)) : Holds Q (t.bind f) := by
  induction h with
  | ret h => exact hf _ h
  | round bad h1 _ ih => exact .round bad h1 ih
theorem Wins.bind {P : α → Prop} {Q : β → Prop} {t : Pt α} {f : α → Pt β} (h : Wins P t)
    (hf : ∀ a, P a → Wins Q (f a)) : Wins Q (t.bind f) := by
  induction h with
  | ret h => exact hf _ h
  | round m _ ih => exact .round m ih
theorem Holds.mono {P Q : α → Prop} {t : Pt α} (h : Holds P t) (hf : ∀ a, P a → Q a) : Holds Q t := by
  induction h with
  | ret h => exact .ret (hf _ h)
  | round bad h1 _ ih => exact .round bad h1 ih
theorem Wins.mono {P Q : α → Prop} {t : Pt α} (h : Wins P t) (hf : ∀ a, P a → Q a) : Wins Q t := by
  induction h with
  | ret h => exact .ret (hf _ h)
  | round m _ ih => exact .round m ih

open Classical in
/-- v is the probability that some interactive prover ends outside P -/
inductive Val (P : α → Prop) : Pt α → ℚ → Prop
  | ret {a} : Val P (ret a) (if P a then 0 else 1)
  | round {ε M C fin k} (m : M) (f : C → ℚ) : (∀ c, Val P (k m c) (f c)) →
      Val P (round ε M C fin k) (@Ex C fin f)
/-- e bounds the sum of the round errors along every path -/
inductive Tot : Pt α → ℚ → Prop
  | ret {a e} : 0 ≤ e → Tot (ret a) e
  | round {ε M C fin k e} : 0 ≤ e → (∀ m c, Tot (k m c) e) → Tot (round ε M C fin k) (ε + e)

lemma Ex_le {C : Type} [Fintype C] {f : C → ℚ} {e : ℚ} (he : 0 ≤ e) (h : ∀ c, f c ≤ e) : Ex f ≤ e := by
  unfold Ex
  refine div_le_of_le_mul₀ (by positivity) he ((sum_le_card_nsmul _ _ e fun c _ => h c).trans ?_)
  simp [mul_comm]
lemma Val.le_one {P : α → Prop} {t : Pt α} {v : ℚ} (h : Val P t v) : v ≤ 1 := by
  induction h with
  | ret => split_ifs <;> norm_num
  | round m f _ ih => exact Ex_le zero_le_one ih

/-- sanity: round-by-round soundness gives interactive soundness with the sum of the errors -/
theorem Holds.sound {P : α → Prop} {t : Pt α} (h : Holds P t) : ∀ {v e : ℚ}, Val P t v → Tot t e → v ≤ e := by
  classical
  induction h with
  | ret h => intro v e hv he; cases hv; cases he; simpa [h]
  | @round ε M C fin k bad h1 _ ih =>
    intro v e hv he
    cases hv with | round m f hf => ?_
    cases he with | @round _ _ _ _ _ e e0 he => ?_
    have : Ex f = Pr (bad m) + Ex fun c => f c - if bad m c then 1 else 0 := by
      unfold Ex Pr; rw [← add_div, sum_sub_distrib, sum_boole]; simp
    rw [this]
    refine add_le_add (h1 m) (Ex_le e0 fun c => ?_)
    split_ifs with hc
    · linarith [(hf c).le_one]
    · simpa using ih m c hc (hf c) (he m c)
end Pt
end SampledLists
#print axioms SampledLists.Pt.Holds.sound
