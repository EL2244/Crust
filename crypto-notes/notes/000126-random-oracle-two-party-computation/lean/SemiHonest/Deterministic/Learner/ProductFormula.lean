import SemiHonest.Background.Conversation

/-!
# The product formula

Fix the messages `h` and a table `σ` of answers. Let each party draw, on its own, a secret and an oracle that agree with them.
As long as the parties have no query in common outside `σ`, a real execution is distributed exactly like these two independent
draws, up to a constant factor. This is Step 1 of Appendix A.
-/

noncomputable section
namespace SemiHonest.Deterministic
open Classical Finset

/-- The learner of Barak and Mahmoody is specified by the conversation that it watches and by two numbers. -/
structure Learner (Z V S M : Type) extends Conversation Z V S M where
  /-- The distribution of each party's secret. -/
  secret : Bool → Law S
  /-- A query is heavy if it has probability above `q`. -/
  q : ℝ
  /-- The number of queries after each message. -/
  budget : ℕ

/-- An execution is determined by the oracle and the two secrets. -/
abbrev Outcome (Z V S : Type) := (Z → V) × (Bool → S)

variable {Z V S M α : Type}

theorem ex_pi_bool (μ : Bool → Law S) (i : Bool) (φ : S → S → ℝ) :
    ((Law.pi μ).ex fun s => φ (s i) (s !i)) = (μ i).ex fun a => (μ !i).ex (φ a) := by
  rw [Law.ex_pi_update μ i, Law.ex_comm]
  refine Law.ex_congr _ fun a => ?_
  simpa using Law.ex_pi_apply μ (!i) (φ a)

namespace Learner
variable (L : Learner Z V S M) (i : Bool) (h : List M) (σ : Table Z V)

/-- The first `n` messages. -/
def transcript (n : ℕ) (ω : Outcome Z V S) : List M := L.history false (ω.2 false) (ω.2 true) ω.1 n

/-- The conversation starts with the messages `h`. -/
def Said (ω : Outcome Z V S) : Prop := L.transcript h.length ω = h

/-- The queries of the party `i` during the messages `h`. -/
abbrev asked (ω : Outcome Z V S) : Finset Z := L.queries i (ω.2 i) h ω.1

theorem transcript_eq (n : ℕ) (ω : Outcome Z V S) : L.transcript n ω = L.history i (ω.2 i) (ω.2 !i) ω.1 n := by
  cases i
  · rfl
  · exact L.history_swap true _ _ _ n

theorem said_iff (ω : Outcome Z V S) : L.Said h ω ↔ L.Follows i (ω.2 i) h ω.1 ∧ L.Follows (!i) (ω.2 !i) h ω.1 := by
  rw [Said, L.transcript_eq i, Conversation.history_eq_iff]

variable [Fintype Z] [Finite V] [Nonempty V]

/-- A random execution, given that the oracle agrees with `σ`. -/
def world : Law (Outcome Z V S) := σ.law.prod (.pi L.secret)

/-- A secret and an oracle for the party `i` alone, given that they agree with `σ` and with its messages in `h`. These are the
distributions `α` and `β` of the paper. -/
def side : Law (S × (Z → V)) := ((L.secret i).prod σ.law).cond fun x => L.Follows i x.1 h x.2

/-- The probability of the condition in `side`. -/
def weight : ℝ := ((L.secret i).prod σ.law).pr fun x => L.Follows i x.1 h x.2

theorem weights_nonneg : 0 ≤ L.weight i h σ * L.weight (!i) h σ := by unfold weight; positivity

/-- Redrawing the oracle on a set `E` does not disturb a computation that meets `E` only inside the table. -/
theorem piecewise_agrees {σ : Table Z V} {H G : Z → V} (hH : H ∈ σ.law.support) (hG : G ∈ σ.law.support) {D E : Finset Z}
    (apart : D ∩ E ⊆ σ.dom) : ∀ z ∈ D, E.piecewise G H z = H z := fun z hz => by
  by_cases hE : z ∈ E
  · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 (Table.mem_dom.1 (apart (mem_inter.2 ⟨hz, hE⟩)))
    rw [E.piecewise_eq_of_mem _ _ hE, Table.mem_support_law.1 hH z c hc, Table.mem_support_law.1 hG z c hc]
  · exact ite_eq_right hE

/-- **The product formula (A.1).** The party `i` may have gone on to ask the queries `D` and to compute `out`. Its own oracle
corresponds to the real one with the other party's answers drawn afresh. -/
theorem product_formula {D : S → (Z → V) → Finset Z} {out : S → (Z → V) → α} (hD : ∀ a, Local (D a) (D a))
    (hout : ∀ a, Local (D a) (out a)) (sub : ∀ a H, L.queries i a h H ⊆ D a H) (ψ : S × α × (Z → V) → S × Table Z V → ℝ) :
    ((L.world σ).ex fun ω => if L.Said h ω ∧ D (ω.2 i) ω.1 ∩ L.asked (!i) h ω ⊆ σ.dom then
        σ.law.ex fun G => ψ (ω.2 i, out (ω.2 i) ω.1, (L.asked (!i) h ω).piecewise G ω.1) (L.view (!i) (ω.2 !i) h ω.1)
      else 0) =
      L.weight i h σ * L.weight (!i) h σ * (L.side i h σ).ex fun x => (L.side (!i) h σ).ex fun y =>
        if D x.1 x.2 ∩ L.queries (!i) y.1 h y.2 ⊆ σ.dom then ψ (x.1, out x.1 x.2, x.2) (L.view (!i) y.1 h y.2) else 0 := by
  let φ (a b : S) (Hb Ha : Z → V) : ℝ :=
    if (L.Follows i a h Ha ∧ L.Follows (!i) b h Hb) ∧ D a Ha ∩ L.queries (!i) b h Hb ⊆ σ.dom then
      ψ (a, out a Ha, Ha) (L.view (!i) b h Hb) else 0
  have exchange (a b : S) {H G : Z → V} (hH : H ∈ σ.law.support) (hG : G ∈ σ.law.support) :
      φ a b ((L.queries (!i) b h H).piecewise H G) ((L.queries (!i) b h H).piecewise G H) =
        if (L.Follows i a h H ∧ L.Follows (!i) b h H) ∧ D a H ∩ L.queries (!i) b h H ⊆ σ.dom then
          ψ (a, out a H, (L.queries (!i) b h H).piecewise G H) (L.view (!i) b h H) else 0 := by
    have kept : ∀ z ∈ L.queries (!i) b h H, (L.queries (!i) b h H).piecewise H G z = H z := fun z hz => ite_eq_left hz
    simp only [φ, L.local_queries _ _ _ _ _ kept, L.local_follows _ _ _ _ _ kept, L.local_view _ _ _ _ _ kept]
    by_cases apart : D a H ∩ L.queries (!i) b h H ⊆ σ.dom
    · have same := piecewise_agrees hH hG apart
      simp only [hD a _ _ same, hout a _ _ same, (L.local_follows i a h).mono (sub a) _ _ same]
    · rw [ite_eq_right fun e => apart ?_, ite_eq_right fun e => apart e.2]
      rw [hD a _ H fun z hz => (piecewise_agrees hH hG e.2 z hz).symm]
      exact e.2
  trans (Law.pi L.secret).ex fun s => σ.law.ex fun Hb => σ.law.ex (φ (s i) (s !i) Hb)
  · rw [world, Law.ex_prod']
    refine Law.ex_congr _ fun s => ?_
    rw [← σ.ex_exchange (L.local_queries (!i) (s !i) h)]
    refine Law.ex_congr_support _ fun H hH => ?_
    rw [Law.ex_congr_support _ fun G hG => exchange _ _ hH hG]
    simp only [L.said_iff i]
    split_ifs <;> simp
  · rw [ex_pi_bool L.secret i fun a b => σ.law.ex fun Hb => σ.law.ex (φ a b Hb), mul_assoc, ← Law.ex_const_mul]
    simp only [weight, side, Law.pr_mul_ex_cond, Law.ex_prod]
    refine Law.ex_congr _ fun a => ?_
    rw [← Law.ex_prod _ σ.law fun y => σ.law.ex (φ a y.1 y.2), Law.ex_comm]
    refine Law.ex_congr _ fun Ha => ?_
    by_cases follows : L.Follows i a h Ha <;> simp [φ, follows, Law.ex_prod, ite_and]

/-- The product formula, for an event that depends only on the two sets of queries. -/
theorem pr_queries {D : S → (Z → V) → Finset Z} (hD : ∀ a, Local (D a) (D a)) (sub : ∀ a H, L.queries i a h H ⊆ D a H)
    (E : Finset Z → Finset Z → Prop) :
    ((L.world σ).pr fun ω =>
        (L.Said h ω ∧ D (ω.2 i) ω.1 ∩ L.asked (!i) h ω ⊆ σ.dom) ∧ E (D (ω.2 i) ω.1) (L.asked (!i) h ω)) =
      L.weight i h σ * L.weight (!i) h σ * (L.side i h σ).ex fun x => (L.side (!i) h σ).pr fun y =>
        D x.1 x.2 ∩ L.queries (!i) y.1 h y.2 ⊆ σ.dom ∧ E (D x.1 x.2) (L.queries (!i) y.1 h y.2) := by
  simpa only [Law.pr_eq, Law.ex_const, Conversation.view, Table.dom_of, ite_and]
    using L.product_formula i h σ hD hD sub fun x v => if E x.2.1 v.2.dom then 1 else 0

end Learner
end SemiHonest.Deterministic
