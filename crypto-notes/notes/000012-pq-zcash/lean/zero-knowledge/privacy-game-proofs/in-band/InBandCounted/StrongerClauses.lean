import InBandCounted.Served
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite
/-! # Facts about the game itself: sure wins, stronger clauses, budgets and widths -/
namespace PrivacyGame
open Hide
variable {G : Sig} {E vmax : Nat} {S : Scheme G} {X X' : Pub G → Query G → Bool} {wc : G.Call → Prop} {wq : Query G → Prop}
/-- A play whose output is b, or always the opposite, on every oracle has advantage 1. -/
theorem advantage_one {N A} (hN : 0 < N) (c : Bool) (h : ∀ ω b, play E vmax S X ω b A = (b ^^ c)) (l) :
    advantage E vmax S X N l A = 1 := by
  cases c <;> simp [advantage, h, Ex_const hN]
theorem Ex_one {ι} [DecidableEq ι] {N} (hN : 0 < N) {f : (ι → Nat) → Bool} (h : ∀ ω, f ω = true) (l) :
    Ex N l (fun ω => if f ω then 1 else 0) = 1 := by simp [h, Ex_const hN]
/-- makes the queries in order, whatever the answers, and outputs f of the last answer -/
def inTurn (f : Ans G → Bool) : List (Query G) → Ans G → Adv G
  | [], a => .out (f a) | q :: l, _ => .query q (inTurn f l)
def failed : Ans G → Bool | .fail => true | _ => false
/-- a wallet that never pays -/
def idle (S : Scheme G) : Scheme G := { S with pay := fun _ _ _ _ _ _ B => (none, [], B) }
/-- To check p on every oracle, check it on one that refutes p if any does. The kernel can run a play on that oracle as long as
no branch reads its values. -/
theorem all_of_worst {α} [Nonempty α] {p : α → Prop} (h : p (Classical.epsilon fun x => ¬p x)) (x) : p x :=
  by_contra fun n => Classical.epsilon_spec (p := fun x => ¬p x) ⟨x, n⟩ h
theorem Within.makes {A : Adv G} {h n} (g : Within wc wq A h n) : Makes E vmax S X wc wq A h n := fun ω b => by
  generalize Pub.init = C; generalize Priv.mk .. = σ
  induction A generalizing h n C σ with
  | out => trivial
  | call c k ih => exact ⟨g.1, g.2.1, ih _ (g.2.2 _) ..⟩
  | query q k ih => exact ⟨g.1, g.2.1, ih _ (g.2.2 _) ..⟩
/-- a query that the game always refuses -/
def void : Query G := .unseen false (.ask 0 0 (.out 0 0))
variable (E vmax X') in
/-- A, with each query that X' refuses replaced by the void query -/
def narrow : Adv G → Pub G → Adv G
  | .out b, _ => .out b | .call c k, C => .call c fun r => narrow (k r) C
  | .query q k, C => .query (if C.allows E vmax X' q then q else void) fun a => narrow (k a) (C.after E q a)
theorem narrow_run (h : ∀ (C : Pub G) q, C.allows E vmax X' q → C.allows E vmax X q) (v : wq void) (ω b) (A : Adv G) :
    ∀ C σ, game E vmax S X ω b (narrow E vmax X' A C) C σ = game E vmax S X' ω b A C σ ∧ ∀ c n,
      Keeps E vmax S X' wc wq ω b A c n C σ → Keeps E vmax S X wc wq ω b (narrow E vmax X' A C) c n C σ := by
  induction A with
  | out => exact fun _ _ => ⟨rfl, fun _ _ => id⟩
  | call c k ih => exact fun _ _ => ⟨(ih ..).1, fun _ _ g => ⟨g.1, g.2.1, (ih ..).2 _ _ g.2.2⟩⟩
  | query q k ih =>
    intro C σ
    by_cases a : C.allows E vmax X' q
    · simp only [narrow, game, Keeps, a, h C q a, if_true]
      exact ⟨(ih ..).1, fun _ _ g => ⟨g.1, g.2.1, (ih ..).2 _ _ g.2.2⟩⟩
    · have z : C.allows E vmax X void = false := by simp [Pub.allows, void, Book.ok]
      have e : C.after E void .refused = C.after E q .refused := by cases q <;> rfl
      simp only [narrow, game, Keeps, a, z, e, Bool.false_eq_true, if_false]
      exact ⟨(ih ..).1, fun _ _ g => ⟨g.1, v, (ih ..).2 _ _ g.2.2⟩⟩
/-- **A bound under the clauses X holds under any clauses that refuse more.** -/
theorem stronger {N c n} {ε : ℚ} (h : ∀ (C : Pub G) q, C.allows E vmax X' q → C.allows E vmax X q) (v : wq void)
    (g : ∀ A, Makes E vmax S X wc wq A c n → ∃ l₀, ∀ l, l₀ ⊆ l → advantage E vmax S X N l A ≤ ε)
    (A) (m : Makes E vmax S X' wc wq A c n) : ∃ l₀, ∀ l, l₀ ⊆ l → advantage E vmax S X' N l A ≤ ε := by
  have r := fun ω b => narrow_run (S := S) (wc := wc) h v ω b A .init ⟨fun _ => none, S.box, [], [], []⟩
  have e : ∀ ω b, play E vmax S X ω b (narrow E vmax X' A .init) = play E vmax S X' ω b A := fun ω b => (r ω b).1
  have := g _ fun ω b => (r ω b).2 _ _ (m ω b)
  simp only [advantage, e] at this; exact this
/-! Tools to show that every query and call has some width -/
open Filter
theorem ev_sq (a : Nat) : ∀ᶠ w in atTop, a ≤ w * w := (eventually_ge_atTop a).mono fun w h => h.trans (Nat.le_mul_self w)
theorem ev_mem {α} (l : List α) {p : α → Nat → Prop} (h : ∀ x, ∀ᶠ w in atTop, p x w) : ∀ᶠ w in atTop, ∀ x ∈ l, p x w :=
  (eventually_all_finite l.finite_toSet).2 fun x _ => h x
macro "large" : tactic => `(tactic| repeat' first
  | exact Filter.eventually_ge_atTop _ | exact ev_sq _ | exact Filter.Eventually.of_forall fun _ => trivial | apply_assumption
  | refine Filter.Eventually.and ?_ ?_ | refine ev_mem _ fun _ => ?_ | refine Filter.eventually_all.2 fun _ => ?_)
#print axioms advantage_one
#print axioms stronger
end PrivacyGame
