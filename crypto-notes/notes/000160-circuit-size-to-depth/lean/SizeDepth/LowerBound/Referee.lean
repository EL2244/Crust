import SizeDepth.LowerBound.History
import SizeDepth.LowerBound.Instance

/-! The referee's checks are local rules, so the game of a plain machine is an instance of QBF. -/

namespace SizeDepth.Reduction.PlainMachine

open Complexity

variable {Q τ : Type} [DecidableEq τ] (M : PlainMachine Q τ) {e : List Bool → Tree} {L r T : List Bool → ℕ}

/-- The columns of the table are the moves, the history, the name of a cell, and the defence. -/
theorem isLocal_referee (hL : PTime e L) (hr : BTime e r) :
    IsLocal e (fun x => (r x + 1) * L x + 2 * (r x + 1)) fun x (t : ℕ → Bool × View Q τ × Bool × (Option τ → Digit)) =>
      M.Obeys (fun j => (t j).1) (r x) (fun j => (t j).2.1) ∧
        M.Defends x (L x) (r x) (fun j => (t j).2.1) (fun j => (t j).2.2.1) fun j => (t j).2.2.2 := by
  have below {x i} (h : i < L x) : (r x + 1) * i + (r x + 1) ≤ (r x + 1) * L x := Nat.mul_le_mul_left _ h
  simp only [Obeys, Defends, Follows, forall_and]
  refine .and (.and ?ends (.and ?choice ?state)) (.and (.and ?name (.and ?lowest (.and ?adds ?highest))) ?content)
  case ends =>
    exact .rule (fun _ u v _ => u.2.1.state = M.start ∧ M.accepting v.2.1.state) (fun _ => 1) (fun _ => 1)
      (fun x _ _ => (⟨0⟩, ⟨r x⟩, ⟨0⟩)) (by simp) (by intros; dsimp only; omega) (by polytime)
  case choice =>
    exact .rule (fun _ u v w => u.2.1.choice = if M.universal u.2.1.state then w.1 else v.1) (fun _ => 1) r
      (fun _ _ k => (⟨k⟩, ⟨2 * k⟩, ⟨2 * k + 1⟩)) (by simp [pick]) (by intros; dsimp only; omega) (by polytime)
  case state =>
    exact .rule (fun _ u v _ => v.2.1.state = M.next u.2.1) (fun _ => 1) r
      (fun _ _ k => (⟨k⟩, ⟨k + 1⟩, ⟨0⟩)) (by simp) (by intros; dsimp only; omega) (by polytime)
  case name =>
    exact .rule (fun _ u v _ => ∀ t, (u.2.2.2 t).bit = v.2.2.1) L (fun _ => 1)
      (fun x i _ => (⟨(r x + 1) * i⟩, ⟨i⟩, ⟨0⟩))
      (fun _ _ => ⟨fun h i hi _ _ t => h t i hi, fun h t i hi => h i hi 0 Nat.one_pos t⟩)
      (fun x i hi _ _ => by have := below hi; have := Nat.add_one_mul (r x) i; dsimp only; omega) (by polytime)
  case lowest =>
    exact .rule (fun s u _ _ => ∀ t, (u.2.2.2 t).Lowest (t.elim ⟨none, s, .right⟩ (M.access · u.2.1))) (fun _ => 1) r
      (fun _ _ k => (⟨k⟩, ⟨0⟩, ⟨0⟩))
      (fun _ _ => by
        simp only [Nat.mul_zero, Nat.zero_add]
        exact ⟨fun h _ _ k hk t => h t k hk, fun h t k hk => h 0 Nat.one_pos k hk t⟩)
      (by intros; dsimp only; omega) (by polytime)
  case adds =>
    exact .rule (fun _ u v w => ∀ t, (u.2.2.2 t).Adds (v.2.2.2 t) (w.2.2.2 t)) L r
      (fun x i k => (⟨(r x + 1) * i + k⟩, ⟨(r x + 1) * i + (k + 1)⟩, ⟨(r x + 1) * i + (r x + 1) + k⟩))
      (fun _ _ => ⟨fun h i hi k hk t => h t i hi k hk, fun h t i hi k hk => h i hi k hk t⟩)
      (fun _ _ hi _ _ => by have := below hi; dsimp only; omega) (by polytime)
  case highest =>
    exact .rule (fun s u v w => ∀ t, (u.2.2.2 t).Highest (v.2.2.2 t) (t.elim ⟨none, s, .right⟩ (M.access · w.2.1)))
      (fun _ => 1) r (fun x _ k => (⟨(r x + 1) * L x + k⟩, ⟨(r x + 1) * L x + (k + 1)⟩, ⟨k⟩))
      (fun _ _ => ⟨fun h _ _ k hk t => h t k hk, fun h t k hk => h 0 Nat.one_pos k hk t⟩)
      (by intros; dsimp only; omega) (by polytime)
  case content =>
    exact .rule (fun _ u v _ => ∀ t, (u.2.2.2 t).held = if t = some M.input then (v.2.2.2 none).held else none)
      (fun _ => 1) (fun _ => 1) (fun x _ _ => (⟨(r x + 1) * L x⟩, ⟨(r x + 1) * L x + r x⟩, ⟨0⟩))
      (by simp) (by intros; dsimp only; omega) (by polytime)

/-- The game of `r` steps is printed as an instance of QBF, in about `r log r` pieces. -/
theorem exists_instance [Finite Q] [Finite τ] (he : InTime (fun x => x) (fun x => (e x).word) T) (hr : BTime e r)
    (long : ∀ x, x.length ≤ r x) :
    ∃ Φ : List Bool → QuantifiedFormula, Printable e (fun x => (r x + 1) * (Nat.log 2 (r x) + 4)) T (fun x => encode (Φ x)) ∧
      ∀ x, (Φ x).IsClosed ∧ (encode (Φ x) ∈ QBF ↔ M.Wins (r x) (M.initial x)) := by
  have : Nonempty (View Q τ) := ⟨M.start, fun _ => none, false⟩
  have hL : PTime e fun x => Nat.log 2 (r x) + 1 + 1 := by polytime
  obtain ⟨Φ, printed, closed, game⟩ := (M.isLocal_referee hL hr).exists_instance he (by polytime)
  refine ⟨Φ, (congrArg (Printable e · T fun x => encode (Φ x)) (funext fun x => by ring)).mp printed, fun x => ⟨closed x, ?_⟩⟩
  obtain ⟨a₀, iff⟩ := game x
  simp only [iff, ← M.accepting_iff_defends _ (long x) (Nat.lt_pow_succ_log_self Nat.one_lt_two _).le]
  exact (M.wins_iff_quantified x (by omega) a₀).symm

end SizeDepth.Reduction.PlainMachine
