import Games.N000010.Cpa
/-! The two phases of the adversaries for IND-CCA and IND-CPA together keep the budget of the adversary of note 000010. -/
open Sylvanite Classical Games.Rational
open Frm hiding run
namespace Games.N000010
variable {C M HX HY : Type}

theorem roll_bind {S : Faest.Sig} {α β γ} (k : β → Faest.Prog S α) (z) (f : α → Faest.Prog S γ) (l m) :
    (roll k z l m).bind f = roll (fun b => (k b).bind f) (z.bind f) l m := by
  induction l generalizing m with
  | nil => rfl
  | cons p l ih => exact congrArg (Faest.Prog.unif _) (funext fun i => by simp only [← ih]; split <;> rfl)

/-- IND-CCA: whichever challenge `c` comes between the phases, hash queries and decryptions keep their budgets. -/
theorem cca_cost (w : HX ⊕ C → ℕ) (m₀ : M) (c : _ → C) (B : Guesser HX HY C M) (l n)
    (h : B.Budget (Sum.elim (fun x => w (.inl x)) (Sum.elim (fun d => w (.inr d)) fun _ => 0)) n) :
    (dice ((first m₀ B l).bind fun o => o.2.2 (c o))).Cost w n := by
  induction B generalizing l n with
  | ret g => exact .pure _ _
  | ask x k ih =>
    rcases x with x | d | q
    · exact cost_query.2 ⟨h.1, fun y => ih _ _ _ (h.2 _)⟩
    · exact cost_query.2 ⟨h.1, fun y => ih _ _ _ (h.2 _)⟩
    · simp only [first, Faest.Prog.bind]; split
      exacts [.pure _ _, second_cost _ _ _ _ (h.2 _)]
  | coin d k ih =>
    rw [first, roll_bind]
    exact roll_cost (S := ⟨HX ⊕ C, _⟩) _ _ _ d.nn (fun p hp h0 => ih _ _ _ (h _ ⟨_, hp, h0⟩)) _

/-- IND-CPA: the same for hash queries. -/
theorem cpa_cost (m₀ : M) (c : _ → C) (B : Guesser HX HY C M) (n) (h : B.Budget (Sum.elim (fun _ => 1) fun _ => 0) n) :
    (dice ((before m₀ B).bind fun o => o.2.2 (c o))).QBound n := by
  induction B generalizing n with
  | ret g => exact .pure _ _
  | ask x k ih =>
    rcases x with x | d | q
    exacts [cost_query.2 ⟨h.1, fun y => ih _ _ (h.2 _)⟩, .pure _ _, after_cost _ _ _ (h.2 _)]
  | coin d k ih =>
    rw [before, roll_bind]
    exact roll_cost (S := ⟨HX, _⟩) _ _ _ d.nn (fun p hp h0 => ih _ _ (h _ ⟨_, hp, h0⟩)) _

end Games.N000010
