import Vrf.Math.Database.Witness.Games
import Common.OracleGames.Witness.Rule
/-! # Controls: each term and each premise on growth is needed -/
noncomputable section
namespace Vrf.Database.Witness
open Classical Common Quantum Quantum.Textbook Function
open scoped ENNReal

/-- Two entries with the value 0 win. The first makes the list heavy, so no new answer wins on a light list. -/
def twice : Game Bool (Fin 4) Empty Unit Unit Unit := ⟨.pure (), fun _ _ => .pure (), fun _ _ _ => (),
  fun _ D => (false, 0) ∈ D ∧ (true, 0) ∈ D, fun _ _ D => if ∃ x, (x, 0) ∈ D then 1 else 0, 1⟩
def both : Prog (Call Bool Empty) (Call.Reply (Fin 4) Unit) Unit := .ask (.look false) fun _ => .ask (.look true) fun _ => .ret ()
/-- With δ = ε = 0 two looks win with chance 1/16, under b = 1/2, so the term for heavy lists is needed. -/
def HeavyNeeded : Prop := twice.Ok 2 0 (1 / 4) 0 ∧ chance twice (fun _ => (fun _ => ()) <$> both) twice.wins = 1 / 16 ∧
  ¬ Resists (fun _ => false) both 2 0 2 1 1 0 (1 / 4) 0 0 1
/-- A step tosses a coin. It wins the game, or, if the game is loaded, raises the load. -/
def coin (loaded : Bool) : Game Unit Unit Unit Bool Bool Unit := ⟨.pure false, fun _ _ => unif Bool, fun s _ b => s || b,
  fun s _ => !loaded && s, fun s _ _ => (loaded && s).toNat, 1⟩
def toss : Prog (Call Unit Unit) (Call.Reply Unit Bool) Unit := .ask (.step ()) fun _ => .ret ()
/-- One step meets both bounds exactly at m ε = 1/2, also as a cost. A step that moves a load makes a list heavy with
chance 1/2, where no entry moves a load, so η = 0 and b = 0. -/
def LateNeeded : Prop := (∀ N, (coin false).Ok N 0 0 (1 / 2)) ∧
  chance (coin false) (fun _ => (fun _ => ()) <$> toss) (coin false).wins = 1 / 2 ∧
  (∀ e < 1 / 2, ¬ Resists (fun _ => false) toss 0 1 0 1 1 0 0 (1 / 2) e 1) ∧
  (∀ N, (coin false).Priced N 0 0 fun s => if s then 1 else 0) ∧
  spent (coin false) (fun _ => (fun _ => ()) <$> toss) (fun s => if s then 1 else 0) = .ofReal (1 / 2) ∧
  (∀ s ∈ (coin true).start.support, ∀ i, (coin true).load s i ∅ = 0) ∧ (∀ s i D D', (coin true).load s i D = (coin true).load s i D') ∧
  (∀ s D, ¬ (coin true).wins s D) ∧
  chance (coin true) (fun _ => (fun _ => ()) <$> toss) (coin true).Heavy = 1 / 2
/-- The values add up to 0. The property is not kept when a list grows. -/
def zero := plain fun D : Entries ℕ (Fin 5) => D.Nonempty ∧ ∑ a ∈ D, a.2 = 0
def picks : Prog (Call ℕ Empty) (Call.Reply (Fin 5) Unit) Unit := .ask (.ask 0) fun a : Fin 5 =>
  if a = 0 then .ask (.look 0) fun _ => .ret () else .ask (.look 1) fun b : Fin 5 =>
    if b = 0 then .ret () else .ask (.look (if a + b = 0 then 0 else 2)) fun _ => .ret ()
/-- Each new answer wins with chance 1/5, and three queries win with chance 77/125, above 3/5. -/
def GrowsNeeded : Prop := (zero.wins () {(0, 0)} ∧ ¬ zero.wins () {(0, 0), (1, 1)}) ∧ ¬ zero.wins () ∅ ∧
  (∀ N D x, Fresh N D x → pr (unif _) (fun y => zero.wins () (insert (x, y) D)) ≤ 1 / 5) ∧
  Law.Calls (fun _ => true) picks 3 ∧ chance zero (fun _ => (fun _ => ()) <$> picks) zero.wins = 77 / 125 ∧ (3 * (1 / 5) : ℝ) < 77 / 125

theorem through_ok {Q α : Type} {R : Q → Type} {a c : Q → Bool} {p : Prog Q R α} {n} (h : Law.Calls c p n) :
    (through R).run p = p ∧ (through R).Fits (fun _ => false) a c p 1 n := by
  refine ⟨?_, fits_of_own _ nofun ?_⟩
  · rw [Relay.run_eq]
    generalize (fun _ => none : Side (through R).V) = T
    clear h
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
  · induction p generalizing n with
    | ret a => trivial
    | draw q k ih => exact fun b hb => ih b (h b hb)
    | ask x k ih => exact (if_neg nofun).mpr ⟨h.1, fun r => ih r (h.2 r)⟩
theorem heavyNeeded : HeavyNeeded := by
  have ok : twice.Ok 2 0 (1 / 4) 0 := by
    refine ⟨fun _ _ => by simp [twice], fun _ D D' _ l => ⟨fun h => ⟨l h.1, l h.2⟩, fun _ => ?_⟩, fun _ D x _ _ h => ?_,
      fun _ D x _ _ => ⟨fun y => ?_, (pr_mono _ fun y h => ?_).trans ((Textbook.Witness.pr_point 0).trans_le (by simp))⟩, fun _ _ => nofun⟩
    · simp only [twice]; split_ifs with a b
      exacts [le_rfl, (b (a.imp fun _ => @l _)).elim, zero_le_one, le_rfl]
    · have h0 (x) : (x, 0) ∉ D := fun c => h ⟨(), by simp only [twice]; rw [if_pos ⟨x, c⟩]⟩
      refine (pr_mono (E' := fun _ => False) _ fun y w => ?_).trans (by simp [pr])
      cases x <;> simp [twice, h0] at w
    · simp only [twice]; split_ifs <;> omega
    · simp only [twice] at h
      split_ifs at h with a b b
      any_goals omega
      obtain ⟨x', c⟩ := b
      simp only [Finset.mem_insert, Prod.mk.injEq] at c
      exact c.elim (·.2.symm) fun e => (a ⟨x', e⟩).elim
  have val : chance twice (fun _ => (fun _ => ()) <$> both) twice.wins = 1 / 16 := by
    rw [chance_eq twice fun _ => both, show twice.start = .pure () from rfl, tsum_pure_mul', both, look_none _ _ _ _ rfl]
    refine (congrArg ENNReal.toReal (tsum_congr fun y => congrArg _ (look_none _ _ _ _ (by simp) _))).trans ?_
    simp only [mean_ret, mark]
    simp [twice, tsum_fintype, Fin.sum_univ_four]
    norm_num
  refine ⟨ok, val, fun r => ?_⟩
  have c : Law.Calls (fun c : Call Bool Empty => !c matches .step _) both 2 := ⟨by simp, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  have := (r _ _ _ _ _ _ twice (fun _ => through _) ok (by simp) rfl fun _ => ⟨(through_ok c).2, by
    rw [(through_ok (a := fun _ => true) c).1]; exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩).1
  rw [(through_ok (a := fun _ => true) c).1, val] at this
  norm_num at this
theorem lateNeeded : LateNeeded := by
  have half : pr (unif Bool) (· = true) = 1 / 2 := (Textbook.Witness.pr_point true).trans (by simp)
  have ok (N) (ε : ℝ) (h : 1 / 2 ≤ ε) : (coin false).Ok N 0 0 ε :=
    ⟨fun s h => by simp_all [coin], fun _ _ _ _ _ => ⟨id, fun _ => le_rfl⟩, fun s D x _ w _ => by simp_all [coin, pr],
      fun s D x i _ => ⟨fun _ => by simp [coin], by simp [coin, pr]⟩,
      fun s D k _ _ => ⟨fun _ _ => rfl, fun w => by simp_all [coin]⟩⟩
  have run (l) (E : Bool → Entries Unit Unit → Prop) (h : ∀ s, E s ∅ ↔ s = true) :
      chance (coin l) (fun _ => (fun _ => ()) <$> toss) E = 1 / 2 := by
    rw [chance_eq (coin l) fun _ => toss, show (coin l).start = .pure false from rfl, tsum_pure_mul', toss, step_mean]
    simp [mark, coin, h, tsum_fintype]
  have val := run false (coin false).wins (by simp [coin])
  refine ⟨fun N => ok N _ le_rfl, val, fun e he r => ?_, fun N => ⟨ok N 1 (by norm_num), by simp [coin], fun s _ => ?_, fun s D k _ _ w => ?_⟩,
    ?_, by simp [coin], fun _ _ _ _ => rfl, by simp [coin], run true _ fun s => by cases s <;> simp [coin, Game.Heavy]⟩
  · have c : Law.Calls (fun c : Call Unit Unit => !c matches .step _) toss 0 := ⟨le_rfl, fun _ => trivial⟩
    have := (r _ _ _ _ _ _ (coin false) (fun _ => through _) (ok _ _ le_rfl) (by simp) rfl fun _ => ⟨(through_ok c).2, by
      rw [(through_ok (a := fun _ => true) c).1]; exact ⟨le_rfl, fun _ => trivial⟩⟩).1
    rw [(through_ok (a := fun _ => true) c).1, val] at this
    linarith
  · cases s <;> simp [coin, ENNReal.mul_inv_cancel]
  · cases s
    · rw [← weigh]; simp [coin]
    · simp [coin] at w
  · rw [spent_eq (coin false) fun _ => toss, show (coin false).start = .pure false from rfl, tsum_pure_mul', toss, step_mean]
    simp [paid, coin, tsum_fintype]
theorem growsNeeded : GrowsNeeded := by
  refine ⟨by simp [zero, plain], by simp [zero, plain], fun N D x f => (pr_mono _ fun y h => ?_).trans
    ((Textbook.Witness.pr_point (-∑ a ∈ D, a.2)).trans_le (by simp)), ⟨by simp, fun a => ?_⟩, ?_, by norm_num⟩
  · have := h.2
    rw [Finset.sum_insert (f.2.2 y)] at this
    exact eq_neg_of_add_eq_zero_left this
  · dsimp only; split_ifs
    · exact ⟨by simp, fun _ => trivial⟩
    · refine ⟨by simp, fun b => ?_⟩
      dsimp only; split_ifs
      exacts [trivial, ⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩]
  rw [chance_eq zero fun _ => picks, show zero.start = .pure () from rfl, tsum_pure_mul', picks, ask_none _ _ _ _ rfl]
  have key (a : Fin 5) : mean (seen zero) (if a = 0 then .ask (.look 0) fun _ => .ret () else .ask (.look 1) fun b : Fin 5 =>
      if b = 0 then .ret () else .ask (.look (if a + b = 0 then 0 else 2)) fun _ => .ret ())
      (@update _ _ (fun _ _ => propDecidable _) (fun _ => none) 0 (some a), (), ∅) (mark zero.wins) =
      if a = 0 then 1 else ∑' b, unif (Fin 5) b * if b = 0 ∨ a + b = 0 then 1 else 5⁻¹ := by
    split_ifs with h
    · rw [look_some (y := a) _ _ _ _ (by simp)]; simp [mark, zero, plain, h]
    rw [look_none _ _ _ _ (by simp)]
    refine tsum_congr fun b => congrArg _ ?_
    by_cases h1 : b = 0
    · simp [mark, zero, plain, h1]
    by_cases h2 : a + b = 0
    · rw [if_neg h1, if_pos h2, look_some (y := a) _ _ _ _ (by simp)]; simp [mark, zero, plain, h2]
    · rw [if_neg h1, if_neg h2, look_none _ _ _ _ (by simp)]
      simp [mark, zero, plain, h1, h2, add_eq_zero_iff_eq_neg]
  refine (congrArg ENNReal.toReal (tsum_congr fun a => congrArg (unif (Fin 5) a * ·) (key a))).trans ?_
  simp +decide [tsum_fintype, Fin.sum_univ_five, ENNReal.toReal_add, ENNReal.mul_eq_top]
  norm_num
/-- The types that the claims range over have members. -/
def Inhabited : Prop := Nonempty (Game Bool (Fin 4) Empty Unit Unit Unit) ∧ Nonempty (Call Unit Empty) ∧
  Nonempty (Relay (Call.Reply (X := Unit) (K := Unit) Unit Bool) (Call.Reply (X := Unit) (K := Unit) Unit Bool))
theorem controls : HeavyNeeded ∧ LateNeeded ∧ GrowsNeeded ∧ Inhabited :=
  ⟨heavyNeeded, lateNeeded, growsNeeded, ⟨twice⟩, ⟨.ask ()⟩, ⟨through _⟩⟩
end Vrf.Database.Witness
