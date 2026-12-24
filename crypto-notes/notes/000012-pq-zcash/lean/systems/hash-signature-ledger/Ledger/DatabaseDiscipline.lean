import Ledger.LeakStateTrees
/-! A step of Theorem 7 (privacy for a fixed hash). The hybrid argument needs a discipline on which secret
terms are drawn or compared. DB (in DisciplineOnPlays) states it for a play, reading terms through the normal
form Fix (in LeakOffBadTerms). This file derives from it the discipline T1.Disc of the proof's first game. -/
namespace PrunedLedger
open Hide KeyedHops Classical
variable {H : Hash Nat} {V W : List T} {C : List (T × T)}
local notation "ω" => om H fun _ => 0
theorem d_ev {L an} (x : T) {σ} (w : IV ω σ L an) (cl : Closed σ) {k}
    (h : ∀ r σ', IV ω σ' L an → Closed σ' → ExtInv ω σ σ' → Res (SI ω σ') x r → (k r σ').Disc V W C) :
    (ev1 H x σ k).Disc V W C :=
  p_ev (Φ := fun t => t.Disc V W C) (fun _ => trivial) x w cl h

theorem cmp_disc {u u' kN kT} (h : ∀ W C, kN W C → T1.Disc kT V W C) (W C) (g : CmpD V u u' kN W C) :
    (cmp1 u u' kT).Disc V W C := by
  unfold CmpD at g; unfold cmp1
  split_ifs at g ⊢ <;> first | exact h _ _ g | exact ⟨g.1, g.2.1, h _ _ g.2.2⟩
theorem ties_disc {x D} {kN : List T → Nx} {kT : List T → T1} (h : ∀ D W C, kN D W C → (kT D).Disc V W C) (W C)
    (g : TiesD V x D kN W C) : (ties1 x D kT).Disc V W C := by
  unfold TiesD at g; unfold ties1
  cases e : watch x with
  | none => rw [e] at g; exact h _ _ _ g
  | some u =>
    rw [e] at g; dsimp only at g ⊢
    split_ifs at g ⊢
    · exact h _ _ _ g
    · generalize u :: D = D' at g ⊢
      have : ∀ (D : List T) W C, D.foldr (CmpD V u) (kN D') W C → (D.foldr (cmp1 u) (kT D')).Disc V W C := by
        intro D; induction D with
        | nil => exact h _
        | cons a D ih => exact cmp_disc ih
      exact this _ _ _ g
theorem sec_nw {S : Rel Tag} (f : Func S) {x i} (g : Res S x (.s i)) : ¬ (nOf S x).IsW := fun o => by
  have := n_sec f g; revert o this; cases nOf S x <;> simp [Tm.IsW]
theorem rep_eq {S : Rel Tag} (f : Func S) {L x r} (g : Res S x r) : repn L (nOf S) x = rep L x r := by
  cases r with
  | w v => simp [repn, rep, (n_w f).2 g, Tm.IsW]
  | s i => simp [repn, rep, sec_nw f g]
theorem db_play (p : Play Tag) : ∀ σ L an D V W C, IV ω σ L an → Closed σ →
    DB ω p L an (nOf (ST ω σ)) D V W C → (gameOne H p σ L D).Disc V W C := by
  have dr : ∀ (x : T) (k : Nat → Play Tag), (∀ v σ L an D V W C, IV ω σ L an → Closed σ →
      DB ω (k v) L an (nOf (ST ω σ)) D V W C → (gameOne H (k v) σ L D).Disc V W C) → ∀ σ L an D V W C,
      IV ω σ L an → Closed σ → DB ω (.dec x k) L an (nOf (ST ω σ)) D V W C → (gameOne H (.dec x k) σ L D).Disc V W C := by
    intro x k ih σ L an D V W C w cl db
    rw [gameOne]
    refine d_ev x w cl fun r σ' w' cl' ex g => ?_
    rw [← ex.2.2] at db
    have f := w'.func cl'
    cases r with
    | w v => exact ih v _ _ _ _ _ _ _ w' cl' (db.1 v ((n_w f).2 (g.mono (si_st _))))
    | s i =>
      refine ties_disc (fun D W C q => ?_) _ _ (db.2 (sec_nw f (g.mono (si_st _))))
      refine ⟨q.1, q.2.1, q.2.2.1, fun v hv => ?_⟩
      exact p_settle (Φ := fun t => t.Disc _ W C) trivial (fun σ2 w2 cl2 =>
        ih v σ2 _ _ _ _ _ _ w2 cl2 (q.2.2.2 v _ (w2.fix cl2))) _ _ (w'.draw g hv) (by simp [St.put])
  induction p with
  | ret => intros; trivial
  | ask t a k ih =>
    intro σ L an D V W C w cl db
    refine p_look (Φ := fun t => t.Disc V W C) (fun _ => trivial) w cl fun v σ' w' cl' ex _ => ih v σ' _ _ _ _ _ _ w' cl' ?_
    have e : nOf (ST ω σ') = nOf (ST ω σ) := ex.2.2
    rw [← e] at db; exact db v (w'.fix cl')
  | shw x k ih =>
    intro σ L an D V W C w cl db
    have e : gameOne H (.shw x k) σ L D = gameOne H (.dec x k) σ L D := by rw [gameOne, gameOne]
    rw [e]; exact dr x k ih σ L an D V W C w cl db
  | dec x k ih => exact dr x k ih
  | test x y k ih =>
    intro σ L an D V W C w cl db
    rw [gameOne]
    refine d_ev x w cl fun r σ' w' cl' ex g => d_ev y w' cl' fun r' σ2 w2 cl2 ex2 g2 => ?_
    rw [← (ex.trans ex2).2.2] at db
    have f := w2.func cl2
    have g1 := (g.mono ex2.2.1).mono (si_st _); have g3 := g2.mono (si_st _)
    have e : r = r' ↔ nOf (ST ω σ2) x = nOf (ST ω σ2) y :=
      ⟨fun e => k2 f w2.uniq _ _ _ g1 (e ▸ g3), fun e => Res.func f _ _ _ (k1 f _ _ _ e g1) g3⟩
    dsimp only; split
    · rw [decide_eq_decide.2 e]; exact ih _ _ _ _ _ _ _ _ (w2.see _) cl2 db.1
    · rename_i c
      have ne : r ≠ r' := c
      have := db.2 (mt e.2 ne)
      rw [rep_eq f g1, rep_eq f g3] at this
      rw [decide_eq_false ne]
      exact ties_disc (fun D => ties_disc fun D => cmp_disc fun W C => ih false _ _ _ D V W C (w2.see _) cl2) _ _ this
theorem db_disc (H : Hash Nat) (p : Play Tag)
    (h : ∀ n, Fix (om H fun _ => 0) [] [] n → DB (om H fun _ => 0) p [] [] n [] [] [] []) :
    (gameOne H p .init [] []).Disc [] [] [] :=
  have cl : Closed (τ := Tag) .init := by simp [Closed, St.init]
  db_play p _ _ _ _ _ _ _ iv_init cl (h _ (iv_init.fix cl))
end PrunedLedger
