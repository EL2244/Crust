import PrunedLedger.TwoMachineSimulation
import PrunedLedger.BaseSimulation
namespace PrunedLedger.Split
open Hide
variable {P : Params} {S : Scheme Nat} {U : Nat} {α : Type}
/-- drop notes and flags -/
def er : O Tag → O Tag
  | .ret b => .ret b | .ask c k => .ask c fun v => er (k v) | .coin k => .coin fun v => er (k v)
  | .note _ _ k => er k | .flag _ _ k => er k
theorem pr_er (N b) (o : O Tag) : ∀ T, pr N b (er o) T = pr N b o T := by
  induction o <;> intro T <;> simp only [er, pr, *]
theorem er_H (g p k) : er (LeakSimulator.H g p k) = LeakSimulator.H g p fun v => er (k v) := by unfold LeakSimulator.H; split <;> rfl
def ls (σ : St Tag) : LS := ⟨σ.tab, σ.next⟩
variable {l : List Nat} {f : α → Table Tag → List Nat → O Tag}
theorem er_node {c σ k} {k' : Ref → LS → LK α} (h : ∀ r σ, er (k r σ) = (k' r (ls σ)).run σ.prog l f) :
    er (node c σ k) = (nodeL c (ls σ) k').run σ.prog l f := by
  unfold node nodeL; dsimp only
  cases c.plain with
  | some p => simp only [St.look, er_H, St.flag, er, h, LK.run]; rfl
  | none =>
    show er (match σ.tab.lookup c with | some r => _ | none => _) =
      LK.run (match σ.tab.lookup c with | some r => _ | none => _) _ _ _
    cases σ.tab.lookup c <;> exact h _ _
mutual
theorem er_ev : ∀ (x : T) {σ k} {k' : Ref → LS → LK α}, (∀ r σ, er (k r σ) = (k' r (ls σ)).run σ.prog l f) →
    er (evI x σ k) = (evL x (ls σ) k').run σ.prog l f
  | .w _, _, _, _, h => h _ _
  | .atom _, _, _, _, h => er_node (c := .atom _) h
  | .h _ a, _, _, _, h => by rw [evI, evL]; exact er_evs a fun _ _ => er_node h
theorem er_evs : ∀ (a : List T) {σ k} {k' : List Ref → LS → LK α},
    (∀ r σ, er (k r σ) = (k' r (ls σ)).run σ.prog l f) → er (evIs a σ k) = (evLs a (ls σ) k').run σ.prog l f
  | [], _, _, _, h => h _ _
  | x :: a, _, _, _, h => by rw [evIs, evLs]; exact er_ev x fun _ _ => er_evs a fun _ _ => h _ _
end
theorem er_settle {k} {k' : LS → LK α} (h : ∀ σ, er (k σ) = (k' (ls σ)).run σ.prog l f) :
    ∀ n σ, er (settle n σ k) = (settleL n (ls σ) k').run σ.prog l f
  | 0, _ => h _
  | n + 1, σ => by
    rw [settle, settleL, show (ls σ).tab = σ.tab from rfl]
    rcases pick σ.tab with _ | ⟨p, v | i, t⟩
    · exact h _
    · exact er_settle h n _
    · simp only [St.note, St.flag, er, er_H, er_settle h n, LK.run]; rfl
theorem er_play {F : α → List Nat → Play Tag} {f : α × LS → Table Tag → List Nat → O Tag}
    (h : ∀ a l σ, er (ideal (F a l) σ) = f (a, ls σ) σ.prog l) (p : Pm α) :
    ∀ l σ, er (ideal (p.play l F) σ) = (leak p (ls σ)).run σ.prog l f := by
  induction p with
  | ret a => exact h a
  | shw x k ih =>
    intro l σ; rw [Pm.play, ideal, leak]
    refine er_ev x fun r σ => ?_
    cases r with
    | w v => exact ih _ _
    | s i => exact congrArg O.coin (funext fun v => er_settle (ih _) _ _)
  | dec x k ih =>
    intro l σ; rw [Pm.play, ideal, leak]
    refine er_ev x fun r σ => ?_
    cases r with
    | w v => exact ih _ _ _
    | s i => exact congrArg O.coin (funext fun v => er_settle (ih v _) _ _)
  | test x y k ih =>
    intro l σ; rw [Pm.play, ideal, leak]
    exact er_ev x fun r σ => er_ev y fun r' σ => ih _ _ _
theorem er_ask {t a k σ} {f : Nat → LS → Table Tag → O Tag} (h : ∀ v σ, er (ideal (k v) σ) = f v (ls σ) σ.prog) :
    er (ideal (.ask t a k) σ) = LeakSimulator.H σ.prog (.call t a) fun v => f v (ls σ) σ.prog := by
  simp only [ideal, St.look, er_H, St.flag, er, h]; rfl
variable {ω : K Tag Nat → Nat} {F : α → List Nat → Play Tag}
theorem graft_run (p : Play Tag) (k : Bool → Pm α) : ((graft p k).play l F).run ω = ((k (p.run ω)).play l F).run ω := by
  induction p with
  | ret => rfl
  | ask t a _ ih => simp only [graft, Pm.play, Play.run, ih, Tm.ev, Tm.evs_eq, ev_w]
  | _ => simp only [graft, Pm.play, Play.run, *]
theorem verdict_run {m a} (d : Den ω m a) (k : Bool → Pm α) :
    ((verdict m k).play l F).run ω = ((k a).play l F).run ω := by rw [verdict, graft_run, d]; rfl
theorem shows_run (a : α) : ∀ (x : List T) l, ((shows x a).play l F).run ω = (F a (l ++ x.map (Tm.ev ω))).run ω
  | [], l => by simp [shows, Pm.play]
  | x :: t, l => (shows_run a t _).trans (by simp)
theorem decs_run : ∀ (x : List T) (k : List Nat → Pm α),
    ((decs x k).play l F).run ω = ((k (x.map (Tm.ev ω))).play l F).run ω
  | [], _ => rfl
  | _ :: t, _ => decs_run t _
theorem pair_up (g : T → Nat) (r) : ∀ ps : List (T × T),
    pairUp ps.length ((ps.flatMap fun p => [p.1, p.2]).map g ++ r) = ps.map (fun p => (g p.1, g p.2)) ∧
    ((ps.flatMap fun p => [p.1, p.2]).map g ++ r).drop (2 * ps.length) = r
  | [] => ⟨by cases r <;> rfl, rfl⟩
  | _ :: ps => ⟨congrArg (_ :: ·) (pair_up g r ps).1, (pair_up g r ps).2⟩
theorem cc_ev : ∀ l : List T, (ccT l).map (Tm.ev ω) = (ccCalls (l.map (Tm.ev ω))).map (Call.val (Hω ω))
  | [] | [_] => rfl
  | _ :: _ :: l => congrArg (_ :: ·) (cc_ev l)
end PrunedLedger.Split
