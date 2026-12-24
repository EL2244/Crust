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
theorem er_asks : ∀ (D : List Call) {k σ} {f : List Nat → LS → Table Tag → O Tag},
    (∀ v σ, er (ideal (k v) σ) = f v (ls σ) σ.prog) →
    er (ideal (each (fun c : Call => (Play.ask c.1 c.2 : M Nat)) D k) σ) = answers σ.prog D fun v => f v (ls σ) σ.prog
  | [], _, _, _, h => h _ _
  | _ :: D, k, _, f, h => er_ask (f := fun v s g => answers g D fun vs => f (v :: vs) s g) fun v _ =>
      er_asks D (k := fun vs => k (v :: vs)) (f := fun vs => f (v :: vs)) fun _ _ => h _ _
theorem er_game (rs) (A : Adv U) : ∀ h B σ, er (ideal (gameS P S rs A h B) σ) = world P S rs A h (ls σ) σ.prog B := by
  induction A with
  | out b => intros; rfl
  | ask c k ih => exact fun h B σ => er_ask (f := fun v s g => world P S rs (k v) h s g B) fun _ _ => ih _ _ _ _
  | boxV x w D k ih =>
    exact fun h B σ => er_asks D
      (f := fun vs s g => world P S rs k h s g (B.addV P (tableH D vs) x w D)) fun _ _ => ih _ _ _
  | boxS x w D k ih =>
    exact fun h B σ => er_asks D
      (f := fun vs s g => world P S rs k h s g (B.addS P S (tableH D vs) x w D)) fun _ _ => ih _ _ _
  | look k ih => exact fun h B σ => ih _ _ _ _
  | move m k ih => exact fun h B σ => er_play (fun _ _ _ => ih _ _ _ _) _ _ _
theorem er_all (A : Adv U) : er (ideal (playS P S A) .init) = simulated P S A :=
  er_play (fun _ _ _ => er_game _ A _ _ _) _ _ _

/-! evaluated, playS is the real game -/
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
theorem move_run (h : Hon U T) (B m) (K : Reply × Hon U T × Box → Play Tag) :
    ((moveL P S (rsOf ω U) h m).play [] fun o l => K ((build P S B l o.1).1, o.2, (build P S B l o.1).2)).run ω =
    (moveT P S (rsOf ω U) h B m K).run ω := by
  have sh : ∀ (o : Option (List T × Option (Entry U T))) (h' : Hon U T), (Pm.play (match o with
      | none => .ret (Shape.refuse, h) | some (l, none) => shows l (.words, h')
      | some (l, some e) => shows (l ++ [sigKey .h ((envT S (rsOf ω U)).sk e.a),
          (e.plan P (envT S (rsOf ω U))).run.msg .h]) (.signed, h')) []
      fun o l => K ((build P S B l o.1).1, o.2, (build P S B l o.1).2)).run ω = ((match o with
      | none => pure (.refuse, h, B)
      | some (l, e) => do
        let l ← each shw l
        let sg ← each (fun e : Entry U T => do
          return S.sign ((rsOf ω U).getD e.a 0) (← shw ((e.plan P (envT S (rsOf ω U))).run.msg .h))) e.toList
        return (.words (l ++ sg), h', B) : M _) K).run ω := by
    rintro (_ | ⟨l, _ | e⟩) h'
    · rfl
    all_goals refine (shows_run _ _ _).trans (Eq.trans ?_ (Den.each _ l (fun x _ => .shw x) _).symm)
    · simp [build, each, pure, bind]
    · simp [build, each, pure, bind, shw, Play.run, rsOf, envT, List.getD]
  cases m with
  | credit a k N ch => exact (verdict_run (Den.acceptT _ _ _ _) _).trans (Den.acceptT _ _ _ _ fun b => K (.words [b.toNat], h, B)).symm
  | plan a q z =>
    refine (verdict_run (Den.okT _ _) _).trans (Eq.trans ?_ (Den.okT _ _ _).symm)
    dsimp only; split
    · refine (decs_run _ _).trans (Eq.trans ?_ (Den.each _ _ (fun x _ => .dec _) _).symm)
      rw [List.map_map]; rfl
    · rfl
  | release p ch ℓ fee =>
    rcases m : h.plans[p]? with _ | e <;> simp only [moveL, moveT, m]
    · rfl
    have d : ∃ r, Den ω (proveT P (envT S (rsOf ω U)) e ch ℓ fee) r :=
      ⟨_, (Den.each _ _ fun _ _ => .acceptT _ _ _ _).bind
        ((Den.each _ _ fun _ _ => .each _ _ fun _ _ => .evidT _ _).bind (.pure rfl))⟩
    obtain ⟨r, d⟩ := d
    refine (verdict_run d _).trans (Eq.trans ?_ (d _).symm)
    dsimp only; split
    swap; rfl
    refine (shows_run _ _ _).trans (Eq.trans ?_ ((Den.each _ _ (fun x _ => .shw x) _).trans
      (Den.each (fun p : T × T => (p.1.ev ω, p.2.ev ω)) _ (fun x _ => by exact fun _ => rfl) _)).symm)
    simp only [build, List.nil_append, List.map_append, List.append_assoc, ← List.drop_drop,
      List.drop_left' (List.length_map _), List.take_left' (List.length_map _), pair_up]
    rfl
  | _ => simp only [moveL, moveT]; generalize Move.shows P _ h _ = o; exact sh o _
theorem gameS_eq (hP : P.Ok) (hS : S.Correct) (A : Adv U) : ∀ (h : Hon U T) B, HOk P S ω h →
    (gameS P S (rsOf ω U) A h B).run ω = gameR P S (envR S ω) A (h.ev ω) B := by
  induction A with
  | out b => intros; rfl
  | ask c k ih => exact fun h B ok => ih _ h B ok
  | boxV x w D k ih =>
    intro h B ok; obtain ⟨H', d, a⟩ := Den.askAll (ω := ω) D
    rw [gameS, d, addV_eq a]; exact ih h _ ok
  | boxS x w D k ih =>
    intro h B ok; obtain ⟨H', d, a⟩ := Den.askAll (ω := ω) D
    rw [gameS, d, addS_eq a]; exact ih h _ ok
  | look k ih => exact fun h B ok => ih _ h B ok
  | move m k ih =>
    intro h B ok; obtain ⟨r, d, ok', e⟩ := den_move hP hS ok B m
    rw [gameS, move_run h B m fun r => gameS P S (rsOf ω U) (k r.1) r.2.1 r.2.2, d, gameR, e]; exact ih _ _ _ ok'
theorem playS_eq (hP : P.Ok) (hS : S.Correct) (A : Adv U) :
    (playS P S A).run ω = gameR P S (envR S ω) A ⟨[], [], []⟩ ⟨[], []⟩ :=
  (decs_run _ _).trans (by rw [List.map_map]; exact gameS_eq hP hS A _ _ (by simp [HOk]))
end PrunedLedger.Split
