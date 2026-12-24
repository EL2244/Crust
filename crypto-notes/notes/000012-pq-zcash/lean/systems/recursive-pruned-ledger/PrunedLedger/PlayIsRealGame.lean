import PrunedLedger.NodeSimulation
import PrunedLedger.DropNotesFlags
import PrunedLedger.BaseSimulation
namespace PrunedLedger.Guard
open Hide Split
variable {P : Rows} {S : Setup} {U : Nat} {ω : K Tag Nat → Nat}
/-! without notes and flags, the ideal run of the play is the simulated game -/
theorem er_asks : ∀ (D : List Call) {k σ} {f : List Nat → LS → Table Tag → O Tag},
    (∀ v σ, er (ideal (k v) σ) = f v (ls σ) σ.prog) →
    er (ideal (each (fun c : Call => (Play.ask c.1 c.2 : M Nat)) D k) σ) = answers σ.prog D fun v => f v (ls σ) σ.prog
  | [], _, _, _, h => h _ _
  | _ :: D, k, _, f, h => er_ask (f := fun v s g => answers g D fun vs => f (v :: vs) s g) fun v _ =>
      er_asks D (k := fun vs => k (v :: vs)) (f := fun vs => f (v :: vs)) fun _ _ => h _ _
theorem er_game (rs) (A : Adv U) : ∀ h B σ, er (ideal (gameG P S rs A h B) σ) = world P S rs A h (ls σ) σ.prog B := by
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
theorem er_all (A : Adv U) : er (ideal (playG P S A) .init) = simulated P S A :=
  er_play (fun _ _ _ => er_game _ A _ _ _) _ _ _

/-! evaluated, the play is the real game -/
theorem table_ok (f : K Tag Nat → Nat) (D : List Call) :
    Agree (Hω f) (tableH D (D.map fun c => f (.call c.1 c.2))) D := by
  intro c hc; unfold tableH
  induction D with
  | nil => cases hc
  | cons x D ih =>
    by_cases e : c = x
    · subst e; simp
    · have : (c == x) = false := by simpa using e
      simp only [List.map_cons, List.zip_cons_cons, List.lookup, this]
      exact ih (by simpa [e] using hc)
theorem move_run (h : Hon U T) (B m) (K : Reply × Hon U T × Box → Play Tag) :
    ((moveL P (envT S (rsOf S ω)) B.m h m).play [] fun o l => K ((Split.build P S B l o.1).1, o.2, (Split.build P S B l o.1).2)).run ω =
    (moveT P S (rsOf S ω) h B m K).run ω := by
  have sh : ∀ (o : Option (List T × Option (Entry U T))) (h' : Hon U T), (Pm.play (match o with
      | none => .ret (Shape.refuse, h) | some (l, none) => shows l (.words, h')
      | some (l, some e) => shows (l ++ [sigKey .h ((envT S (rsOf S ω)).sk e.a),
          (e.plan P (envT S (rsOf S ω))).run.msg .h]) (.signed, h')) []
      fun o l => K ((Split.build P S B l o.1).1, o.2, (Split.build P S B l o.1).2)).run ω = ((match o with
      | none => pure (.refuse, h, B)
      | some (l, e) => do
        let l ← each shw l
        let sg ← each (fun e : Entry U T => do
          return S.sign ((rsOf S ω).getD ((S.acct e.a).mem.headD 0) 0) (← shw ((e.plan P (envT S (rsOf S ω))).run.msg .h))) e.toList
        return (.words (l ++ sg), h', B) : M _) K).run ω := by
    rintro (_ | ⟨l, _ | e⟩) h'
    · rfl
    all_goals refine (shows_run _ _ _).trans (Eq.trans ?_ (Den.each _ l (fun x _ => .shw x) _).symm)
    · simp [Split.build, each, pure, bind]
    · simp only [Option.toList, each, pure, bind, shw, Play.run, rs_get]; simp [Split.build, List.getD]; rfl
  cases m with
  | credit a k N ch => exact (verdict_run (Den.acceptT _ _ _ _) _).trans (Den.acceptT _ _ _ _ fun b => K (.words [b.toNat], h, B)).symm
  | plan a q z =>
    refine (verdict_run (Den.okT _ _) _).trans (Eq.trans ?_ (Den.okT _ _ _).symm)
    dsimp only; split
    · refine (decs_run _ _).trans (Eq.trans ?_ (Den.each _ _ (fun x _ => .dec _) _).symm)
      rw [List.map_map]
      refine (shows_run _ _ _).trans (Eq.trans ?_ ((Den.each _ _ (fun x _ => .shw x) _).trans (Den.each
        (f := fun c : Call => (Play.ask c.1 c.2 : M Nat)) (Call.val (Hω ω)) _ (fun _ _ _ => rfl) _)).symm)
      simp only [Split.build, List.nil_append, List.map_append, List.drop_left' (List.length_map _),
        List.take_left' (List.length_map _), cc_ev]
      rfl
    · rfl
  | release p ch ℓ fee =>
    rcases m : h.plans[p]? with _ | e <;> simp only [moveL, moveT, m]
    · rfl
    have d : ∃ r, Den ω (proveT P (envT S (rsOf S ω)) e ch ℓ fee) r :=
      ⟨_, (Den.each _ _ fun _ _ => .acceptT _ _ _ _).bind
        ((Den.each _ _ fun _ _ => .each _ _ fun _ _ => .evidT _ _).bind (.pure rfl))⟩
    obtain ⟨r, d⟩ := d
    refine (verdict_run d _).trans (Eq.trans ?_ (d _).symm)
    dsimp only; split
    swap; rfl
    refine (shows_run _ _ _).trans (Eq.trans ?_ ((Den.each _ _ (fun x _ => .shw x) _).trans
      (Den.each (fun p : T × T => (p.1.ev ω, p.2.ev ω)) _ (fun x _ => by exact fun _ => rfl) _)).symm)
    simp only [Split.build, List.nil_append, List.map_append, List.append_assoc, ← List.drop_drop,
      List.drop_left' (List.length_map _), List.take_left' (List.length_map _), pair_up]
    rfl
  | _ => simp only [moveL, moveT]; generalize Move.shows P _ h _ = o; exact sh o _
theorem gameG_eq (hP : P.Ok) (hS : S.Correct) (A : Adv U) : ∀ (h : Hon U T) B, HOk P S ω h →
    (gameG P S (rsOf S ω) A h B).run ω = gameR P S (envR S ω) A (h.ev ω) B := by
  induction A with
  | out b => intros; rfl
  | ask c k ih => exact fun h B ok => ih _ h B ok
  | boxV x w D k ih =>
    intro h B ok; obtain ⟨H', d, a⟩ := Den.askAll (ω := ω) D
    rw [gameG, d, addV_eq a]; exact ih h _ ok
  | boxS x w D k ih =>
    intro h B ok; obtain ⟨H', d, a⟩ := Den.askAll (ω := ω) D
    rw [gameG, d, addS_eq a]; exact ih h _ ok
  | look k ih => exact fun h B ok => ih _ h B ok
  | move m k ih =>
    intro h B ok; obtain ⟨r, d, ok', e⟩ := den_move hP hS ok B m
    rw [gameG, move_run h B m fun r => gameG P S (rsOf S ω) (k r.1) r.2.1 r.2.2, d, gameR, e]; exact ih _ _ _ ok'
theorem playG_eq (hP : P.Ok) (hS : S.Correct) (A : Adv U) :
    (playG P S A).run ω = gameR P S (envR S ω) A ⟨[], [], []⟩ ⟨[], [], []⟩ :=
  (decs_run _ _).trans (by rw [List.map_map]; exact gameG_eq hP hS A _ _ (by simp [HOk]))
end PrunedLedger.Guard
