import PrunedLedger.BoxSimulation
import PrunedLedger.PlayIsRealGame
namespace PrunedLedger.Guard
open Hide Split
variable {P : Rows} {S : Setup} {U : Nat} {α β ι : Type} {X : Mach β ι}
theorem table_on (H : Hash Nat) (D : List Call) : tableH D (D.map (·.val H)) = M.on H D := by
  funext t a; unfold M.on; split
  · exact table_ok (fun | .call t a => H t a | _ => 0) D (t, a) ‹_›
  · rw [tableH, List.lookup_eq_none_iff.2 fun p m => by
      simpa using fun e : (t, a) = p.1 => ‹¬ _› (e ▸ (List.of_mem_zip m).1)]; rfl
theorem ask_real {E : Env U Nat} {h B} : ∀ D (k : List Nat → Adv U),
    gameR P S E (asking D k) h B = gameR P S E (k (D.map (·.val E.H))) h B
  | [], _ => rfl | _ :: D, _ => ask_real D _
theorem ask_world {rs h s g B} : ∀ D (k : List Nat → Adv U),
    world P S rs (asking D k) h s g B = answers g D fun vs => world P S rs (k vs) h s g B
  | [], _ => rfl | c :: D, _ => congrArg (LeakSimulator.H g (.call c.1 c.2)) (funext fun _ => ask_world D _)
theorem in_real {E : Env U Nat} (A : AdvAnyBox U β ι) : ∀ h B b, gameR P S E (inside X A b) h B = gameBox P S X E A h B b := by
  induction A <;> intro h B b <;> simp only [inside, gameR, gameBox, ask_real, table_on, *]
theorem in_world (rs) (A : AdvAnyBox U β ι) : ∀ h s g B b, world P S rs (inside X A b) h s g B = worldBox P S X rs A h s g B b := by
  induction A <;> intro h s g B b <;> simp only [inside, world, worldBox, ask_world, *]
variable {W W' : Nat → Prop} {s : LS}
mutual
theorem Lit.mono (h : ∀ v, W v → W' v) : ∀ x, Lit W x → Lit W' x
  | .w _, a => h _ a | .atom _, a => a | .h _ l, a => Lits.mono h l a
theorem Lits.mono (h : ∀ v, W v → W' v) : ∀ x, Lits W x → Lits W' x
  | [], a => a | x :: l, a => ⟨Lit.mono h x a.1, Lits.mono h l a.2⟩
end
theorem plain_args {c : K Tag Ref} {p} (e : c.plain = some p) : ∀ u ∈ p.args, .w u ∈ c.args := by
  cases c <;> simp only [K.plain, Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq] at e
  obtain ⟨-, rfl⟩ := e
  intro u m; obtain ⟨r, m, e⟩ := List.mem_filterMap.1 m
  cases r <;> cases e; exact m
theorem Holds.put (h : Holds W s) (i v) : Holds (fun u => u = v ∨ W u) (s.put i v) := by
  refine List.forall_mem_map.2 fun e m u q => ?_
  obtain ⟨r, a, b⟩ : ∃ r ∈ e.2 :: e.1.args, r.put i v = .w u := by
    rw [← List.mem_map]; obtain ⟨c, r⟩ := e; cases c <;> exact q
  unfold Ref.put at b; split at b
  · cases b; exact .inl rfl
  · exact .inr (h e m u (b ▸ a))
/-- k is sound on every larger set -/
def Up (W : Nat → Prop) (k : List Ref → LS → LK (α × LS)) : Prop :=
  ∀ W' r s, (∀ v, W v → W' v) → (∀ v, .w v ∈ r → W' v) → Holds W' s → Said (k r s) W'
theorem said_node {c k} (h : Holds W s) (a : ∀ v, .w v ∈ c.args → W v) (g : Up (α := α) W fun r => k (r.headD (.s 0))) :
    Said (nodeL c s k) W := by
  unfold nodeL; split
  · exact ⟨fun u m => a u (plain_args ‹_› u m), fun v => g _ [.w v] _ (fun _ => .inr) (by simp)
      fun e m u q => .inr (h e m u q)⟩
  split
  · rename_i r e
    obtain ⟨l1, l2, e, -⟩ := List.lookup_eq_some_iff.1 e
    exact g _ [r] _ (fun _ => id) (fun v m => h (c, r) (by simp [e]) v (List.mem_singleton.1 m ▸ .head _)) h
  · exact g _ [.s _] _ (fun _ => id) (by simp) (List.forall_mem_cons.2 ⟨by simpa using a, h⟩)
mutual
theorem said_ev : ∀ (x : T) {W s k}, Lit W x → Holds W s → Up (α := α) W (fun r => k (r.headD (.s 0))) → Said (evL x s k) W
  | .w n, _, _, _, a, h, g => g _ [.w n] _ (fun _ => id) (by simpa [Lit] using a) h
  | .atom i, _, _, _, _, h, g => said_node (c := .atom i) h nofun g
  | .h _ l, _, _, _, a, h, g => by
    rw [evL]; exact said_evs l a h fun W' r s u b h => said_node h b fun W2 r s u' => g W2 r s fun v q => u' v (u v q)
theorem said_evs : ∀ (x : List T) {W s k}, Lits W x → Holds W s → Up (α := α) W k → Said (evLs x s k) W
  | [], _, _, _, _, h, g => g _ _ _ (fun _ => id) nofun h
  | x :: l, _, _, _, a, h, g => by
    rw [evLs]
    refine said_ev x a.1 h fun W' r s u b h => said_evs l (a.2.mono u _) h fun W2 r' s u' b' =>
      g W2 _ s (fun v q => u' v (u v q)) fun v m => (List.mem_cons.1 m).elim (fun e => u' v (b v ?_)) (b' v)
    cases r; cases e; exact e ▸ .head _
end
theorem said_settle {k} : ∀ n {W s}, Holds W s → Up (α := α) W (fun _ => k) → Said (settleL n s k) W
  | 0, _, _, h, g => g _ [] _ (fun _ => id) nofun h
  | n + 1, W, s, h, g => by
    rw [settleL]
    rcases e : pick s.tab with _ | ⟨p, r, l⟩
    · exact g _ [] _ (fun _ => id) nofun h
    obtain ⟨l1, l2, c, e1, rfl, e3⟩ := pick_some _ e
    have m := h (c, r) (by simp [e1])
    have h' : Holds W ⟨l1 ++ l2, s.next⟩ := fun e q => h e (by simp [e1] at q ⊢; tauto)
    have a := fun u q => m u (.tail _ (plain_args e3 u q))
    cases r
    · exact ⟨List.forall_mem_cons.2 ⟨m _ (.head _), a⟩, said_settle n h' g⟩
    · exact ⟨a, fun v => said_settle n (h'.put _ v) fun W2 r s u => g W2 r s fun v q => u v (.inr q)⟩
theorem said_leak (p : Pm α) (w : Written W p) : Up W fun _ => leak p := by
  induction p with
  | ret => exact fun _ _ _ _ _ h => h
  | shw x k ih =>
    intro W1 _ s u _ h; simp only [leak]
    refine said_ev x (w.1.mono u _) h fun W2 r s u' b h => ?_
    have d := fun i v => said_settle s.tab.length (h.put i v) fun W3 r s u3 => ih w.2 W3 r s fun v q => u3 v (.inr (u' v (u v q)))
    rcases r with _ | ⟨v | i, r⟩
    exacts [d _, ⟨b v (.head _), ih w.2 _ [] _ (fun v q => u' v (u v q)) nofun h⟩, d _]
  | dec x k ih =>
    intro W1 _ s u _ h; simp only [leak]
    refine said_ev x (w.1.mono u _) h fun W2 r s u' b h => ?_
    have d := fun i v => said_settle s.tab.length (h.put i v) fun W3 r s u3 =>
      ih v (w.2 v) W3 r s fun v q => u3 v (.inr (u' v (u v q)))
    rcases r with _ | ⟨v | i, r⟩
    exacts [d _, ih v (w.2 v) _ [] _ (fun v q => u' v (u v q)) nofun h, d _]
  | test x y k ih =>
    exact fun W1 _ s u _ h => said_ev x (w.1.mono u _) h fun W2 r s u' b h => said_ev y (w.2.1.mono (fun v q => u' v (u v q)) _) h
      fun W3 r s u3 _ h => ih _ (w.2.2 _) W3 [] s (fun v q => u3 v (u' v (u v q))) nofun h
end PrunedLedger.Guard
