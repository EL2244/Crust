import WalletProgram.OnceFrames
/-! The pick when no kept file touches a held note: a function of View, act and what is parked. -/
namespace LedgerRules.HostCore
open List
theorem mrg_congr {α} {k k' : α → Nat} {n x y} (h : ∀ a ∈ x ++ y, k a = k' a) : mrg k n x y = mrg k' n x y := by
  induction n generalizing x y with
  | zero => simp [mrg]
  | succ n i => cases x <;> cases y <;> simp only [mrg]; rw [h _ (by simp), h _ (by simp), i fun a m => h a (by grind), i fun a m => h a (by grind)]
theorem srt_congr {α} {k k' : α → Nat} {n l} (h : ∀ a ∈ l, k a = k' a) : srt k n l = srt k' n l := by
  induction n generalizing l with
  | zero => simp [srt]
  | succ n i =>
    rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩; rfl; rfl; simp only [srt]
    rw [i fun a m => h a (mem_of_mem_take m), i fun a m => h a (mem_of_mem_drop m), mrg_congr fun a m => h a ((mem_append.1 m).elim (mem_of_mem_take <| mem_srt.1 ·) (mem_of_mem_drop <| mem_srt.1 ·))]
theorem pick_clear {S : Sys} {v : View S} {p a b} (h : ∀ q ∈ p, ∀ e ∈ v.held, meets 0 [e] q = false) (g : a.again = false ∧ b.again = false) (o : ∀ e ∈ v.held, a.ok e = b.ok e ∧ a.key e = b.key e) (f : a.fits = b.fits ∧ a.k = b.k) :
    (v.pick p a).2 = (v.pick [] b).2 := by
  have c : (v.free (p.filter (!v.void ·))).filter a.ok = v.held.filter b.ok := by
    rw [View.free, filter_eq_self.2 fun e m => all_eq_true.2 fun q u => by simpa [meets] using h q (mem_filter.1 u).1 e m]; exact filter_congr fun e m => (o e m).1
  simp only [View.pick, g, Bool.false_eq_true, ite_false, c, f, filter_nil, foldl_nil]; rw [View.free, filter_eq_self.2 fun _ _ => all_nil, srt_congr fun e m => (o e (mem_filter.1 m).1).2]; congr 1
  have : ∀ q ∈ p.filter v.lapsed, q ∈ p := fun _ m => (mem_filter.1 m).1
  generalize p.filter v.lapsed = l at this; induction l with
  | nil => rfl
  | cons q l i =>
    rw [foldl_cons, find?_eq_none.2 fun e m => by simp [h q (this q mem_cons_self) e (mem_filter.1 (mem_srt.1 m)).1]]; simpa using i fun q m => this q (mem_cons_of_mem _ m)
end LedgerRules.HostCore
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
variable {E : Env} {c : Ctx E} {s : State E}
def pkView (v : View E.sys) (x : E.Act) (π : E.N → Nat → Bool) : List E.N := let l := v.chain.length
  (v.pick [] ⟨false, false, fun e => E.ok x l e.x e.born, fun e => 1 + (E.key x l ((v.held.filter fun e => E.ok x l e.x e.born).map fun e => (e.x, e.born)) (e.x, e.born)).getD 0, fun y => E.fits x l (y.map fun e => (e.x, e.born)) && y.head?.all fun e => !π e.x e.born, E.count x, 0⟩).2.map (·.x)
theorem pay_pick {k x y l co q} (m : .planned y l co q ∈ (pay c s k x).2) : y = x ∧ ((∀ i l n, E.key x i l n ≠ none) → E.again x = false → (∀ q ∈ s.pend, q.aid ≠ E.aid x ∧ ∀ e ∈ k.v.held, meets 0 [e] q = false) →
    l = pkView k.v x (E.parked c.a k.k k.v.chain)) := by
  unfold pay at m; dsimp only at m; repeat' split at m
  all_goals try (simp at m; done)
  rename_i z _ _ _ _; rcases mem_append.1 m with m | m; rotate_left; (rcases poll_out _ m with t | ⟨_, _, _, t⟩ <;> cases t)
  simp only [mem_cons, reduceCtorEq, Out.planned.injEq, not_mem_nil, or_false, false_or] at m; obtain ⟨rfl, rfl, -⟩ := m; refine ⟨rfl, fun ky ag h => congrArg (map _) ?_⟩
  have z := (Option.filter_eq_some_iff.1 z).1; simp only [St.pick, Option.ite_none_right_eq_some, Option.some.injEq] at z; rw [← z.2]
  refine pick_clear (fun q u => (h q (mem_filter.1 u).1).2) ⟨?_, rfl⟩ (fun e u => ⟨?_, ?_⟩) ⟨rfl, rfl⟩ <;> simp only [askOf]
  · rw [ag, any_eq_false.2 fun q u => by simp [(h q u).1]]; simp
  · rw [all_eq_true.2 fun q t => by simp [(h q t).2 e u]]; simp
  · rw [any_eq_false.2 fun q t => by simp [(h q t).2 e u], filter_congr (q := fun e => E.ok y k.v.chain.length e.x e.born) fun e u => by rw [all_eq_true.2 fun q t => by simp [(h q t).2 e u], Bool.and_true]]; cases t : E.key ..; exact absurd t (ky _ _ _); simp
theorem word_pay {u y l co q} (h : (∃ x, u = .pay x) ∨ ∃ j, u = .go .redo j) : .planned y l co q ∈ (user c s u).2 → ∃ k ∈ s.on c, ∃ x, .planned y l co q ∈ (pay c s k x).2 := by
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> unfold user <;> dsimp only <;> repeat' split
  all_goals first | contradiction | exact elim_ (p := fun r : R E => _ ∈ r.2 → _) (fun m => ⟨_, ‹_›, _, m⟩) (fun _ m => absurd m go_npO) | exact elim_ (p := fun r : R E => _ ∈ r.2 → _) nofun (fun _ m => ⟨_, ‹_›, _, m⟩) | simp
variable {N : HushGames.Net} {L : Link N E} {g : HushGames.Cfg N} {now co} {a : L.Eg → E.A}
theorem emits_e {x l z q i} : ∀ (os : List (Out (L.env g))) {h : Host L g}, (∀ o ∈ os, o.low ∨ o = .planned x l z q ∨ ∃ m r z, o = .press m i r z) → (os.foldl (Host.emit · now co a) h).e = h.e
  | [], _, _ => rfl
  | o :: os, _, t => (emits_e os fun y m => t y (mem_cons_of_mem _ m)).trans <| by
    rcases t o mem_cons_self with t | rfl | ⟨_, _, _, rfl⟩; (cases o <;> first | exact t.elim | rfl); rfl; rfl
end LedgerRules.ConsentProgram
