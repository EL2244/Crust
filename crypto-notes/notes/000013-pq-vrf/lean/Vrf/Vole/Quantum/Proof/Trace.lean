import Vrf.Vole.Statement.Quantum
import Vrf.Vole.Proof.Val
import Vrf.Select.Proof.TieSide
import Vrf.Qrom.Counted
/-! # The verifier recovers the transcript -/
noncomputable section
namespace Vrf.Vole
open Classical Common Qrom Select
open scoped ENNReal
variable {Z G Y α β : Type} {V : Z → Type} {RG : G → Type} {g g' : Table V}

theorem seen_ask {z : Z} {k : V z → Prog Z V β} : Seen g g' (.ask z k) ↔ g' z = g z ∧ Seen g g' (k (g z)) := by
  simp only [Seen, logged, val_ask, val_map, List.mem_cons, forall_eq_or_imp]
@[simp] theorem seen_pure (b : β) : Seen g g' (pure b) := fun _ h => nomatch h
@[simp] theorem seen_call {z : Z} : Seen g g' (call z) ↔ g' z = g z := seen_ask.trans (and_iff_left (seen_pure _))
@[simp] theorem seen_bind {p : Prog Z V α} {f : α → Prog Z V β} : Seen g g' (p >>= f) ↔ Seen g g' p ∧ Seen g g' (f (val g p)) := by
  induction p with
  | ret a => exact (and_iff_right (seen_pure a)).symm
  | draw p k ih => exact ih _
  | ask z k ih => exact seen_ask.trans ((and_congr_right' (ih _)).trans (and_assoc.symm.trans (and_congr_left' seen_ask.symm)))
@[simp] theorem seen_map {p : Prog Z V α} {f : α → β} : Seen g g' (f <$> p) ↔ Seen g g' p :=
  (seen_bind (f := fun a => pure (f a))).trans (and_iff_left (seen_pure _))
theorem Seen.val {p : Prog Z V α} (h : Seen g g' p) : val g' p = val g p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact ih _ h
  | ask z k ih => obtain ⟨e, h⟩ := seen_ask.1 h; rw [val_ask, val_ask, e]; exact ih _ h

/-- The program, with a table that holds its answers. -/
def traced : Prog Z V β → Table V → Prog Z V (β × Table V)
  | .ret b, t => .ret (b, t)
  | .draw p k, t => .draw p fun b => traced (k b) t
  | .ask z k, t => .ask z fun v => traced (k v) (Function.update t z v)
theorem traced_fst (p : Prog Z V β) (t) : Prod.fst <$> traced p t = p := by
  induction p generalizing t with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b t)
  | ask z k ih => exact congrArg (Prog.ask z) (funext fun v => ih v _)
theorem traced_plain {p : Prog Z V β} (h : NoDraw p) (t) : NoDraw (traced p t) := by
  induction p generalizing t with
  | ret a => trivial
  | draw p k ih => exact h
  | ask z k ih => exact fun v => ih v (h v) _
theorem traced_calls {o} {p : Prog Z V β} {n} (h : Law.Calls o p n) (t) : Law.Calls o (traced p t) n := by
  induction p generalizing t n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb) _
  | ask z k ih => exact ⟨h.1, fun v => ih v (h.2 v) _⟩
theorem traced_keeps (p : Prog Z V β) (t) {z} (h : t z = g z) : (val g (traced p t)).2 z = g z := by
  induction p generalizing t with
  | ret a => exact h
  | draw p k ih => exact ih _ t h
  | ask y k ih =>
    refine ih _ _ ?_
    by_cases e : z = y
    · subst e; simp
    · rwa [Function.update_of_ne e]
theorem traced_seen (p : Prog Z V β) (t) : Seen g (val g (traced p t)).2 p := by
  induction p generalizing t with
  | ret a => exact seen_pure a
  | draw p k ih => exact ih _ t
  | ask y k ih => exact seen_ask.2 ⟨traced_keeps (k (g y)) _ (Function.update_self ..), ih _ _⟩

theorem given_left (g : Table V) {p : Prog Z V β} (h : NoDraw p) : given (RG := RG) g (Core.left p) = pure (val g p) := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact h.elim
  | ask y k ih => exact ih _ (h _)
theorem given_seq (g : Table V) (p : Prog (Z ⊕ G) (Two V RG) α) (f : α → Prog (Z ⊕ G) (Two V RG) β) :
    given g (p >>= f) = given g p >>= fun y => given g (f y) := by
  induction p with
  | ret => rfl
  | draw _ _ ih => exact congrArg _ (funext ih)
  | ask x k ih => cases x <;> [exact ih _; exact congrArg _ (funext ih)]
theorem law_then (E : Env G RG) (g : Table V) (p : Prog (Z ⊕ G) (Two V RG) α) {f : α → Prog Z V β} (h : ∀ x, NoDraw (f x)) :
    E.law (given g (p >>= fun x => Core.left (f x))) = (E.law (given g p)).map fun x => val g (f x) := by
  rw [given_seq, ← law_map]; simp only [given_left g (h _)]; rfl
theorem calls_left {o : Z → Bool} {p : Prog Z V β} {n} (h : Law.Calls o p n) :
    Law.Calls (Sum.elim o fun _ : G => false) (Core.left (R' := RG) p) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask z k ih => exact ⟨h.1, fun v => ih v (h.2 v)⟩
theorem left_map (f : α → β) (p : Prog Z V α) : Core.left (R' := RG) (f <$> p) = f <$> Core.left p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask z k ih => exact congrArg (Prog.ask (Sum.inl z)) (funext ih)

namespace PublicCoin
variable (P : PublicCoin V α Y) (ν : (z : Z) → PMF (V z))
/-- The verifier, which returns the transcript of an accepted untrue output. -/
def run (x : α) : Prog Z V (Option Y) :=
  (fun r => if r.1 = true ∧ P.untrue x then some (P.view r.2 x) else none) <$>
    traced (P.verify x) fun z => (ν z).support_nonempty.some
/-- The attacker and then the verifier. -/
def play (p : Prog (Z ⊕ G) (Two V RG) α) : Prog (Z ⊕ G) (Two V RG) (Option Y) := p >>= fun x => Core.left (P.run ν x)
variable {P} {o : Z → Bool} {n : ℕ} (ok : P.Ok o n)
theorem cheats_eq (E : Env G RG) (p) : P.cheats ν E p = (passes ν E (P.play ν p) (·.isSome)).toReal := by
  rw [passes, play, _root_.map_bind]
  refine congrArg (Env.Pr _) (bind_congr fun x => ?_)
  dsimp only
  rw [← traced_fst (P.verify x) fun z => (ν z).support_nonempty.some, run, left_map, left_map, bind_map_left, Functor.map_map]
  refine bind_congr fun r => congrArg pure ?_
  by_cases h : r.1 = true ∧ P.untrue x <;> simp [h]
include ok
theorem play_calls (x) : Law.Calls (Sum.elim o fun _ : G => false) (Core.left (R' := RG) (P.run ν x)) n :=
  calls_left (lawCalls_map _ (traced_calls (ok.calls x) _))
theorem play_player {a q d h p} (c : Player (RG := RG) a o q d h p) : Player a o q d (h + n) (P.play ν p) :=
  Counted.bind c (play_calls ν ok)
theorem play_implies (E : Env G RG) (p) {F} (f : P.Forces ν F) :
    Implies ν E (P.play ν p) (·.isSome) fun g y => ∃ v, y = some v ∧ F g v := fun g hg y hy t => by
  rw [play, law_then E g p (f := P.run ν) fun x => noDraw_map _ (traced_plain (ok.plain x) _)] at hy
  obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  have e : (val g (traced (P.verify x) fun z => (ν z).support_nonempty.some)).1 = val g (P.verify x) := by
    rw [← val_map g Prod.fst, traced_fst]
  simp only [run, val_map, e] at t ⊢
  split_ifs at t ⊢ with h
  · exact ⟨_, rfl, by rw [ok.sees g _ x h.1 (traced_seen _ _)]; exact f g x hg h.1 h.2⟩
  · cases t
end PublicCoin
end Vrf.Vole
