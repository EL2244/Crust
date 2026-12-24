import Vrf.Hash.OneInput.Statement
import Vrf.Hash.OneInput.Proof.Fixed
import Vrf.Hash.Proof.Finder
import Vrf.Hash.Bias.Main
/-! Two openings of one input, and the bounds on forks and bias. -/
noncomputable section
namespace Vrf.Hash.OneInput
open Classical Common Vrf.Core Function
open Quantum hiding mean mean_bind mean_map mean_mul mean_mono
variable {Msg X P α : Type} {s : Shape Msg} (g : s.Pt → Node)

theorem log_each {n : ℕ} (f : Fin n → Log P α) : (each n f).1 = (fun i => (f i).1) ∧ ∀ x, x ∈ (each n f).2 ↔ ∃ i, x ∈ (f i).2 := by
  induction n with
  | zero => exact ⟨Subsingleton.elim (α := Fin 0 → α) .., fun x => ⟨fun h => (nomatch h), fun ⟨i, _⟩ => i.elim0⟩⟩
  | succ n ih =>
    obtain ⟨a, b⟩ := ih fun i => f i.succ
    refine ⟨?_, fun x => ?_⟩
    · show (Fin.cons (f 0).1 (each n fun i => f i.succ).1 : Fin (n + 1) → α) = _
      rw [a]; exact Fin.cons_self_tail fun i => (f i).1
    · show x ∈ (f 0).2 ++ ((each n fun i => f i.succ).2 ++ []) ↔ _
      simp [b, Fin.exists_fin_succ]
def top (t : Half) (c : ℕ) (π : s.Proof) (y : Fin s.v → Node) : Log s.Pt Node :=
  noted g (.leaf t (ix c) π.1 y) >>= fun x => climb (par s (noted g)) 0 c x π.2.2
theorem mem_root {t c d π x} : x ∈ (root s (noted g) t c d π).2 ↔ (∃ i : Fin s.v, x ∈ (run s (noted g) t c i (d i) s.top (π.2.1 i)).2) ∨
    x ∈ (top g t c π fun i => (run s (noted g) t c i (d i) s.top (π.2.1 i)).1).2 := by
  rw [← (log_each _).2, ← (log_each _).1]; exact List.mem_append
theorem root_top (t c d π) : rootI s g t c d π = (top g t c π fun i => (run s (noted g) t c i (d i) s.top (π.2.1 i)).1).1 := by
  rw [← (log_each _).1]; exact (sim_root s (Sim.value _) (H := noted g) (H' := g) (fun _ => rfl) t c d π).symm
/-- Two paths to one root hold a collision, or they come from one proof. -/
theorem roots_meet {t c d d'} {π π' : s.Proof} (l : π.2.2.length = π'.2.2.length) (r : rootI s g t c d π = rootI s g t c d' π')
    (h : π.1 = π'.1 → d = d') : π = π' ∨ ∃ x ∈ (root s (noted g) t c d π).2, ∃ x' ∈ (root s (noted g) t c d' π').2, Collides g (x, x') := by
  refine or_iff_not_imp_right.2 fun n => ?_
  rw [root_top, root_top] at r
  have m := Meet.bind (g := g) (.noted (.leaf t (ix c) π.1 fun i => (run s (noted g) t c i (d i) s.top (π.2.1 i)).1)
    (.leaf t (ix c) π'.1 fun i => (run s (noted g) t c i (d' i) s.top (π'.2.1 i)).1))
    (f := fun x => climb (par s (noted g)) 0 c x π.2.2) (f' := fun x => climb (par s (noted g)) 0 c x π'.2.2)
    (Meet.climb (pt := fun _ _ l r => Point.parent l r) (fun _ _ _ _ _ _ e => by cases e; exact ⟨rfl, rfl⟩) _ _ _ _ l)
  obtain ⟨a, b⟩ := by_contra fun k => let ⟨w, _, u, v, z⟩ := m.collides r k
    n ⟨_, (mem_root g).2 (.inr v), _, (mem_root g).2 (.inr z), u⟩
  simp only [Point.leaf.injEq, true_and] at a
  obtain rfl := h a.1
  refine Prod.ext a.1 (Prod.ext (funext fun i => by_contra fun k => ?_) b)
  obtain ⟨w, -, u, v, z⟩ := (Meet.walk (g := g) (pt := fun k x => Point.step t (ix (32 * c + i)) (.ofNat _ (s.top - 1 - k)) x)
    (fun _ _ _ e => by injection e) (s.top - d i) _ _).collides (congrFun a.2 i) k
  exact n ⟨_, (mem_root g).2 (.inl ⟨i, v⟩), _, (mem_root g).2 (.inl ⟨i, z⟩), u⟩
theorem pick_noted (pk c r m) : (pick s (noted g) pk c r m).1 = pickI s g pk c r m := sim_pick s (Sim.value _) (fun _ => rfl) ..
theorem root_noted (t c d π) : (root s (noted g) t c d π).1 = rootI s g t c d π := sim_root s (Sim.value _) (fun _ => rfl) ..
theorem verify_log {pk c m π z} (l : π.2.2.length = s.h) (h : pickI s g pk c π.1 m = some z) (r : rootI s g pk.salt c z.2 π = pk.root) :
    (verify s (noted g) pk c m π).2 = (pick s (noted g) pk c π.1 m).2 ++ ((root s (noted g) pk.salt c z.2 π).2 ++
      [.output pk (ix c) (ix (if s.counter then z.1 else 0)) π.1 π.2.1 m]) := by
  rw [verify, if_pos l, Log.bind_snd, pick_noted, h, Option.elim_some, Log.bind_snd, root_noted, if_pos r]; rfl
/-- A trace is the log with the hashes. -/
def paired : Sim (StateT (List (s.Pt × Node)) Id) (Log s.Pt) where
  rel p u := ∀ l, p l = (u.1, l ++ u.2.map fun x => (x, g x))
  pure _ l := by simp; rfl
  bind := fun {_ _ p u f _} h k l => by
    show f (p l).1 (p l).2 = _
    rw [h, k]; simp
theorem trace_eq (pk c m π) : trace s (M := Id) g pk c m π = (verify s (noted g) pk c m π).2.map fun x => (x, g x) :=
  congrArg Prod.snd (sim_verify s (paired g) (H' := noted g) (fun _ _ => rfl) pk c m π [])
theorem extract : Extract := fun _ s g pk c m π π' ne a b => by
  obtain ⟨_, a⟩ := Option.ne_none_iff_exists'.1 a
  obtain ⟨_, b⟩ := Option.ne_none_iff_exists'.1 b
  obtain ⟨l, z, p, r, -⟩ := (verify_some s g).1 a
  obtain ⟨l', z', p', r', -⟩ := (verify_some s g).1 b
  obtain ⟨x, u, x', v, w⟩ := (roots_meet g (l.trans l'.symm) (r.trans r'.symm) fun k => by
    rw [k, p'] at p; cases p; rfl).resolve_left ne
  rw [clash, trace_eq, trace_eq]
  cases h : List.find? _ _ with
  | none =>
    refine absurd (decide_eq_true (p := _ ∧ _) w) (List.find?_eq_none.1 h ((x, g x), x', g x') (List.mem_product.2 ⟨?_, ?_⟩))
    · exact List.mem_map_of_mem (by simp [verify_log g l p r, u])
    · exact List.mem_map_of_mem (by simp [verify_log g l' p' r', v])
  | some y =>
    obtain ⟨i, j⟩ := List.mem_product.1 (List.mem_of_find?_eq_some h (a := (y.1, y.2)))
    obtain ⟨_, -, i⟩ := List.mem_map.1 i
    obtain ⟨_, -, j⟩ := List.mem_map.1 j
    have := List.find?_some h
    replace this := of_decide_eq_true this
    exact ⟨_, rfl, this.1, by show g y.1.1 = g y.2.1; rw [← i, ← j] at this ⊢; exact this.2⟩

section
variable {M : Type → Type _} [Monad M] [LawfulMonad M] (C : Cost M) {H : s.Pt → M Node} (h : ∀ x, C.le (H x) 1)
omit [LawfulMonad M] in
theorem cost_each {n a} {f : Fin n → M α} (k : ∀ i, C.le (f i) a) : C.le (each n f) (n * a) := by
  induction n with
  | zero => exact C.mono (C.pure _) (by simp)
  | succ n ih => exact C.mono (C.bind (k 0) fun _ => C.bind_pure (ih fun _ => k _)) (by rw [Nat.succ_mul]; omega)
omit [LawfulMonad M] in
theorem cost_find {β} {f : α → M (Option β)} (k : ∀ a, C.le (f a) 1) (l : List α) : C.le (l.findSomeM? f) l.length := by
  induction l with
  | nil => exact C.pure _
  | cons a l ih => exact C.mono (C.bind (k a) fun | some _ => C.mono (C.pure _) (Nat.zero_le _) | none => ih) (by simp [add_comm])
include h
omit [LawfulMonad M] in
theorem cost_pick (pk c r m) : C.le (pick s H pk c r m) s.tries :=
  C.mono (C.bind_pure (cost_find C (fun _ => C.bind_pure (h _)) _)) (by simp)
omit [LawfulMonad M] in
theorem cost_root (t c d π) : C.le (root s H t c d π) (s.v * s.top + (1 + π.2.2.length)) :=
  C.bind (cost_each C fun _ => C.mono (C.walk (fun _ _ => h _) ..) (by omega)) fun _ =>
    C.bind (h _) fun _ => C.mono (C.climb (fun _ _ _ _ => h _) ..) (by omega)
theorem cost_verify (pk c m π) : C.le (verify s H pk c m π) (calls s) := by
  unfold verify; split
  · refine C.mono (C.bind (b := s.v * s.top + (1 + π.2.2.length) + 1) (cost_pick C h ..) fun
      | none => C.mono (C.pure _) (Nat.zero_le _)
      | some _ => C.bind (cost_root C h ..) fun _ => C.ite (C.map _ (h _)) (C.mono (C.pure _) zero_le_one)) (by unfold calls; omega)
  · exact C.mono (C.pure _) (Nat.zero_le _)
end
/-- At a fixed oracle, a program with a state has the value of the plain function. -/
def stated (σ : Type) (H : X → Node) : Sim (StateT σ (Prog X (Nodes X))) (StateT σ Id) where
  rel p u := ∀ l, fixed H (p l) = .pure (u l)
  pure _ _ := rfl
  bind := fun {_ _ p _ f _} h k l => by
    show fixed H (p l >>= fun r => f r.1 r.2) = _
    rw [fixed_bind, h, PMF.pure_bind, k]; rfl
theorem fixed_trace (e : s.Pt ↪ X) (H : X → Node) (pk c m π) :
    fixed H (trace s (oracle e) pk c m π) = .pure (trace s (M := Id) (H ∘ e) pk c m π) := by
  refine (fixed_bind ..).trans ?_
  rw [show fixed H _ = _ from sim_verify s (stated _ H) (H' := fun p l => ((H ∘ e) p, l ++ [(p, (H ∘ e) p)])) (fun _ _ => rfl) pk c m π [],
    PMF.pure_bind]; rfl
theorem unique : Unique := fun _ X s e => by
  have fv (H : X → Node) (pk c m π) : fixed H (verify s (oracle e) pk c m π) = .pure (verifyI s (H ∘ e) pk c m π) :=
    sim_verify s (Sim.fixed H) (H := oracle e) (H' := H ∘ e) (fun _ => rfl) ..
  have two (E A) (hE : Tabled E All) : twice (scheme s e).toVerifier E A ≤ collision E (oracle e) ((finder s e).run A ()) := tabled_le hE fun H => by
    rw [fixed_collision, finder, run_finally, fixed_bind, fixed_bind, PMF.bind_bind]
    refine bind_true_le _ fun ⟨c, p⟩ _ => ?_
    simp only [fixed_bind, fv, fixed_trace, PMF.pure_bind]
    show _ ≤ ((PMF.pure _).bind _ : PMF Prop) True
    rw [PMF.pure_bind]
    refine pure_true_le fun ⟨a, b, k⟩ => ?_
    obtain ⟨u, v, w⟩ := extract _ s _ _ _ _ _ _ k a b
    rw [v]; exact w
  have tr (pk c m π) : Law.Calls All (trace s (oracle e) pk c m π) (calls s) :=
    Law.calls_map.2 (cost_verify (Cost.state _ _ All) (fun _ _ => Law.calls_map.2 (calls_call ..)) pk c m π [])
  have adds : Adds (finder s e) All All (2 * calls s) :=
    adds_finally fun _ => two_mul (calls s) ▸ calls_seq (tr ..) fun _ => (Cost.calls _ All).bind_pure (tr ..)
  refine ⟨fun E A hE => ⟨tabled_le hE fun H => ?_, two E A hE⟩, adds, rare_of e (fun A => two _ A (tabled_rom X)) adds⟩
  rw [fixed_bind, fixed_bind]
  refine bind_true_le _ fun ⟨c, p⟩ _ => ?_
  simp only [fixed_bind, fv, PMF.pure_bind]
  exact pure_true_le fun ⟨a, b, k⟩ => ⟨a, b, fun u => k (by rw [u])⟩
end Vrf.Hash.OneInput
