import Vrf.Ring.Statement.Blocks
import Vrf.Math.Apart
import Vrf.Math.Tables
import Vrf.Vole.Proof.Val
import Vrf.Nizk.Proof.Twin
/-! # The code's calls are random oracles, and private oracles may be drawn last -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Nizk Vrf.Math
variable {Z Q Q' X α γ σ : Type} {V : Z → Type} {R : Q → Type} {R' : Q' → Type} {E : X → Type}
theorem avoids_of_calls {C : Z → Prop} {o : Z → Bool} (i : ∀ z, C z → o z) {p : Prog Z V α} (h : p.Calls o 0) : Avoids C p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact ⟨fun c => by have := h.1; simp [i z c] at this, fun v => ih v (by simpa using h.2 v)⟩
theorem avoids_up {C : Z ⊕ X → Prop} {p : Prog Z V α} (h : Avoids (C <| .inl ·) p) : Avoids C (up p : Prog _ (Two V E) α) := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact ⟨h.1, fun v => ih v (h.2 v)⟩
namespace Blocks
variable {β : Blocks V} {ν : (z : Z) → PMF (V z)} (h : β.Exact ν)
def whole (β : Blocks V) (b : β.B) : Prog (Z ⊕ β.B) (Two V β.E) (Fin (β.n b) → β.U b) := do
  let m ← up (β.model b)
  let e ← call (R := Two V β.E) (.inr b)
  pure ((β.split b).symm (m, e))
def calls (β : Blocks V) (b : β.B) : Prog β.Call β.Ans (Fin (β.n b) → β.U b) := each _ fun j => call (R := β.Ans) ⟨b, j⟩
def part (β : Blocks V) (y : β.Call) : Prog β.B (fun b => Fin (β.n b) → β.U b) (β.Ans y) := (· y.2) <$> call y.1
theorem law_calls (p : Prog β.B (fun b => Fin (β.n b) → β.U b) α) :
    (Env.random fun y => unif (β.Ans y)).law (p.via β.calls) = (Env.random fun _ => unif _).law p := by
  refine Apart.law_eq (h := β.calls) (C := fun b (y : β.Call) => y.1 = b) (fun b => Vole.noDraw_each fun _ => Vole.noDraw_call _)
    (fun b => .each fun j => .call fun c => c rfl) (fun _ _ _ a b => a.symm.trans b) (fun b => ?_) p
  rw [← Env.law_random, unif_pi]
  refine (FreshOn.each (C := fun j (y : β.Call) => y = ⟨b, j⟩) (μ := fun _ => unif (β.U b)) (fun j T e => ?_) fun i j n => .call fun e => ?_).law
  · simp only [call, lazy, e _ rfl]; exact PMF.bind_pure _
  · cases e; exact n rfl
include h
theorem noDraw_whole (b) : NoDraw (β.whole b) :=
  Vole.noDraw_bind (Vole.noDraw_via (fun _ => Vole.noDraw_call _) (h.plain b)) fun _ _ => trivial
theorem law_whole (p : Prog β.B (fun b => Fin (β.n b) → β.U b) α) :
    (Env.random (laws ν fun b => unif (β.E b))).law (p.via β.whole) = (Env.random fun _ => unif _).law p := by
  refine Apart.law_eq (C := fun b (z : Z ⊕ β.B) => z.elim β.home id = b) (noDraw_whole h)
    (fun b => (avoids_up (avoids_of_calls (fun z c => decide_eq_true c) (h.own b))).bind fun _ => ⟨fun c => c rfl, fun _ => trivial⟩)
    (fun _ _ _ a b => a.symm.trans b) (fun b => ?_) p
  rw [whole, lazy_after (C := (· = .inr b)) (avoids_up (avoids_of_calls (o := fun _ => false) nofun (.none _ 0)))
    (F := fun m => (unif (β.E b)).map fun e => (β.split b).symm (m, e)) fun m T e => by
      simp only [call, bind_eq, Prog.bind, lazy, e _ rfl]; rfl]
  have : lazy (laws ν fun b => unif (β.E b)) (up (β.model b)) (fun _ => none) = unif _ := by
    rw [← h.law, ← Env.law_random, ← Env.law_random]
    have := Apart.rename (ν := laws ν fun b => unif (β.E b)) Sum.inl_injective (fun _ v => v) (fun _ => PMF.map_id _) (β.model b)
    simp only [id_map'] at this
    exact this
  rw [this, ← unif_map_equiv (β.split b).symm, unif_prod, PMF.map_bind]
  simp only [PMF.map_comp]; rfl
theorem exact (p : Prog β.Call β.Ans Prop) :
    (Env.random fun y => unif (β.Ans y)).Pr p = (Env.random (laws ν fun b => unif (β.E b))).Pr (p.via β.back) := by
  have a : ∀ g, fixed g ((p.via β.part).via β.calls) = fixed g p := fun g => by
    rw [via_via]
    refine fixed_via g _ g (fun y => ?_) p
    rw [Vole.fixed_eq_val g (Vole.noDraw_via (h := β.calls) (p := β.part y) (fun b => Vole.noDraw_each fun _ => Vole.noDraw_call _)
      (Vole.noDraw_map _ (Vole.noDraw_call _)))]
    simp [part, calls]
  have s := steady_random fun y => unif (β.Ans y)
  rw [le_antisymm (s.pr_le fun g => (congrFun (congrArg _ (a g)) True).ge) (s.pr_le fun g => (congrFun (congrArg _ (a g)) True).le),
    Env.Pr, law_calls, ← law_whole h, via_via]
  congr 4
  funext y; simp [part, whole, back]; rfl
/-- The code's answers at the tables `g` and `x`. -/
def table (β : Blocks V) (g : (z : Z) → V z) (x : (b : β.B) → β.E b) (y : β.Call) : β.Ans y :=
  (β.split y.1).symm (Vole.val g (β.model y.1), x y.1) y.2
theorem noDraw_back (y) : NoDraw (β.back y) :=
  Vole.noDraw_bind (Vole.noDraw_via (fun _ => Vole.noDraw_call _) (h.plain _)) fun _ _ => trivial
theorem fixed_back (g x y) : fixed (join g x) (β.back y) = .pure (β.table g x y) := by
  rw [Vole.fixed_eq_val _ (noDraw_back h y)]
  simp [back, up, join, table]
theorem val_run (g x z) : Vole.val (β.table g x) (β.run z) = g z := by
  simp only [run, Vole.val_map, Vole.val_each, Vole.val_call, table]
  exact (congrArg (fun t : β.M _ × β.E _ => β.read z t.1) (Equiv.apply_symm_apply ..)).trans (h.reads g z)
end Blocks

/-- `p` keeps private oracles, and is `P x` once they are fixed to `x`. -/
def Keeps (ξ : (b : X) → PMF (E b)) (p : Prog Q R α) (P : ((b : X) → E b) → Prog Q R α) : Prop :=
  ∃ r : Prog (Q ⊕ X) (Two R E) α, p = aside ξ r ∧ ∀ x, r.via (plug x) = P x
where plug (x : (b : X) → E b) : (c : Q ⊕ X) → Prog Q R (Two R E c) | .inl c => call c | .inr b => pure (x b)
namespace Keeps
variable {ξ : (b : X) → PMF (E b)} {p : Prog Q R α} {P : ((b : X) → E b) → Prog Q R α}
theorem up_keeps (p : Prog Q R α) (T) : (up p).serve (keeps ξ) T = (·, T) <$> p := by
  rw [up, serve_via]
  simp only [serve_call, keeps]
  rw [serve_still call p T, via_self]
theorem up_plug (p : Prog Q R α) (x : (b : X) → E b) : (up p).via (plug x) = p := by
  rw [up, via_via]; exact via_self p
theorem base (r : Prog (Q ⊕ X) (Two R E) α) : Keeps ξ (aside ξ r) fun x => r.via (plug x) := ⟨r, rfl, fun _ => rfl⟩
theorem after (h : Keeps ξ p P) (k : α → Prog Q R γ) : Keeps ξ (p >>= k) fun x => P x >>= k := by
  obtain ⟨r, rfl, e⟩ := h
  exact ⟨r >>= fun a => up (k a), by simp [aside, up_keeps], fun x => by simp [e, up_plug]⟩
theorem map (h : Keeps ξ p P) (f : α → γ) : Keeps ξ (f <$> p) fun x => f <$> P x := h.after fun a => pure (f a)
theorem before (p : Prog Q R γ) {k : γ → Prog Q R α} {K : γ → ((b : X) → E b) → Prog Q R α} (h : ∀ a, Keeps ξ (k a) (K a)) :
    Keeps ξ (p >>= k) fun x => p >>= (K · x) := by
  choose r e e' using h
  exact ⟨up p >>= r, by rw [funext e]; simp [aside, up_keeps], fun x => by simp [e', up_plug]⟩
theorem serve (h : Keeps ξ p P) (k : (c : Q) → σ → Prog Q' R' (R c × σ)) (s : σ) : Keeps ξ (p.serve k s) fun x => (P x).serve k s := by
  obtain ⟨r, rfl, e⟩ := h
  let k' : (c : Q ⊕ X) → σ → Prog (Q' ⊕ X) (Two R' E) (Two R E c × σ) := fun
    | .inl c, s => up (k c s) | .inr b, s => (·, s) <$> call (R := Two R' E) (.inr b)
  refine ⟨r.serve k' s, ?_, fun x => ?_⟩
  · simp only [aside, serve_map, serve_serve_pair, Functor.map_map]
    refine Eq.trans ?_ (congrArg (_ <$> ·) (serve_abs (h := fun x u => (fun r => (r.1.1, r.1.2, r.2)) <$> (keeps ξ x u.1).serve k u.2)
      Prod.swap (fun c u => ?_) r (fun _ => none, s)))
    · simp
    · rcases c with c | b
      · simp [k', keeps, up_keeps]
      · simp only [k', keeps, serve_map, serve_call, Prod.swap]
        cases u.1 b <;> first | rfl | simp
  · beta_reduce
    rw [← e, via_serve, serve_via]
    congr 1; funext c s
    rcases c with c | b
    · simp [k', up_plug, plug]
    · rfl
theorem via (h : Keeps ξ p P) (k : (c : Q) → Prog Q' R' (R c)) : Keeps ξ (p.via k) fun x => (P x).via k := by
  simpa [serve_still] using (h.serve (fun c (s : Unit) => (·, s) <$> k c) ()).map Prod.fst
end Keeps
/-- A game on the code's calls against a game on the model, table by table. -/
theorem Blocks.pr_le {β : Blocks V} {ν : (z : Z) → PMF (V z)} [∀ z, Countable (V z)] (h : β.Exact ν) {P : ((b : β.B) → β.E b) → Prog Z V Prop}
    {p : Prog Z V Prop} (k : Keeps (fun b => unif (β.E b)) p P) {p' : Prog β.Call β.Ans Prop} :
    ((∀ g x, fixed (β.table g x) p' True ≤ fixed g (P x) True) → (Env.random fun y => unif (β.Ans y)).Pr p' ≤ (Env.random ν).Pr p) ∧
    ((∀ g x, fixed g (P x) True ≤ fixed (β.table g x) p' True) → (Env.random ν).Pr p ≤ (Env.random fun y => unif (β.Ans y)).Pr p') := by
  obtain ⟨r, rfl, e⟩ := k
  have : ∀ c, Countable (Two V β.E c) := fun c => by cases c <;> infer_instance
  have s := steady_random (laws ν fun b => unif (β.E b))
  have j : ∀ t : (c : Z ⊕ β.B) → Two V β.E c, t = join (fun z => t (.inl z)) fun b => t (.inr b) := fun t => funext fun c => by cases c <;> rfl
  have a : ∀ g x, fixed (join g x) (p'.via β.back) = fixed (β.table g x) p' := fun g x => fixed_via _ _ _ (Blocks.fixed_back h g x) _
  have b : ∀ g x, fixed g (P x) = fixed (join g x) r := fun g x => by
    rw [← e]; exact fixed_via _ _ _ (fun c => by cases c <;> rfl) _
  rw [Blocks.exact h, ← rom_pr, rom_random_pr]
  constructor <;> intro i <;> refine s.pr_le fun t => ?_ <;> rw [j t, a, ← b] <;> exact i ..
end Vrf.Ring
