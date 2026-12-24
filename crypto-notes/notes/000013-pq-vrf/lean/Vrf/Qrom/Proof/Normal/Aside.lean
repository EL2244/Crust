import Vrf.Qrom.Proof.Normal.Base
import Vrf.Qrom.Hide
import Vrf.Qrom.Plant
import Common.Hops.Main
/-! # Private oracles and hosts -/
noncomputable section
namespace Vrf.Qrom.Normal
open Classical Vrf.Core Function Vrf.Math
open Quantum (Still Mixture Tabled Code Attacker)
open Common hiding right map_bind
open scoped ENNReal
variable {Q Q' Z α β σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))

theorem serve_left (p : Prog Q R α) (T) : (left p : Prog _ (Two R V) α).serve (keeps ν) T = (·, T) <$> p := by
  rw [left, serve_via]; exact (serve_still (fun x => call x) p T).trans (by rw [via_self])
theorem aside_bind (p : Prog _ (Two R V) α) (f : α → Prog Q R β) : aside ν p >>= f = aside ν (p >>= fun a => left (f a)) := by
  simp only [aside, serve_seq, serve_left, map_bind, bind_map_left, Functor.map_map, id_map']
theorem aside_only (p : Prog Q R α) : aside ν (left p) = p := by simp only [aside, serve_left, Functor.map_map, id_map']
theorem bind_aside (p : Prog Q R α) (f : α → Prog _ (Two R V) β) : p >>= (fun a => aside ν (f a)) = aside ν (left p >>= f) := by
  simp only [aside, serve_seq, serve_left, map_bind, bind_map_left]
theorem aside_map (p : Prog _ (Two R V) α) (f : α → β) : aside ν (f <$> p) = f <$> aside ν p := by
  simp only [aside, serve_map, Functor.map_map]
/-- A host, with the private oracles passed on. -/
def beneath (V : Z → Type) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) : (c : Q ⊕ Z) → σ → Prog _ (Two R' V) (Two R V c × σ)
  | .inl x, s => left (h x s)
  | .inr z, s => (·, s) <$> right (call z)
theorem aside_serve (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog _ (Two R V) α) (s : σ) :
    (aside ν p).serve h s = aside ν (p.serve (beneath V h) s) := by
  have key (T) : (Prod.fst <$> p.serve (keeps ν) T).serve h s = Prod.fst <$> (p.serve (beneath V h) s).serve (keeps ν) T := by
    induction p using Prog.induction_do generalizing s T with
    | hp a => rfl
    | hs _ l k ih => simp only [serve_seq, serve_sample, map_bind, bind_map_left, ih]
    | hc x k ih =>
      rcases x with x | z
      · simp only [serve_seq, serve_call, keeps, beneath, serve_left, map_bind, bind_map_left, ih]
      · have : (right (call z) : Prog _ (Two R' V) _) = call (Sum.inr z) := via_call ..
        simp only [serve_seq, serve_call, keeps, beneath, map_bind, bind_map_left, this, ih]
        cases T z
        · simp only [bind_map_left, serve_map, serve_sample]
        · simp only [serve_pure, pure_bind]
  exact key _
theorem aside_right (p : Prog Z V α) : (aside ν (right p) : Prog Q R α).Same (sample ((Env.random ν).law p)) := by
  rw [Env.law_random, aside, right, serve_via]
  generalize (fun _ => none : Tab V) = T
  induction p generalizing T with
  | ret a => exact (Prog.Same.sample_pure a pure).symm
  | draw l k ih => exact (Prog.Same.right (sample l) fun b => ih b T).trans (Prog.Same.sample_bind l _ pure).symm
  | ask z k ih =>
    simp only [Prog.ask_eq, serve_seq, serve_call, keeps, map_bind]
    cases e : T z with
    | some v => rw [← Prog.ask_eq, lazy_ask_some k e]; simpa only [pure_bind, serve_call, keeps] using ih v T
    | none =>
      rw [← Prog.ask_eq, lazy_ask_none k e, bind_map_left]
      refine .trans (Prog.Same.right _ fun v => ?_) (Prog.Same.sample_bind (ν z) _ pure).symm
      simpa only [serve_call, keeps, bind_pure] using ih v _
theorem random_aside {Z' : Type} {V' : Z' → Type} (ν' : (z : Z') → PMF (V' z)) (ν₂ : (c : Z ⊕ Z') → PMF (Two V V' c))
    (h : ∀ z, ν₂ (.inl z) = ν z) (h' : ∀ z, ν₂ (.inr z) = ν' z) (p : Prog _ (Two V V') α) :
    (Env.random ν).law (aside ν' p) = (Env.random ν₂).law p := by
  rw [Env.law_random, Env.law_random, aside, moved]; congr 1 <;> funext c <;> cases c
  exacts [(h _).symm, (h' _).symm, rfl, rfl]
theorem random_rename {Z' : Type} {V' : Z' → Type} {ν' : (z : Z') → PMF (V' z)} {e : Z → Z'} (m : (z : Z) → V' (e z) → V z)
    (he : Injective e) (hm : ∀ z, (ν' (e z)).map (m z) = ν z) (p : Prog Z V α) :
    (Env.random ν').law (p.via fun z => m z <$> call (e z)) = (Env.random ν).law p := by
  rw [Env.law_random, Env.law_random]; exact Hop.tables.1 _ _ _ _ _ _ _ e m p he hm
theorem event_none (G : Games R V) (E) (a : Q → Bool) (h : ∀ s x, ¬ a x → G.hit s x = pure False) (p : Prog Q R α) :
    G.event E a p = 0 := by
  have step (x) (u : G.σ × Prop) (i : ¬ u.2) : Leaves (fun r => ¬ r.2.2) (G.watch a x u) := by
    unfold Games.watch
    by_cases e : a x
    · rw [if_pos e, pure_bind]; exact Hop.leaves_bind (Hop.leaves_true _) fun _ _ w => w.elim i id
    · rw [if_neg e, h _ _ e, pure_bind]; exact Hop.leaves_bind (Hop.leaves_true _) fun _ _ w => w.elim i id
  have : Leaves Not (G.start >>= fun s => p.serve (G.watch a) (s, False) >>= fun r => pure r.2.2) :=
    Hop.leaves_bind (Hop.leaves_true _) fun s _ => Hop.leaves_bind (Hop.leaves_serve _ step p (s, False) id) fun _ w => w
  refine le_antisymm (Env.pr_le_ofReal _ le_rfl ((Env.law_true _ _).trans_le (mean_le _ fun s _ => mean_le _ fun r hr => ?_)))
    (Env.pr_nonneg _ _)
  exact (ind_neg (lawWith_leaves this s r hr)).trans_le zero_le
theorem pure_inj {a b : α} (e : PMF.pure a = PMF.pure b) : a = b := by
  simpa only [PMF.support_pure, Set.singleton_eq_singleton_iff] using congrArg PMF.support e
theorem beside_pr (E : Env Q R) (p : Prog _ (Two R V) Prop) : (beside E (.random ν)).Pr p = E.Pr (aside ν p) := by
  rw [Env.Pr, Math.law_beside]; rfl
theorem pr_le_of {E : Env Q R} (hE : Tabled E all) {p p' p'' : Prog Q R Prop}
    (h : ∀ g, fixed g p True ≤ fixed g p' True + fixed g p'' True) : E.Pr p ≤ E.Pr p' + E.Pr p'' :=
  toReal_le_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) (by simpa using mix_pr hE (c := 0) (by simpa using h))
theorem pr_mono {E : Env Q R} (hE : Tabled E all) {p p' : Prog Q R Prop} (h : ∀ g, fixed g p True ≤ fixed g p' True) :
    E.Pr p ≤ E.Pr p' := by
  have := pr_le_of hE (p'' := pure False) fun g => (h g).trans le_self_add
  rwa [pr_pure, if_neg id, add_zero] at this
theorem pr_le_const {E : Env Q R} (hE : Tabled E all) {p : Prog Q R Prop} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ g, (fixed g p True).toReal ≤ c) : E.Pr p ≤ c := E.pr_le_ofReal hc <| by
  rw [← mean_ind_true]
  exact tabled_le hE p _ fun g => (mean_ind_true _).trans_le ((ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) hc).2 (h g))
theorem pr_near {E : Env Q R} (hE : Tabled E all) {p p' : Prog Q R Prop} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ g, |(fixed g p True).toReal - (fixed g p' True).toReal| ≤ c) : |E.Pr p - E.Pr p'| ≤ c := by
  have t := (tabling _ Empty Unit _ Nothing E fun _ => pure ()).2 hE
  have a := t.2.2 p p' (pure False) c hc fun g => by have := (abs_le.1 (h g)).2; simp; linarith
  have b := t.2.2 p' p (pure False) c hc fun g => by have := (abs_le.1 (h g)).1; simp; linarith
  simp only [pr_pure, if_false, add_zero] at a b
  exact abs_le.2 ⟨by linarith, by linarith⟩
end Vrf.Qrom.Normal
