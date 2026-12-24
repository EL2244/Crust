import Vrf.Nizk.Proof.DigestsCore
import Vrf.Nizk.Proof.Twin
/-! # Two-step hashes: the simulated world as one game for both families -/
noncomputable section
namespace Vrf.Nizk
open Classical Common Function
open scoped ENNReal
variable {G S W Z P K α β σ τ : Type} {RG : G → Type} {V : Z → Type} {rel : S → W → Prop}
theorem Twin.serve_off {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    {h' : (x : Q) → τ → Prog Q' R' (R x × τ)} {Rel : σ → τ → Prop}
    (step : ∀ x s t, o x = false → Rel s t → Twin (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) (h x s) (h' x t)) {p : Prog Q R α}
    (c : p.Calls o 0) {s t} (e : Rel s t) : Twin (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) (p.serve h s) (p.serve h' t) := by
  induction p generalizing s t with
  | ret a => exact .ret ⟨rfl, e⟩
  | draw q k ih => exact .draw q fun x => ih x (c x) e
  | ask x k ih =>
    refine (step x s t (by have := c.1; cases e : o x <;> simp_all) e).bind fun r r' ⟨a, b⟩ => ?_
    rw [← a]; exact ih _ (by simpa using c.2 _) b
theorem same_via_off {Q : Type} {R : Q → Type} {o : Q → Bool} {g : (x : Q) → Prog Q R (R x)} (hg : ∀ x, o x = false → g x = call x)
    {p : Prog Q R α} (c : Law.Calls o p 0) : (p.via g).Same p := by
  induction p with
  | ret a => exact .of_eq rfl
  | draw q k ih => exact .sample_right q fun b hb => ih b (c b hb)
  | ask x k ih =>
    show ((g x).bind _).Same _
    rw [hg x (by have := c.1; cases e : o x <;> simp_all)]
    exact .call_right x fun r => ih r (by simpa using c.2 r)

namespace Digests
variable {δ : Digests V}
def foreign (own : δ.Mark → Prop) (z : Z) : Bool := decide (∃ τ, δ.ι.e τ = z ∧ ¬ own τ)
/-- At most `a` marked calls, all at points that `own` allows. -/
def Within (own : δ.Mark → Prop) (a : ℕ) (p : Prog Z V α) : Prop := Law.Calls (foreign own) p 0 ∧ Law.Calls δ.marked p a
end Digests
open Digests
/-- What the two steps ask of the system. -/
structure System.Local (Γ : System rel V P K) (δ : Digests V) (own : S → δ.Mark → Prop) (same : S → S → Prop) (Good : S → Prop)
    (a : ℕ) : Prop where
  unset : ∀ u τ, Γ.set u (δ.ι.e τ) = none
  unguessed : ∀ u τ v, Γ.guess u ⟨δ.ι.e τ, v⟩ = []
  same : ∀ s s', Good s → Good s' → (same s s' ↔ Γ.same s s')
  prove : ∀ s w, Within (own s) a (Γ.prove s w)
  verify : ∀ s π, Within (own s) a (Γ.verify s π)
  simulate : ∀ s u, Within (own s) a (Γ.simulate s u)
  extract : ∀ s L L' π, mine (own s) L = mine (own s) L' → Γ.extract L s π = Γ.extract L' s π
  inj : ∀ b p p', allowed own Good ⟨b, p⟩ → allowed own Good ⟨b, p'⟩ → δ.parts b p = δ.parts b p' → p = p'
namespace Digests
variable {δ : Digests V} (Γ : System rel V P K) (own : S → δ.Mark → Prop) (same : S → S → Prop) (Good : S → Prop)
def left (p : Prog Z V α) : δ.Game RG S P W α := p.via fun z => call (R := Mix.Reply RG V δ.Ans W) (.left z)
def mixQuery (z : Z) (c : δ.Game RG S P W (V z)) (t : Γ.State) : δ.Game RG S P W (V z × Γ.State) :=
  (fun v => (v, { t with asked := ⟨z, v⟩ :: t.asked })) <$> (Γ.set t.sim z).elim c pure
def mixTry : (c : Try G δ.Pt S P) → Γ.State → δ.Game RG S P W (c.Reply RG δ.Ans W K × Γ.State)
  | .other g, t => (·, t) <$> call (R := Mix.Reply RG V δ.Ans W) (.other g)
  | .hash (.rest y), t => mixQuery Γ y.1 (call (R := Mix.Reply RG V δ.Ans W) (.right (.rest y))) t
  | .hash y, t => (·, t) <$> call (R := Mix.Reply RG V δ.Ans W) (.right y)
  | .simulate s, t => if Good s then (fun r => (r.1, { t with sim := r.2, simulated := s :: t.simulated })) <$>
      left (Γ.simulate s t.sim) else pure (none, t)
  | .check s π, t => if Good s then do
      let r ← (Γ.verify s π).serve (fun z => mixQuery Γ z (call (R := Mix.Reply RG V δ.Ans W) (.left z))) t
      let w : Option W ← call (R := Mix.Reply RG V δ.Ans W) (.read s π)
      pure ((r.1, w), { r.2 with failed := t.failed ∨ (r.1 = true ∧ ∀ s' ∈ t.simulated, ¬ Γ.same s' s) ∧ ¬ ∃ w' ∈ w, rel s w' })
    else pure ((false, none), t)
  | .guesses, t => pure (t.asked.flatMap (Γ.guess t.sim), t)
def guard {Y : Type} {U : Y → Type} : (c : Try G Y S P) → Trier RG U S W P K (c.Reply RG U W K)
  | .simulate s => if Good s then call (Try.simulate s) else pure none
  | .check s π => if Good s then call (Try.check s π) else pure (false, none)
  | c => call c
/-- A query to the new oracles, answered from the old ones. -/
def turn {Q : Type} {R : Q → Type} (H : δ.A → δ.D) (old : (z : Z) → Prog Q R (V z)) (spare : (o : δ.Out) → Prog Q R (δ.OutV o)) :
    (y : δ.Pt) → List δ.A → Prog Q R (δ.Ans y × List δ.A)
  | .inner a, l => pure (H a, a :: l)
  | .rest y, l => (·, l) <$> old y.1
  | .outer b d, l => (·, l) <$> (find fun p => allowed own Good ⟨b, p⟩ ∧ Fits H (· ∈ l) ⟨b, d⟩ p).elim (spare ⟨b, d⟩)
      fun p => δ.ι.m ⟨b, p⟩ <$> old (δ.ι.e ⟨b, p⟩)
def tryHost (H : δ.A → δ.D) : (c : Try G δ.Pt S P) → List δ.A → Trier (Two RG δ.OutV) V S W P K (c.Reply RG δ.Ans W K × List δ.A)
  | .other g, l => (·, l) <$> call (Try.other (Sum.inl g))
  | .hash y, l => turn own Good H (fun z => call (Try.hash z)) (fun o => call (Try.other (Sum.inr o))) y l
  | .simulate s, l => (·, l) <$> guard Good (.simulate s)
  | .check s π, l => (·, l) <$> guard Good (.check s π)
  | .guesses, l => (·, l) <$> call Try.guesses
def trier (H : δ.A → δ.D) (X : Trier RG δ.Ans S W P K α) : Trier (Two RG δ.OutV) V S W P K α :=
  Prod.fst <$> X.serve (tryHost own Good H) []

theorem left_direct (ex) (p : Prog Z V α) (L : Log δ.Ans) :
    (left p : δ.Game RG S P W α).serve (direct own ex) L = Nizk.own (record (p.via δ.run) L) := by
  rw [left, serve_via, record, serve_via, own_serve]
  exact congrArg (p.serve · L) (funext fun z => funext fun L => serve_call ..)
theorem left_translate (ok ex H) (p : Prog Z V α) (s : δ.Desk) : Twin (fun r r' => r.1 = r'.1 ∧ r.2 = r'.2.L ∧ r'.2.K = s.K)
    (Nizk.own (record p s.L)) ((left p : δ.Game RG S P W α).serve (translate ok ex H) s) := by
  rw [left, serve_via, record, own_serve]
  refine Twin.serve (Rel := fun L (s' : δ.Desk) => L = s'.L ∧ s'.K = s.K) (fun z L s' e => ?_) p ⟨rfl, rfl⟩
  simp only [serve_call, translate, own_map, own_call]
  exact .maps _ fun _ => ⟨rfl, by rw [e.1], e.2⟩

variable {Γ own same Good} {a : ℕ} (l : Γ.Local δ own same Good a)
include l
def Old (t' : (Γ.digested δ own same).State) (u : Γ.State × Log δ.Ans) : Prop := t'.sim = u.1.sim ∧ t'.log = u.2 ∧
  ∀ x, t'.asked.flatMap ((Γ.digested δ own same).guess x) = u.1.asked.flatMap (Γ.guess x)
theorem query_direct (z : Z) (t' u) {x y} (e : Old t' u ∧ t'.simulated = x ∧ u.1.simulated = y) :
    Twin (fun r r' => r.1 = r'.1 ∧ Old r.2 r'.2 ∧ r.2.simulated = x ∧ r'.2.1.simulated = y)
    (Nizk.own (RG := RG) ((δ.run z).serve ((Γ.digested δ own same).query true) t'))
    ((fun r => (r.1.1, r.1.2, r.2)) <$> (mixQuery Γ z (call (R := Mix.Reply RG V δ.Ans W) (.left z)) u.1).serve (direct own Γ.extract) u.2) := by
  obtain ⟨⟨e1, e2, e3⟩, e4⟩ := e
  induction z using δ.ι.cases with
  | h' y =>
    simp only [run_rest, serve_call, System.query, mixQuery, serve_map, show (Γ.digested δ own same).set t'.sim (.rest y) =
      Γ.set u.1.sim y.1 from congrArg (Γ.set · y.1) e1]
    cases Γ.set u.1.sim y.1 with
    | some v => exact .ret ⟨rfl, ⟨e1, e2, fun x => congrArg (_ ++ ·) (e3 x)⟩, e4⟩
    | none =>
      simp only [Option.elim, serve_call, direct, run_rest, record, own_map, own_call, Functor.map_map]
      exact .maps _ fun v => ⟨rfl, ⟨e1, congrArg _ e2, fun x => congrArg (_ ++ ·) (e3 x)⟩, e4⟩
  | h τ =>
    simp only [mixQuery, l.unset, Option.elim, serve_map, serve_call, direct, run_e, record, own_map, Functor.map_map, own_serve]
    refine (Twin.serve_off (p := δ.twice τ) (o := fun y : δ.Pt => y matches .rest _)
      (Rel := fun (t : (Γ.digested δ own same).State) L => Old t (u.1, L) ∧ t.simulated = x) (fun y t L o e => ?_)
      (Prog.Calls.bind_le (.each (a := 0) fun _ => .call_zero rfl _) (fun _ => .call_zero rfl 0) (by simp))
      ⟨⟨e1, e2, e3⟩, e4.1⟩).map fun r r' e => ⟨congrArg _ e.1, ⟨e.2.1.1, e.2.1.2.1, fun x => ?_⟩, e.2.2, e4.2⟩
    · rcases y with _ | _ | _
      iterate 2 exact .maps (call _) fun v => ⟨rfl, ⟨e.1.1, congrArg _ e.1.2.1, e.1.2.2⟩, e.2⟩
      cases o
    · rw [e.2.1.2.2, List.flatMap_cons]; exact (congrArg (· ++ _) (l.unguessed x _ _)).symm
theorem ideal_direct (X : Trier RG δ.Ans S W P K α) : Twin (fun r r' => r.1 = r'.1.1 ∧ (r.2.failed ↔ r'.1.2.failed))
    ((Γ.digested δ own same).ideal true (X.via (guard Good))) ((X.serve (mixTry Γ Good) Γ.first).serve (direct own Γ.extract) []) := by
  rw [System.ideal, serve_via, serve_serve_pair]
  refine Twin.mono (T := fun r r' => r.1 = r'.1.1 ∧ (r.2.failed ↔ r'.1.2.failed)) ?_ fun _ _ h => h
  rw [← id_map (Prog.serve ..)]
  refine (Twin.serve (Rel := fun t' u => Old t' u ∧ t'.simulated = u.1.simulated ∧ (∀ s ∈ u.1.simulated, Good s) ∧
    (t'.failed ↔ u.1.failed)) (fun c t' u e => ?_) X ⟨⟨rfl, rfl, fun _ => rfl⟩, rfl, fun _ h => (List.not_mem_nil h).elim, .rfl⟩).map fun _ _ e => ⟨e.1, e.2.2.2.2⟩
  obtain ⟨⟨e1, e2, e3⟩, e4, e5, e6⟩ := e
  rcases c with g | (x | ⟨b, d⟩ | y) | s | ⟨s, π⟩ | _
  · exact .maps (call _) fun _ => ⟨rfl, ⟨e1, e2, e3⟩, e4, e5, e6⟩
  · exact .maps (call _) fun _ => ⟨rfl, ⟨e1, congrArg _ e2, e3⟩, e4, e5, e6⟩
  · exact .maps (call _) fun _ => ⟨rfl, ⟨e1, congrArg _ e2, e3⟩, e4, e5, e6⟩
  · simp only [guard, serve_call, System.idealHost, System.query, mixTry, mixQuery, serve_map,
      show (Γ.digested δ own same).set t'.sim (.rest y) = Γ.set u.1.sim y.1 from congrArg (Γ.set · y.1) e1]
    cases Γ.set u.1.sim y.1 with
    | some v => exact .ret ⟨rfl, ⟨e1, e2, fun x => congrArg (_ ++ ·) (e3 x)⟩, e4, e5, e6⟩
    | none => exact .maps (call _) fun v => ⟨rfl, ⟨e1, congrArg _ e2, fun x => congrArg (_ ++ ·) (e3 x)⟩, e4, e5, e6⟩
  · simp only [guard, mixTry]
    split
    · rename_i g
      simp only [serve_call, System.idealHost, serve_map, left_direct, Functor.map_map, e2]
      rw [e1]
      exact .maps _ fun _ => ⟨rfl, ⟨rfl, rfl, e3⟩, congrArg _ e4, List.forall_mem_cons.2 ⟨g, e5⟩, e6⟩
    · exact .ret ⟨rfl, ⟨e1, e2, e3⟩, e4, e5, e6⟩
  · simp only [guard, mixTry]
    split
    · rename_i g
      simp only [serve_call, System.idealHost, serve_seq, serve_pure, serve_serve_pair, direct, pure_bind, _root_.map_bind, map_pure,
        bind_map_left, bind_pure_comp, Functor.map_map]
      rw [show (Γ.digested δ own same).verify s π = (Γ.verify s π).via δ.run from rfl, serve_via, own_serve]
      refine (Twin.serve (Rel := fun t u' => Old t u' ∧ t.simulated = t'.simulated ∧ u'.1.simulated = u.1.simulated)
        (fun z t u e => query_direct l z t u e) _ ⟨⟨e1, e2, e3⟩, rfl, rfl⟩).map fun r r' ⟨f1, f2, f3, f4⟩ => ?_
      have w : (Γ.digested δ own same).extract r.2.log s π = Γ.extract (δ.back (own s) r'.2.2) s π := by rw [f2.2.1]; rfl
      refine ⟨by simp only [if_true, w, f1], f2, f3.trans (e4.trans f4.symm), f4 ▸ e5, ?_⟩
      simp only [if_true, w, f1, e6, e4]
      exact or_congr_right (and_congr_left' (and_congr_right' (forall₂_congr fun s' h => not_congr (l.same _ _ (e5 _ h) g))))
    · exact .ret ⟨rfl, ⟨e1, e2, e3⟩, e4, e5, e6⟩
  · exact .ret ⟨(e3 _).trans (by rw [e1]), ⟨e1, e2, e3⟩, e4, e5, e6⟩
end Digests
end Vrf.Nizk
