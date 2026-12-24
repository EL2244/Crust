import Vrf.Qrom.Proof.Normal.TreesAsk
import Vrf.Qrom.Proof.Normal.TreesGame
/-! # Real proofs against the reduction -/
noncomputable section
namespace Vrf.Qrom.Normal.Trees
open Classical Vrf.Core Function Fintype
open Quantum (Tabled Code)
open Common hiding right map_bind
open Vole (Shape Rel Bits Ops Faker Proof Whole Pt Probe Brief val)
open scoped ENNReal
open Nizk (Ask Asker)
variable {Q Z α β σ : Type} {R : Q → Type} {V : Z → Type} {S : System Q R} {Sh : Shape}
  {Rl : Rel Sh.K Sh.Wit Sh.Pad} {X : Subject S Rl} {Γ : Prover Rl V} {t n : ℕ} (fair : X.Fair t) (good : Γ.Good n)
  (g : (x : Q) → R x) (y : S.Pub × S.σ) (A : Prog _ (Two (Two R V) (proved X Γ).Reply) Prop) (w : (z : Z) → V z)

/-- The state has the peeks and the witnesses of the start. -/
def Kept (X : Subject S Rl) (y : S.Pub × S.σ) (s : S.σ) : Prop := (∀ p, S.peek y.1 p s = S.peek y.1 p y.2) ∧ X.wit s = X.wit y.2
theorem two {γ δ : Type} {d : PMF γ} {d' : PMF δ} {F : γ → PMF Prop} {F' : δ → PMF Prop} {a a'} (h : F a = F' a')
    (e : d = .pure a) (e' : d' = .pure a') : d.bind F = d'.bind F' := by rw [e, e', PMF.pure_bind, PMF.pure_bind, h]
include fair
theorem Kept.act {y s a r} (k : Kept X y s) (h : r ∈ (fixed g (S.act y.1 a s)).support) : Kept X y r.2 :=
  have := Math.fixed_leaves g (fair.keeps y.1 a s) r h
  ⟨fun p => (this.1 p).trans (k.1 p), this.2.trans k.2⟩
include good
theorem real_eq (κ : Γ.K) :
    fixed (Math.join (fun _ => ()) w) (((asking X Γ g y).run (fun _ => A) ()).via (Vole.proving (wits X g y) (Γ.prove κ))) =
      fixed (Math.join g w) (A.serve (proved X Γ).bare.host (y.1, y.2, κ) >>= fun r => pure r.1) := by
  let T : (c : Empty ⊕ Z) → Two Nothing V c := Math.join (fun _ => ()) w
  have own {β} (p : Prog Z V β) : val T (Nizk.own p) = val w p := Vole.val_via ..
  rw [Math.fixed_via T _ (fun c => val T (Vole.proving (wits X g y) (Γ.prove κ) c)) fun c => Vole.fixed_eq_val _ ?_]
  swap
  · rcases c with e | z | s
    exacts [e.elim, Vole.noDraw_call _, Vole.noDraw_bind (p := pure _) trivial fun
      | none => trivial | some x => Vole.noDraw_via (fun _ => Vole.noDraw_call _) (good.prove ..)]
  refine (Vole.fixed_bind_val _ (p := (asking X Γ g y).first ())
    (Vole.noDraw_map _ (Vole.noDraw_all fun _ => by exact Vole.noDraw_call _)) _).trans ?_
  erw [Vole.val_map, Vole.val_all]
  refine (Math.fixed_seq ..).trans (.trans ?_ (Math.fixed_seq ..).symm)
  refine run_eq (fun s s' => (s.2 = fun c => val w (Γ.prove κ (stmt X g y c, X.say (stmt X g y c)) (secret X g y c))) ∧
    s' = (y.1, s.1, κ) ∧ Kept X y s.1) ?_ (fun _ _ _ _ => rfl) _ ⟨funext fun c => ?_, rfl, fun _ => rfl, rfl⟩
  swap
  · simp only [Vole.val_call, Vole.proving, wits_stmt g y fair]; exact own _
  rintro c ⟨s, l⟩ _ ⟨hl, rfl, k⟩ F F' H
  have low {β γ} {p : Prog Q R β} (u : NoDraw p) (f : β → γ) : fixed (Math.join g w) (f <$> left p) = .pure (f (val g p)) := by
    rw [Math.fixed_map, Math.fixed_left]; exact (congrArg _ (Vole.fixed_eq_val g u)).trans (PMF.pure_map ..)
  have H' (r) := H r (s, l) (y.1, s, κ) ⟨hl, rfl, k⟩
  rcases c with (x | z) | e | a | p | c
  · exact two (H' (g x)) rfl rfl
  · exact two (H' (w z)) rfl rfl
  · exact two (H' _) rfl (low (fair.output y.1 e s) (·, y.1, s, κ))
  · dsimp only [asking, System.bare]
    simp only [Math.fixed_map, Math.fixed_sample, Math.fixed_left, PMF.bind_map, PMF.map_comp]
    exact (PMF.bind_map ..).trans (bind_congr_support _ fun r hr => H r.1 (r.2, l) (y.1, r.2, κ) ⟨hl, rfl, k.act fair g hr⟩)
  · exact two (H' _) rfl (low (fair.peek y.1 p s) (·, y.1, s, κ))
  · refine two (H' (l c)) rfl ?_
    rw [show l = _ from hl]
    have e : truly y.1 s (X.look y.1 c) = truly y.1 y.2 (X.look y.1 c) := by simp only [truly, k.1]
    dsimp only [System.bare]
    simp only [Math.fixed_map, Math.fixed_seq, Math.fixed_left, Math.fixed_right, e, k.2, Math.join, PMF.pure_map,
      Vole.fixed_eq_val g (noDraw_truly fair _ _ (fair.look ..)), PMF.pure_bind, Vole.fixed_eq_val w (good.prove ..)]
    rfl
theorem ideal_eq (once : Prop) (ok : Sound X g y) :
    fixed (Math.join (fun _ => ()) w) ((Γ.T.simulate once ((asking X Γ g y).run (fun _ => A) ())).via (wits X g y).answer) =
      (Subgaussian.pi fun _ : X.C => Γ.cell).bind fun r => fixed (Math.join g (Math.join w r))
        (A.serve (Law.nest (nearby X Γ).host (beneath (Own X Γ) S.bare.host)) (y.1, y) >>= fun r => pure r.1) := by
  let T : (c : Empty ⊕ Z) → Two Nothing V c := Math.join (fun _ => ()) w
  let u := fun c => val T ((wits X g y).answer c)
  let ε := equivFin X.C
  rw [Math.fixed_via T _ u fun c => Vole.fixed_eq_val _ (by rcases c with e | z | s | s <;> first | trivial | exact fun _ => trivial)]
  rw [Ops.Tells.simulate, map_eq_pure_bind, Code.run, serve_seq, LawfulMonad.bind_assoc, Math.fixed_seq]
  simp only [serve_nest]
  have first := each_law good once u X.say (fun i => stmt X g y (ε.symm i))
    (fun i j e => ε.symm.injective (fair.apart _ _ _ _ _ e)) (fun i => by simp only [u, Vole.Wits.answer, wits_stmt g y fair]; rfl)
    [] fun _ h => nomatch h
  refine (congrArg (PMF.bind · _) ((congrArg _ ((serve_map ..).trans (congrArg _ (serve_map ..)))).trans ((Math.fixed_map ..).trans
    (congrArg _ ((Math.fixed_map ..).trans (congrArg _ first)))))).trans ?_
  rw [← Math.pi_reindex ε fun _ => Γ.cell, Subgaussian.pi_eq_each, PMF.bind_map, PMF.bind_map, PMF.bind_map, PMF.bind_map]
  refine congrArg _ (funext fun r => (Math.fixed_seq ..).trans (.trans ?_ (Math.fixed_seq ..).symm))
  let kept := fun c => val w (Γ.kept (stmt X g y c, X.say (stmt X g y c)) (r (ε c)))
  obtain ⟨l, hl⟩ : ∃ l, (List.ofFn fun i => (stmt X g y (ε.symm i),
      val w (Γ.kept (stmt X g y (ε.symm i), X.say (stmt X g y (ε.symm i))) (r i)))).reverse ++ [] = l := ⟨_, rfl⟩
  have mem (x) : x ∈ l ↔ ∃ c, x = (stmt X g y c, kept c) := by
    rw [← hl, List.append_nil, List.mem_reverse, List.mem_ofFn]
    exact ⟨fun ⟨i, e⟩ => ⟨ε.symm i, by rw [← e]; simp only [kept, Equiv.apply_symm_apply]⟩,
      fun ⟨c, e⟩ => ⟨ε c, by rw [e]; simp only [Equiv.symm_apply_apply]; rfl⟩⟩
  refine run_eq (fun s s' => s = ((s'.2.2, fun c => (kept c).map (·.proof)), l) ∧ s'.1 = y.1 ∧ s'.2.1 = y.1 ∧ Kept X y s'.2.2) ?_
    (fun _ _ _ _ => rfl) _ ⟨?_, rfl, rfl, fun _ => rfl, rfl⟩
  swap
  · subst hl; simp only [kept, ε, Equiv.symm_apply_apply]; rfl
  rintro c _ ⟨_, _, s⟩ ⟨rfl, rfl, rfl, k⟩ F F' H
  let G := Math.join (R' := Own X Γ) g (Math.join w fun c => r (ε c))
  let v : (c : _) → Two (Two R S.Seen) (Own X Γ) c := Math.join (Math.join g fun p => val g (S.peek y.1 p y.2)) fun z => G (.inr z)
  have ans := val_answers g y fair good ok v (fun _ => rfl) fun _ => rfl
  have low {β γ} {p : Prog Q R β} (u : NoDraw p) (f : β → γ) : fixed G (left (f <$> p)) = .pure (f (val g p)) := by
    rw [Math.fixed_left, Math.fixed_map]; exact (congrArg _ (Vole.fixed_eq_val g u)).trans (PMF.pure_map ..)
  have ask (c) : fixed G (Law.nest (fun c k => (·, k) <$> call (R := Two (Two R S.Reply) (Own X Γ)) (.inl c)) (beneath (Own X Γ) S.bare.host)
      c (y.1, y.1, s)) = (fixed G (left (S.bare.host c (y.1, s)))).map fun r => (r.1, y.1, r.2) := by
    rw [Law.nest, serve_map, serve_call, Functor.map_map, Math.fixed_map]; rfl
  have run (c) : fixed G (((answers X Γ y.1 c).via fun
      | .inl (.inl x) => left (left (call x)) | .inl (.inr p) => left (right (call (R := S.Reply) (.peek p)))
      | .inr z => right (call z)).serve (beneath (Own X Γ) S.bare.host) (y.1, s)) = .pure (val v (answers X Γ y.1 c), y.1, s) := by
    refine (congrArg _ (serve_via ..)).trans ((fixed_kept (t := v) ?_ _).trans ?_)
    · rintro ((x | p) | z)
      · rfl
      · exact (congrArg _ (serve_call _ (Sum.inl (Sum.inr (Asks.peek p))) _)).trans ((low (fair.peek ..) _).trans (by rw [k.1]; rfl))
      · rfl
    · rw [Vole.fixed_eq_val v (noDraw_answers fair good ..), PMF.pure_map]
  have run' (c) := (congrArg (fixed G) (serve_map _ _ (·, y.1) _)).trans ((Math.fixed_map ..).trans ((congrArg _ (run c)).trans (PMF.pure_map ..)))
  have H' (r) := H r ((s, fun c => (kept c).map (·.proof)), l) (y.1, y.1, s) ⟨rfl, rfl, rfl, k⟩
  rcases c with (x | z) | e | a | p | c
  · exact two (H' (g x)) rfl rfl
  · refine two (H' (val v (answers X Γ y.1 (.inl z)))) ?_ ((Math.fixed_map ..).trans ((congrArg _ (run' (.inl z))).trans (PMF.pure_map ..)))
    rw [ans.2 l z mem]
    dsimp only [Law.nest, asking]
    rw [serve_map, serve_call, Ops.Tells.host, Functor.map_map, Functor.map_map, Math.fixed_map,
      Vole.fixed_eq_val u (noDraw_query ..), val_query, PMF.pure_map]
    rfl
  · exact two (H' _) rfl ((ask (.inr (.output e))).trans ((congrArg _ (low (fair.output y.1 e s) (·, y.1, s))).trans (PMF.pure_map ..)))
  · refine .trans ?_ (congrArg (PMF.bind · F') (ask (.inr (.act a)))).symm
    dsimp only [Law.nest, asking, System.bare]
    simp only [serve_map, serve_sample, Math.fixed_map, Math.fixed_sample, Math.fixed_left, PMF.bind_map, PMF.map_comp]
    exact (bind_congr_support _ fun r hr => H r.1 ((r.2, _), l) (y.1, y.1, r.2) ⟨rfl, rfl, rfl, k.act fair g hr⟩).trans
      (Eq.symm (by exact PMF.bind_map ..))
  · exact two (H' _) rfl ((ask (.inr (.peek p))).trans ((congrArg _ (low (fair.peek y.1 p s) (·, y.1, s))).trans (PMF.pure_map ..)))
  · refine two (H' (val v (answers X Γ y.1 (.inr c)))) ?_ ((Math.fixed_map ..).trans ((congrArg _ (run' (.inr c))).trans (PMF.pure_map ..)))
    rw [ans.1 c]; rfl
end Vrf.Qrom.Normal.Trees
