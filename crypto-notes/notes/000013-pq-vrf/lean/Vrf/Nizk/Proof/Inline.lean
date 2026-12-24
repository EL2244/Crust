import Vrf.Nizk.Proof.Counts
/-! # The verifier run through queries, and the hop from real proofs to extraction -/
noncomputable section
namespace Vrf.Nizk
open Classical Common Function
variable {G S W Z P K α β γ : Type} {RG : G → Type} {V : Z → Type} {rel : S → W → Prop} {q n m : ℕ}
theorem Ask.own_fits {p : Prog Z V α} (h : Law.Calls (fun _ => true) p q) : (Ask.own p : Asker RG V S W P α).Fits q 0 :=
  ⟨calls_via_one (fun _ => Hop.calls_one _) h, calls_via_zero (fun z => (Asker.Fits.hash z).2) p⟩
theorem Try.own_fits {p : Prog Z V α} (h : Law.Calls (fun _ => true) p q) : (Try.own p : Trier RG V S W P K α).Fits q 0 0 :=
  ⟨calls_via_one (fun _ => Hop.calls_one _) h, calls_via_zero (fun z => (Trier.Fits.hash z).2.1) p,
    calls_via_zero (fun z => (Trier.Fits.hash z).2.2) p⟩
namespace System
variable (Γ : System rel V P K) (watch : Bool)
theorem real_own (p : Prog Z V α) (L) : (Ask.own p).serve (Γ.realHost (RG := RG)) L = (·, L) <$> own p := by
  rw [Ask.own, serve_via, own, ← serve_still]; rfl
theorem forget_own' (p : Prog Z V α) (L) : (Ask.own p).serve (Γ.forgetHost (RG := RG)) L = (·, L) <$> Try.own p := by
  rw [Ask.own, serve_via, Try.own, ← serve_still]; rfl
theorem ideal_own' (p : Prog Z V α) (t) : (Try.own p).serve (Γ.idealHost (RG := RG) watch) t = own (p.serve (Γ.query watch) t) := by
  rw [Try.own, serve_via, own_serve]; exact congrArg (p.serve · t) (funext fun z => funext fun t => serve_call _ _ _)
theorem real_bind_own (B : Asker RG V S W P α) (p : α → Prog Z V β) (f : α → β → γ) :
    Γ.real (B >>= fun a => f a <$> Ask.own (p a)) = Γ.real B >>= fun a => f a <$> own (p a) := by
  simp [real, real_own]
theorem forget_bind_own (B : Asker RG V S W P α) (p : α → Prog Z V β) (f : α → β → γ) :
    Γ.forget (B >>= fun a => f a <$> Ask.own (p a)) = Γ.forget B >>= fun r => (fun b => (f r.1 b, r.2)) <$> Try.own (p r.1) := by
  simp [forget, forget_own']
theorem verifyAll_cons (x : S × P) (l : List (S × P)) :
    Γ.verifyAll (x :: l) = Γ.verify x.1 x.2 >>= fun r => (r :: ·) <$> Γ.verifyAll l := by simp [verifyAll]
theorem own_verifyAll (l : List (S × P)) : (own (Γ.verifyAll l) : World RG V _) = Γ.verdicts l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [verifyAll_cons, verdicts_cons, own_bind, own_map, ih]
theorem Lawful.verifyAll {Γ : System rel V P K} {t np nv ns} (h : Γ.Lawful t np nv ns) (l : List (S × P)) :
    Law.Calls (fun _ => true) (Γ.verifyAll l) (nv * l.length) := by
  induction l with
  | nil => trivial
  | cons x l ih => rw [verifyAll_cons]; exact Hop.calls_le (h.verify _ _) (fun _ => Law.calls_map.2 ih) (by simp [mul_add, add_comm])
theorem check_patched (s : S) (π : P) (t : Γ.State) :
    (·.1.1) <$> Γ.idealHost (RG := RG) watch (.check s π) t = own ((Γ.verify s π).via (Γ.patched t.sim)) := by
  simp only [idealHost, Functor.map_map, ← own_map]; exact congrArg own (Γ.queries_fst watch _ t)
theorem checks_patched (l : List (S × P)) (t : Γ.State) : (·.1.map Prod.fst) <$> (checks l).serve (Γ.idealHost (RG := RG) watch) t =
    own ((Γ.verifyAll l).via (Γ.patched t.sim)) := by
  induction l generalizing t with
  | nil => rfl
  | cons x l ih =>
    simp only [checks_cons, verifyAll_cons, serve_seq, serve_call, serve_map, via_bind, via_map, own_bind, own_map,
      ← Γ.check_patched watch, _root_.map_bind, bind_map_left, Functor.map_map]
    refine bind_congr_leaves (Γ.step watch (.check x.1 x.2) t) fun r k => ?_
    rw [← k.1, ← ih r.2, Functor.map_map]; rfl
/-- Checks at the end give the verdicts of the verifier run through queries. -/
theorem ideal_checks (X : Trier RG V S W P K α) (l : α → List (S × P)) :
    (fun r => (r.1.1, r.1.2.map Prod.fst)) <$> Γ.ideal watch (X >>= fun a => (a, ·) <$> checks (l a)) =
      Prod.fst <$> Γ.ideal watch (X >>= fun a => (a, ·) <$> Try.own (Γ.verifyAll (l a))) := by
  simp only [ideal_bind, _root_.map_bind, serve_map, Functor.map_map, ideal_own']
  refine bind_congr fun r => ?_
  have := (Γ.checks_patched (RG := RG) watch (l r.1) r.2).trans (congrArg own (Γ.queries_fst watch _ r.2).symm)
  simpa using congrArg ((r.1, ·) <$> ·) this
/-- Checks anywhere. -/
theorem ideal_inline (X : Trier RG V S W P K α) : Prod.fst <$> Γ.ideal watch (Γ.inline X) = Prod.fst <$> Γ.ideal false X := by
  let H (c : Try G Z S P) (u : Γ.σ) := (fun r => (r.1, r.2.1)) <$> Γ.coreHost (RG := RG) c (u, [], False)
  have a := serve_abs (h := Γ.coreHost (RG := RG)) (h' := H) Prod.fst (fun c u => by cases c <;> simp [H, coreHost]) X
    (Γ.start, [], False)
  have b := serve_abs (h := fun c t => (Γ.inlineHost (RG := RG) c).serve (Γ.idealHost watch) t) (h' := H) State.sim (fun c t => by
    cases c with
    | check s π =>
      simp only [H, inlineHost, coreHost, serve_map, ideal_own', ← Γ.queries_fst watch, own_map, Functor.map_map]
      exact map_congr_leaves (leaves_own (Γ.queries_kept watch _ t)) fun r k => by rw [k.1]
    | guesses => rfl
    | other g => rfl
    | hash z =>
      simpa [H, coreHost, core, blindHost, inlineHost] using
        congrArg ((fun r => (r.1, r.2.1)) <$> ·) (Γ.blind_step (RG := RG) watch (.hash z) t)
    | simulate s =>
      simpa [H, coreHost, core, blindHost, inlineHost] using
        congrArg ((fun r => (r.1, r.2.1)) <$> ·) (Γ.blind_step (RG := RG) watch (.simulate s) t)) X Γ.first
  rw [← ideal_false_blind, ideal_eq, inline, serve_via]
  have c := congrArg (Prod.fst <$> ·) (Γ.ideal_blind_core false X)
  have d := congrArg (Prod.fst <$> ·) (b.trans a.symm)
  simp only [Functor.map_map] at c d
  exact d.trans c.symm
theorem Lawful.inline_fits {Γ : System rel V P K} {t np nv ns} (l : Γ.Lawful t np nv ns) {X : Trier RG V S W P K α}
    (h : X.Fits q n m) : (Γ.inline X).Fits (q + nv * m) n 0 := by
  have one (c : Try G Z S P) : (Γ.inlineHost (RG := RG) c).Fits ((c matches .hash _).toNat + nv * (c matches .check ..).toNat)
      (c matches .simulate _).toNat 0 := by
    cases c with
    | check s π => exact ((Try.own_fits (l.verify s π)).map _).mono (by simp) le_rfl le_rfl
    | guesses => exact .pure _
    | _ => exact .call _
  refine ⟨?_, calls_via_one (fun c => (one c).2.1) h.2.1, calls_via_zero (fun c => (one c).2.2) X⟩
  have := calls_serve (Finset.univ : Finset (Fin 2)) ![(· matches .hash _), (· matches .check ..)] ![1, nv]
    (h := fun c (u : Unit) => (·, u) <$> Γ.inlineHost (RG := RG) c) (m := ![q, m]) (p := X)
    (fun c _ => Law.calls_map.2 (Law.calls_mono (one c).1 (by simp))) (fun i _ => by fin_cases i; exacts [h.1, h.2.2]) ()
  rw [serve_still, Law.calls_map] at this
  exact Law.calls_mono this (by simp)
variable (E : Env (G ⊕ Z) (Two RG V))
/-- Real proofs, then a list of proofs that the real verifier reads: the event in the simulated world, with a witness for
each accepted statement that is fresh. -/
theorem real_extract (B : Asker RG V S W P α) (l : α → List (S × P)) (A : α → List Bool → Prop) :
    let B' := B >>= fun a => A a <$> Ask.own (Γ.verifyAll (l a))
    let X := Γ.forget B >>= fun r => (r, ·) <$> checks (l r.1)
    E.Pr (Γ.real B >>= fun a => A a <$> Γ.verdicts (l a)) ≤ Γ.slack E B' + Γ.hit E B' + Γ.simExt E X +
      E.Pr ((fun r => A r.1.1.1 (r.1.2.map Prod.fst) ∧
        List.Forall₂ (fun x => Γ.Good (r.1.1.2.map Prod.fst) x.1) (l r.1.1.1) r.1.2) <$> Γ.ideal true X) := by
  intro B' X
  have a := Γ.real_le E true B'
  have b := Γ.le_simExt_add E X (A := fun r => A r.1.1.1 (r.1.2.map Prod.fst))
    (leaves_mono (Γ.forget_checks_good true B fun r => l r.1) fun r i f x => And.intro x (i f))
  have c := congrArg ((fun r => A r.1.1 r.2) <$> ·) (Γ.ideal_checks true (Γ.forget B) fun r => l r.1)
  have d : (·.1.1) <$> Γ.ideal true (Γ.forget B') = (fun r => A r.1.1.1 r.1.2) <$>
      Γ.ideal true (Γ.forget B >>= fun a => (a, ·) <$> Try.own (Γ.verifyAll (l a.1))) := by
    simp only [B', forget_bind_own, ideal_bind, _root_.map_bind, serve_map, Functor.map_map]
  simp only [Functor.map_map] at c
  simp only [B', real_bind_own, own_verifyAll] at a
  rw [d, ← c] at a
  linarith
end System
end Vrf.Nizk
