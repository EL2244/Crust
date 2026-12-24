import Vrf.Nizk.Proof.Counts
/-! # A system whose oracles are part of a larger family -/
noncomputable section
namespace Vrf.Nizk
open Classical Common Function
variable {G S W Z Z' P K α β : Type} {RG : G → Type} {V : Z → Type} {V' : Z' → Type} {rel : S → W → Prop}
  (ι : Into V V') (Γ : System rel V P K) {q n m : ℕ}
namespace Into
theorem split_e (z : Z) : ι.split (ι.e z) = .inl ⟨z, rfl⟩ := by
  have h : ∃ y, ι.e y = ι.e z := ⟨z, rfl⟩
  rw [split, dif_pos h]; exact congrArg _ (Subtype.ext (ι.inj h.choose_spec))
theorem split_rest (y : ι.Rest) : ι.split y.1 = .inr ⟨y.2⟩ := dif_neg fun ⟨z, e⟩ => y.2 z e
theorem at_e (z : Z) : ι.at' ⟨z, rfl⟩ = ι.m z := rfl
@[elab_as_elim] theorem cases {A : Z' → Prop} (y : Z') (h : ∀ z, A (ι.e z)) (h' : ∀ y : ι.Rest, A y.1) : A y := by
  by_cases e : ∃ z, ι.e z = y
  · obtain ⟨z, rfl⟩ := e; exact h z
  · exact h' ⟨y, fun z a => e ⟨z, a⟩⟩
section
variable {Q : Type} {R : Q → Type} (own : (z : Z) → Prog Q R (V z)) (rest : (y : ι.Rest) → Prog Q R (V' y.1))
theorem hash_e (z : Z) : ι.hash own rest (ι.e z) = (ι.m z).symm <$> own z := by rw [hash, split_e]; rfl
theorem hash_rest (y : ι.Rest) : ι.hash own rest y.1 = rest y := by rw [hash, split_rest]
end
theorem log_e (z : Z) (v) (L : Log V') : ι.log (⟨ι.e z, v⟩ :: L) = ⟨z, ι.m z v⟩ :: ι.log L :=
  List.filterMap_cons_some (by simp only [entry, split_e]; rfl)
theorem log_rest (y : ι.Rest) (v) (L : Log V') : ι.log (⟨y.1, v⟩ :: L) = ι.log L :=
  List.filterMap_cons_none (by simp only [entry, split_rest]; rfl)
theorem set_e (u) (z : Z) : (Γ.along ι).set u (ι.e z) = (Γ.set u z).map (ι.m z).symm := by
  simp only [System.along, split_e]; rfl
theorem set_rest (u) (y : ι.Rest) : (Γ.along ι).set u y.1 = none := by simp only [System.along, split_rest]; rfl
theorem own_down (p : Prog Z V α) : (own p : World (Two RG (Rest.Val ι)) V α).via ι.down = own (ι.up p) := by
  rw [own, own, up, via_via, via_via]; exact congrArg p.via (funext fun z => rfl)
theorem world_down (B : World RG V' α) : (ι.world B).via ι.down = B := by
  rw [world, via_via]
  refine (congrArg B.via (funext fun c => ?_)).trans (via_self B)
  rcases c with g | y
  · rfl
  · induction y using ι.cases with
    | h z => simp [hash_e, down]
    | h' y => simp [hash_rest, down]
theorem real_eq (B : Asker RG V' S W P α) : (Γ.along ι).real B = (Γ.real (ι.asker B)).via ι.down := by
  rw [System.real, System.real, via_map, asker, serve_via, via_serve]
  refine congrArg (_ <$> B.serve · []) (funext fun c => funext fun L => ?_)
  cases c with
  | other g => rfl
  | hash y =>
    induction y using ι.cases with
    | h z => simp [askHost, hash_e, down, System.realHost]
    | h' y => simp [askHost, hash_rest, down, System.realHost]
  | prove s w =>
    simp only [askHost, serve_call, System.realHost]
    show (if Γ.Admits L s w then _ else _) = _
    split
    · rw [via_map, own_down]; rfl
    · rfl
theorem forget_eq (B : Asker RG V' S W P α) : Γ.forget (ι.asker B) = ι.trier ((Γ.along ι).forget B) := by
  rw [System.forget, System.forget, asker, trier, serve_via, via_serve]
  refine congrArg (B.serve · []) (funext fun c => funext fun L => ?_)
  cases c with
  | other g => rfl
  | hash y =>
    induction y using ι.cases with
    | h z => simp [askHost, tryHost, hash_e, System.forgetHost]
    | h' y => simp [askHost, tryHost, hash_rest, System.forgetHost]
  | prove s w =>
    simp only [askHost, serve_call, System.forgetHost]
    show _ = Prog.via _ (if Γ.Admits L s w then _ else _)
    split <;> rfl
def state (t : (Γ.along ι).State) : Γ.State := ⟨t.sim, t.simulated, ι.log t.asked, ι.log t.log, t.lied, t.failed⟩
theorem query_e (watch : Bool) (z : Z) (t : (Γ.along ι).State) : (fun r => (ι.m z r.1, ι.state Γ r.2)) <$>
    (Γ.along ι).query watch (ι.e z) t = ι.up (Γ.query watch z (ι.state Γ t)) := by
  unfold System.query
  rw [set_e]
  show _ = ι.up (match Γ.set t.sim z with | some v => _ | none => _)
  cases Γ.set t.sim z <;> cases watch <;> simp [up, state, log_e]
theorem query_rest (watch : Bool) (y : ι.Rest) (t : (Γ.along ι).State) :
    (fun r => (r.1, ι.state Γ r.2)) <$> (Γ.along ι).query watch y.1 t = (·, ι.state Γ t) <$> call y.1 := by
  unfold System.query
  rw [set_rest]
  cases watch <;> simp [state, log_rest]
theorem queries (watch : Bool) (p : Prog Z V α) (t : (Γ.along ι).State) : (fun r => (r.1, ι.state Γ r.2)) <$>
    (ι.up p).serve ((Γ.along ι).query watch) t = ι.up (p.serve (Γ.query watch) (ι.state Γ t)) := by
  rw [up, up, serve_via, via_serve]
  exact serve_abs (ι.state Γ) (fun z t => by rw [serve_map, serve_call, Functor.map_map]; exact ι.query_e Γ watch z t) p t
theorem records (p : Prog Z V α) (L : Log V') : (fun r => (r.1, ι.log r.2)) <$> record (ι.up p) L = ι.up (record p (ι.log L)) := by
  rw [up, up, record, record, serve_via, via_serve]
  exact serve_abs ι.log (fun z t => by simp [log_e]) p L
theorem ideal_eq (watch : Bool) (X : Trier RG V' S W P K α) :
    (fun r => (r.1, ι.state Γ r.2)) <$> (Γ.along ι).ideal watch X = (Γ.ideal watch (ι.trier X)).via ι.down := by
  rw [System.ideal, System.ideal, trier, serve_via, via_serve]
  refine serve_abs (ι.state Γ) (fun c t => ?_) X _
  cases c with
  | other g => rfl
  | hash y =>
    induction y using ι.cases with
    | h z =>
      simp only [tryHost, hash_e, serve_map, serve_call, System.idealHost, via_map, own_down, ← query_e, own_map, Functor.map_map,
        Equiv.symm_apply_apply]
    | h' y =>
      simp only [tryHost, hash_rest, serve_call, System.idealHost]
      exact (own_map _ _).symm.trans (congrArg own (ι.query_rest Γ watch y t))
  | simulate s =>
    simp only [tryHost, serve_call, System.idealHost, via_map, own_down, Functor.map_map]
    have := ι.records (Γ.simulate s t.sim) t.log
    simp only [state, ← this, own_map, Functor.map_map]; rfl
  | check s π =>
    simp only [tryHost, serve_call, System.idealHost, via_map, own_down, ← queries, own_map, Functor.map_map]; rfl
  | guesses =>
    simp only [tryHost, serve_call, System.idealHost, state, via_pure, map_pure]
    congr 2
    induction t.asked with
    | nil => rfl
    | cons y l ih =>
      rw [List.flatMap_cons, ih, log, log, List.filterMap_cons]
      show (ι.entry y).elim [] _ ++ _ = _
      cases ι.entry y <;> rfl

/-- Random oracles on the larger family are random oracles of the system beside the rest. -/
theorem rom_down (E : Env G RG) {ν : (z : Z) → PMF (V z)} {ν' : (y : Z') → PMF (V' y)} (h : ∀ z, (ν' (ι.e z)).map (ι.m z) = ν z)
    (p : World (Two RG (Rest.Val ι)) V α) : (rom E ν').law (p.via ι.down) = (rom (rom E fun y : ι.Rest => ν' y.1) ν).law p := by
  let E₁ : Env ((G ⊕ ι.Rest) ⊕ Z) (Two (Two RG (Rest.Val ι)) V) :=
    ⟨E.σ × Tab V', (rom E ν').start, fun c u => lawWith (rom E ν').answer (ι.down c) u⟩
  have e : (rom E ν').law (p.via ι.down) = E₁.law p := congrArg (PMF.bind _) (funext fun s => congrArg _ (lawWith_via ..))
  let a (T : Tab V') : Tab (Rest.Val ι) := fun y => T y.1
  let b (T : Tab V') : Tab V := fun z => (T (ι.e z)).map (ι.m z)
  refine e.trans (law_abs (E := E₁) (E' := rom (rom E fun y : ι.Rest => ν' y.1) ν) (fun u : E.σ × Tab V' => ((u.1, a u.2), b u.2))
    ((PMF.map_comp ..).trans (Eq.symm (PMF.map_comp ..))) (fun c (u : E.σ × Tab V') => ?_) p)
  rcases c with (g | y) | z
  · refine (congrArg _ (lawWith_call (rom E ν').answer (.inl g) u)).trans ((PMF.map_comp ..).trans ?_)
    exact Eq.symm (PMF.map_comp ..)
  · refine (congrArg _ (lawWith_call (rom E ν').answer (.inr y.1) u)).trans ((PMF.map_comp ..).trans ?_)
    refine Eq.trans ?_ (Eq.symm (PMF.map_comp ..))
    refine ro_abs ν' (μ := fun y : ι.Rest => ν' y.1) (y := y) id (PMF.map_id _) (T := u.2) (T' := a u.2)
      (fun T => ((u.1, a T), b T)) (fun T => ((u.1, T), b u.2)) (by simp [a]) rfl fun v => ?_
    refine Prod.ext (Prod.ext rfl (funext fun x => ?_)) (funext fun z => by simp [b, update_of_ne (y.2 z)])
    by_cases i : x = y
    · subst i; simp [a]
    · exact (update_of_ne (fun e => i (Subtype.ext e)) ..).trans (by simp [a, i])
  · refine (congrArg _ ((lawWith_map ..).trans (congrArg _ (lawWith_call ..)))).trans
      ((PMF.map_comp ..).trans ((PMF.map_comp ..).trans ?_))
    refine ro_abs ν' (μ := ν) (y := z) (ι.m z) (h z) (T := u.2) (T' := b u.2)
      (fun T => ((u.1, a T), b T)) (fun T => ((u.1, a u.2), T)) rfl rfl fun v => ?_
    refine Prod.ext (Prod.ext rfl (funext fun x => by simp [a, update_of_ne (x.2 z).symm])) (funext fun x => ?_)
    by_cases i : x = z
    · subst i; simp [b]
    · simp [b, update_of_ne i, update_of_ne fun e => i (ι.inj e)]
variable (E : Env G RG) {ν : (z : Z) → PMF (V z)} {ν' : (y : Z') → PMF (V' y)} (h : ∀ z, (ν' (ι.e z)).map (ι.m z) = ν z)
include h
theorem pr_down (p : World (Two RG (Rest.Val ι)) V Prop) :
    (rom E ν').Pr (p.via ι.down) = (rom (rom E fun y : ι.Rest => ν' y.1) ν).Pr p := by rw [Env.Pr, ι.rom_down E h, Env.Pr]
theorem simExt_eq (X : Trier RG V' S W P K α) :
    (Γ.along ι).simExt (rom E ν') X = Γ.simExt (rom (rom E fun y : ι.Rest => ν' y.1) ν) (ι.trier X) := by
  rw [System.simExt, System.simExt, ← ι.pr_down E h, via_map, ← ideal_eq, Functor.map_map]; rfl
theorem simSound_eq (X : Trier RG V' S W P K α) :
    (Γ.along ι).simSound (rom E ν') X = Γ.simSound (rom (rom E fun y : ι.Rest => ν' y.1) ν) (ι.trier X) := by
  rw [System.simSound, System.simSound, ← ι.pr_down E h, via_map, ← ideal_eq, Functor.map_map]; rfl
theorem zk_eq (B : Asker RG V' S W P Prop) :
    (Γ.along ι).zk (rom E ν') B = Γ.zk (rom (rom E fun y : ι.Rest => ν' y.1) ν) (ι.asker B) := by
  rw [System.zk, System.zk, ← ι.pr_down E h, ← ι.pr_down E h, real_eq, forget_eq, via_map, ← ideal_eq, Functor.map_map]
theorem slack_eq (B : Asker RG V' S W P Prop) :
    (Γ.along ι).slack (rom E ν') B = Γ.slack (rom (rom E fun y : ι.Rest => ν' y.1) ν) (ι.asker B) := by
  have : Γ.orGuessed (ι.asker B) = ι.trier ((Γ.along ι).orGuessed B) := by
    simp only [System.orGuessed, forget_eq, trier, via_bind, via_call, via_pure, tryHost]; rfl
  rw [System.slack, System.slack, ← ι.pr_down E h, ← ι.pr_down E h, real_eq, this, via_map, ← ideal_eq, Functor.map_map]
theorem hit_eq (B : Asker RG V' S W P α) :
    (Γ.along ι).hit (rom E ν') B = Γ.hit (rom (rom E fun y : ι.Rest => ν' y.1) ν) (ι.asker B) := by
  have : Γ.guessed (ι.asker B) = ι.trier ((Γ.along ι).guessed B) := by
    simp only [System.guessed, forget_eq, trier, via_bind, via_call, via_pure, tryHost]; rfl
  rw [System.hit, System.hit, ← ι.pr_down E h, this, via_map, ← ideal_eq, Functor.map_map]
theorem sound_eq (B : World RG V' (S × P)) :
    (Γ.along ι).sound (rom E ν') B = Γ.sound (rom (rom E fun y : ι.Rest => ν' y.1) ν) (ι.world B) := by
  simp only [System.sound, ← ι.pr_down E h, via_bind, world_down, own_down, via_pure]; rfl
theorem incomplete_eq (B : World RG V' (S × W)) :
    (Γ.along ι).incomplete (rom E ν') B = Γ.incomplete (rom (rom E fun y : ι.Rest => ν' y.1) ν) (ι.world B) := by
  simp only [System.incomplete, ← ι.pr_down E h, via_bind, world_down, own_down, via_pure, up]
  congr 1; refine bind_congr fun x => congrArg (own · >>= _) (bind_congr fun π => ?_)
  cases π <;> rfl
omit h
theorem calls_hash {Q : Type} {R : Q → Type} {o : Q → Bool} {own : (z : Z) → Prog Q R (V z)} {rest : (y : ι.Rest) → Prog Q R (V' y.1)}
    (a : ∀ z, Law.Calls o (own z) n) (b : ∀ y, Law.Calls o (rest y) n) (y : Z') : Law.Calls o (ι.hash own rest y) n := by
  induction y using ι.cases with
  | h z => rw [hash_e]; exact Law.calls_map.2 (a z)
  | h' y => rw [hash_rest]; exact b y
theorem world_calls {B : World RG V' α} (c : Law.Calls Sum.isRight B q) : Law.Calls Sum.isRight (ι.world B) q :=
  calls_via_one (fun x => by
    cases x
    · exact Hop.calls_call _ le_rfl
    · refine ι.calls_hash (fun _ => ?_) (fun _ => ?_) _ <;> exact Hop.calls_one _) c
theorem asker_fits {B : Asker RG V' S W P α} (c : B.Fits q n) : (ι.asker B).Fits q n := by
  refine ⟨calls_via_one (fun x => ?_) c.1, calls_via_one (fun x => ?_) c.2⟩ <;> cases x <;>
    first | exact Hop.calls_call _ le_rfl | (simp only [askHost]; refine ι.calls_hash (fun _ => ?_) (fun _ => ?_) _ <;> exact Hop.calls_call _ (by simp))
theorem trier_fits {X : Trier RG V' S W P K α} (c : X.Fits q n m) : (ι.trier X).Fits q n m := by
  refine ⟨calls_via_one (fun x => ?_) c.1, calls_via_one (fun x => ?_) c.2.1, calls_via_one (fun x => ?_) c.2.2⟩ <;> cases x <;>
    first | exact Hop.calls_call _ le_rfl | (simp only [tryHost]; refine ι.calls_hash (fun _ => ?_) (fun _ => ?_) _ <;> exact Hop.calls_call _ (by simp))
theorem calls_up {p : Prog Z V α} (c : Law.Calls (fun _ => true) p n) : Law.Calls (fun _ => true) (ι.up p) n :=
  calls_via_one (fun _ => Law.calls_map.2 (Hop.calls_one _)) c
theorem noDraw_up {p : Prog Z V α} (c : NoDraw p) : NoDraw (ι.up p) := by
  induction p with
  | ret => trivial
  | draw => exact c.elim
  | ask z k ih => exact fun v => ih _ (c _)
end Into
namespace System
variable {Γ} {ν : (z : Z) → PMF (V z)} {ν' : (y : Z') → PMF (V' y)}
theorem Lawful.along {t np nv ns} (l : Γ.Lawful t np nv ns) : (Γ.along ι).Lawful t np nv ns where
  refl := l.refl
  start y := by
    induction y using ι.cases with
    | h z => exact (ι.set_e Γ _ z).trans (congrArg _ (l.start z))
    | h' y => exact ι.set_rest Γ _ y
  plain s π := ι.noDraw_up (l.plain s π)
  guesses u y := by
    show ((ι.entry y).elim [] (Γ.guess u)).length ≤ t
    cases ι.entry y
    · exact Nat.zero_le _
    · exact l.guesses ..
  prove s w := ι.calls_up (l.prove s w)
  verify s π := ι.calls_up (l.verify s π)
  simulate s u := ι.calls_up (l.simulate s u)
variable (e : ∀ z, (ν' (ι.e z)).map (ι.m z) = ν z)
include e
theorem Complete.along {ε} (h : Γ.Complete ν ε) : (Γ.along ι).Complete ν' ε :=
  fun _ _ E B q c => (ι.incomplete_eq Γ E e B).trans_le (h _ _ _ _ q (ι.world_calls c))
theorem Hides.along {ε} (h : Γ.Hides ν ε) : (Γ.along ι).Hides ν' ε :=
  fun _ _ E B q n c => (ι.slack_eq Γ E e B).trans_le (h _ _ _ _ q n (ι.asker_fits c))
theorem Sound.along {ε} (h : Γ.Sound ν ε) : (Γ.along ι).Sound ν' ε :=
  fun _ _ E B q c => (ι.sound_eq Γ E e B).trans_le (h _ _ _ _ q (ι.world_calls c))
theorem SimSound.along {ε} (h : Γ.SimSound ν ε) : (Γ.along ι).SimSound ν' ε :=
  fun _ _ _ E X q n m c => (ι.simSound_eq Γ E e X).trans_le (h _ _ _ _ _ q n m (ι.trier_fits c))
theorem Extracts.along {ε} (h : Γ.Extracts ν ε) : (Γ.along ι).Extracts ν' ε :=
  fun _ _ _ E X q n m c => (ι.simExt_eq Γ E e X).trans_le (h _ _ _ _ _ q n m (ι.trier_fits c))
end System
end Vrf.Nizk
