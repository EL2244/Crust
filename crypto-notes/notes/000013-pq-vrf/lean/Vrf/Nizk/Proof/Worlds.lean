import Vrf.Nizk.Statement.Reductions
import Vrf.Nizk.Proof.Basic
/-! # The simulated world -/
noncomputable section
namespace Vrf.Nizk
open Classical Common Function
variable {G S W Z P K α β : Type} {RG : G → Type} {V : Z → Type} {rel : S → W → Prop}
theorem same_bind_leaves {Q : Type} {R : Q → Type} {A : α → Prop} {p : Prog Q R α} (h : Leaves A p) {f g : α → Prog Q R β}
    (e : ∀ a, A a → (f a).Same (g a)) : (p >>= f).Same (p >>= g) := fun _ H s => by
  rw [lawWith_seq, lawWith_seq]
  exact bind_congr_support _ fun r hr => e _ (lawWith_leaves h s r hr) _ H _
theorem plain_bind (B : World RG V α) (f : α → World RG V β) :
    (System.plain (B >>= f) : Trier RG V S W P K β) = System.plain B >>= fun a => System.plain (f a) := via_bind _ _ _
theorem plain_map (f : α → β) (B : World RG V α) : (System.plain (f <$> B) : Trier RG V S W P K β) = f <$> System.plain B :=
  via_map _ _ _
theorem checks_nil : (checks [] : Trier RG V S W P K _) = pure [] := rfl
theorem checks_cons (x : S × P) (l : List (S × P)) : (checks (x :: l) : Trier RG V S W P K _) =
    call (Try.check x.1 x.2) >>= fun r => (r :: ·) <$> checks l := by simp [checks]
theorem blind_bind (X : Trier RG V S W P K α) (f : α → Trier RG V S W P K β) : blind (X >>= f) = blind X >>= fun a => blind (f a) :=
  via_bind _ _ _
theorem blind_map (f : α → β) (X : Trier RG V S W P K α) : blind (f <$> X) = f <$> blind X := via_map _ _ _
theorem blind_plain (B : World RG V α) : blind (System.plain B : Trier RG V S W P K α) = System.plain B :=
  (via_via _ _ B).trans (congrArg B.via (funext fun c => by cases c <;> exact via_call _ _))
theorem noted_fst (X : Trier RG V S W P K α) : Prod.fst <$> noted X = X :=
  (serve_fst (Inv := fun _ => True) (g := call) (fun _ _ _ => Hop.leaves_true _)
    (fun c _ _ => by cases c <;> simp [notes]) X trivial).trans (via_self X)

namespace System
variable (Γ : System rel V P K) (watch : Bool)
def first : Γ.State := ⟨Γ.start, [], [], [], False, False⟩
theorem ideal_eq (X : Trier RG V S W P K α) : Γ.ideal watch X = X.serve (Γ.idealHost watch) Γ.first := rfl
theorem ideal_bind (X : Trier RG V S W P K α) (f : α → Trier RG V S W P K β) :
    Γ.ideal watch (X >>= f) = Γ.ideal watch X >>= fun r => (f r.1).serve (Γ.idealHost watch) r.2 := serve_seq _ _ _ _
theorem ideal_map (f : α → β) (X : Trier RG V S W P K α) :
    Γ.ideal watch (f <$> X) = (fun r => (f r.1, r.2)) <$> Γ.ideal watch X := serve_map _ _ _ _
theorem real_map (f : α → β) (B : Asker RG V S W P α) : Γ.real (f <$> B) = f <$> Γ.real B := by simp [real]
theorem forget_map (f : α → β) (B : Asker RG V S W P α) : Γ.forget (f <$> B) = (fun r => (f r.1, r.2)) <$> Γ.forget B :=
  serve_map _ _ _ _
theorem blind_forget (B : Asker RG V S W P α) : blind (Γ.forget B) = Γ.forget B :=
  (via_serve _ _ B _).trans (congrArg (B.serve · []) (funext fun c => funext fun L => by
    cases c <;> simp only [forgetHost]
    · exact (via_map ..).trans (by rw [via_call]; rfl)
    · exact (via_map ..).trans (by rw [via_call]; rfl)
    · split
      · exact (via_map ..).trans (by rw [via_call]; rfl)
      · rfl))
theorem verdicts_cons (x : S × P) (l : List (S × P)) : (Γ.verdicts (x :: l) : World RG V _) =
    own (Γ.verify x.1 x.2) >>= fun r => (r :: ·) <$> Γ.verdicts l := by simp [verdicts]

/-! ## Queries -/
/-- What queries leave as it was. -/
def Kept (t t' : Γ.State) : Prop := t'.sim = t.sim ∧ t'.simulated = t.simulated ∧ t'.lied = t.lied ∧ t'.failed = t.failed ∧
  (watch = false → t' = t)
theorem query_fst (z : Z) (t : Γ.State) : Prod.fst <$> Γ.query watch z t = Γ.patched t.sim z := by
  unfold query patched; cases Γ.set t.sim z <;> simp
theorem query_kept (z : Z) (t : Γ.State) : Leaves (fun r => Γ.Kept watch t r.2) (Γ.query watch z t) := by
  unfold query; cases Γ.set t.sim z
  · exact fun _ => by cases watch <;> simp [Kept, Leaves, Prog.bind]
  · cases watch <;> simp [Kept, leaves_pure]
theorem queries_kept (p : Prog Z V α) (t : Γ.State) : Leaves (fun r => Γ.Kept watch t r.2) (p.serve (Γ.query watch) t) :=
  leaves_serve (Inv := Γ.Kept watch t) (fun z _ h => leaves_mono (Γ.query_kept watch z _) fun _ k =>
    ⟨k.1.trans h.1, k.2.1.trans h.2.1, k.2.2.1.trans h.2.2.1, k.2.2.2.1.trans h.2.2.2.1,
      fun e => (k.2.2.2.2 e).trans (h.2.2.2.2 e)⟩) p ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
theorem queries_fst (p : Prog Z V α) (t : Γ.State) : Prod.fst <$> p.serve (Γ.query watch) t = p.via (Γ.patched t.sim) :=
  serve_fst (Inv := fun t' => t'.sim = t.sim) (fun z _ h => leaves_mono (Γ.query_kept watch z _) fun _ k => k.1.trans h)
    (fun z _ h => h ▸ Γ.query_fst watch z _) p rfl
theorem patched_unset {u : Γ.σ} (h : ∀ z, Γ.set u z = none) : Γ.patched u = call := funext fun z => by simp [patched, h]

/-! ## One step of the host -/
/-- What one step does to the state. -/
def Step : (c : Try G Z S P) → Γ.State → c.Reply RG V W K × Γ.State → Prop
  | .other _, t, r => r.2 = t
  | .hash _, t, r => Γ.Kept watch t r.2
  | .simulate s, t, r => r.2.simulated = s :: t.simulated ∧ r.2.asked = t.asked ∧ r.2.lied = t.lied ∧ r.2.failed = t.failed
  | .check s _, t, r => r.2.sim = t.sim ∧ r.2.simulated = t.simulated ∧ (watch = false → r.2.asked = t.asked ∧ r.1.2 = none) ∧
      (r.2.lied ↔ t.lied ∨ (r.1.1 = true ∧ Γ.Fresh t.simulated s) ∧ ¬ ∃ w, rel s w) ∧ (r.2.failed ↔ t.failed ∨ ¬ Γ.Good t.simulated s r.1)
  | .guesses, t, r => r = (t.asked.flatMap (Γ.guess t.sim), t)
theorem step (c : Try G Z S P) (t : Γ.State) : Leaves (Γ.Step watch c t) (Γ.idealHost (RG := RG) watch c t) := by
  cases c with
  | other g => exact fun _ => rfl
  | hash z => exact leaves_own (Γ.query_kept watch z t)
  | simulate s => exact Hop.leaves_map _ fun _ => ⟨rfl, rfl, rfl, rfl⟩
  | check s π =>
    refine leaves_map_iff.2 (leaves_own (leaves_mono (Γ.queries_kept watch _ t) fun r k => ⟨k.1, k.2.1, fun e => ?_, Iff.rfl, ?_⟩))
    · exact ⟨(congrArg State.asked (k.2.2.2.2 e) :), by simp [e]⟩
    · simp only [Good, Fresh, Classical.not_imp, and_assoc]
  | guesses => exact rfl
/-- An invariant of the steps holds at the end. -/
theorem leaves_ideal {Inv : Γ.State → Prop} (keep : ∀ (c : Try G Z S P) t r, Γ.Step (RG := RG) watch c t r → Inv t → Inv r.2)
    (X : Trier RG V S W P K α) {t : Γ.State} (h : Inv t) : Leaves (fun r => Inv r.2) (X.serve (Γ.idealHost watch) t) :=
  leaves_serve (fun c t h => leaves_mono (Γ.step watch c t) fun r k => keep c t r k h) X h
theorem failed_stays (X : Trier RG V S W P K α) (t : Γ.State) :
    Leaves (fun r => t.failed → r.2.failed) (X.serve (Γ.idealHost watch) t) :=
  Γ.leaves_ideal watch (Inv := fun u => t.failed → u.failed) (fun c u r k h f => by
    cases c with
    | other g => exact k ▸ h f
    | hash z => exact k.2.2.2.1 ▸ h f
    | simulate s => exact k.2.2.2 ▸ h f
    | check s π => exact k.2.2.2.2.2 (.inl (h f))
    | guesses => exact k ▸ h f) X id
theorem simulated_grows (X : Trier RG V S W P K α) (t : Γ.State) :
    Leaves (fun r => t.simulated ⊆ r.2.simulated) (X.serve (Γ.idealHost watch) t) :=
  Γ.leaves_ideal watch (Inv := fun u => t.simulated ⊆ u.simulated) (fun c u r k h => by
    cases c with
    | other g => exact k ▸ h
    | hash z => exact k.2.1 ▸ h
    | simulate s => exact k.1 ▸ List.subset_cons_of_subset _ h
    | check s π => exact k.2.1 ▸ h
    | guesses => exact k ▸ h) X fun _ h => h
theorem lied_failed (X : Trier RG V S W P K α) : Leaves (fun r => r.2.lied → r.2.failed) (Γ.ideal watch X) :=
  Γ.leaves_ideal watch (Inv := fun u => u.lied → u.failed) (fun c u r k h => by
    cases c with
    | other g => exact k ▸ h
    | hash z => exact k.2.2.2.1 ▸ k.2.2.1 ▸ h
    | simulate s => exact k.2.2.2 ▸ k.2.2.1 ▸ h
    | check s π =>
      exact fun l => k.2.2.2.2.2 ((k.2.2.2.1.1 l).imp h fun n g => n.2 ((g n.1.1 n.1.2).imp fun _ w => w.2))
    | guesses => exact k ▸ h) X id
/-- After `forget`, the simulated statements are those of the requests that were served, and nothing was checked. -/
theorem forget_state (B : Asker RG V S W P α) : Leaves (fun r => r.2.simulated = r.1.2.map Prod.fst ∧
    (∀ x ∈ r.1.2, rel x.1 x.2) ∧ ¬ r.2.lied ∧ ¬ r.2.failed) (Γ.ideal watch (Γ.forget B)) := by
  rw [ideal_eq, forget, serve_serve_pair, leaves_map_iff]
  refine leaves_serve (Inv := fun u : List (S × W) × Γ.State => u.2.simulated = u.1.map Prod.fst ∧
    (∀ x ∈ u.1, rel x.1 x.2) ∧ ¬ u.2.lied ∧ ¬ u.2.failed) (fun c u h => ?_) B ⟨rfl, by simp, id, id⟩
  rw [leaves_map_iff]
  cases c with
  | other g => exact fun _ => h
  | hash z =>
    simp only [forgetHost, serve_map, serve_call, leaves_map_iff]
    exact leaves_mono (Γ.step watch (.hash z) u.2) fun r k => ⟨k.2.1.trans h.1, h.2.1, k.2.2.1 ▸ h.2.2.1, k.2.2.2.1 ▸ h.2.2.2⟩
  | prove s w =>
    simp only [forgetHost]
    split
    · rename_i a
      simp only [serve_map, serve_call, leaves_map_iff]
      exact leaves_mono (Γ.step watch (.simulate s) u.2) fun r k => ⟨k.1.trans (by rw [h.1]; rfl),
        List.forall_mem_cons.2 ⟨a.1, h.2.1⟩, k.2.2.1 ▸ h.2.2.1, k.2.2.2 ▸ h.2.2.2⟩
    · exact h

/-! ## Watching changes nothing that a blind adversary sees -/
def core (t : Γ.State) : Γ.σ × List S × Prop := (t.sim, t.simulated, t.lied)
def coreHost : (c : Try G Z S P) → Γ.σ × List S × Prop → World RG V (c.Reply RG V W K × Γ.σ × List S × Prop)
  | .other g, u => (·, u) <$> call (Sum.inl g)
  | .hash z, u => (·, u) <$> own (Γ.patched u.1 z)
  | .simulate s, u => (fun r => (r.1, r.2, s :: u.2.1, u.2.2)) <$> own (Γ.simulate s u.1)
  | .check s π, u => (fun b => ((b, none), u.1, u.2.1, u.2.2 ∨ (b = true ∧ Γ.Fresh u.2.1 s) ∧ ¬ ∃ w, rel s w)) <$>
      own ((Γ.verify s π).via (Γ.patched u.1))
  | .guesses, u => pure ([], u)
theorem blind_step (c : Try G Z S P) (t : Γ.State) : (fun r => (r.1, Γ.core r.2)) <$> (blindHost c).serve (Γ.idealHost watch) t =
    Γ.coreHost (RG := RG) c (Γ.core t) := by
  cases c with
  | other g => rfl
  | hash z =>
    simp only [blindHost, serve_call, idealHost, coreHost, core, ← Γ.query_fst watch, own_map, Functor.map_map]
    exact map_congr_leaves (leaves_own (Γ.query_kept watch z t)) fun r k => by rw [k.1, k.2.1, k.2.2.1]
  | simulate s =>
    simp only [blindHost, serve_call, idealHost, coreHost, core, Functor.map_map]
    conv_rhs => rw [← record_fst (Γ.simulate s t.sim) t.log, own_map, Functor.map_map]
  | check s π =>
    simp only [blindHost, serve_map, serve_call, idealHost, coreHost, core, ← Γ.queries_fst watch, own_map, Functor.map_map]
    exact map_congr_leaves (leaves_own (Γ.queries_kept watch _ t)) fun r k => by rw [k.1, k.2.1]; rfl
  | guesses => rfl
theorem unwatched (c : Try G Z S P) (t : Γ.State) (h : t.asked = []) :
    Leaves (fun r => r.2.asked = []) (Γ.idealHost (RG := RG) false c t) := leaves_mono (Γ.step false c t) fun r k => by
  cases c with
  | other g => exact k ▸ h
  | hash z => exact k.2.2.2.2 rfl ▸ h
  | simulate s => exact k.2.1 ▸ h
  | check s π => exact (k.2.2.1 rfl).1 ▸ h
  | guesses => exact k ▸ h
theorem blind_unwatched (c : Try G Z S P) (t : Γ.State) (h : t.asked = []) :
    (blindHost c).serve (Γ.idealHost (RG := RG) false) t = Γ.idealHost false c t := by
  cases c with
  | check s π => simp [blindHost, idealHost]
  | guesses => simp [blindHost, idealHost, h]
  | _ => exact serve_call _ _ _
/-- Without the watch every adversary is blind. -/
theorem ideal_false_blind (X : Trier RG V S W P K α) : Γ.ideal false (blind X) = Γ.ideal false X := by
  rw [ideal_eq, blind, serve_via]
  have e := serve_abs_inv id (h := fun c t => (blindHost c).serve (Γ.idealHost (RG := RG) false) t) (h' := Γ.idealHost false)
    (Inv := fun t => t.asked = []) (fun c t h => Γ.blind_unwatched c t h ▸ Γ.unwatched c t h)
    (fun c t h => by simp [Γ.blind_unwatched c t h]) X (s := Γ.first) rfl
  simpa [ideal_eq] using e
theorem ideal_blind_core (X : Trier RG V S W P K α) :
    (fun r => (r.1, Γ.core r.2)) <$> Γ.ideal watch (blind X) = X.serve Γ.coreHost (Γ.start, [], False) := by
  rw [ideal_eq, blind, serve_via]; exact serve_abs Γ.core (Γ.blind_step watch) X _
/-- The result, the simulator's state, the simulated statements and `lied`, with the watch and without. -/
theorem watch_core (X : Trier RG V S W P K α) :
    (fun r => (r.1, Γ.core r.2)) <$> Γ.ideal true (blind X) = (fun r => (r.1, Γ.core r.2)) <$> Γ.ideal false X := by
  rw [ideal_blind_core, ← ideal_false_blind, ideal_blind_core]
theorem watch_fst (X : Trier RG V S W P K α) : Prod.fst <$> Γ.ideal true (blind X) = Prod.fst <$> Γ.ideal false X := by
  simpa using congrArg (Prod.fst <$> ·) (Γ.watch_core X)
theorem watch_lied (X : Trier RG V S W P K α) : (·.2.lied) <$> Γ.ideal true (blind X) = (·.2.lied) <$> Γ.ideal false X := by
  simpa [core] using congrArg ((·.2.2.2) <$> ·) (Γ.watch_core X)
theorem watch_forget (B : Asker RG V S W P α) :
    Prod.fst <$> Γ.ideal true (Γ.forget B) = Prod.fst <$> Γ.ideal false (Γ.forget B) := by rw [← watch_fst, blind_forget]

/-! ## Programs that ask for no simulated proof -/
variable {Γ}
theorem plain_kept (B : World RG V α) (t : Γ.State) :
    Leaves (fun r => Γ.Kept watch t r.2) ((plain B).serve (Γ.idealHost watch) t) := by
  rw [plain, serve_via]
  refine leaves_serve (Inv := Γ.Kept watch t) (fun c u h => ?_) B ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  cases c with
  | inl g => exact fun _ => h
  | inr z =>
    simp only [serve_call]
    exact leaves_mono (Γ.step watch (.hash z) u) fun _ k => ⟨k.1.trans h.1, k.2.1.trans h.2.1, k.2.2.1.trans h.2.2.1,
      k.2.2.2.1.trans h.2.2.2.1, fun e => (k.2.2.2.2 e).trans (h.2.2.2.2 e)⟩
theorem hash_fst (z : Z) {t : Γ.State} (h : ∀ z, Γ.set t.sim z = none) :
    Prod.fst <$> Γ.idealHost (RG := RG) watch (.hash z) t = call (R := Two RG V) (Sum.inr z) :=
  (own_map _ _).symm.trans ((congrArg own (Γ.query_fst watch z t)).trans (by rw [Γ.patched_unset h, own_call]))
theorem plain_fst (B : World RG V α) {t : Γ.State} (h : ∀ z, Γ.set t.sim z = none) :
    Prod.fst <$> (plain B).serve (Γ.idealHost watch) t = B := by
  rw [plain, serve_via]
  refine (serve_fst (Inv := fun u : Γ.State => u.sim = t.sim) (g := call) (fun c u e => ?_) (fun c u e => ?_) B rfl).trans (via_self B)
  · cases c with
    | inl g => exact fun _ => e
    | inr z => simp only [serve_call]; exact leaves_mono (Γ.step watch (.hash z) u) fun _ k => k.1.trans e
  · cases c with
    | inl g => rfl
    | inr z => simp only [serve_call]; exact hash_fst watch z (e ▸ h)
theorem check_fst (s : S) (π : P) {t : Γ.State} (h : ∀ z, Γ.set t.sim z = none) :
    (·.1.1) <$> Γ.idealHost (RG := RG) watch (.check s π) t = own (Γ.verify s π) := by
  simp only [idealHost, Functor.map_map, ← own_map]
  exact congrArg own ((Γ.queries_fst watch _ t).trans (by rw [Γ.patched_unset h, via_self]))
theorem checks_state (l : List (S × P)) (t : Γ.State) : Leaves (fun r => r.2.sim = t.sim ∧ r.2.simulated = t.simulated ∧
    (r.2.failed ↔ t.failed ∨ ¬ List.Forall₂ (fun x => Γ.Good t.simulated x.1) l r.1))
    ((checks l).serve (Γ.idealHost (RG := RG) watch) t) := by
  induction l generalizing t with
  | nil => exact ⟨rfl, rfl, by simp⟩
  | cons x l ih =>
    simp only [checks_cons, serve_seq, serve_call, serve_map]
    refine Hop.leaves_bind (Γ.step watch (.check x.1 x.2) t) fun r k => leaves_map_iff.2 (leaves_mono (ih r.2) fun u j => ?_)
    refine ⟨j.1.trans k.1, j.2.1.trans k.2.1, ?_⟩
    rw [j.2.2, k.2.2.2.2, k.2.1, List.forall₂_cons, not_and_or, or_assoc]
theorem checks_fst (l : List (S × P)) {t : Γ.State} (h : ∀ z, Γ.set t.sim z = none) :
    (·.1.map Prod.fst) <$> (checks l).serve (Γ.idealHost (RG := RG) watch) t = Γ.verdicts l := by
  induction l generalizing t with
  | nil => rfl
  | cons x l ih =>
    simp only [checks_cons, verdicts_cons, serve_seq, serve_call, serve_map, ← check_fst watch x.1 x.2 h, _root_.map_bind,
      bind_map_left, Functor.map_map]
    refine bind_congr_leaves (Γ.step watch (.check x.1 x.2) t) fun r k => ?_
    rw [← ih (t := r.2) (k.1 ▸ h), Functor.map_map]; rfl
variable (h0 : ∀ z, Γ.set Γ.start z = none)
include h0
/-- A plain program keeps its law in the simulated world. -/
theorem ideal_plain (B : World RG V α) : Prod.fst <$> Γ.ideal watch (plain B) = B := plain_fst watch B h0
/-- The same with one check after it: the verdict is the real verifier's. -/
theorem ideal_plain_check (B : World RG V α) (s : α → S) (π : α → P) :
    (fun r => (r.1.1, r.1.2.1)) <$> Γ.ideal watch (plain B >>= fun a => (a, ·) <$> call (Try.check (s a) (π a))) =
      B >>= fun a => (a, ·) <$> own (Γ.verify (s a) (π a)) := by
  conv_rhs => rw [← ideal_plain watch h0 B, bind_map_left]
  rw [ideal_bind, _root_.map_bind]
  refine bind_congr_leaves (plain_kept watch B _) fun r k => ?_
  rw [← check_fst watch _ _ (t := r.2) (k.1 ▸ h0), serve_map, serve_call, Functor.map_map, Functor.map_map]
/-- The same with a list of checks. -/
theorem ideal_plain_checks (B : World RG V α) (l : α → List (S × P)) :
    (fun r => (r.1.1, r.1.2.map Prod.fst)) <$> Γ.ideal watch (plain B >>= fun a => (a, ·) <$> checks (l a)) =
      B >>= fun a => (a, ·) <$> Γ.verdicts (l a) := by
  conv_rhs => rw [← ideal_plain watch h0 B, bind_map_left]
  rw [ideal_bind, _root_.map_bind]
  refine bind_congr_leaves (plain_kept watch B _) fun r k => ?_
  rw [← checks_fst watch _ (t := r.2) (k.1 ▸ h0), serve_map, Functor.map_map, Functor.map_map]
/-- A program with checks anywhere and no simulated proof meets the real verifier. -/
theorem ideal_bare {X : Trier RG V S W P K α} (hX : Law.Calls (· matches .simulate _) X 0) :
    (Prod.fst <$> Γ.ideal false X).Same (X.via Γ.bare) := by
  suffices ∀ t : Γ.State, t.sim = Γ.start → t.asked = [] → (Prod.fst <$> X.serve (Γ.idealHost false) t).Same (X.via Γ.bare) from
    this _ rfl rfl
  induction X with
  | ret a => exact fun _ _ _ => .refl _
  | draw q k ih => exact fun t a b => .sample_right q fun x hx => ih x (hX x hx) t a b
  | ask c k ih =>
    intro t a b
    have e : Prod.fst <$> Γ.idealHost false c t = Γ.bare (RG := RG) c := by
      cases c with
      | other g => rfl
      | hash z => exact hash_fst false z (a ▸ h0)
      | simulate s => exact absurd hX.1 (by simp)
      | check s π => rw [bare, ← check_fst false s π (t := t) (a ▸ h0)]; simp [idealHost]
      | guesses => simp [idealHost, bare, b]
    show (Prod.fst <$> (Γ.idealHost false c t >>= _)).Same (Γ.bare c >>= _)
    rw [← e, _root_.map_bind, bind_map_left]
    refine same_bind_leaves (leaves_and (Γ.step false c t) (Γ.unwatched c t b)) fun r j =>
      ih r.1 (Law.calls_mono (hX.2 _) (Nat.sub_le ..)) r.2 ?_ j.2
    cases c with
    | other g => exact j.1 ▸ a
    | hash z => exact j.1.1.trans a
    | simulate s => exact absurd hX.1 (by simp)
    | check s π => exact j.1.1.trans a
    | guesses => exact j.1 ▸ a
end System
end Vrf.Nizk
