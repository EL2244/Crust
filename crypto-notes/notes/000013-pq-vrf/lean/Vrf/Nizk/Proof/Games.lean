import Vrf.Nizk.Proof.Worlds
/-! # How the games bound one another -/
noncomputable section
namespace Vrf.Nizk
open Classical Common Function
variable {G S W Z P K α β : Type} {RG : G → Type} {V : Z → Type} {rel : S → W → Prop}
theorem below_bind_leaves {Q : Type} {R : Q → Type} {A : α → Prop} {p : Prog Q R α} (h : Leaves A p) {f g : α → Prog Q R Prop}
    (e : ∀ a, A a → (f a).Below (g a)) : (p >>= f).Below (p >>= g) := fun _ H s => by
  rw [mean_lawWith_seq, mean_lawWith_seq]
  exact mean_mono _ fun r hr => e _ (lawWith_leaves h s r hr) _ H _
theorem below_of_not {Q : Type} {R : Q → Type} {p : Prog Q R Prop} (h : Leaves Not p) (q : Prog Q R Prop) : p.Below q :=
  fun _ H s => ((mean_ind_eq_zero _ _).2 (lawWith_leaves h s)).trans_le zero_le

namespace System
theorem Good.mono {Γ : System rel V P K} {L L' : List S} {s : S} {r : Bool × Option W} (h : Γ.Good L s r) (l : L ⊆ L') :
    Γ.Good L' s r := fun a b => h a fun _ m => b _ (l m)
theorem good_nil {Γ : System rel V P K} {s : S} {r : Bool × Option W} : Γ.Good [] s r ↔ (r.1 = true → ∃ w ∈ r.2, rel s w) := by
  simp [Good, Fresh]
theorem fresh_iff {Γ : System rel V P K} (h : Γ.same = Eq) {L : List S} {s : S} : Γ.Fresh L s ↔ s ∉ L := by
  simp only [Fresh, h]; exact ⟨fun a m => a s m rfl, fun a _ m e => a (e ▸ m)⟩
variable (Γ : System rel V P K) (E : Env (G ⊕ Z) (Two RG V))
theorem simExt_map (f : α → β) (X : Trier RG V S W P K α) : Γ.simExt E (f <$> X) = Γ.simExt E X := by
  simp only [simExt, ideal_map, Functor.map_map]
theorem simSound_map (f : α → β) (X : Trier RG V S W P K α) : Γ.simSound E (f <$> X) = Γ.simSound E X := by
  simp only [simSound, ideal_map, Functor.map_map]
theorem simExt_noted (X : Trier RG V S W P K α) : Γ.simExt E (noted X) = Γ.simExt E X := by
  rw [← Γ.simExt_map E Prod.fst, noted_fst]
theorem simSound_le (X : Trier RG V S W P K α) : Γ.simSound E X ≤ Γ.simExt E (blind X) := by
  rw [simSound, ← watch_lied]; exact pr_mono_leaves E (Γ.lied_failed true _)

/-! ## Extraction in a game hop -/
theorem le_simExt_add (X : Trier RG V S W P K α) {A B : α × Γ.State → Prop}
    (h : Leaves (fun r => ¬ r.2.failed → A r → B r) (Γ.ideal true X)) :
    E.Pr (A <$> Γ.ideal true X) ≤ Γ.simExt E X + E.Pr (B <$> Γ.ideal true X) :=
  pr_le_add_leaves E (leaves_mono h fun r i a => (Classical.em r.2.failed).imp id (i · a))
theorem le_simSound_add (X : Trier RG V S W P K α) {A B : α × Γ.State → Prop}
    (h : Leaves (fun r => ¬ r.2.lied → A r → B r) (Γ.ideal false X)) :
    E.Pr (A <$> Γ.ideal false X) ≤ Γ.simSound E X + E.Pr (B <$> Γ.ideal false X) :=
  pr_le_add_leaves E (leaves_mono h fun r i a => (Classical.em r.2.lied).imp id (i · a))
variable (watch : Bool)
theorem check_good (X : Trier RG V S W P K α) (s : α → S) (π : α → P) :
    Leaves (fun r => ¬ r.2.failed → Γ.Good r.2.simulated (s r.1.1) r.1.2)
      (Γ.ideal watch (X >>= fun a => (a, ·) <$> call (Try.check (s a) (π a)))) := by
  rw [ideal_bind]
  refine Hop.leaves_bind (Hop.leaves_true _) fun r _ => ?_
  simp only [serve_map, serve_call, leaves_map_iff]
  exact leaves_mono (Γ.step watch (.check _ _) r.2) fun u k f => k.2.1 ▸ not_not.1 fun n => f (k.2.2.2.2.2 (.inr n))
theorem checks_good (X : Trier RG V S W P K α) (l : α → List (S × P)) :
    Leaves (fun r => ¬ r.2.failed → List.Forall₂ (fun x => Γ.Good r.2.simulated x.1) (l r.1.1) r.1.2)
      (Γ.ideal watch (X >>= fun a => (a, ·) <$> checks (l a))) := by
  rw [ideal_bind]
  refine Hop.leaves_bind (Hop.leaves_true _) fun r _ => ?_
  simp only [serve_map, leaves_map_iff]
  exact leaves_mono (checks_state watch _ r.2) fun u k f => k.2.1 ▸ not_not.1 fun n => f (k.2.2.2 (.inr n))
/-- Checks anywhere in the program. -/
theorem noted_good (X : Trier RG V S W P K α) :
    Leaves (fun r => ¬ r.2.failed → ∀ e ∈ r.1.2, Γ.Good r.2.simulated e.1.1 e.2) (Γ.ideal watch (noted X)) := by
  rw [ideal_eq, noted, serve_serve_pair, leaves_map_iff]
  refine leaves_serve (Inv := fun u : List ((S × P) × Bool × Option W) × Γ.State =>
    ¬ u.2.failed → ∀ e ∈ u.1, Γ.Good u.2.simulated e.1.1 e.2) (fun c u h => ?_) X (by simp)
  cases c with
  | other g => exact fun _ => h
  | hash z =>
    simp only [notes, serve_map, serve_call, leaves_map_iff]
    exact leaves_mono (Γ.step watch (.hash z) u.2) fun r k => k.2.1 ▸ k.2.2.2.1 ▸ h
  | simulate s =>
    simp only [notes, serve_map, serve_call, leaves_map_iff]
    exact leaves_mono (Γ.step watch (.simulate s) u.2) fun r k f e m =>
      (h (k.2.2.2 ▸ f) e m).mono (k.1 ▸ List.subset_cons_self ..)
  | check s π =>
    simp only [notes, serve_map, serve_call, leaves_map_iff]
    exact leaves_mono (Γ.step watch (.check s π) u.2) fun r k f => k.2.1 ▸ List.forall_mem_cons.2
      ⟨not_not.1 fun n => f (k.2.2.2.2.2 (.inr n)), h fun n => f (k.2.2.2.2.2 (.inl n))⟩
  | guesses => exact h
theorem le_noted (X : Trier RG V S W P K α) (A : α → Prop) : E.Pr ((A ·.1) <$> Γ.ideal true X) ≤ Γ.simExt E X +
    E.Pr ((fun r => A r.1.1 ∧ ∀ e ∈ r.1.2, Γ.Good r.2.simulated e.1.1 e.2) <$> Γ.ideal true (noted X)) := by
  have := Γ.le_simExt_add E (noted X) (A := fun r => A r.1.1) (leaves_mono (Γ.noted_good true X) fun r i f a => And.intro a (i f))
  rw [simExt_noted] at this
  conv_lhs => rw [← noted_fst X, ideal_map, Functor.map_map]
  exact this
/-- After requests for proofs, checks of statements that were not served give witnesses. -/
theorem forget_checks_good (B : Asker RG V S W P α) (l : α × List (S × W) → List (S × P)) :
    Leaves (fun r => ¬ r.2.failed → List.Forall₂ (fun x => Γ.Good (r.1.1.2.map Prod.fst) x.1) (l r.1.1) r.1.2)
      (Γ.ideal watch (Γ.forget B >>= fun a => (a, ·) <$> checks (l a))) := by
  rw [ideal_bind]
  refine Hop.leaves_bind (Γ.forget_state watch B) fun r j => ?_
  simp only [serve_map, leaves_map_iff]
  exact leaves_mono (checks_state watch _ r.2) fun u k f => j.1 ▸ not_not.1 fun n => f (k.2.2.2 (.inr n))
/-- The hop to the adversary that sees an acceptance of a new statement only together with a witness. -/
theorem le_strict (X : Trier RG V S W P K Prop) :
    E.Pr (Prod.fst <$> Γ.ideal true X) ≤ Γ.simExt E X + E.Pr (Prod.fst <$> Γ.ideal true (Γ.strict X)) := by
  refine (Γ.le_simExt_add E X (B := fun r => r.1 ∧ ¬ r.2.failed) (leaves_mono (Hop.leaves_true _) fun _ _ f a => ⟨a, f⟩)).trans
    (add_le_add le_rfl (Prog.Below.pr ?_ E))
  rw [strict, ideal_map, Functor.map_map]
  suffices ∀ t : Γ.State, ((fun r => r.1 ∧ ¬ r.2.failed) <$> X.serve (Γ.idealHost true) t).Below
    ((·.1.1) <$> (X.serve Γ.strictHost t.simulated).serve (Γ.idealHost true) t) from this Γ.first
  induction X with
  | ret a => exact fun t => .pure And.left
  | draw q k ih => exact fun t => .right (sample q) fun b => ih b t
  | ask c k ih =>
    intro t
    show (_ <$> (Γ.idealHost true c t >>= _)).Below (_ <$> Prog.serve _ (Γ.strictHost c t.simulated >>= _) t)
    cases c with
    | check s π =>
      simp only [strictHost, serve_seq, serve_call, _root_.map_bind, bind_map_left]
      refine below_bind_leaves (Γ.step true (.check s π) t) fun r j => ?_
      split
      · exact j.2.1 ▸ ih r.1 r.2
      · rename_i n
        exact below_of_not (leaves_map_iff.2 (leaves_mono (Γ.failed_stays true _ r.2) fun u f a =>
          a.2 (f (j.2.2.2.2.2 (.inr n))))) _
    | simulate s =>
      simp only [strictHost, serve_seq, serve_call, _root_.map_bind, bind_map_left]
      exact below_bind_leaves (Γ.step true (.simulate s) t) fun r j => j.1 ▸ ih r.1 r.2
    | hash z =>
      simp only [strictHost, serve_seq, serve_call, _root_.map_bind, bind_map_left]
      exact below_bind_leaves (Γ.step true (.hash z) t) fun r j => j.2.1 ▸ ih r.1 r.2
    | other g =>
      simp only [strictHost, serve_seq, serve_call, _root_.map_bind, bind_map_left]
      exact below_bind_leaves (Γ.step true (.other g) t) fun r j => (congrArg State.simulated j) ▸ ih r.1 r.2
    | guesses =>
      simp only [strictHost, serve_seq, serve_call, _root_.map_bind, bind_map_left]
      exact below_bind_leaves (Γ.step true .guesses t) fun r j => (congrArg (·.2.simulated) j :) ▸ ih r.1 r.2

variable {Γ} (h0 : ∀ z, Γ.set Γ.start z = none)
include h0
/-- One proof that the real verifier reads: the event, and a witness if it accepts. -/
theorem extract_one (B : World RG V α) (s : α → S) (π : α → P) (A : α × Bool → Prop) :
    E.Pr (A <$> (B >>= fun a => (a, ·) <$> own (Γ.verify (s a) (π a)))) ≤ Γ.ext E ((fun a => (s a, π a)) <$> B) +
      E.Pr ((fun r => A (r.1.1, r.1.2.1) ∧ (r.1.2.1 = true → ∃ w ∈ r.1.2.2, rel (s r.1.1) w)) <$>
        Γ.ideal true (plain B >>= fun a => (a, ·) <$> call (Try.check (s a) (π a)))) := by
  have e : Γ.ext E ((fun a => (s a, π a)) <$> B) = Γ.simExt E (plain B >>= fun a => (a, ·) <$> call (Try.check (s a) (π a))) := by
    rw [← Γ.simExt_map E Prod.snd, ext, plain_map]; simp
  rw [← ideal_plain_check true h0, Functor.map_map, e]
  refine Γ.le_simExt_add E _ ?_
  rw [ideal_bind]
  refine Hop.leaves_bind (plain_kept true B _) fun r j => ?_
  simp only [serve_map, serve_call, leaves_map_iff]
  exact leaves_mono (Γ.step true (.check _ _) r.2) fun u k f a =>
    ⟨a, good_nil.1 (j.2.1 ▸ not_not.1 fun n => f (k.2.2.2.2.2 (.inr n)) :)⟩
/-- A list of proofs that the real verifier reads. -/
theorem extract_list (B : World RG V α) (l : α → List (S × P)) (A : α × List Bool → Prop) :
    E.Pr (A <$> (B >>= fun a => (a, ·) <$> Γ.verdicts (l a))) ≤ Γ.simExt E (plain B >>= fun a => (a, ·) <$> checks (l a)) +
      E.Pr ((fun r => A (r.1.1, r.1.2.map Prod.fst) ∧ List.Forall₂ (fun x => Γ.Good [] x.1) (l r.1.1) r.1.2) <$>
        Γ.ideal true (plain B >>= fun a => (a, ·) <$> checks (l a))) := by
  rw [← ideal_plain_checks true h0, Functor.map_map]
  refine Γ.le_simExt_add E _ ?_
  rw [ideal_bind]
  refine Hop.leaves_bind (plain_kept true B _) fun r j => ?_
  simp only [serve_map, leaves_map_iff]
  exact leaves_mono (checks_state true _ r.2) fun u k f a => ⟨a, (j.2.1 ▸ not_not.1 fun n => f (k.2.2.2 (.inr n)) :)⟩
theorem sound_eq (B : World RG V (S × P)) : Γ.sound E B = Γ.simSound E (plain B >>= fun x => call (Try.check x.1 x.2)) := by
  have e : Γ.sound E B = E.Pr ((fun r => r.2 = true ∧ ¬ ∃ w, rel r.1.1 w) <$> (B >>= fun a => (a, ·) <$> own (Γ.verify a.1 a.2))) := by
    simp [sound]
  rw [e, ← ideal_plain_check false h0 B Prod.fst Prod.snd, simSound]
  simp only [ideal_bind, serve_map, serve_call, _root_.map_bind, Functor.map_map]
  refine congrArg E.Pr (bind_congr_leaves (plain_kept false B _) fun r j =>
    map_congr_leaves (Γ.step false (.check _ _) r.2) fun u k => propext (k.2.2.2.1.trans ?_).symm)
  rw [j.2.1, j.2.2.1]; simp [Fresh, first]
theorem sound_le_ext (B : World RG V (S × P)) : Γ.sound E B ≤ Γ.ext E B := by
  have := extract_one E h0 B Prod.fst Prod.snd fun r => r.2 = true ∧ ¬ ∃ w, rel r.1.1 w
  rw [pr_zero E (p := _ <$> Γ.ideal true _) (Hop.leaves_map _ fun r h => h.1.2 ((h.2 h.1.1).imp fun _ w => w.2))] at this
  simpa [sound] using this
omit h0

/-! ## Zero knowledge -/
variable (Γ)
theorem hit_map (f : α → β) (B : Asker RG V S W P α) : Γ.hit E (f <$> B) = Γ.hit E B := by simp [hit, guessed, forget_map]
theorem ideal_guesses (X : Trier RG V S W P K α) (f : α → List (S × K) → β) : Γ.ideal watch (X >>= fun r => f r <$> call Try.guesses) =
    (fun r => (f r.1 (r.2.asked.flatMap (Γ.guess r.2.sim)), r.2)) <$> Γ.ideal watch X := by
  rw [ideal_bind]; rfl
theorem hit_eq (B : Asker RG V S W P α) : Γ.hit E B = E.Pr ((fun r => ∃ x ∈ r.1.2, ∃ z ∈ r.2.asked,
    (x.1, Γ.secret x.2) ∈ Γ.guess r.2.sim z) <$> Γ.ideal true (Γ.forget B)) := by
  have := Γ.ideal_guesses true (Γ.forget B) fun r l => ∃ x ∈ r.2, (x.1, Γ.secret x.2) ∈ l
  rw [hit, guessed]; simp only [bind_pure_comp]; rw [this]; simp only [Functor.map_map, List.mem_flatMap]
theorem orGuessed_eq (B : Asker RG V S W P Prop) : Prod.fst <$> Γ.ideal true (Γ.orGuessed B) = (fun r => r.1.1 ∨ ∃ x ∈ r.1.2,
    ∃ z ∈ r.2.asked, (x.1, Γ.secret x.2) ∈ Γ.guess r.2.sim z) <$> Γ.ideal true (Γ.forget B) := by
  have := Γ.ideal_guesses true (Γ.forget B) fun r l => r.1 ∨ ∃ x ∈ r.2, (x.1, Γ.secret x.2) ∈ l
  rw [orGuessed]; simp only [bind_pure_comp]; rw [this]; simp only [Functor.map_map, List.mem_flatMap]
theorem forget_watch (B : Asker RG V S W P α) :
    (·.1.1) <$> Γ.ideal watch (Γ.forget B) = (·.1.1) <$> Γ.ideal false (Γ.forget B) := by
  cases watch
  · rfl
  · simpa using congrArg (Prod.fst <$> ·) (Γ.watch_forget B)
theorem hit_zero (h : ∀ u z, Γ.guess u z = []) (B : Asker RG V S W P α) : Γ.hit E B = 0 := by
  rw [hit_eq]; exact pr_zero E (Hop.leaves_map _ fun r => by simp [h])
/-- From real proofs to simulated ones. -/
theorem real_le (B : Asker RG V S W P Prop) :
    E.Pr (Γ.real B) ≤ E.Pr ((·.1.1) <$> Γ.ideal watch (Γ.forget B)) + Γ.slack E B + Γ.hit E B := by
  have := E.pr_le_add_of_imp (Γ.ideal true (Γ.forget B)) (B := (·.1.1)) (fun r _ (a : r.1.1 ∨ ∃ x ∈ r.1.2,
    ∃ z ∈ r.2.asked, (x.1, Γ.secret x.2) ∈ Γ.guess r.2.sim z) => a)
  rw [slack, orGuessed_eq, hit_eq, forget_watch, ← Γ.forget_watch true]; linarith
/-- From simulated proofs to real ones. -/
theorem ideal_le (B : Asker RG V S W P Prop) :
    E.Pr ((·.1.1) <$> Γ.ideal watch (Γ.forget B)) ≤ E.Pr (Γ.real B) + Γ.slack E (Not <$> B) + Γ.hit E B := by
  have := Γ.real_le E watch (Not <$> B)
  have e := E.pr_not ((·.1.1) <$> Γ.ideal watch (Γ.forget B))
  rw [real_map, E.pr_not, hit_map, forget_map, ideal_map, Functor.map_map] at this
  rw [Functor.map_map] at e; linarith
theorem zk_le (B : Asker RG V S W P Prop) : Γ.zk E B ≤ max (Γ.slack E B) (Γ.slack E (Not <$> B)) + Γ.hit E B := by
  have := Γ.real_le E false B
  have := Γ.ideal_le E false B
  have := le_max_left (Γ.slack E B) (Γ.slack E (Not <$> B))
  have := le_max_right (Γ.slack E B) (Γ.slack E (Not <$> B))
  rw [zk, abs_le]; constructor <;> linarith
theorem zk_le_of_no_guess (h : ∀ u z, Γ.guess u z = []) (B : Asker RG V S W P Prop) :
    Γ.zk E B ≤ max (Γ.slack E B) (Γ.slack E (Not <$> B)) := by simpa [Γ.hit_zero E h] using Γ.zk_le E B
theorem slack_le_zk (B : Asker RG V S W P Prop) : Γ.slack E B ≤ Γ.zk E B := by
  have := E.pr_mono_map (Γ.ideal true (Γ.forget B)) (A := (·.1.1)) (B := fun r => r.1.1 ∨ ∃ x ∈ r.1.2,
    ∃ z ∈ r.2.asked, (x.1, Γ.secret x.2) ∈ Γ.guess r.2.sim z) fun r _ => .inl
  rw [slack, orGuessed_eq, zk, ← Γ.forget_watch true]
  exact le_trans (by linarith) (le_abs_self _)
end System
end Vrf.Nizk
