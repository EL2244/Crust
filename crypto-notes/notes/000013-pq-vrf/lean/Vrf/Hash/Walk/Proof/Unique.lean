import Vrf.Hash.Walk.Proof.Fixed
/-! Honest proofs and uniqueness. -/
noncomputable section
namespace Vrf.Hash.Walk
open Classical Common Quantum Vrf.Core
variable {X Msg : Type} (s : Shape)

theorem complete : Complete := fun X Msg s e m => by
  have h (g : X → Node) : fixed g (do let k ← (scheme s e).keygen; (scheme s e).fails true k.1 (k.2, k.2) m ()) True = 0 := by
    have k := sim_oracle e g
    simp only [Scheme.fails, fixed_bind, sample, fixed, PMF.bind_pure,
      show ∀ a b, fixed g _ = _ from sim_key s (Sim.fixed g) k, show ∀ a b c, fixed g _ = _ from sim_eval s (Sim.fixed g) k,
      show ∀ a b c, fixed g _ = _ from sim_prove s (Sim.fixed g) k, PMF.pure_bind, Option.elim, map_eq_bind_pure_comp, Function.comp]
    simp [pure, fixed, fixed_bind, show ∀ a b c, fixed g _ = _ from sim_verify s (Sim.fixed g) k, verify_prove]
  exact ⟨fun g => by rw [Scheme.gapAt, Env.Pr, Env.law_fixed, h]; rfl, tabled_zero (tabled_rom X) h⟩

variable (g : Point s.k (Key s) Msg → Node) (pk : Key s) (m : Msg)
theorem reach_noted (π j) : (reach s (noted g) pk m π j).1 = reachI s g pk m π j :=
  sim_reach s (Sim.value _) (fun _ => rfl) ..
theorem meet_reach {π π' : Proof s} {j} (hb : before (π · |>.1) j = before (π' · |>.1) j) (e : (π j).2.length = (π' j).2.length) :
    Meet g (reach s (noted g) pk m π j) (reach s (noted g) pk m π' j) (π j = π' j) := by
  unfold reach; rw [hb]
  generalize hu : index s (noted g) pk m j _ = u
  have a : Meet g (noted g _ >>= fun y => climb (par (noted g)) 0 u.1 y (π j).2) (noted g _ >>= fun y => climb (par (noted g)) 0 u.1 y (π' j).2) _ :=
    (Meet.bind (Meet.noted (g := g) (.leaf pk.1 (addr s j u.1) (π j).1) (.leaf pk.1 (addr s j u.1) (π' j).1))
    (Meet.climb (pt := fun _ _ l r => Point.parent l r) (fun _ _ _ _ _ _ e => by cases e; exact ⟨rfl, rfl⟩) 0 u.1 _ _ e))
  refine ⟨by simpa using a.1, fun h => ?_⟩
  simp only [Log.bind_snd, Log.map_snd, lastDiff_append rfl, lastDiff_self, Option.or_none]
  exact (a.2 (congrArg Prod.snd h)).imp_right fun b => ⟨b.1, Prod.ext (by injection b.2.1) b.2.2⟩
theorem first_differs {π π' : Proof s} {j} (hj : (List.finRange s.k).find? (fun j => π j ≠ π' j) = some j) :
    π j ≠ π' j ∧ before (π · |>.1) j = before (π' · |>.1) j := by
  refine ⟨by simpa using List.find?_some hj, funext fun a => ?_⟩
  obtain ⟨-, n, hn, e, H⟩ := List.find?_eq_some_iff_getElem.1 hj
  have hn : n = j := by simpa [Fin.ext_iff] using e
  have : π ⟨a, a.2.trans j.2⟩ = π' ⟨a, a.2.trans j.2⟩ := by simpa using H a (hn ▸ a.2)
  exact congrArg Prod.fst this
theorem fits_clash {k h : ℕ} {Pk : Type} (g : Point k Pk Msg → Node) {κ} {T : Top k h κ} {r r'} (f : fits (M := Id) g r κ T = true)
    (f' : fits (M := Id) g r' κ T = true) {j} (idx : (r j).1 = (r' j).1) :
    let l := (fits (noted g) r κ T).2; let l' := (fits (noted g) r' κ T).2
    (∃ u ∈ lastDiff l l', Collides g u ∧ u.1 ∈ l ∧ u.2 ∈ l') ∨ lastDiff l l' = none ∧ (r j).2 = (r' j).2 := by
  cases κ
  · by_cases e : (fun j => (r j).2) = fun j => (r' j).2
    · exact .inr ⟨by simp [fits, lastDiff, e], congrFun e j⟩
    · exact .inl ⟨(.roots _, .roots _), by simp [fits, lastDiff, e],
        ⟨by simpa using e, (of_decide_eq_true f).trans (of_decide_eq_true f').symm⟩, by simp [fits], by simp [fits]⟩
  · exact .inr ⟨rfl, (of_decide_eq_true f j).symm.trans (idx ▸ of_decide_eq_true f' j)⟩

theorem unique : Unique := fun Msg s g pk m π π' ne h h' => by
  have mem (σ : Proof s) (h : verify (M := Id) s g pk m σ ≠ none) : (∀ j, (σ j).2.length = depth s.h s.kind) ∧
      fits (M := Id) g (reachI s g pk m σ) s.kind pk.2 = true ∧ ∀ x, (x ∈ (fits (noted g) (reachI s g pk m σ) s.kind pk.2).2 ∨
        ∃ j, x ∈ (reach s (noted g) pk m σ j).2) → x ∈ (verify s (noted g) pk m σ).2 := by
    rw [verify_eq] at h
    have a := not_not.1 fun a => h (if_neg a)
    refine ⟨a.1, a.2, fun x hx => ?_⟩
    have : (each s.k (reach s (noted g) pk m σ)).1 = reachI s g pk m σ :=
      ((Sim.value _).each fun j => reach_noted s g pk m σ j).trans (each_id _)
    simp only [verify, if_pos a.1, Log.bind_snd, List.mem_append, this]
    exact hx.elim (fun h => .inr (.inl h)) fun ⟨j, h⟩ => .inl (mem_each _ j h)
  obtain ⟨l, f, i⟩ := mem π h; obtain ⟨l', f', i'⟩ := mem π' h'
  obtain ⟨j, hj⟩ : ∃ j, (List.finRange s.k).find? (fun j => π j ≠ π' j) = some j := Option.isSome_iff_exists.1 <| by
    rw [List.find?_isSome]; simpa using Function.ne_iff.1 ne
  obtain ⟨hne, hb⟩ := first_differs s hj
  have M := meet_reach s g pk m hb ((l j).trans (l' j).symm)
  have fin (e : (reachI s g pk m π j).2 = (reachI s g pk m π' j).2) : ∃ u ∈ lastDiff (reach s (noted g) pk m π j).2
      (reach s (noted g) pk m π' j).2, Collides g u ∧ u.1 ∈ (verify s (noted g) pk m π).2 ∧ u.2 ∈ (verify s (noted g) pk m π').2 := by
    obtain ⟨w, a, b, c, d⟩ := M.collides (by
      rw [reach_noted, reach_noted]; exact Prod.ext (congrArg (indexI s g pk m j) hb) e) hne
    exact ⟨w, a, b, i _ (.inr ⟨j, c⟩), i' _ (.inr ⟨j, d⟩)⟩
  simp only [clash, hj, Option.bind_some]
  rcases fits_clash g f f' (j := j) (congrArg (indexI s g pk m j) hb) with ⟨u, a, b, c, d⟩ | ⟨a, b⟩
  · exact ⟨u, by rw [show lastDiff _ _ = some u from a]; rfl, b, i _ (.inl c), i' _ (.inl d)⟩
  · rw [show lastDiff _ _ = none from a]; exact fin b

theorem forks : Forks := fun X Msg s e => by
  intro n
  have adds : Adds (finder s e) All All n := adds_finally fun ((pk, m, π), π') => by
    dsimp only; split
    · next h =>
      have again (σ : Proof s) (hσ : ∀ j, (σ j).2.length = depth s.h s.kind) (o : Option (Fin s.k)) (r) :
          (Cost.state _ _ All).le (do
            o.elim (pure ()) fun j => (fun _ => ()) <$> reach s (logged e) pk m σ j
            fits (logged e) r s.kind pk.2) (2 + depth s.h s.kind + 1) :=
        Cost.bind _ (by
          cases o
          · exact Cost.mono _ (Cost.pure _ _) (Nat.zero_le _)
          · exact Cost.map _ _ (cost_reach s _ (cost_logged e) pk m (hσ _))) fun _ => cost_fits s _ (cost_logged e) _ _
      have one (σ : Proof s) (hσ : ∀ j, (σ j).2.length = depth s.h s.kind) :=
        (Cost.calls _ All).each fun j => cost_reach s _ (H := oracle e) (fun x => calls_call (R := fun _ => Node) All (e x)) pk m (hσ j)
      exact Law.calls_mono (calls_seq (one π fun j => (h j).1) fun _ => calls_seq (one π' fun j => (h j).2) fun _ =>
        calls_compare _ (again π (fun j => (h j).1) _ _) (again π' (fun j => (h j).2) _ _)) (le_of_eq (by simp only [n]; ring))
    · trivial
  have le (E A) (hE : Tabled E All) : (scheme s e).forks E A ≤ collision E (oracle e) ((finder s e).run A ()) := by
    refine tabled_le hE fun g => ?_
    rw [fixed_collision, finder, run_finally, fixed_bind, fixed_bind, PMF.bind_bind]
    refine bind_true_le _ fun ((pk, m, π), π') _ => ?_
    have k := sim_oracle e g
    simp only [fixed_bind, show ∀ a b c, fixed g _ = _ from sim_verify s (Sim.fixed g) k, PMF.pure_bind]
    by_cases w : verify (M := Id) s (fun p => g (e p)) pk m π ≠ none ∧ verify (M := Id) s (fun p => g (e p)) pk m π' ≠ none ∧
      verify (M := Id) s (fun p => g (e p)) pk m π ≠ verify (M := Id) s (fun p => g (e p)) pk m π'
    · obtain ⟨u, hu, c, -⟩ := unique Msg s _ pk m π π' (fun a => w.2.2 (a ▸ rfl)) w.1 w.2.1
      have len (σ) (h : verify (M := Id) s (fun p => g (e p)) pk m σ ≠ none) := by
        rw [verify_eq] at h; exact (not_not.1 fun a => h (if_neg a)).1
      have r (σ) : fixed g _ = _ := (Sim.fixed g).each fun j => sim_reach s _ k pk m σ j
      have again (σ : Proof s) (o : Option (Fin s.k)) (r) : (Sim.logged _ g).rel (do
            o.elim (pure ()) fun j => (fun _ => ()) <$> reach s (logged e) pk m σ j
            fits (logged e) r s.kind pk.2) (do
            o.elim (pure ()) fun j => (fun _ => ()) <$> reach s (noted fun p => g (e p)) pk m σ j
            fits (noted fun p => g (e p)) r s.kind pk.2) :=
        Sim.bind _ (by
          cases o
          · exact Sim.pure _ _
          · exact Sim.map _ _ (sim_reach s _ (sim_logged e g) _ _ _ _)) fun _ => sim_fits s _ (sim_logged e g) _ _
      rw [if_pos fun j => ⟨len _ w.1 j, len _ w.2.1 j⟩]
      simp only [fixed_bind, r, PMF.pure_bind, each_id, fixed_compare _ (again _ _ _) (again _ _ _)]
      refine pure_true_le fun _ => ?_
      convert c
      rw [clash] at hu
      cases ho : (List.finRange s.k).find? fun j => π j ≠ π' j with
      | none => simp only [ho] at hu; simpa [Option.elim] using congrArg (·.getD (.parent 0 0, .parent 0 0)) hu
      | some j =>
        have hl := (meet_reach s (fun p => g (e p)) pk m (π := π) (π' := π') (j := j) (first_differs s ho).2 ((len _ w.1 j).trans (len _ w.2.1 j).symm)).1
        simp only [ho] at hu
        simpa [Option.elim, lastDiff_append hl] using congrArg (·.getD (.parent 0 0, .parent 0 0)) hu
    · exact (pure_true_le (b := False) w).trans (by simp [PMF.pure_apply])
  exact ⟨adds, rare_of e (fun A => le _ A (tabled_rom X)) adds, le⟩
end Vrf.Hash.Walk
