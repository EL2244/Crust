import Vrf.Vole.Proof.Hide.Jobs
/-! # What holds at the end of every simulated game -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Shape Function
open scoped ENNReal
section General
variable {Z α β : Type} {V : Z → Type} {g : (z : Z) → V z} {D : Z → Prop}
/-- On the tables g, the program calls only points in D. -/
def Along (g : (z : Z) → V z) (D : Z → Prop) : Prog Z V α → Prop
  | .ret _ => True
  | .draw p k => Along g D (k p.support_nonempty.some)
  | .ask z k => D z ∧ Along g D (k (g z))
theorem Only.along {p : Prog Z V α} (h : Only D p) : Along g D p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih _ (h _)
  | ask z k ih => exact ⟨h.1, ih _ (h.2 _)⟩
theorem Along.bind {p : Prog Z V α} {f : α → Prog Z V β} (h : Along g D p) (h' : Along g D (f (val g p))) : Along g D (p >>= f) := by
  induction p with
  | ret a => exact h'
  | draw l k ih => exact ih _ h h'
  | ask z k ih => exact ⟨h.1, ih _ h.2 h'⟩
theorem Along.log {p : Prog Z V α} (h : Along g D p) (L) : ∀ y ∈ (val g (Nizk.record p L)).2, y ∈ L ∨ D y.1 := by
  induction p generalizing L with
  | ret a => exact fun y hy => .inl hy
  | draw l k ih => exact ih _ h L
  | ask z k ih => exact fun y hy => (ih _ h.2 _ y hy).elim (fun e => (List.mem_cons.1 e).elim (fun e => .inr (e ▸ h.1)) .inl) .inr
theorem Only.log {p : Prog Z V α} (h : Only D p) (L) : Leaves (fun r => ∀ y ∈ r.2, y ∈ L ∨ D y.1) (Nizk.record p L) := by
  induction p generalizing L with
  | ret a => exact fun y hy => .inl hy
  | draw l k ih => exact fun b => ih b (h b) L
  | ask z k ih =>
    exact fun v => Nizk.leaves_mono (ih v (h.2 v) _) fun r a y hy =>
      (a y hy).elim (fun e => (List.mem_cons.1 e).elim (fun e => .inr (e ▸ h.1)) .inl) .inr
/-- A property with budgets that each step keeps holds at the end. -/
theorem invariant {G S W P K : Type} {RG : G → Type} {rel : S → W → Prop} (Γ : Nizk.System rel V P K) (ν : (z : Z) → PMF (V z))
    {I : ℕ → ℕ → List (S × W) → Γ.State → Prop}
    (hash : ∀ q n L t T z, I (q + 1) n L t → ∀ r ∈ (lawWith (ro ν) (Γ.query true z t) T).support, I q n L r.1.2)
    (prove : ∀ q n L t T s w, I q (n + 1) L t → Γ.Admits L s w →
      ∀ r ∈ (lawWith (ro ν) (Nizk.record (Γ.simulate s t.sim) t.log) T).support, I q n ((s, w) :: L) (Γ.afterSim t s r.1))
    (less : ∀ q n L t, I q (n + 1) L t → I q n L t) (E : Env G RG) (B : Nizk.Asker RG V S W P α) {q n} (hB : B.Fits q n)
    (h0 : I q n [] ⟨Γ.start, [], [], [], False, False⟩) :
    ∀ r ∈ ((Nizk.rom E ν).law (Γ.ideal true (Γ.forget B))).support, ∃ q n, I q n r.1.2 r.2 := by
  have step {β : Type} (p : PMF β) (a : Prop) (b : β → Prop) (h : a → ∀ r ∈ p.support, b r) : mean p (fun r => ind (¬ b r)) ≤ ind (¬ a) :=
    mean_le _ fun r hr => ind_mono fun n c => n (h c r hr)
  have := Γ.potential ν 0 q (Inv := fun _ _ _ => True) (f := fun L t => ind (¬ ∃ q n, I q n L t))
    (Ψ := fun q n L t _ => ind (¬ I q n L t)) (fun q n L t T z _ _ => step _ _ _ (hash q n L t T z))
    (fun q n L t T s w _ _ a => step _ _ _ fun h => prove q n L t T s w h a) (fun _ _ _ _ _ _ _ => Hop.leaves_true _)
    (fun _ _ _ _ => trivial) (fun q n L t _ => ind_mono fun a b => a (less q n L t b))
    (fun q n _ _ _ _ _ => ind_mono fun a b => a ⟨q, n, b⟩) E B hB (by simp) trivial
  rw [ind_neg (not_not.2 h0), nonpos_iff_eq_zero, mean_ind_eq_zero] at this
  exact fun r hr => not_not.1 (this r hr)
end General
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)}
/-- The salt of a point in the trees, of a label or of coins. -/
def Pt.saltOf : Pt R X → Option X.Salt
  | .coins _ σ _ | .node σ .. | .leaf σ .. | .label σ .. => some σ
  | _ => none
namespace Setup
variable {ζ : Ending X} {A : Setup R X ζ}
theorem hid_salt {j : A.Job} {u z} (h : j.hid u z) : z.saltOf = some j.m.σ := by
  rcases h with ⟨-, rfl⟩ | (e | ⟨_, rfl⟩) | ⟨_, _, rfl⟩
  · rfl
  · obtain ⟨_, _, rfl, -⟩ := A.Y.nodes_at _ _ _ _ _ _ e; rfl
  · rfl
  · rfl
/-- The salt σ belongs to the statement s and the sent part a. -/
def Salted (s : A.St) (a : X.Sent) (σ : X.Salt) (log : Lg R X) : Prop :=
  match A.sa with | .hashed => ⟨.salt (A.U.st s) a, σ⟩ ∈ log | .direct e => σ = e (A.U.st s, a) | .bare e => σ = e a
theorem Salted.mono {s : A.St} {a σ} {log log' : Lg R X} (h : Salted s a σ log) (e : log ⊆ log') : Salted s a σ log' := by
  unfold Salted at *; split at h; exacts [e h, h, h]
theorem salt_leaves (s : A.St) (a log) : Leaves (fun r => Salted s a r.1 r.2) (Nizk.record (A.O.salt (A.U.st s) a) log) := by
  obtain ⟨T', e, sa, co, sh, op, pa, Y, St, W, K, U, x, a, t⟩ := A
  cases sa
  exacts [fun _ => List.mem_cons_self, rfl, rfl]
theorem nonce_leaves (log : Lg R X) : Leaves (fun r => r.2 = log ∧ ∀ a, A.co = .derived a → r.1 = a) (Nizk.record A.O.nonce log) := by
  obtain ⟨T', e, sa, co, sh, op, pa, Y, St, W, K, U, x, a, t⟩ := A
  cases co
  exacts [⟨rfl, fun _ e => by cases e; rfl⟩, ⟨rfl, nofun⟩, fun _ => ⟨rfl, nofun⟩]
/-- The points that the simulator calls after its salt. -/
def opens (σ : X.Salt) (c : S.Chal) (lab : S.E → Bits S.Label) (z : Pt R X) : Prop := z.saltOf = none ∨
  (∃ p s, z = .node σ p s ∧ ¬ A.Y.onPath c p) ∨ (∃ i j s, z = .leaf σ i j s ∧ j ≠ part c i) ∨ ∃ t k, z = .label σ t k (lab k)
theorem only_rounds_plain (k a h l) : Only (·.saltOf = none) ((digests R X).rounds k a h l) := by
  induction k generalizing h l with
  | zero => trivial
  | succ k ih => exact only_bind (only_call rfl) fun _ => only_bind (only_call rfl) fun _ => ih ..
theorem along_body {g : Tables R X} {s : A.St} {sent σ plan i c o d f} (r : Ran g s sent σ plan i c o d f) :
    Along g (opens (A := A) σ c f.2.2.2.lab) (body s sent σ plan i c o d) := by
  have grow := (A.Y.regrow_only σ c o).mono (B := opens (A := A) σ c f.2.2.2.lab) fun _ h => .inr (.inl h)
  have tapes (y : S.Leaves S.Seed) (hid : Fin S.τ → S.Com) : Only (opens (A := A) σ c f.2.2.2.lab) (allD fun z : Σ i, Idx (S.n i) =>
      if z.2 = part c z.1 then pure (hid z.1, 0, 0) else A.O.leaf σ z.1 z.2 (y z.1 z.2)) :=
    only_allD fun _ => only_ite (fun _ => trivial) fun h => only_call (.inr (.inr (.inl ⟨_, _, _, rfl, h⟩)))
  obtain ⟨_, _, _, hv⟩ := Ops.looks (O := A.O) g (said s) σ c f.2.2.1 d
  rw [r.view] at hv
  refine grow.along.bind ?_
  rw [r.seeds]
  refine Along.bind ((tapes ..).along.bind (Only.along (only_bind (only_all fun k => only_call ?_) fun _ =>
    only_bind (only_call (.inl rfl)) fun _ => only_bind (only_call (.inl rfl)) fun _ => only_bind (only_call (.inl rfl)) fun _ =>
    only_bind (ζ.only_rounds (fun _ _ => .inl rfl) (fun _ _ _ => .inl rfl) ..) fun _ => only_bind (ζ.only_chi (.inl rfl)) fun _ =>
    only_bind (ζ.only_third (.inl rfl)) fun _ => trivial))) (Only.along (only_bind ?_ fun _ => trivial))
  · refine .inr (.inr (.inr ⟨X.tag fun i j => (f.2.2.2.t i j).1, k, ?_⟩))
    rw [hv.lab, hv.t]; simp only [val_allD, val_ite, val_pure]
  · have hc : (A.O.shown d (val g (A.O.look (said s) σ c f.2.2.1 d)) sent i o).later.c = c := later_c _ rfl i
    show Only _ (A.O.labels σ _)
    unfold Ops.labels
    rw [hc]
    refine only_bind grow fun y => ?_
    rcases y with _ | y
    · trivial
    · exact only_bind (tapes ..) fun _ => trivial
theorem opens_not_hid {j : A.Job} {u z} (hc : Nonempty S.E → S.cut (A.x j.s j.w) ≠ 0)
    (h : opens (A := A) j.m.σ j.m.π.later.c j.m.note z) : z.saltOf = none ∨ z.saltOf = some j.m.σ ∧ ¬ j.hid u z := by
  refine h.imp_right fun h => ⟨by rcases h with ⟨_, _, rfl, -⟩ | ⟨_, _, _, rfl, -⟩ | ⟨_, _, rfl⟩ <;> rfl, fun e => ?_⟩
  rcases e with ⟨-, rfl⟩ | (e | ⟨_, rfl⟩) | ⟨_, k, rfl⟩
  · rcases h with ⟨_, _, e, -⟩ | ⟨_, _, _, e, -⟩ | ⟨_, _, e⟩ <;> cases e
  · obtain ⟨_, _, rfl, p⟩ := A.Y.nodes_at _ _ _ _ _ _ e
    rcases h with ⟨_, _, e, n⟩ | ⟨_, _, _, e, -⟩ | ⟨_, _, e⟩ <;> cases e
    exact n p
  · rcases h with ⟨_, _, e, -⟩ | ⟨_, _, _, e, n⟩ | ⟨_, _, e⟩ <;> cases e
    exact n rfl
  · rcases h with ⟨_, _, e, -⟩ | ⟨_, _, _, e, -⟩ | ⟨_, _, e⟩
    · cases e
    · cases e
    · injection e with _ _ e e'
      subst e
      exact hc ⟨k⟩ (by simpa using e')
/-- One new simulated proof. -/
theorem fresh_step {s : A.St} {log T r} (hr : r ∈ (lawWith (ro Pt.law) (Nizk.record (A.fresh s) log) T).support) :
    log ⊆ r.1.2 ∧ ∀ m ∈ r.1.1, Salted s m.π.sent m.σ r.1.2 ∧ (∀ a, A.co = .derived a → m.π.sent = a) ∧
      ∀ y ∈ r.1.2, y ∈ log ∨ opens (A := A) m.σ m.π.later.c m.note y.1 := by
  refine ⟨lawWith_leaves (record_grows _ _) _ r hr, fun m hm => ?_⟩
  have same := ((fake_same s).symm.trans (fake_tail s)).serve (fun z L => (fun v => (v, (⟨z, v⟩ :: L : Lg R X))) <$> call z) log
  obtain ⟨g, e⟩ := exists_extends Pt.law r.2
  have h := (mem_fixed_of_ro Pt.law hr e).2
  rw [Nizk.record, same.fixed_eq, serve_map, fixed_map] at h
  obtain ⟨b, h, eb⟩ := (PMF.mem_support_map_iff ..).1 h
  change b ∈ (fixed g (Nizk.record _ log)).support at h
  rw [record_bind] at h
  obtain ⟨a, ha, h⟩ := (mem_fixed_bind g).1 h
  obtain ⟨e1, e2⟩ := Math.fixed_leaves g (nonce_leaves log) a ha
  erw [record_bind] at h
  obtain ⟨σ, hσ, h⟩ := (mem_fixed_bind g).1 h
  have s1 := Math.fixed_leaves g (salt_leaves s a.1 a.2) σ hσ
  have s2 := Math.fixed_leaves g ((only_salt (D := (·.saltOf = none)) (fun _ _ => rfl) _ a.1).log a.2) σ hσ
  erw [tail, record_bind] at h
  obtain ⟨plan, hp, h⟩ := (mem_fixed_bind g).1 h
  have keep {β : Type} (l : PMF β) (L : Lg R X) : Leaves (·.2 = L) (Nizk.record (sample l) L) := fun _ => rfl
  rw [Math.fixed_leaves g (keep _ _) plan hp] at h
  obtain ⟨f, hf, rfl⟩ : ∃ f, b.1 = some f ∧ f.1 = m := by
    rw [← eb] at hm; exact Option.map_eq_some_iff.1 hm
  rcases ef : A.F.found plan.1 with _ | ⟨i, c⟩ <;> rw [ef] at h
  · rw [(mem_fixed_val g (noDraw_record (noDraw_pure _) _)).1 h] at hf; cases hf
  simp only [record_bind] at h
  obtain ⟨o, ho, h⟩ := (mem_fixed_bind g).1 h
  rw [Math.fixed_leaves g (keep _ _) o ho] at h
  obtain ⟨d, hd, h⟩ := (mem_fixed_bind g).1 h
  rw [Math.fixed_leaves g (keep _ _) d hd] at h
  have v := (mem_fixed_val g (noDraw_record (noDraw_body ..) _)).1 h
  have q := ran ((val_record g _ σ.2).symm.trans ((congrArg Prod.fst v).symm.trans hf))
  have sub : σ.2 ⊆ b.2 := v ▸ val_leaves g (record_grows _ _)
  have el : r.1.2 = b.2 := by rw [← eb]
  have hc := q.chal
  have hn : f.1.note = f.2.2.2.lab := by rw [q.eq]
  have hs : f.1.σ = σ.1 := by rw [q.eq]
  have ht : f.1.π.sent = a.1 := by rw [q.eq]; rfl
  rw [el, hc, hn, hs, ht]
  refine ⟨s1.mono sub, e2, fun y hy => ?_⟩
  rcases (along_body q).log σ.2 y (v ▸ hy) with h | h
  · exact (s2 y h).imp (e1 ▸ id) .inl
  · exact .inr h

/-- What holds with room for q further queries and n further proofs, out of Q and N. -/
structure Tidy (Q N q n : ℕ) (r : A.End) : Prop where
  made : r.sim.length + n ≤ N
  asked : r.2.asked.length + q ≤ Q
  align : (firsts r.1).map Prod.fst = r.sim.map Prod.fst
  rel : ∀ x ∈ r.1, A.U.rel x.1 x.2
  salted : ∀ y ∈ r.sim, ∀ m ∈ y.2, Salted y.1 m.π.sent m.σ r.2.log ∧ ∀ a, A.co = .derived a → m.π.sent = a
  apart : A.co.once → r.sim.Pairwise fun y y' => A.U.st y.1 ≠ A.U.st y'.1
  calls : ∀ z ∈ r.2.log, (∃ y ∈ r.2.asked, y.1 = z.1) ∨ z.1.saltOf = none ∨ stuck r ∨
    ∃ j ∈ r.jobs, z.1.saltOf = some j.m.σ ∧ ∀ u, ¬ j.hid u z.1
theorem Tidy.less {Q N q n r} (h : Tidy (A := A) Q N q n r) : Tidy Q N 0 0 r :=
  { h with made := by have := h.made; omega, asked := by have := h.asked; omega }
theorem tidy (hU : A.U.Direct A.x A.a) {G α : Type} {RG : G → Type} (E : Env G RG) (B : Nizk.Asker RG Pt.Ans A.St A.W (Proof A.O) α)
    {q n} (hB : B.Fits q n) : ∀ r ∈ ((Nizk.rom E Pt.law).law (A.Γ.ideal true (A.Γ.forget B))).support, Tidy q n 0 0 (r.1.2, r.2) := by
  refine fun r hr => (invariant A.Γ Pt.law (I := fun a b L t => Tidy q n a b (L, t)) (fun a b L t T z h r hr => ?_)
    (fun a b L t T s w h ad r hr => ?_) (fun a b L t h => { h with made := by have := h.made; omega }) E B hB
    ⟨by simp [End.sim, Setup.Γ, Ops.system], by simp, rfl, nofun, nofun, fun _ => .nil, nofun⟩ r hr).elim fun _ h => h.elim fun _ h => h.less
  · unfold Nizk.System.query at hr
    rcases e : A.Γ.set t.sim z with _ | v <;> rw [e] at hr
    · obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hr
      refine { h with asked := by have := h.asked; simp at *; omega, salted := fun y hy m hm => ?_, calls := fun x hx => ?_ }
      · exact (h.salted y hy m hm).imp_left (·.mono (List.subset_cons_self ..))
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact .inl ⟨_, List.mem_cons_self, rfl⟩
        · exact (h.calls x hx).imp_left fun ⟨v, a, b⟩ => ⟨v, List.mem_cons_of_mem _ a, b⟩
    · rw [mem_lawWith_pure.1 hr]
      exact { h with asked := by have := h.asked; simp at *; omega
                     calls := fun x hx => (h.calls x hx).imp_left fun ⟨v, a, b⟩ => ⟨v, List.mem_cons_of_mem _ a, b⟩ }
  have rel : ∀ x ∈ (s, w) :: L, A.U.rel x.1 x.2 := List.forall_mem_cons.2 ⟨ad.1, h.rel⟩
  rcases simulate_same hU s t.sim with ⟨y, hy, o, e⟩ | ⟨no, e⟩
  · rw [show A.Γ.simulate s t.sim = _ from e] at hr
    obtain rfl := mem_lawWith_pure.1 hr
    have f : firsts ((s, w) :: L) = firsts L := by
      obtain ⟨x, hx, e⟩ := List.mem_map.1 (h.align ▸ List.mem_map_of_mem (f := Prod.fst) hy)
      exact if_pos ⟨o.1, x, firsts_sub hx, by rw [e]; exact o.2⟩
    exact ⟨by have := h.made; exact le_trans (Nat.le_succ _) this, h.asked, f ▸ h.align, rel, h.salted, h.apart, fun z hz => by
      have := h.calls z hz; unfold End.jobs at *; rw [f]; exact this⟩
  · have := e.serve (fun z L => (fun v => (v, (⟨z, v⟩ :: L : Lg R X))) <$> call z) t.log _ (ro Pt.law) T
    erw [this, serve_map] at hr
    obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hr
    obtain ⟨sub, new⟩ := fresh_step hx
    have f : firsts ((s, w) :: L) = (s, w) :: firsts L := if_neg fun ⟨o, y, hy, e⟩ => by
      obtain ⟨y', hy', e'⟩ := firsts_meet hy
      obtain ⟨z, hz, e''⟩ := List.mem_map.1 (h.align.symm ▸ List.mem_map_of_mem (f := Prod.fst) hy')
      exact no z hz ⟨o, by rw [e'', e', e]⟩
    refine ⟨by have := h.made; exact le_of_eq_of_le (Nat.succ_add_eq_add_succ ..) this, h.asked,
      by rw [f]; exact congrArg (s :: ·) h.align, rel, fun y hy m hm => ?_,
      fun o => List.pairwise_cons.2 ⟨fun y hy e => no y hy ⟨o, e.symm⟩, h.apart o⟩, fun z hz => ?_⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨(new m hm).1, (new m hm).2.1⟩
      · exact (h.salted y hy m hm).imp_left (·.mono sub)
    · rcases Option.eq_none_or_eq_some x.1.1 with em | ⟨m, em⟩
      · exact .inr (.inr (.inl ⟨_, List.mem_cons_self, em⟩))
      have js : End.jobs ((s, w) :: L, A.Γ.afterSim t s ((x.1.1.map (·.π), (s, x.1.1) :: t.sim), x.1.2)) =
          ⟨s, w, m, (End.sim (L, t)).length⟩ :: End.jobs (L, t) := by
        unfold End.jobs; rw [f]; simp only [End.sim, Nizk.System.afterSim, em]; rfl
      rcases (new m em).2.2 z hz with o | o
      · refine (h.calls z o).imp_right (Or.imp_right (Or.imp (fun ⟨y, a, b⟩ => ⟨y, List.mem_cons_of_mem _ a, b⟩) fun ⟨j, a, b⟩ => ?_))
        exact ⟨j, js ▸ List.mem_cons_of_mem _ a, b⟩
      · by_cases c : z.1.saltOf = none
        · exact .inr (.inl c)
        have := fun u => (opens_not_hid (j := ⟨s, w, m, (End.sim (L, t)).length⟩) (u := u) (hU.cut s w ad.1) o).resolve_left c
        exact .inr (.inr (.inr ⟨_, js ▸ List.mem_cons_self, (this (Classical.arbitrary _)).1, fun u => (this u).2⟩))
end Setup
end Vrf.Vole
