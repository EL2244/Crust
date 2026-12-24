import Vrf.Vole.Proof.Hide.CountClash
import Vrf.Vole.Proof.Hide.Lazy
import Vrf.Vole.Proof.Hide.Spread
/-! # One simulated proof meets older points rarely -/
noncomputable section
namespace Vrf.Vole
open Classical Common Fintype Gadget Shape Function
open scoped ENNReal
section General
variable {Z α : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
/-- A run that draws nothing comes out the same on each table that holds its entries. -/
theorem ro_replay {p : Prog Z V α} (h : NoDraw p) {T T' : Tab V} {r : α × Tab V} (hr : r ∈ (lawWith (ro ν) p T).support)
    (e : ∀ z v, r.2 z = some v → T' z = some v) : lawWith (ro ν) p T' = .pure (r.1, T') := by
  induction p generalizing T with
  | ret a => rw [mem_lawWith_pure.1 hr]; rfl
  | draw p k ih => exact h.elim
  | ask z k ih =>
    obtain ⟨b, hb, m⟩ := (PMF.mem_support_bind_iff ..).1 hr
    rw [lawWith, ro_some ν (e z b.1 (ro_grows ν m (by rw [(mem_ro ν hb).1, update_self]))), PMF.pure_bind]
    exact ih _ (h _) m
theorem ro_ne {p : Prog Z V α} {T : Tab V} {r : α × Tab V} (hr : r ∈ (lawWith (ro ν) p T).support) {z} (h : T z ≠ none) :
    r.2 z ≠ none := by obtain ⟨v, e⟩ := Option.ne_none_iff_exists'.1 h; rw [ro_grows ν hr e]; simp
theorem Only.new {A : Z → Prop} {p : Prog Z V α} (h : Only A p) {T : Tab V} {r : α × Tab V} (hr : r ∈ (lawWith (ro ν) p T).support)
    {z} (a : r.2 z ≠ none) (b : T z = none) : A z := by_contra fun n => a ((h.keeps ν hr n).trans b)
end General
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)}
def Pt.salted : Pt R X → Option X.Salt | .node σ .. | .leaf σ .. | .label σ .. => some σ | _ => none
/-- The same point, but for the tag of a label. -/
def Pt.alike (z z' : Pt R X) : Prop := z = z' ∨ ∃ σ t t' k l, z = .label σ t k l ∧ z' = .label σ t' k l
namespace Setup
variable {ζ : Ending X} {A : Setup R X ζ}
/-- The hidden points other than the coins. -/
def Job.dark (j : A.Job) (u : A.Y.Rest) (z : Pt R X) : Prop := A.Y.inTree j.m.σ (A.x j.s j.w) j.m.π.later.c j.m.π.opening u z ∨
  ∃ t k, z = .label j.m.σ t k (j.m.note k + S.cut (A.x j.s j.w))
theorem inTree_kind {σ w c o u z} (h : A.Y.inTree σ w c o u z) :
    (∃ p s, z = .node σ p s ∧ A.Y.onPath c p) ∨ ∃ i s, z = .leaf σ i (part c i) s :=
  h.imp (A.Y.nodes_at _ _ _ _ _ _) fun ⟨i, e⟩ => ⟨i, _, e⟩
theorem Job.dark_salt {j : A.Job} {u z} (h : j.dark u z) : z.salted = some j.m.σ := by
  rcases h with h | ⟨_, _, rfl⟩
  · rcases inTree_kind h with ⟨_, _, rfl, -⟩ | ⟨_, _, rfl⟩ <;> rfl
  · rfl
variable (σ : X.Salt) (c : S.Chal) (o : A.T.Open) (d : S.Draws)
def probe : Run X R (S.Leaves S.Seed × S.Tapes) :=
  A.T.regrow σ c o >>= fun s => (s.getD default, ·) <$> A.O.opened σ c (s.getD default) d.2.2.1
def labelsOf (r : S.Leaves S.Seed × S.Tapes) := label (corrected (rows r.1 r.2 c) d.1 c)
theorem only_probe : Only (fun z => (∃ p s, z = .node σ p s ∧ ¬ A.Y.onPath c p) ∨ ∃ i j s, j ≠ part c i ∧ z = .leaf σ i j s)
    (probe σ c o d) := only_bind ((A.Y.regrow_only ..).mono fun _ => .inl) fun _ => only_map _ <| only_map _ <|
  only_allD fun _ => only_ite (fun _ => trivial) fun n => only_call (.inr ⟨_, _, _, n, rfl⟩)
theorem noDraw_probe : NoDraw (probe σ c o d) := noDraw_bind (A.Y.plain σ (Classical.arbitrary _) 0 c o).2.2 fun _ =>
  noDraw_map _ (noDraw_map _ (noDraw_allD fun _ => noDraw_ite trivial (noDraw_call _)))
variable (s : A.St) (sent : X.Sent) (plan : A.F.Plan) (i : Fin A.O.C.counters)
/-- The simulator after its draws. -/
def drawn : Run X R (Option (A.O.Made A.F)) := do
  let some r ← A.O.T.regrow σ c o | pure none
  let v ← A.O.look (A.U.st s, A.a s) σ c r d
  pure (some ⟨σ, A.O.shown d v sent i o, ← A.F.note σ (A.O.shown d v sent i o), v.h, plan⟩)
/-- The simulator from its tapes to its last digest. -/
def chainOn (y : S.Leaves S.Seed × S.Tapes) : Run X R A.O.Seen := do
  let say := (A.a s).2 d.2.2.2.2.2
  let r := corrected (rows y.1 y.2 c) d.1 c
  let z ← all fun e => A.O.hash σ (fun i j => (y.2 i j).1) e (label r e)
  let q := tags r fun e => z e + form e c • d.2.1 e
  let h ← A.O.C.first (A.U.st s) σ (fun i j => (y.2 i j).1, d.1, d.2.1) (A.a s).1
  let (M, c₁) ← A.O.C.one h
  let h ← A.O.C.second h d.2.2.2.1 (R.beta (A.U.st s) (A.a s).1 M d.2.2.2.1 q (S.lift c)) (say [c₁])
  let (h, l) ← A.O.C.rounds R.more (fun _ => say) h [(c₁, say [c₁])]
  let χ ← A.O.C.chi h
  let h ← A.O.C.third h d.2.2.2.2.1 (Rel.const (R.batch (A.U.st s) (A.a s).1 l χ) d.2.2.2.2.1 q (S.lift c))
  pure ⟨y.2, label r, z, q, M, l, χ, h, fun i =>
    ⟨(A.a s).1, d.2.2.2.1, say [c₁], fun r => say ((l.map Prod.fst).drop (R.more - 1 - r)), d.2.2.2.2.1, c, i⟩⟩
theorem only_chainOn (r) : Only (fun z => z.salted = none ∨ ∃ t e, z = .label σ t e (labelsOf c d r e)) (chainOn σ c d s r) :=
  only_bind (only_all fun _ => only_call (.inr ⟨_, _, rfl⟩)) fun _ => only_bind (only_call (.inl rfl)) fun _ =>
    only_bind (only_call (.inl rfl)) fun _ => only_bind (only_call (.inl rfl)) fun _ =>
    only_bind (ζ.only_rounds (fun _ _ => .inl rfl) (fun _ _ _ => .inl rfl) ..) fun _ => only_bind (ζ.only_chi (.inl rfl)) fun _ =>
    only_bind (ζ.only_third (.inl rfl)) fun _ => trivial
theorem leaves_chainOn (r) : Leaves (fun v => (v.later i).c = c) (chainOn σ c d s r) := by
  iterate 7 refine Hop.leaves_bind (Hop.leaves_true _) fun _ _ => ?_
  exact rfl
variable {σ c o} (hc : A.short c) (ho : o ∈ (A.opening c).support)
include hc ho
theorem drawn_eq : drawn σ c o d s sent plan i = probe σ c o d >>= fun r => chainOn σ c d s r >>= fun v =>
    (fun n => some ⟨σ, A.O.shown d v sent i o, n, v.h, plan⟩) <$> A.F.note σ (A.O.shown d v sent i o) := by
  obtain ⟨fix, garbled, hidden, α, a, pads⟩ := d
  rw [probe, LawfulMonad.bind_assoc]
  refine Nizk.bind_congr_leaves (A.Y.regrows σ c hc o ho) fun y hy => ?_
  obtain _ | y := y
  · cases hy
  simp only [Ops.look, Ops.opened, chainOn, Option.getD_some, LawfulMonad.bind_assoc, bind_map_left, Functor.map_map]
  rfl
theorem note_eq {v : A.O.Seen} (hv : (v.later i).c = c) :
    A.F.note σ (A.O.shown d v sent i o) = labelsOf c d <$> probe σ c o d := by
  subst hv
  rw [probe, _root_.map_bind]
  refine Nizk.bind_congr_leaves (A.Y.regrows σ _ hc o ho) fun y hy => ?_
  obtain _ | y := y
  · cases hy
  simp only [Ops.opened, Option.getD_some, Functor.map_map]
  rfl
/-- What a run after the draws leaves: its proof, and as new salted points the verifier's labels alone. -/
theorem after_probe {T r r'} (hr : r ∈ (lawWith (ro Pt.law) (probe (A := A) σ c o d) T).support)
    (hr' : r' ∈ (lawWith (ro Pt.law) (chainOn σ c d s r.1 >>= fun v => (fun n => some (⟨σ, A.O.shown d v sent i o, n, v.h, plan⟩ :
      A.O.Made A.F)) <$> A.F.note σ (A.O.shown d v sent i o)) r.2).support) :
    (∃ m, r'.1 = some m ∧ m.σ = σ ∧ m.π.later.c = c ∧ m.π.opening = o ∧ m.note = labelsOf c d r.1) ∧
      ∀ z, r'.2 z ≠ none → r.2 z = none → z.salted = none ∨ ∃ t e, z = .label σ t e (labelsOf c d r.1 e) := by
  obtain ⟨v, hv, h⟩ := mem_lawWith_seq.1 hr'
  have e := lawWith_leaves (leaves_chainOn σ c d s i r.1) _ v hv
  obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 h
  rw [note_eq d sent i hc ho e] at hy
  obtain ⟨y', hy', rfl⟩ := mem_lawWith_map.1 hy
  rw [ro_replay _ (noDraw_probe σ c o d) hr fun z x => ro_grows _ hv] at hy'
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hy'
  exact ⟨⟨_, rfl, rfl, e, rfl, rfl⟩, fun z => (only_chainOn σ c d s r.1).new _ hv⟩
omit hc ho
variable {s} {w : A.W} (k : ℕ) {T : Tab (Pt.Ans (R := R) (X := X))} {B : Pt R X → Prop} {Old : Finset (Pt R X)}
/-- A point of B is called for the first time, or a hidden point of the new proof is in the table or in B. -/
def Fresh (s : A.St) (w : A.W) (k : ℕ) (T : Tab (Pt.Ans (R := R) (X := X))) (B : Pt R X → Prop) (u : A.Y.Rest)
    (r : Option (A.O.Made A.F) × Tab (Pt.Ans (R := R) (X := X))) : Prop :=
  ∃ z, (B z ∧ r.2 z ≠ none ∧ T z = none) ∨ ∃ m ∈ r.1, (Job.mk s w m k).dark u z ∧ (r.2 z ≠ none ∨ B z)
include hc ho in
theorem drawn_fresh (cut : Nonempty S.E → S.cut (A.x s w) ≠ 0) (hT : ∀ z, T z ≠ none → z.salted ≠ none → z ∈ Old)
    (hB : ∀ z, B z → z.salted ≠ none ∧ ∃ z' ∈ Old, z.alike z') (u) :
    mean (lawWith (ro Pt.law) (drawn σ c o d s sent plan i) T) (fun r => ind (Fresh s w k T B u r)) ≤
      ∑ z ∈ Old, ind (z.salted = some σ) * mean (lawWith (ro Pt.law) (probe (A := A) σ c o d) fun _ => none) fun r =>
        ind (r.2 z ≠ none ∨ A.Y.inTree σ (A.x s w) c o u z ∨
          ∃ t k, z = .label σ t k (labelsOf c d r.1 k) ∨ z = .label σ t k (labelsOf c d r.1 k + S.cut (A.x s w))) := by
  let E (r : (S.Leaves S.Seed × S.Tapes) × Tab (Pt.Ans (R := R) (X := X))) (P : Pt R X → Prop) := ∃ z ∈ Old, z.salted = some σ ∧
    (P z ∨ A.Y.inTree σ (A.x s w) c o u z ∨
      ∃ t k, z = .label σ t k (labelsOf c d r.1 k) ∨ z = .label σ t k (labelsOf c d r.1 k + S.cut (A.x s w)))
  have kind {T r z} (hr : r ∈ (lawWith (ro Pt.law) (probe (A := A) σ c o d) T).support) := (only_probe σ c o d).new _ hr (z := z)
  rw [drawn_eq d s sent plan i hc ho, mean_lawWith_seq]
  refine (mean_mono _ (g' := fun r => ind (E r fun z => r.2 z ≠ none ∧ T z = none)) fun r hr => mean_le _ fun r' hr' => ind_mono ?_).trans ?_
  · obtain ⟨⟨m, e, rfl, rfl, rfl, n⟩, new⟩ := after_probe d s sent plan i hc ho hr hr'
    have old {z} (h : B z) (e : (r.2 z ≠ none ∧ T z = none) ∨ A.Y.inTree m.σ (A.x s w) m.π.later.c m.π.opening u z ∨ ∃ t k,
        z = .label m.σ t k (labelsOf m.π.later.c d r.1 k) ∨ z = .label m.σ t k (labelsOf m.π.later.c d r.1 k + S.cut (A.x s w))) :
        E r fun z => r.2 z ≠ none ∧ T z = none := by
      obtain ⟨z', m', rfl | ⟨_, _, _, _, _, rfl, rfl⟩⟩ := (hB z h).2
      · refine ⟨_, m', ?_, e⟩
        rcases e with e | e | ⟨_, _, rfl | rfl⟩
        · rcases kind hr e.1 e.2 with ⟨_, _, rfl, -⟩ | ⟨_, _, _, -, rfl⟩ <;> rfl
        · rcases inTree_kind e with ⟨_, _, rfl, -⟩ | ⟨_, _, rfl⟩ <;> rfl
        all_goals rfl
      · rcases e with e | e | ⟨_, _, e | e⟩
        · rcases kind hr e.1 e.2 with ⟨_, _, e, -⟩ | ⟨_, _, _, -, e⟩ <;> cases e
        · exact (A.Y.not_label e).elim
        · cases e; exact ⟨_, m', rfl, .inr (.inr ⟨_, _, .inl rfl⟩)⟩
        · cases e; exact ⟨_, m', rfl, .inr (.inr ⟨_, _, .inr rfl⟩)⟩
    rintro ⟨z, ⟨b, a, a'⟩ | ⟨m', e', h, a⟩⟩
    · by_cases f : r.2 z = none
      · exact (new z a f).elim (absurd · (hB z b).1) fun ⟨_, _, e⟩ => old b (.inr (.inr ⟨_, _, .inl e⟩))
      · exact old b (.inl ⟨f, a'⟩)
    · cases e.symm.trans e'
      have h' := h.imp_right fun ⟨t, k, e⟩ => (⟨t, k, .inr (n ▸ e)⟩ : ∃ t k, z = Pt.label m.σ t k (labelsOf m.π.later.c d r.1 k) ∨
        z = Pt.label m.σ t k (labelsOf m.π.later.c d r.1 k + S.cut (A.x s w)))
      refine a.elim (fun a => ?_) fun b => old b (.inr h')
      by_cases f : T z = none
      swap; · exact ⟨z, hT z f (fun e => nomatch (Job.dark_salt h).symm.trans e), Job.dark_salt h, .inr h'⟩
      exfalso
      by_cases f' : r.2 z = none
      · rcases new z a f' with e | ⟨_, _, rfl⟩
        · exact nomatch (Job.dark_salt h).symm.trans e
        · rcases h with h | ⟨_, k, h⟩
          · exact A.Y.not_label h
          · injection h with _ _ e₁ e₂
            subst e₁; exact cut ⟨‹_›⟩ (left_eq_add.1 (n ▸ e₂))
      · rcases kind hr f' f with ⟨_, _, rfl, p⟩ | ⟨_, _, _, p, rfl⟩ <;> rcases h with h | ⟨_, _, h⟩
        · rcases inTree_kind h with ⟨_, _, e, q⟩ | ⟨_, _, e⟩ <;> cases e
          exact p q
        · cases h
        · rcases inTree_kind h with ⟨_, _, e, q⟩ | ⟨_, _, e⟩ <;> cases e
          exact p rfl
        · cases h
  refine (anew _ _ T fun _ => ind_le_one _).trans ((mean_mono _ (g' := fun r => ind (E r fun z => r.2 z ≠ none)) fun r hr => ?_).trans ?_)
  · split
    · next h =>
      obtain ⟨z, a, b⟩ := h
      have : z.salted = some σ := by rcases kind hr a rfl with ⟨_, _, rfl, -⟩ | ⟨_, _, _, -, rfl⟩ <;> rfl
      exact (ind_pos ⟨z, hT z b (by simp [this]), this, .inl a⟩).ge
    · exact ind_mono fun ⟨z, a, b, e⟩ => ⟨z, a, b, e.imp_left fun e => (atop_ne e.1).resolve_left (not_not.2 e.2)⟩
  · refine (mean_ind_exists_le ..).trans (Finset.sum_le_sum fun z _ => ?_)
    simp only [ind_and, mean_mul, le_refl]
/-- The step, beside a term ψ that pays for it. -/
theorem late_fresh {ε b : ℝ≥0∞} (hε : A.Y.Spread ε) (cut : Nonempty S.E → S.cut (A.x s w) ≠ 0) {Ω : Type} (μ : PMF Ω)
    {B : Ω → Pt R X → Prop} {Old : Ω → Finset (Pt R X)} (hT : ∀ ω z, T z ≠ none → z.salted ≠ none → z ∈ Old ω)
    (hB : ∀ ω z, B ω z → z.salted ≠ none ∧ ∃ z' ∈ Old ω, z.alike z') {n : ℝ≥0∞} (hn : ∀ ω, ∑ z ∈ Old ω, ind (z.salted = some σ) ≤ n)
    {ψ : Option (A.O.Made A.F) × Tab Pt.Ans → ℝ≥0∞} (h0 : ψ (none, T) ≤ b)
    (h1 : ∀ r ∈ (lawWith (ro Pt.law) (A.late s sent σ) T).support, (∃ m ∈ r.1, m.σ = σ) → ψ r + n * ε ≤ b) :
    mean (lawWith (ro Pt.law) (A.late s sent σ) T) (fun r =>
      mean μ (fun ω => mean (unif A.Y.Rest) fun u => ind (Fresh s w k T (B ω) u r)) + ψ r) ≤ b := by
  rw [late, mean_lawWith_sample_seq]
  refine mean_le _ fun p hp => ?_
  have sup {i c r} (e : A.F.found p = some (i, c)) (h : r ∈ (lawWith (ro Pt.law)
      (sample (A.opening c) >>= fun o => sample (unif S.Draws) >>= fun d => drawn σ c o d s sent p i) T).support) :=
    h1 r (mem_lawWith_seq.2 ⟨(p, T), mem_lawWith_sample.2 ⟨hp, rfl⟩, by simp only [e]; exact h⟩)
  rcases e : A.F.found p with _ | ⟨i, c⟩
  · refine (mean_pure ..).trans_le (le_trans (add_le_add_left (mean_le _ fun ω _ => mean_le _ fun u _ => (ind_neg ?_).le) _) (by simpa))
    rintro ⟨z, ⟨-, a, b⟩ | ⟨_, h, -⟩⟩
    exacts [a b, nomatch h]
  have hc := found_short e
  change mean (lawWith _ (sample (A.opening c) >>= fun o => sample (unif S.Draws) >>= fun d => drawn σ c o d s sent p i) T) _ ≤ _
  simp only [mean_lawWith_sample_seq, mean_add]
  refine le_trans (add_le_add (show _ ≤ n * ε from ?_) le_rfl) ?_
  · simp only [mean_comm (lawWith _ _ _) μ, mean_comm (unif S.Draws) μ, mean_comm (A.opening c) μ]
    refine mean_le _ fun ω _ => ?_
    simp only [mean_comm (lawWith _ _ _) (unif A.Y.Rest), mean_comm (unif S.Draws) (unif A.Y.Rest)]
    refine (mean_mono _ fun o ho => mean_mono _ fun u _ => mean_mono _ fun d _ =>
      drawn_fresh d sent p i hc ho k cut (hT ω) (hB ω) u).trans ?_
    simp only [mean_sum, mean_mul]
    refine (Finset.sum_le_sum fun z _ => mul_le_mul_right (hε A.e A.sa A.co σ (A.x s w) c z hc) _).trans ?_
    rw [← Finset.sum_mul]; exact mul_le_mul_left (hn ω) _
  · rw [add_comm, ← mean_add_const]
    refine mean_le _ fun o ho => ?_
    rw [← mean_add_const]
    refine mean_le _ fun d hd => ?_
    rw [← mean_add_const]
    refine mean_le _ fun r hr => sup e ((PMF.mem_support_bind_iff ..).2 ⟨o, ho, (PMF.mem_support_bind_iff ..).2 ⟨d, hd, hr⟩⟩) ?_
    rw [drawn_eq d s sent p i hc ho] at hr
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨⟨m, e, e', -⟩, -⟩ := after_probe d s sent p i hc ho hy hr
    exact ⟨m, e, e'⟩
end Setup
end Vrf.Vole
