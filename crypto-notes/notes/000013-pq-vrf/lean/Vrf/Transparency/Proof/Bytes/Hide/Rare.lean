import Vrf.Transparency.Proof.Bytes.Hide.Compare
import Vrf.Vole.Proof.Hide.Tidy
/-! # One simulated proof meets older points rarely -/
noncomputable section
namespace Vrf.Transparency.Bytes.Veil
open Classical Common Vrf.Vole Vrf.Vole.Gadget Vrf.Vole.Shape Vrf.Vole.Sound Function
open Fintype (card)
open scoped ENNReal
variable {cap : ℕ} {S : Shape} {R : Rel S.K S.Wit S.Pad} {O : Ops R Pt (Ans cap)} {F : Faker O} {s : R.St}
/-- The points of the chain, of labels and of the note, and the form of the last digest. -/
structure Neat (Y : Veil O F s) where
  first : ∀ σ f m, Only (·.sort = 4) (O.C.first s σ f m)
  one : ∀ h, Only (·.sort = 4) (O.C.one h)
  second : ∀ h a b m, Only (·.sort = 4) (O.C.second h a b m)
  ask : ∀ k h, Only (·.sort = 4) (O.C.ask k h)
  next : ∀ k h m, Only (·.sort = 4) (O.C.next k h m)
  chi : ∀ h, Only (·.sort = 4) (O.C.chi h)
  hash : ∀ σ t e l, Only (· = Y.labelPt σ e l) (O.hash σ t e l)
  note : ∀ σ π, Only (·.sort ≤ 1) (F.note σ π)
  (pt : O.C.D → (Fin S.dm → S.K) → S.K → Pt) (digest : Fin (2 ^ cap) → O.C.D) (key : O.C.D → ℕ)
  third : ∀ h a a0, O.C.third h a a0 = digest <$> call (pt h a a0)
  pt_inj : ∀ h a a0 a' a0', pt h a a0 = pt h a' a0' → a = a'
  pt_sort : ∀ h a a0, (pt h a a0).sort = 4
  spread : ∀ n, mean (unif (Fin (2 ^ cap))) (fun v => ind (key (digest v) = n)) ≤ (2 ^ 256)⁻¹
variable (Y : Veil O F s) (a : R.Say) (sent : O.Sent) (σ : O.Salt) (plan : F.Plan) (i : Fin O.C.counters) (c : S.Chal) (o : O.T.Open)
def labelsOf (c : S.Chal) (fix : S.Fix) (y : S.Leaves S.Seed × S.Tapes) := Shape.label (corrected (rows y.1 y.2 c) fix c)
/-- From the tapes to the weights. The draw a is not read. -/
def mid (s : R.St) (a : R.Say) (σ : O.Salt) (c : S.Chal) (fix : S.Fix) (garbled : S.E → Bits S.Mask) (α : Fin S.ln → S.K) (pads : S.Pad → S.K)
    (y : S.Leaves S.Seed × S.Tapes) :
    Run cap ((S.E → Bits S.Mask) × S.Tags × R.Mat × R.Ch × O.C.D × List (R.Ch × R.Msg) × (R.NH → S.K)) := do
  let say := a.2 pads
  let r := corrected (rows y.1 y.2 c) fix c
  let z ← all fun e => O.hash σ (fun i j => (y.2 i j).1) e (Shape.label r e)
  let q := tags r fun e => z e + form e c • garbled e
  let h ← O.C.first s σ (fun i j => (y.2 i j).1, fix, garbled) a.1
  let (M, c₁) ← O.C.one h
  let h ← O.C.second h α (R.beta s a.1 M α q (S.lift c)) (say [c₁])
  let (h, l) ← O.C.rounds R.more (fun _ => say) h [(c₁, say [c₁])]
  let χ ← O.C.chi h
  pure (z, q, M, c₁, h, l, χ)
def close (s : R.St) (a : R.Say) (sent : O.Sent) (σ : O.Salt) (plan : F.Plan) (i : Fin O.C.counters) (c : S.Chal) (o : O.T.Open) (d : S.Draws)
    (y : S.Leaves S.Seed × S.Tapes) (m : (S.E → Bits S.Mask) × S.Tags × R.Mat × R.Ch × O.C.D × List (R.Ch × R.Msg) × (R.NH → S.K)) (h : O.C.D) :
    Run cap (Option (Whole O F)) :=
  let say := a.2 d.2.2.2.2.2
  let v : O.Seen := ⟨y.2, labelsOf c d.1 y, m.1, m.2.1, m.2.2.1, m.2.2.2.2.2.1, m.2.2.2.2.2.2, h, fun i =>
    ⟨a.1, d.2.2.2.1, say [m.2.2.2.1], fun r => say ((m.2.2.2.2.2.1.map Prod.fst).drop (R.more - 1 - r)), d.2.2.2.2.1, c, i⟩⟩
  (fun n => some (⟨σ, O.shown d v sent i o, n, h, plan⟩, d, y.1, v)) <$> F.note σ (O.shown d v sent i o)
variable {c o} (hc : Y.short c) (ho : o ∈ (F.opening c).support)
include hc ho in
theorem body_eq (d : S.Draws) : body s a sent σ plan i c o d = seen O σ c o d.2.2.1 >>= fun y => mid s a σ c d.1 d.2.1 d.2.2.2.1 d.2.2.2.2.2 y >>= fun m =>
    O.C.third m.2.2.2.2.1 d.2.2.2.2.1 (Rel.const (R.batch s a.1 m.2.2.2.2.2.1 m.2.2.2.2.2.2) d.2.2.2.2.1 m.2.1 (S.lift c)) >>=
      close s a sent σ plan i c o d y m := by
  obtain ⟨fix, garbled, hidden, α, a', pads⟩ := d
  rw [seen, LawfulMonad.bind_assoc]
  refine Nizk.bind_congr_leaves (Y.regrows σ c hc o ho) fun y hy => ?_
  obtain _ | y := y
  · cases hy
  simp only [Ops.look, Ops.opened, mid, Option.getD_some, LawfulMonad.bind_assoc, bind_map_left, Functor.map_map, LawfulMonad.pure_bind]
  rfl
theorem leaves_close {d y m h} : Leaves (fun r => ∃ f, r = some f ∧ f.1.h = h ∧ f.2.2.2.lab = labelsOf c d.1 y) (close s a sent σ plan i c o d y m h) :=
  Hop.leaves_map _ fun _ => ⟨_, rfl, rfl, rfl⟩
variable {Y} (N : Neat Y)
include N in
theorem only_mid (fix garbled α pads y) : Only (fun z => z.sort = 4 ∨ ∃ e, z = Y.labelPt σ e (labelsOf c fix y e)) (mid s a σ c fix garbled α pads y) := by
  have r (k m h l) : Only (·.sort = 4) (O.C.rounds k m h l) := by
    induction k generalizing h l with
    | zero => trivial
    | succ k ih => exact only_bind (N.ask ..) fun _ => only_bind (N.next ..) fun _ => ih ..
  exact only_bind (only_all fun e => (N.hash ..).mono fun _ h => .inr ⟨e, h⟩) fun _ => Only.mono (A := (·.sort = 4)) (only_bind (N.first ..) fun _ =>
    only_bind (N.one _) fun _ => only_bind (N.second ..) fun _ => only_bind (r ..) fun _ => only_bind (N.chi _) fun _ => trivial) fun _ => .inl
theorem mean_tail (L : Nizk.Log (Ans cap)) (T : Tb cap) (ψ) : mean (lawWith (ro (law cap)) (Nizk.record (tail F s a sent σ) L) T) ψ =
    mean F.plan fun plan => (F.found plan).elim (ψ ((none, L), T)) fun y => mean (F.opening y.2) fun o => mean (unif S.Draws) fun d =>
      mean (lawWith (ro (law cap)) (Nizk.record (body s a sent σ plan y.1 y.2 o d) L) T) ψ := by
  have step {α : Type} (μ : PMF α) (f : α → Run cap (Option (Whole O F))) : mean (lawWith (ro (law cap)) (Nizk.record (sample μ >>= f) L) T) ψ =
      mean μ fun x => mean (lawWith (ro (law cap)) (Nizk.record (f x) L) T) ψ := mean_bind ..
  rw [tail, step]
  refine congrArg _ (funext fun plan => ?_)
  rcases F.found plan with _ | ⟨i, c⟩
  · exact mean_pure ..
  · simp only [step, Option.elim]
variable {a sent σ} {L : Nizk.Log (Ans cap)} {T : Tb cap}
include N in
/-- What a run leaves: no proof and the old log, or a proof whose calls are no last calls, and whose labels are the verifier's. -/
theorem after {r} (hr : r ∈ (lawWith (ro (law cap)) (Nizk.record (tail F s a sent σ) L) T).support) : r.1 = (none, L) ∨
    ∃ f, r.1.1 = some f ∧ f.1.σ = σ ∧ Y.note f.1.note = f.2.2.2.lab ∧
      ∀ y ∈ r.1.2, y ∈ L ∨ y.1.sort ≠ 3 ∧ (y.1.sort = 2 → ∃ e, y.1 = Y.labelPt σ e (f.2.2.2.lab e)) := by
  by_contra n
  refine hr ((mean_ind_eq _ r).symm.trans (nonpos_iff_eq_zero.1 ?_))
  rw [mean_tail]
  refine mean_le _ fun plan _ => ?_
  rcases hf : F.found plan with _ | ⟨i, c⟩
  · exact (ind_neg fun e : ((none, L), T) = r => n (.inl (congrArg Prod.fst e).symm)).le
  refine mean_le _ fun o ho => mean_le _ fun d _ => mean_le _ fun r' hr' => (ind_neg ?_).le
  rintro rfl
  obtain ⟨g, e⟩ := exists_extends (law cap) r'.2
  have v := eq_val_of_ro _ (noDraw_record (Y.noDraw_body ..) _) hr' e
  have hc := (Y.found_ok _ _ _ hf).2
  have al : Along g (fun z => z.sort ≠ 3 ∧ (z.sort = 2 → ∃ e, z = Y.labelPt σ e (labelsOf c d.1 (val g (seen O σ c o d.2.2.1)) e)))
      (body s a sent σ plan i c o d) := by
    rw [Y.body_eq a sent σ plan i hc ho]
    refine ((Y.only_seen ..).mono fun z h => ⟨by omega, by omega⟩).along.bind (Only.along (only_bind ((only_mid a σ N ..).mono ?_) fun m =>
      only_bind ?_ fun _ => only_map _ ((N.note ..).mono fun z h => ⟨by omega, by omega⟩)))
    · rintro z (h | ⟨e, rfl⟩)
      exacts [⟨by omega, by omega⟩, ⟨by rw [Y.label_sort]; omega, fun _ => ⟨e, rfl⟩⟩]
    · rw [N.third]; exact only_map _ (only_call (by rw [N.pt_sort]; exact ⟨by omega, by omega⟩))
  have lv : ∃ f, val g (body s a sent σ plan i c o d) = some f ∧ f.2.2.2.lab = labelsOf c d.1 (val g (seen O σ c o d.2.2.1)) := by
    rw [Y.body_eq a sent σ plan i hc ho, val_bind, val_bind, val_bind]
    obtain ⟨f, a, -, b⟩ := val_leaves g (leaves_close a sent σ plan i)
    exact ⟨f, a, b⟩
  obtain ⟨f, b, lab⟩ := lv
  have q := Y.ran b
  exact n (.inr ⟨f, by rw [v, val_record, b], by rw [q.eq], q.note, fun y hy => lab ▸ al.log L y (v ▸ hy)⟩)
/-- The last digest is new. -/
theorem ground_rare (Old : Finset ℕ) {n : ℕ} (hT : Tab.size T ≤ n) :
    mean (lawWith (ro (law cap)) (Nizk.record (tail F s a sent σ) L) T) (fun r => ind (∃ f ∈ r.1.1, N.key f.1.h ∈ Old)) ≤
      (n + (2 * S.width + (card S.E + Y.a + Y.b + R.more + 5)) : ℕ) / (card (Fin S.dm → S.K) : ℕ) + Old.card * (2 ^ 256)⁻¹ := by
  rw [mean_tail]
  refine mean_le _ fun plan _ => ?_
  rcases hf : F.found plan with _ | ⟨i, c⟩
  · exact (ind_neg fun ⟨_, e, _⟩ => nomatch e).le.trans zero_le
  refine mean_le _ fun o ho => ?_
  simp only [fun p : Run cap (Option (Whole O F)) => Nizk.mean_record (law cap) p L T fun r => ind (∃ f ∈ r.1, N.key f.1.h ∈ Old), Y.body_eq a sent σ plan i (Y.found_ok _ _ _ hf).2 ho]
  refine (mean_unif_inst _).trans_le ((mean_unif_prod _).trans_le (mean_le _ fun fix _ => (mean_unif_inst _).trans_le
    ((mean_unif_prod _).trans_le (mean_le _ fun gb _ => (mean_unif_prod _).trans_le (mean_le _ fun hid _ => (mean_unif_prod _).trans_le
    (mean_le _ fun α _ => (mean_unif_prod _).trans_le ?_))))))
  rw [mean_comm]
  refine mean_le _ fun pads _ => ?_
  simp only [mean_lawWith_seq]
  rw [mean_comm]
  refine mean_le _ fun r hr => ?_
  rw [mean_comm]
  refine mean_le _ fun r' hr' => ?_
  have H := Y.fair
  have s1 := ro_table_grows (law cap) (n := 2 * S.width) (((H.regrow ..).bind fun _ => ((H.tapes ..).map _).map _).mono (by omega)).2.law (fun _ => rfl) T r hr
  have s2 := ro_table_grows (law cap) (n := card S.E + Y.a + Y.b + R.more + 5) (((Brief.all fun _ => H.hash ..).bind fun _ => (H.first ..).bind fun _ =>
    (H.one _).bind fun _ => (H.second ..).bind fun _ => (H.rounds ..).bind fun _ => (H.chi _).bind fun _ => .pure _ 0).mono (by omega)).2.law
    (fun _ => rfl) _ r' hr'
  let p (b : Fin S.dm → S.K) := N.pt r'.1.2.2.2.2.1 b (Rel.const (R.batch s a.1 r'.1.2.2.2.2.2.1 r'.1.2.2.2.2.2.2) b r'.1.2.1 (S.lift c))
  refine (mean_mono _ (g' := fun b => ind (b ∈ {b | r'.2 (p b) ≠ none}) + Old.card * (2 ^ 256)⁻¹) fun b _ => ?_).trans ?_
  · rw [N.third, mean_lawWith_map, lawWith_call]
    refine (mean_mono _ (g' := fun v => ind (N.key (N.digest v.1) ∈ Old)) fun v _ => mean_le _ fun x hx => ind_mono ?_).trans ?_
    · rintro ⟨f, e, m⟩
      obtain ⟨f', e', h, -⟩ := lawWith_leaves (leaves_close a sent σ plan i) _ x hx
      cases e'.symm.trans e; rwa [h] at m
    by_cases k : r'.2 (p b) = none
    · rw [ro_none _ k, mean_map]
      refine le_add_left ((mean_ind_mono _ (E' := fun v => ∃ n ∈ Old, N.key (N.digest v) = n) fun v _ h => ⟨_, h, rfl⟩).trans
        ((mean_ind_exists_le ..).trans ((Finset.sum_le_card_nsmul _ _ _ fun n _ => N.spread n).trans_eq (nsmul_eq_mul ..))))
    · exact (mean_ind_le_one ..).trans (le_add_right (ind_pos k).ge)
  rw [mean_add_const]
  refine add_le_add_left (mean_unif_set _ _ ((Set.encard_le_encard_of_injOn (f := p) (t := Tab.dom r'.2) (fun _ h => h)
    fun _ _ _ _ e => N.pt_inj _ _ _ _ _ e).trans (s2.trans ?_))) _
  push_cast at s1 ⊢
  exact (add_le_add_left (s1.trans (add_le_add_left hT _)) _).trans_eq (add_assoc ..)
/-- The labels of a new proof are new. -/
theorem label_rare (w : Bits S.Wit) (Old : Finset Pt) (hT : ∀ z, T z ≠ none → z ∈ Old) {ε : Pt → ℝ≥0∞}
    (sp : ∀ c, Y.short c → ∀ z, mean (F.opening c) (fun o => mean (unif S.Draws) fun d => mean (lawWith (ro (law cap)) (seen O σ c o d.2.2.1) fun _ => none)
      fun r => ind (r.2 z ≠ none ∨ ∃ e, z = Y.labelPt σ e (labelsOf c d.1 r.1 e) ∨ z = Y.labelPt σ e (labelsOf c d.1 r.1 e + S.cut w))) ≤ ε z) :
    mean (lawWith (ro (law cap)) (Nizk.record (tail F s a sent σ) L) T) (fun r => ind (∃ f ∈ r.1.1, ∃ z ∈ Old, ∃ e,
      z = Y.labelPt σ e (f.2.2.2.lab e) ∨ z = Y.labelPt σ e (f.2.2.2.lab e + S.cut w))) ≤ ∑ z ∈ Old, ε z := by
  rw [mean_tail]
  refine mean_le _ fun plan _ => ?_
  rcases hf : F.found plan with _ | ⟨i, c⟩
  · exact (ind_neg fun ⟨_, e, _⟩ => nomatch e).le.trans zero_le
  have hc := (Y.found_ok _ _ _ hf).2
  simp only [Option.elim]
  refine le_trans ?_ (Finset.sum_le_sum fun z _ => sp c hc z)
  rw [← mean_sum]
  refine mean_mono _ fun o ho => ?_
  rw [← mean_sum]
  refine mean_mono _ fun d _ => ?_
  refine (Nizk.mean_record (law cap) _ L T fun r : Option (Whole O F) × _ => ind (∃ f ∈ r.1, ∃ z ∈ Old, ∃ e,
    z = Y.labelPt σ e (f.2.2.2.lab e) ∨ z = Y.labelPt σ e (f.2.2.2.lab e + S.cut w))).trans_le ?_
  rw [Y.body_eq a sent σ plan i hc ho, mean_lawWith_seq]
  refine (mean_mono _ (g' := fun r => ind (∃ z ∈ Old, ∃ e, z = Y.labelPt σ e (labelsOf c d.1 r.1 e) ∨
    z = Y.labelPt σ e (labelsOf c d.1 r.1 e + S.cut w))) fun r _ => mean_le _ fun x hx => ind_mono ?_).trans
    ((anew _ _ T fun _ => ind_le_one _).trans (le_trans (mean_mono _ fun r _ => ?_) (mean_ind_exists_le ..)))
  · rintro ⟨f, e, m⟩
    obtain ⟨f', e', -, h⟩ := lawWith_leaves (Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun _ _ =>
      Nizk.leaves_mono (leaves_close a sent σ plan i) fun _ ⟨f, a, _, b⟩ => ⟨f, a, trivial, b⟩ :
        Leaves (fun x => ∃ f : Whole O F, x = some f ∧ True ∧ f.2.2.2.lab = labelsOf c d.1 r.1) _) _ x hx
    cases e'.symm.trans e; exact h ▸ m
  · split
    · next h => obtain ⟨z, a, b⟩ := h; exact (ind_pos ⟨z, hT z b, .inl a⟩).ge
    · exact ind_mono fun ⟨z, a, b⟩ => ⟨z, a, .inr b⟩
variable (Y) in
include Y in
theorem none_rare : mean (lawWith (ro (law cap)) (Nizk.record (tail F s a sent σ) L) T) (fun r => ind (r.1.1 = none)) ≤ .ofReal F.stuck := by
  rw [mean_tail, Faker.stuck, ← mean_ind, ENNReal.ofReal_toReal (mean_ind_ne_top _ _)]
  refine mean_mono _ fun p _ => ?_
  rcases e : F.found p with _ | ⟨i, c⟩
  · exact (ind_le_one _).trans (ind_pos rfl).ge
  refine mean_le _ fun o ho => mean_le _ fun d _ => mean_le _ fun r hr => (ind_neg fun n => ?_).le.trans zero_le
  obtain ⟨g, x⟩ := exists_extends (law cap) r.2
  rw [eq_val_of_ro _ (noDraw_record (Y.noDraw_body ..) _) hr x, val_record] at n
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (val_leaves g (Y.regrows σ c (Y.found_ok _ _ _ e).2 o ho))
  cases n.symm.trans (val_body hy)
end Vrf.Transparency.Bytes.Veil
