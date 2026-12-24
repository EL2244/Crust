import Vrf.Transparency.Statement.Correct
/-! # What later calls leave of the audits and lookups that have passed -/
noncomputable section
namespace Vrf.Transparency.Anchored
open Classical Common Alternating Function
variable {X Key S F Sh C Sd P A : Type} [Field F] [AddCommGroup Sh] {c : Cipher Key F Sh} {H : Hash X S F C Sd}
  {sh sh' : List (Says S F Sh)} {g g' g₁ g₁' : Gen S F Sh C A}
theorem Hash.Audited.mono {e} (h : H.Audited sh g e) (s : sh ⊆ sh') : H.Audited sh' g e :=
  ⟨h.1, h.2, h.3, h.4, fun a i => (h.5 a i).imp fun _ x => ⟨s x.1, x.2⟩⟩
/-- What stays of a generation until its end. -/
structure Alike (g g' : Gen S F Sh C A) : Prop where
  (pk : g'.pk = g.pk) (start : g'.start = g.start) (closing : g'.closing = g.closing) (share : g'.share = g.share)
  (rest : g'.rest = g.rest) (carried : g'.carried = g.carried)
theorem Alike.refl (g : Gen S F Sh C A) : Alike g g := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Alike.closing_eq (a : Alike g₁ g₁') : Anchored.closing g g₁' = Anchored.closing g g₁ := by
  simp only [Anchored.closing, a.pk, a.closing, a.rest, a.carried]
theorem Hash.Carried.mono {γ} (h : H.Carried sh g g₁ γ) (s : sh ⊆ sh') (a : Alike g₁ g₁') : H.Carried sh' g g₁' γ := by
  have r (b i x) : H.carryRow g g₁' γ.2 b i x = H.carryRow g g₁ γ.2 b i x := by simp only [Hash.carryRow, a.pk, a.closing, a.share, a.carried]
  refine ⟨a.carried ▸ h.1, a.carried ▸ a.closing ▸ h.2, a.carried ▸ a.closing ▸ h.3, a.carried ▸ a.share ▸ h.4, fun x i => ?_, fun x i => ?_⟩
  · rw [r, a.pk]; exact (h.5 x i).imp fun _ x => ⟨s x.1, x.2⟩
  · rw [r, a.pk]; exact (h.6 x (a.carried ▸ i)).imp fun _ x => ⟨s x.1, x.2⟩
theorem Accepts.mono {part e x a} (h : Accepts c H part sh g e x a) (s : sh ⊆ sh') (l : Alike g g') (t : g'.at e = g.at e) :
    Accepts c H part sh' g' e x a := by
  unfold Accepts at h ⊢
  rw [l.pk, l.start, t]
  refine ⟨h.1, h.2.1, ?_⟩
  cases a with
  | absent y => exact ⟨h.2.2.1.imp fun _ x => ⟨s x.1, x.2⟩, h.2.2.2⟩
  | present => exact h.2.2
theorem at_mem (nd : (g.entries.map (·.1)).Nodup) {e y v} : g.at e y = some v ↔ (y, v) ∈ g.entries ∧ v.epoch ≤ e := by
  unfold Gen.at
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
    have := List.find?_some ha
    simp only [decide_eq_true_eq] at this
    exact ⟨this.1 ▸ List.mem_of_find?_eq_some ha, this.2⟩
  · rcases f : g.entries.find? _ with _ | a
    · simpa [h.2] using List.find?_eq_none.1 f _ h.1
    · have := List.find?_some f
      simp only [decide_eq_true_eq] at this
      rw [List.inj_on_of_nodup_map nd (List.mem_of_find?_eq_some f) h.1 this.1]; rfl

variable (γ : Closing S F C (Option P × Option P) → (Fin 4 → F) × Sd) (H)
/-- The generation `i` has ended, and has passed its audits. -/
def Ended (v : View X S F Sh C P) (sh : List (Says S F Sh)) (i : ℕ) : Prop :=
  H.Carried sh (v.g i) (v.g (i + 1)) (γ (closing (v.g i) (v.g (i + 1)))) ∧ (v.Timely → (v.g i).start < (v.g (i + 1)).start ∧
    ((∀ d ∈ v.due, d.1 ≠ i) → H.Audited sh (v.g i) (v.g (i + 1)).start))
variable (c) in
/-- The lookup that was made at the view `u` stands at the view `v`. -/
def Stands (u v : View X S F Sh C P) (sh : List (Says S F Sh)) (x : X) (a : Answer Key S F C) : Prop :=
  u.n ≤ v.n ∧ u.clock <:+ v.clock ∧ (v.Timely → ∀ e, (∀ d ∈ v.clock, d.1 ≤ e ↔ d ∈ u.clock) → (v.g u.n).start ≤ e ∧
    (∀ i, u.n < i → i ≤ v.n → e < (v.g i).start) ∧ a.history c H x (v.g u.n).pk = ((u.records.filter (·.1 = x)).map (·.2)).reverse ∧
    ((v.g u.n).at e (a.last c H x (v.g u.n).pk) = none → Accepts c H false sh (v.g u.n) e x a))
/-- One call. -/
structure Step (v v' : View X S F Sh C P) : Prop where
  n : v.n ≤ v'.n
  clock : v'.clock = v.clock ∨ ∃ d, v'.clock = d :: v.clock
  old : ∀ i < v.n, v'.g i = v.g i
  now : Alike (v.g v.n) (v'.g v.n)
  tree : ∀ e, (∀ d, v'.clock = d :: v.clock → e < d.1) → (v'.g v.n).at e = (v.g v.n).at e
  new : ∀ i, v.n < i → i ≤ v'.n → v'.clock = ((v'.g i).start, none) :: v.clock
  due : ∀ d ∈ v.due, d.1 ≠ v.n → d ∈ v'.due
variable {H γ} {u v v' : View X S F Sh C P}
theorem Step.refl (v : View X S F Sh C P) : Step v v :=
  ⟨le_rfl, .inl rfl, fun _ _ => rfl, .refl _, fun _ _ => rfl, fun _ a b => (a.not_ge b).elim, fun _ a _ => a⟩
theorem Step.suffix (s : Step v v') : v.clock <:+ v'.clock := by
  obtain e | ⟨d, e⟩ := s.clock <;> simp [e]
theorem Step.timely (s : Step v v') (t : v'.Timely) : v.Timely := List.Pairwise.sublist s.suffix.sublist t
theorem Step.alike (s : Step v v') {i} (h : i ≤ v.n) : Alike (v.g i) (v'.g i) :=
  h.eq_or_lt.elim (· ▸ s.now) fun l => s.old i l ▸ .refl _
theorem Ended.step {i} (h : Ended H γ v sh i) (l : i < v.n) (s : Step v v') (m : sh ⊆ sh') : Ended H γ v' sh' i := by
  have a := s.alike (i := i + 1) l
  unfold Ended
  rw [s.old i l, a.closing_eq, a.start]
  exact ⟨h.1.mono m a, fun t => (h.2 (s.timely t)).imp_right fun f n =>
    (f fun d hd e => n d (s.due d hd (e ▸ l.ne)) e).mono m⟩
theorem View.Timely.fresh {d} {l} (t : v.Timely) (e : v.clock = d :: l) : d ∉ l := fun i => by
  rw [View.Timely, e] at t; exact ((List.rel_of_pairwise_cons t i).2 (.inr rfl)).false
theorem Stands.step {x a} (h : Stands c H u v sh x a) (s : Step v v') (m : sh ⊆ sh') : Stands c H u v' sh' x a := by
  refine ⟨h.1.trans s.n, h.2.1.trans s.suffix, fun t e he => ?_⟩
  obtain ⟨a₁, a₂, a₃, a₄⟩ := h.2.2 (s.timely t) e fun d i => he d (s.suffix.subset i)
  have late : ∀ d ∈ v'.clock, d ∈ v.clock ∨ e < d.1 := fun d i =>
    (le_or_gt d.1 e).imp_left fun l => h.2.1.subset ((he d i).1 l)
  have al := s.alike h.1
  have tr : (v'.g u.n).at e = (v.g u.n).at e := h.1.eq_or_lt.elim (fun q => q ▸ s.tree e fun d i => (late d (i ▸ List.mem_cons_self)).resolve_left (t.fresh i)) fun l => by rw [s.old _ l]
  rw [al.pk, al.start, tr]
  refine ⟨a₁, fun i l l' => ?_, a₃, fun n => (a₄ n).mono m al tr⟩
  rcases le_or_gt i v.n with g | g
  · exact (s.alike g).start ▸ a₂ i l g
  · have := s.new i g l'
    exact (late _ (this ▸ List.mem_cons_self)).resolve_left (t.fresh this)

/-! ## Chains -/
variable (c H) (x : X) (p : Pk S F)
/-- The digest that the last entry of the chain gives. -/
def lastD : F → F → List (Opening Key C) → F
  | _, d, [] => d
  | y, d, o :: l => lastD (c.E o.r (H.points p y 4)) (if o.kind = .carried then d else H.digest (rebuild c H x p y d o)) l
theorem follow_concat (o : Opening Key C) : ∀ (l : List (Opening Key C)) (y d : F),
    let a := rebuild c H x p (follow c H x p y d l).2 (lastD c H x p y d l) o
    follow c H x p y d (l ++ [o]) = ((follow c H x p y d l).1 ++ [(a, o.r)], c.E o.r (H.points p a.2.1 4)) ∧
    lastD c H x p y d (l ++ [o]) = if o.kind = .carried then lastD c H x p y d l else H.digest a
  | [], _, _ => ⟨rfl, rfl⟩
  | o' :: l, y, d => by
    have := follow_concat o l (c.E o'.r (H.points p y 4)) (if o'.kind = .carried then d else H.digest (rebuild c H x p y d o'))
    simp only [List.cons_append, follow, lastD, this, and_self]
omit [Field F] [AddCommGroup Sh] in
theorem cycle_sum {M : Type} [AddCommGroup M] (two : ∀ a : M, a + a = 0) (n : ℕ) (m : ℕ → M) :
    ∑ i ∈ Finset.range n, (m i + m ((i + 1) % n)) = 0 := by
  rw [Finset.sum_add_distrib, show ∑ i ∈ Finset.range n, m ((i + 1) % n) = ∑ i ∈ Finset.range n, m i from ?_, two]
  rcases n with _ | n; · rfl
  rw [Finset.sum_range_succ, Finset.sum_range_succ', Nat.mod_self]
  exact congrArg (· + _) (Finset.sum_congr rfl fun i h => by rw [Nat.mod_eq_of_lt (by simpa using h)])
end Vrf.Transparency.Anchored
