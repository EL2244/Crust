import TowerProofs.AcceptedGateListing
import TowerProofs.TwoStageCells
/-! The main statement under CU, and the judged world: a judge tags statements that are true in the log; tags are tested through an oracle. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
namespace TowerProofs
namespace Ideal
variable {Q1 E1 Q2 E2 : Type} (I : Ideal Q1 E1) (J : Ideal Q2 E2)
/-- two independent primitives -/
@[reducible] noncomputable def prod : Ideal (Q1 ⊕ Q2) (E1 ⊕ E2) where
  Ω := I.Ω × J.Ω
  fin := inferInstance
  ans ω := Sum.map (I.ans ω.1) (J.ans ω.2)
  Gr ω := Sum.elim (I.Gr ω.1) (J.Gr ω.2)
  gr_ans ω q := by cases q; exacts [I.gr_ans _ _, J.gr_ans _ _]
  ans_gr ω ω' q h := by cases q; exacts [congrArg _ (I.ans_gr _ _ _ h), congrArg _ (J.ans_gr _ _ _ h)]
theorem prod_con (D) : (I.prod J).con D = I.con D.toLeft ×ˢ J.con D.toRight := by
  ext ω; rw [mem_product, mem_con, mem_con, mem_con]; simp only [Sum.forall, mem_toLeft, mem_toRight]; rfl
variable {I J} {M : ℕ} {u v : ℝ}
theorem Step.left {R} (s : I.Step R M u v) (hu : 0 ≤ u) (hv : 0 ≤ v) : (I.prod J).Step (fun D => R D.toLeft) M u v := by
  intro D q hD n
  have c : (#D.toLeft : ℝ) ≤ #D := Nat.cast_le.mpr card_toLeft_le
  cases q with
  | inr q => rw [filter_false_of_mem fun ω _ r => n (by beta_reduce at r ⊢; convert r using 1; ext; simp), card_empty, Nat.cast_zero]; positivity
  | inl q =>
    refine le_trans (Nat.cast_le.mpr (card_le_card (t := {ω ∈ I.con D.toLeft | R (insert (I.ans ω q) D.toLeft)} ×ˢ J.con D.toRight) fun ω m => ?_)) ?_
    · have := mf.mp m; rw [prod_con, mem_product] at this
      exact mem_product.mpr ⟨mf.mpr ⟨this.1.1, by convert this.2 using 1; ext; simp⟩, this.1.2⟩
    · rw [prod_con, card_product, card_product, Nat.cast_mul, Nat.cast_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((s _ q (card_toLeft_le.trans_lt hD) n).trans (by gcongr)) (by positivity)
theorem Step.right {R} (s : J.Step R M u v) (hu : 0 ≤ u) (hv : 0 ≤ v) : (I.prod J).Step (fun D => R D.toRight) M u v := by
  intro D q hD n
  have c : (#D.toRight : ℝ) ≤ #D := Nat.cast_le.mpr card_toRight_le
  cases q with
  | inl q => rw [filter_false_of_mem fun ω _ r => n (by beta_reduce at r ⊢; convert r using 1; ext; simp), card_empty, Nat.cast_zero]; positivity
  | inr q =>
    refine le_trans (Nat.cast_le.mpr (card_le_card (t := I.con D.toLeft ×ˢ {ω ∈ J.con D.toRight | R (insert (J.ans ω q) D.toRight)}) fun ω m => ?_)) ?_
    · have := mf.mp m; rw [prod_con, mem_product] at this
      exact mem_product.mpr ⟨this.1.1, mf.mpr ⟨this.1.2, by convert this.2 using 1; ext; simp⟩⟩
    · rw [prod_con, card_product, card_product, Nat.cast_mul, Nat.cast_mul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left ((s _ q (card_toRight_le.trans_lt hD) n).trans (by gcongr)) (by positivity)
end Ideal
section Tags
variable (Mu Tag : Type) [Fintype Mu] [Fintype Tag]
/-- an issued tag (none), or the answer of a test -/
abbrev TE := (Mu × Tag) × Option Bool
/-- a private random function: the judge reads a value, anyone tests a pair -/
@[reducible] noncomputable def tags : Ideal (Mu ⊕ Mu × Tag) (TE Mu Tag) where
  Ω := Mu → Tag
  fin := Fintype.ofFinite _
  ans ω := Sum.elim (fun m => ((m, ω m), none)) fun v => (v, some (decide (ω v.1 = v.2)))
  Gr ω e := ω e.1.1 = e.1.2 ↔ e.2 ≠ some false
  gr_ans ω q := by cases q <;> simp
  ans_gr ω ω' q h := by cases q <;> simpa using h
variable {Mu Tag}
/-- a pair passed the test and was never issued -/
def Orph (D : Finset (TE Mu Tag)) : Prop := ∃ v, (v, some true) ∈ D ∧ (v, none) ∉ D ∧ ∀ t, ((v.1, t), none) ∉ D
theorem tags_step {M : ℕ} {u : ℝ} (hM : M < Fintype.card Tag) (hu : 1 ≤ u * ((Fintype.card Tag - M : ℕ) : ℝ)) : (tags Mu Tag).Step Orph M u 0 := by
  intro D q hD n
  have N0 : (0 : ℝ) < ((Fintype.card Tag - M : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hM
  have u0 : 0 ≤ u := by nlinarith
  rw [zero_mul, add_zero]
  have old : ∀ e, Orph (insert e D) → e.2 = some true ∧ ∀ t o, ((e.1.1, t), o) ∈ D → o = some false := by
    rintro e ⟨v, a, b, c⟩
    simp only [mem_insert, not_or] at a b c
    obtain rfl := a.resolve_right fun a => n ⟨v, a, b.2, fun t => (c t).2⟩
    refine ⟨rfl, fun t o m => ?_⟩
    rcases o with _ | _ | _
    exacts [((c t).2 m).elim, rfl, (n ⟨_, m, (c t).2, fun t => (c t).2⟩).elim]
  rcases q with m | ⟨m, t⟩
  · rw [filter_false_of_mem fun ω _ r => (by cases (old _ r).1), card_empty, Nat.cast_zero]; positivity
  · have : #{ω ∈ (tags Mu Tag).con D | Orph (insert ((tags Mu Tag).ans ω (.inr (m, t))) D)} * (Fintype.card Tag - M) ≤ #((tags Mu Tag).con D) := by
      refine le_trans (Nat.mul_le_mul_left (m := #(univ \ D.image (·.1.2))) _ ?_) ?_
      · rw [card_univ_diff]; exact Nat.sub_le_sub_left (card_image_le.trans hD.le) _
      rw [← card_product]
      refine card_le_card_of_injOn (fun p => Function.update p.1 m p.2) (fun p h => ?_) fun p h p' h' e => ?_
      · obtain ⟨h1, h2⟩ := mem_product.mp h
        refine (Ideal.mem_con _).mpr fun e k => ?_
        by_cases c : e.1.1 = m
        · have : e.2 = some false := (old _ (mf.mp h1).2).2 e.1.2 e.2 (show ((m, e.1.2), e.2) ∈ D from c ▸ k)
          simp only [c, Function.update_self, this, ne_eq, not_true, iff_false]
          exact fun x => (mem_sdiff.mp h2).2 (mem_image.mpr ⟨e, k, x.symm⟩)
        · simp only [Function.update_of_ne c]; exact (Ideal.mem_con _).mp (mf.mp h1).1 e k
      · have a : p.1 m = t := by simpa using (old _ (mf.mp (mem_product.mp h).1).2).1
        have a' : p'.1 m = t := by simpa using (old _ (mf.mp (mem_product.mp h').1).2).1
        refine Prod.ext (funext fun j => ?_) (by simpa using congrFun e m)
        by_cases c : j = m
        · rw [c, a, a']
        · simpa [Function.update_of_ne c] using congrFun e j
    refine le_of_mul_le_mul_right (le_trans (b := (#((tags Mu Tag).con D) : ℝ)) (by exact_mod_cast this) ?_) N0
    rw [mul_right_comm]; exact le_mul_of_one_le_left (by positivity) hu
end Tags
/-- The judge: Tr B μ ev = the statement μ is true in the log B by the evidence ev, which holds the call gates eg and the tag gates et. -/
structure Judge (Ent G Mu Tag : Type) where
  Ev : Type
  Tr : (Ent → Prop) → Mu → Ev → Prop
  mono : ∀ {B B' m e}, (∀ x, B x → B' x) → Tr B m e → Tr B' m e
  eg : Ev → List G
  et : Ev → List (Mu × Tag)
/-- a party of the judged world -/
inductive JP (Qy Ent Mu Tag Ev α : Type) : Type
  | ret (a : α)
  | ask (q : Qy) (k : Ent → JP Qy Ent Mu Tag Ev α)
  | judge (m : Mu) (e : Ev) (k : Option Tag → JP Qy Ent Mu Tag Ev α)
  | ver (v : Mu × Tag) (k : Bool → JP Qy Ent Mu Tag Ev α)
namespace Judge
variable {Qy Ent G Mu Tag α : Type} (j : Judge Ent G Mu Tag) (Hold : Ent → G → Prop)
/-- the pair was issued or passed a test -/
def Vt (D : Finset (Ent ⊕ TE Mu Tag)) (v : Mu × Tag) : Prop := .inr (v, none) ∈ D ∨ .inr (v, some true) ∈ D
def Pass (D : Finset (Ent ⊕ TE Mu Tag)) (m : Mu) (e : j.Ev) : Prop := j.Tr (.inl · ∈ D) m e ∧ (∀ g ∈ j.eg e, ∃ x, .inl x ∈ D ∧ Hold x g) ∧ ∀ v ∈ j.et e, Vt D v
theorem Pass.up {D D' m e} (s : D ⊆ D') (h : j.Pass Hold D m e) : j.Pass Hold D' m e :=
  ⟨j.mono (fun _ a => s a) h.1, fun g a => (h.2.1 g a).imp fun _ x => ⟨s x.1, x.2⟩, fun v a => (h.2.2 v a).imp (s ·) (s ·)⟩
/-- the game; the result lists what was judged -/
noncomputable def real [Inhabited α] : JP Qy Ent Mu Tag j.Ev α → Finset (Ent ⊕ TE Mu Tag) → OP (Qy ⊕ Mu ⊕ Mu × Tag) (Ent ⊕ TE Mu Tag) (α × List (Mu × j.Ev))
  | .ret a, _ => .ret (a, [])
  | .ask q k, D => .ask (.inl q) fun e => e.elim (fun x => real (k x) (insert e D)) fun _ => .ret default
  | .ver v k, D => .ask (.inr (.inr v)) fun e => real (k (e.elim (fun _ => false) (·.2.getD false))) (insert e D)
  | .judge m x k, D => if j.Pass Hold D m x then .ask (.inr (.inl m)) fun e => (real (k (e.getRight?.map (·.1.2))) (insert e D)).bind fun r => .ret (r.1, (m, x) :: r.2) else real (k none) D
theorem real_inv [Inhabited α] [Fintype Mu] [Fintype Tag] (I : Ideal Qy Ent) (ω) (p : JP Qy Ent Mu Tag j.Ev α) (D) :
    let L := (I.prod (tags Mu Tag)).log ω (j.real Hold p D) D; let r := (j.real Hold p D).run ((I.prod (tags Mu Tag)).ans ω)
    (∀ x ∈ r.2, j.Pass Hold L x.1 x.2) ∧ ∀ v, .inr (v, none) ∈ L → .inr (v, none) ∈ D ∨ ∃ e, (v.1, e) ∈ r.2 := by
  induction p generalizing D with
  | ret => exact ⟨nofun, fun _ => .inl⟩
  | ask q k ih => exact (ih _ _).imp_right fun h v m => (h v m).imp_left fun a => (mem_insert.mp a).resolve_left (by simp)
  | ver q k ih => exact (ih _ _).imp_right fun h v m => (h v m).imp_left fun a => (mem_insert.mp a).resolve_left (by simp)
  | judge m x k ih =>
    simp only [real]; split_ifs with h
    · simp only [Ideal.log, OP.run, OP.run_map, Ideal.log_map]
      obtain ⟨a, b⟩ := ih _ _
      refine ⟨List.forall_mem_cons.mpr ⟨h.up _ _ ((subset_insert _ _).trans (Ideal.sub_log _ _ _ _)), a⟩, fun v c => ?_⟩
      rcases b v c with c | ⟨e, c⟩
      · exact (mem_insert.mp c).symm.imp_right fun c => ⟨x, by cases c; exact .head _⟩
      · exact .inr ⟨e, .tail _ c⟩
    · exact ih _ _
end Judge
namespace System
open SealedCell
variable {In Out G T : Type} [Fintype Out] {σ : Sig In Out} (s : System σ G) (vg : ∀ i, (s.t.N i).X → (s.t.N i).W → List T)
  (Imp : Log In Out → (T → Prop) → ℕ → Fact → Prop) (rank : Item s.t.N → ℕ)
/-- Imp B Vt n f: a verifier accepted an object of rank below n that asserts f (Vt = tags that passed); vg = tag gates -/
structure GoodRank (ε : ℝ) : Prop extends s.t.GoodProof ε where
  step : ∀ h B Iss Vt it w, (∀ e, B e → h e.1 = e.2) → s.Fn B Iss → (s.t.N it.i).Valid it.x it.a w → (∀ g ∈ (s.t.N it.i).gates it.x w, Iss g) → (∀ v ∈ vg it.i it.x w, Vt v) →
    ∀ f, s.outs it f → Rule s.Γ (s.m.env h Iss) (s.m.Q h B) (Imp B Vt (rank it)) f
  ax : ∀ h B Iss, (∀ e, B e → h e.1 = e.2) → s.Fn B Iss → s.Γ.Ax (s.m.env h Iss) (s.m.Q h B)
/-- CU: the gates of the table that is decoded for an accepted object are in the record -/
def CU (B : Log In Out) (Iss : G → Prop) (Vt : T → Prop) : Prop := ∀ n f, Imp B Vt n f → ∃ k, s.t.Ok B k ∧ rank k < n ∧ s.outs k f ∧
  (s.t.Val B k → (∀ g ∈ s.t.gs B k, Iss g) ∧ ∀ v ∈ vg k.i k.x (s.t.ext B k), Vt v)
def AcceptsFn (h : In → Out) (B : Log In Out) (Iss : G → Prop) (Vt : T → Prop) (c : Led) : Prop :=
  s.Fn B Iss → Accepted s.Γ (s.m.env h Iss) (s.m.Q h B) (s.m.par h) (fun f => ∃ n, Imp B Vt n f) c
variable {s vg Imp rank}
theorem fn' {ε D Iss} {h : In → Out} (n : ¬ σ.Rb (s.Bad ε) D) (hh : ∀ e ∈ D, h e.1 = e.2) (d0 : s.D0 ⊆ D) (lw : s.Law (· ∈ D)) (is : ∀ x, Iss x → ∃ e ∈ D, s.Hold e x) : s.Fn (· ∈ D) Iss :=
  ⟨⟨h, hh⟩, d0, is, fun c => n (.inl c), fun e m z => n (.inr ⟨e, m, .inr (.inl z)⟩), lw, fun e m z => n (.inr ⟨e, m, .inr (.inr z)⟩)⟩
/-- The main statement, deterministic, in any world -/
theorem accept_gives_witness {ε D h Iss Vt c} (g : s.GoodRank vg Imp rank ε) (n : ¬ σ.Rb (s.Bad ε) D) (hh : ∀ e ∈ D, h e.1 = e.2) (f : s.Fn (· ∈ D) Iss)
    (cu : s.CU vg Imp rank (· ∈ D) Iss Vt) (a : s.AcceptsFn Imp h (· ∈ D) Iss Vt c) : s.Wit h (· ∈ D) Iss c := by
  have J := s.m.good h (· ∈ D) Iss f.col f.zero
  have : _root_.Fact _ := ⟨g.ax h _ _ hh f⟩
  have all : ∀ k u, Imp (· ∈ D) Vt k u → u.True s.Γ (s.m.env h Iss) (s.m.Q h (· ∈ D)) := fun k => by
    induction k using Nat.strong_induction_on with | _ k ih =>
    intro u m
    obtain ⟨it, o, l, m, x⟩ := cu k u m
    have v := Tree.val_of_ok g.toGoodProof (fun _ _ => .inl) n o
    exact (g.step h _ _ _ it _ hh f v (x v).1 (x v).2 u m).sound J (ih _ l)
  exact ⟨J, (a f).reach J fun u ⟨k, m⟩ => all k u m⟩
end System
namespace System
open SealedCell
variable {In Out G Mu Tag Qy : Type} [Fintype Out] [Fintype Mu] [Fintype Tag] {σ : Sig In Out} (s : System σ G) (vg : ∀ i, (s.t.N i).X → (s.t.N i).W → List (Mu × Tag))
  (rank : Item s.t.N → ℕ) (j : Judge (In × Out) G Mu Tag)
instance : Inhabited Led := ⟨{}⟩
/-- acceptance in the judged world: a tag passed, and every evidence for its statement makes the verifier that reads the evidence accept -/
def ImpJ (B : Log In Out) (Vt : Mu × Tag → Prop) (n : ℕ) (f : Fact) : Prop := ∃ v, Vt v ∧ ∀ e, j.Tr B v.1 e →
  ∃ k, s.t.Ok B k ∧ rank k < n ∧ s.outs k f ∧ s.t.gs B k ⊆ j.eg e ∧ vg k.i k.x (s.t.ext B k) ⊆ j.et e
variable (I : Ideal Qy (In × Out)) (fw : I.Ω → In → Out) (A : JP Qy (In × Out) Mu Tag j.Ev Led)
noncomputable def D0J : Finset (In × Out ⊕ TE Mu Tag) := s.D0.disjSum ∅
noncomputable def gameJ := j.real s.Hold A s.D0J
noncomputable def logJ (ω : (I.prod (tags Mu Tag)).Ω) := (I.prod (tags Mu Tag)).log ω (s.gameJ j A) s.D0J
noncomputable def outJ (ω : (I.prod (tags Mu Tag)).Ω) := (s.gameJ j A).run ((I.prod (tags Mu Tag)).ans ω)
/-- the gates of all judged evidence -/
def IssJ (ω : (I.prod (tags Mu Tag)).Ω) (g : G) : Prop := ∃ x ∈ (s.outJ j I A ω).2, g ∈ j.eg x.2
def WinJ (ω : (I.prod (tags Mu Tag)).Ω) : Prop := let B := (· ∈ (s.logJ j I A ω).toLeft)
  s.AcceptsFn (s.ImpJ vg rank j) (fw ω.1) B (s.IssJ j I A ω) (Judge.Vt (s.logJ j I A ω)) (s.outJ j I A ω).1 ∧ ¬ s.Wit (fw ω.1) B (s.IssJ j I A ω) (s.outJ j I A ω).1
variable {s vg rank j I fw}
theorem fnJ (hfw : ∀ ω e, I.Gr ω e → fw ω e.1 = e.2) (hlw : ∀ ω B, (∀ e, B e → I.Gr ω e) → s.Law B) {ε ω} (m : ω ∈ (I.prod (tags Mu Tag)).con s.D0J)
    (n : ¬ σ.Rb (s.Bad ε) (s.logJ j I A ω).toLeft) : (∀ e ∈ (s.logJ j I A ω).toLeft, fw ω.1 e.1 = e.2) ∧ s.Fn (· ∈ (s.logJ j I A ω).toLeft) (s.IssJ j I A ω) :=
  have lg : ∀ e ∈ (s.logJ j I A ω).toLeft, I.Gr ω.1 e := fun e k => Ideal.log_gr _ ω _ _ ((Ideal.mem_con _).mp m) _ (mem_toLeft.mp k)
  ⟨fun e k => hfw _ e (lg e k), fn' n (fun e k => hfw _ e (lg e k)) (fun e k => mem_toLeft.mpr (Ideal.sub_log _ _ _ _ (inl_mem_disjSum.mpr k))) (hlw _ _ lg)
    fun g ⟨x, a, b⟩ => (((j.real_inv s.Hold I ω A s.D0J).1 x a).2.1 g b).imp fun _ y => ⟨mem_toLeft.mpr y.1, y.2⟩⟩
theorem badJ {ε u v : ℝ} {N Q : ℕ} (hu : 0 ≤ u) (hv : 0 ≤ v) (st : I.Step (σ.Rb (s.Bad ε)) N u v) (h0 : ¬ σ.Rb (s.Bad ε) s.D0) (hM : #s.D0 + Q ≤ N)
    (hQ : ∀ ω, ((s.gameJ j A).calls ((I.prod (tags Mu Tag)).ans ω)).length ≤ Q) :
    (I.prod (tags Mu Tag)).PrC s.D0J (fun ω => σ.Rb (s.Bad ε) (s.logJ j I A ω).toLeft) ≤ Q * (u + v * #s.D0) + v * (Q ^ 2 / 2) := by
  have c : #(s.D0J (Mu := Mu) (Tag := Tag)) = #s.D0 := by simp [D0J]
  exact c ▸ Ideal.bound _ hu hv (st.left hu hv) (by rwa [D0J, toLeft_disjSum]) (c ▸ hM) _ hQ
/-- The end statement in the judged world: no forgery term; t = the chance of one guess -/
theorem ledgerJ (hfw : ∀ ω e, I.Gr ω e → fw ω e.1 = e.2) (hlw : ∀ ω B, (∀ e, B e → I.Gr ω e) → s.Law B) {ε u v t : ℝ} {N Q : ℕ} (g : s.GoodRank vg (s.ImpJ vg rank j) rank ε)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (st : I.Step (σ.Rb (s.Bad ε)) N u v) (h0 : ¬ σ.Rb (s.Bad ε) s.D0) (hM : #s.D0 + Q ≤ N) (hN : N < Fintype.card Tag) (t0 : 0 ≤ t)
    (ht : 1 ≤ t * ((Fintype.card Tag - N : ℕ) : ℝ)) (hQ : ∀ ω, ((s.gameJ j A).calls ((I.prod (tags Mu Tag)).ans ω)).length ≤ Q) :
    (I.prod (tags Mu Tag)).PrC s.D0J (s.WinJ vg rank j I fw A) ≤ Q * (u + v * #s.D0) + v * (Q ^ 2 / 2) + Q * t := by
  have o := Ideal.bound (I.prod (tags Mu Tag)) t0 le_rfl ((tags_step hN ht).right t0 le_rfl) (D0 := s.D0J) (by simp [D0J, Orph]) (by simpa [D0J] using hM) _ hQ
  simp only [zero_mul, add_zero] at o
  refine le_trans (Ideal.PrC_mono _ fun ω m ⟨a, n⟩ => ?_) ((Ideal.PrC_or _ _ _ _).trans (add_le_add (badJ A hu hv st h0 hM hQ) o))
  by_contra c; rw [not_or] at c
  obtain ⟨hh, f⟩ := fnJ A hfw hlw m c.1
  obtain ⟨i1, i2⟩ := j.real_inv s.Hold I ω A s.D0J
  refine n (accept_gives_witness g c.1 hh f (fun k x ⟨y, y1, y2⟩ => ?_) a)
  obtain ⟨z, z1⟩ : ∃ z, Sum.inr ((y.1, z), none) ∈ s.logJ j I A ω := by_contra fun q =>
    c.2 ⟨y, mem_toRight.mpr (y1.resolve_left fun r => q ⟨_, r⟩), fun r => q ⟨_, mem_toRight.mp r⟩, fun _ r => q ⟨_, mem_toRight.mp r⟩⟩
  obtain ⟨e, e1⟩ := (i2 _ z1).resolve_left (by simp [D0J])
  obtain ⟨it, b1, b2, b3, b4, b5⟩ := y2 e (j.mono (fun _ => mem_toLeft.mpr) (i1 _ e1).1)
  exact ⟨it, b1, b2, b3, fun _ => ⟨fun g r => ⟨_, e1, b4 r⟩, fun g r => (i1 _ e1).2.2 g (b5 r)⟩⟩
end System
end TowerProofs
