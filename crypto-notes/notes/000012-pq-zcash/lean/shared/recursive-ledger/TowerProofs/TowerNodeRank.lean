import TowerProofs.TowerAcceptance
import TowerProofs.SidesGood
import TowerProofs.ReferenceAssembled
/-! The short tower, rank 2: one plain node over batches. Only its own oracle is ideal; the rows state real BLAKE3 compressions. -/
set_option maxRecDepth 20000
set_option synthInstance.maxSize 4000
open Classical
namespace TowerProofs.SliceQuantum
open TowerProofs.BlakeCipher hiding words
open ReferenceVerifier SlotProgramsModel Leaf WeightExact ModelParams Bt
open Rgs (dK0)
/-- T = programs by table number; a node x runs the program T (f x).tab, the text m over the batch ch x -/
structure Nt extends Bt where
  bv : ℕ → ℕ
  T : ℕ → Prog
  ch : Fin (n + 1) → Fin (n + 1)
namespace Nt
variable (t : Nt) (x : Fin (t.n + 1))
abbrev f : ReferenceVerifier.Fmt := (t.vk x).f
abbrev P : Prog := t.T (t.f x).tab
def tab (i : ℕ) (y : ℕ → ℕ → Q) : Q := if i < 11 then tabN i y else tabP (t.T i) y (inner (t.T i).view y)
/-- the exact values of all tables -/
def tv (i : ℕ) (v : List (List Q)) : Q := t.tab i (vx v)
noncomputable def TB : TowerProofs.T2 Q := epsilon fun TB => Tabs (t.f x) (t.P x) TB t.tv
structure OkN : Prop where
  good : ∀ TB, ReferenceVerifier.Good (t.f x) (t.P x) TB (t.q x) (t.f x).lv.tail (t.lv x).1 (t.lv x).2
  num : 4 ≤ (t.f x).X ∧ 11 ≤ (t.f x).tab ∧ (t.f x).nm = 0 ∧ (t.f x).np = 2 ∧ t.ns x = 2 * 2 ^ (t.f x).gg ∧ t.rk x < 65536 ∧ t.ns x ≤ 65536 ∧ t.bat (t.ch x)
  lay : (after (t.body x)).isEmpty = true ∧ okH (t.ro x) (t.tbl x) kk 1024 (t.rk x) (t.body x) 0 0 [] 0 false = true
  agr : ∃ vid th ptr V, agree t.VT vid th ptr V (t.ns x) 1024 0 (t.body x) (t.f x).ref = true
  shp : shp (t.ns x) (t.f x).ref = true
  tag : ∃ G C, Tag.tagK t.VT [t.fd x] (t.ns x) (t.body x) G C = true
  txt : (t.P x).view = t.VT ∧ ∃ (σ : Type) (A : Adv σ) (s : σ), check (t.P x) A s ((Top.m (t.kid (t.ch x))).pg t.bv) = true
def Ok : Prop := t.toBt.Ok ∧ bitOk t.VT t.bv = true ∧ ∀ x, ¬ t.bat x → t.OkN x
noncomputable def p2 : IOP (List TowerField.K) (NF.Cell0 1024) (List TowerField.K) O := if t.bat x then t.p x else VQ (coin0 1024) dK0 (t.f x) (t.P x) (t.TB x) (t.q x) (t.f x).lv.tail (t.lv x).1 (t.lv x).2
/-- the extractor: client al of the decoded table -/
noncomputable def cl (T : List (Tab (List TowerField.K))) (o : O) (al : ℕ) : Rows.Client :=
  (kl (t.f x)).cl (((coin0 1024).core (t.f x).X dK0 ((kl (t.f x)).sys (t.P x)) ((t.f x).LN + 10) (lv0 (coin0 1024) dK0 (t.f x) (t.q x) (t.lv x).1) (lvs (coin0 1024) dK0 (t.f x) 1 (t.f x).lv.tail (t.lv x).2)).X T o) al
/-- the calls that a client holds -/
def Gs (W : Rows.Client) (g : Rows.In × Rows.Out) : Prop := ∃ c d, (t.P x).ct[ctq (t.P x).inb c]? = some d ∧ g = Rows.gate (W.cal c) d
/-- the true calls of BLAKE3's cipher -/
def RealB (g : Rows.In × Rows.Out) : Prop := g.2 = Rows.E g.1
def dgs (S : List Q) (al : ℕ) : List Q := [S.getD (2 * al) 0, S.getD (2 * al + 1) 0]
/-- W holds true calls only; on them the child passes on a list with digest d -/
def Holds (W : Rows.Client) (d : List Q) : Prop := (∀ g, t.Gs x W g → RealB g) ∧ ∃ S, S.length = t.ns (t.ch x) ∧ t.Pass (t.Gs x W) (t.ch x) S ∧ Dig (t.Gs x W) (t.rk (t.ch x)) S d
def Φ2 (T : List (Tab (List TowerField.K))) (o : O) : Prop := if t.bat x then t.Φ x T o else ∀ al, 2 * al < t.ns x → t.Holds x (t.cl x T o al) (dgs (words dK0 (t.f x) o.1) al)
/-- The node check -/
def PassN (B : Rows.In × Rows.Out → Prop) (S : List Q) : Prop := ¬ t.bat x ∧ ∃ pub, SlotProgramsModel.Acc B ⟨t.VT, t.tv, pub⟩ t.NN (t.kid x) [] S
variable {t x}
theorem zx : Zx t.tv := fun i f f' a => congrArg (t.tab i) (by
  funext i y; unfold vx; induction a generalizing i with
  | nil => rfl
  | cons a _ ih => cases i; exacts [a y, ih _])
theorem tabs (o : t.OkN x) : Tabs (t.f x) (t.P x) (t.TB x) t.tv :=
  epsilon_spec (tabs_ex t.tab (fun i => by unfold tab; split; exacts [ProgramTables.tabN_ml ‹_›, ProgramTables.tabP_ml _ _]) (fun i l => funext fun _ => if_pos l) (funext fun _ => if_neg (by have := o.num.2.1; omega)))
variable (h : t.Ok)
include h
theorem regdBatch (x) : Regd t.NN t.VT (t.kid x) := by
  by_cases b : t.bat x; exact Bt.regd h.1 b
  have o := h.2.2 x b
  exact ModelParams.regd t.fd t.inj id Function.injective_id t.ro t.tbl (l := [x]) ⟨o.num.2.2.2.2.2.1, by rw [o.num.2.2.2.2.1]; positivity, o.num.2.2.2.2.2.2.1, by simp⟩ o.lay.1 (List.forall_mem_singleton.2 o.lay.2) o.tag
theorem safe2 (x) : (t.p2 x).Safe (1 / 2 ^ 132) (t.Φ2 x) [] := by
  unfold p2 Φ2; split; exact Bt.safe h.1 x
  have o := h.2.2 x ‹_›; obtain ⟨n1, -, n3, n4, n5, -, -, n8⟩ := o.num; obtain ⟨v, _, _, _, c⟩ := o.txt
  refine IOP.Safe.mono (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))) (fun T a _ y al m => ?_) (safeQ dK0 (o.good _) (by show 4096 ≤ 1 + 4 * 1024; omega) (tabs o))
  obtain ⟨r1, r2, r3⟩ := y.2 al (by omega)
  obtain ⟨par, S, l, k, d⟩ := client_sem (B := t.Gs x (t.cl x T a al)) (N := t.NN) c (v ▸ h.2.1) (v ▸ regdBatch h _) _ _ r2 r3 fun c d e => ⟨c, d, e, rfl⟩
  obtain rfl : par = [] := have ⟨_, _, _, s, _⟩ := k; s.elim (·.2) fun n => absurd rfl n.1
  refine ⟨by rintro _ ⟨c, d, e, rfl⟩; exact Rows.n4_sound _ _ (r1 c d e), S, l, ⟨n8, _, _, zx, v ▸ k⟩, ?_⟩
  simpa [pb, pubV, n3, n4, dgs, Nat.mul_comm, Bt.kid] using d
theorem PassN.ex {B S} (fn : ∀ z y y', B (z, y) → B (z, y') → y = y') (a : t.PassN x B S) : ∃ o, Ex B t.NN x (t.p2 x) (t.NN.fd x) [] 0 [] [] o ∧ words dK0 (t.f x) o.1 = S := by
  obtain ⟨b, pub, fd, f, u, s, i, e⟩ := a
  obtain ⟨w, -⟩ | ⟨n, -⟩ := s; swap; exact absurd rfl n
  cases w; cases t.NN.fd_inj (a₂ := x) i
  have o := h.2.2 x b; obtain ⟨_, _, _, _, g⟩ := o.agr; have sp := o.shp
  simp only [Bt.shp, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at sp
  obtain ⟨v, m⟩ : ∃ v, .stm 1 v (t.f x).ns ∈ (t.f x).ref := by obtain ⟨i, m, k⟩ := sp.2; cases i <;> simp at k; exact ⟨_, k.1 ▸ k.2 ▸ m⟩
  obtain ⟨ρ, y, -, k⟩ := agree_sound (par := []) (cell_ex fn) zx g e
  obtain ⟨r, c⟩ := runQ (cx0 1024 t.tv ρ y) (o.good _) (tabs o)
  refine ⟨(y, r), by rw [p2, if_neg b]; exact run_ex (cx0_std 1024 _ _ _) c (fun _ _ _ _ m => of_decide_eq_true (sp.1 _ m)) _ _ _ _ _ k, ?_⟩
  have s := hi_stm _ _ _ _ _ _ k m; have n := hi_len _ _ _ _ _ _ k m
  dsimp only at s n; rw [← s]; rw [← s, List.length_take] at n
  exact List.ext_getElem (by simp [words, R]; omega) fun i _ t => by
    have : i < (toQ y).length := by simp at t; omega
    simp [words, R, dK0, this]
omit h
variable (t) in
def DecN (D : t.Lg) (x : Fin (t.n + 1)) (W : ℕ → Rows.Client) : Prop := ∃ tr o, t.NN.fmt.Acc (· ∈ D) x (t.NN.ver t.p2 x) [] tr o ∧ W = t.cl x (t.NN.fmt.tabs (· ∈ D) x tr) o
variable (t) in
def KnowHonest (D : t.Lg) : Prop := t.Know D ∧ ∀ x S, t.PassN x (prim t.π (· ∈ D)) S → ∃ W, t.DecN D x W ∧ ∀ al, 2 * al < t.ns x → t.Holds x (W al) (dgs S al)
include h
theorem knowLayouts {D : t.Lg} {F : Rows.In → BlakeCipher.Cell t.π} (fn : ∀ e ∈ D, F e.1 = e.2) (k : t.NN.Know t.p2 t.Φ2 D) : t.KnowHonest D := by
  refine ⟨Bt.know h.1 fn fun x o e => ?_, fun x S a => ?_⟩
  · by_cases b : t.bat x
    · have := k x o (by rwa [p2, if_pos b]); simp only [NF.ver, p2, Φ2, if_pos b] at this; exact this
    · rw [Bt.p, if_neg b] at e; cases e
  · obtain ⟨o, e, rfl⟩ := a.ex h fun z y y' ⟨e, m, u, v⟩ ⟨e', m', u', v'⟩ => (outp z.cv).injective (by rw [← v, ← v', ← fn e m, ← fn e' m', u, u'])
    obtain ⟨tr, c, f⟩ := k x o e; rw [Φ2, if_neg a.1] at f; exact ⟨_, ⟨tr, o, c, rfl⟩, f⟩
/-- G a random function, one event for seals and nodes. -/
theorem step2G {β : Type} {Q : ℕ} (q0 : Q ≤ 2 ^ 129) (A : OP Rows.In (Rows.In × BlakeCipher.Cell t.π) β) (hQ : ∀ ω, (A.calls ((idealG t.π).ans ω)).length ≤ Q) :
    (idealG t.π).Pr (fun ω => ¬ t.KnowHonest ((idealG t.π).log ω A ∅)) ≤ NF.b1 (1 / 2 ^ 132) (5 / 6) Q :=
  (Ideal.Pr_mono _ fun ω => mt (knowLayouts h (Ideal.log_gr _ ω _ _ fun _ m => (Finset.notMem_empty _ m).elim))).trans (NF.knowG' (Bt.tagged h.1) (safe2 h) (by norm_num) (Bt.c0 h.1) q0 A hQ)
omit h
/-! the test -/
variable (t) {σ τ ρ : Type}
def pre : Nt := { t with T := fun i => { t.T i with view := t.VT }, vk := fun x => { t.vk x with f := { t.f x with cls := ((t.P x).cls.getD · 0), ct := ctOf (t.P x) } } }
def norm : Nt := { t.pre with toBt := t.pre.toBt.norm }
variable (b : AdB (t.n + 1)) (A : Fin (t.n + 1) → Adv σ × σ) (x : Fin (t.n + 1))
def n1 : Bool := let y := A x; check (t.P x) y.1 y.2 ((Top.m (t.kid (t.ch x))).pg t.bv)
def n2 : Bool := let r := (t.f x).ref; agree t.VT b.vid 999999 b.ptr (b.V x r) (t.ns x) 1024 0 (t.body x) r && (shp (t.ns x) r && t.tg x r)
def n3 : Bool := let f := t.f x; (after (t.body x)).isEmpty && okH (t.ro x) (t.tbl x) kk 1024 (t.rk x) (t.body x) 0 0 [] 0 false && (sides f (t.P x)).all id &&
  decide ((0 < f.lv.length ∧ (t.q x).fb = 1 ∧ ReferenceVerifier.Bot f (t.q x) f.lv.tail (t.lv x).2 (t.lv x).1) ∧ 4 ≤ f.X ∧ 11 ≤ f.tab ∧ f.nm = 0 ∧ f.np = 2 ∧ t.ns x = 2 * 2 ^ f.gg ∧ t.rk x < 65536 ∧ t.ns x ≤ 65536 ∧ t.bat (t.ch x))
def parts : List (Unit → Bool) := (fun _ => bitOk t.VT t.bv) :: (List.finRange (t.n + 1)).flatMap fun x => [fun _ => t.bat x || t.n1 A x, fun _ => t.bat x || t.n2 b x, fun _ => t.bat x || t.n3 x]
/-- The test of the whole tower -/
def ok (c : Ce) (a : AdL τ ρ) : Bool := tasks ((fun _ => t.pre.toBt.ok b c a) :: t.norm.parts b A)
variable {t b A}
attribute [local irreducible] ReferenceVerifier.agree Tag.tagK okH SlotProgramsModel.check Fmt.ref ReferenceVerifier.Bot sides Bt.ok in
theorem ok_all {c} {a : AdL τ ρ} (h : t.ok b A c a = true) : t.norm.Ok ∧ c.Ok t.norm.toLf := by
  simp only [ok, tasks_iff, parts, List.forall_mem_cons, List.forall_mem_flatMap, List.mem_finRange, true_implies, List.not_mem_nil, false_implies, implies_true, and_true] at h
  refine ⟨⟨(Bt.ok_all h.1).1, h.2.1, fun x o => ?_⟩, (Bt.ok_all h.1).2⟩
  have := h.2.2 x
  simp only [o, Bool.false_or, n1, n2, n3, Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨a0, ⟨a1, a2⟩, ⟨⟨a3, a4⟩, a5⟩, a6, a7⟩ := this
  exact ⟨fun _ => good_of_sides _ a5 rfl rfl ⟨by have := a6.1; revert this; unfold Bt.q; cases (t.norm.vk x).f.lv <;> simp, a6.2⟩ ⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩, a7, ⟨a3, a4⟩, ⟨_, _, _, _, a1⟩, a2.1, ⟨_, _, a2.2⟩, rfl, _, _, _, a0⟩
#print axioms ok_all
#print axioms step2G
end Nt
end TowerProofs.SliceQuantum
