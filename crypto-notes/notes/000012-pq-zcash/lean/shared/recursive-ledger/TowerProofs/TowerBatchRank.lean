import TowerProofs.TowerLeafRank
import TowerProofs.RegistryKeccak
import TowerProofs.LinearScheduleCheck
import TowerProofs.TaggedRegistry
/-! The short tower, rank 1: batches and seals. Only their own oracle is ideal; the rows state real Keccak-f. -/
set_option maxRecDepth 20000
open Classical
namespace TowerProofs.SliceQuantum
open TowerProofs.BlakeCipher hiding words
open ReferenceVerifier SlotProgramsModel Leaf WeightExact ModelParams
open Rgs (dK0 clK)
/-- formats 0..n: digest, rank, layout, the body of the verifier, the format's numbers with their certificates; bat = the format is a batch or a seal -/
structure Bt extends Lf where
  n : ℕ
  fd : Fin (n + 1) → Q × Q
  inj : Function.Injective fun i => (fd i).1
  rk : Fin (n + 1) → ℕ
  ro : Fin (n + 1) → ℕ → List ℕ
  tbl : Fin (n + 1) → ℕ → ℕ ⊕ ℕ
  VT : Array (Array Q)
  bat : Fin (n + 1) → Bool
  body : Fin (n + 1) → List HI
  vk : Fin (n + 1) → Vk
  lv : Fin (n + 1) → (LvC ⊕ UdC) × List LvC
namespace Bt
variable (t : Bt)
noncomputable abbrev π := par t.fd t.inj
@[reducible] noncomputable def NN : NF t.π 1024 := nf t.fd t.inj id Function.injective_id t.ro t.tbl
abbrev q (x : Fin (t.n + 1)) : ReferenceVerifier.Lv := (t.vk x).f.lv.headD ⟨0, 0, 0, 0, 0, 0, 0⟩
def ns (x : Fin (t.n + 1)) : ℕ := (t.vk x).f.ns
def kid (x : Fin (t.n + 1)) : Kid := ⟨t.rk x, t.ns x, [t.fd x], t.body x⟩
def shp (n : ℕ) (l : List ReferenceVerifier.Ins) : Bool := (l.all fun | .opn _ w _ _ => w % 4 = 0 | _ => true) && l.any fun | .stm a _ c => a = 1 ∧ c = n | _ => false
structure OkB (x : Fin (t.n + 1)) : Prop where
  good : (t.vk x).GoodK (t.q x) (t.vk x).f.lv.tail (t.lv x).1 (t.lv x).2
  num : 4 ≤ (t.vk x).f.X ∧ (t.vk x).P = t.KP ∧ t.KP.ncall ≤ 64 * (t.vk x).f.neu ∧ t.rk x < 65536 ∧ t.ns x ≤ 65536
  lay : (after (t.body x)).isEmpty = true ∧ okH (t.ro x) (t.tbl x) kk 1024 (t.rk x) (t.body x) 0 0 [] 0 false = true
  agr : ∃ vid th ptr V, agree t.VT vid th ptr V (t.ns x) 1024 0 (t.body x) (t.vk x).ref = true
  shp : shp (t.ns x) (t.vk x).ref = true
  tag : ∃ G C, Tag.tagK t.VT [t.fd x] (t.ns x) (t.body x) G C = true
def Ok : Prop := t.toLf.Ok ∧ (t.n < 2 ^ 16 ∧ ∀ x l r, t.tbl x l = .inr r → l = 1) ∧ ∀ x, t.bat x → t.OkB x
abbrev O := List TowerField.K × List (List Q) × (ℕ → Q)
noncomputable def p (x : Fin (t.n + 1)) : IOP (List TowerField.K) (NF.Cell0 1024) (List TowerField.K) O := if t.bat x then (t.vk x).VK (coin0 1024) dK0 (t.q x) (t.vk x).f.lv.tail (t.lv x).1 (t.lv x).2 else .rej
/-- the extractor: lanes of slot J, from the decoded table and 24 rounds on it -/
noncomputable def ln (x : Fin (t.n + 1)) (T : List (Tab (List TowerField.K))) (o : O) (J : ℕ) : ℕ → TowerField.K := (clK 1024 (t.vk x) (t.q x) (t.vk x).f.lv.tail (t.lv x).1 (t.lv x).2 (fun _ => ()) T o J).ln
def item (S : List Q) (J : ℕ) : Dg := dg (S.getD (2 * J) 0) (S.getD (2 * J + 1) 0)
/-- the true calls of Keccak-f -/
def RealK (g : KeccakPerm.S × KeccakPerm.S) : Prop := g.2 = KeccakPerm.f g.1
def Φ (x : Fin (t.n + 1)) (T : List (Tab (List TowerField.K))) (o : O) : Prop := ∀ J, 2 * J < t.ns x → t.Row RealK (item (words dK0 (t.vk x).f o.1) J) (t.ln x T o J)
/-- The batch check: the verifier's body passes on the statement S with calls in B -/
def Pass (B : Rows.In × Rows.Out → Prop) (x : Fin (t.n + 1)) (S : List Q) : Prop := t.bat x ∧ ∃ tv pub, Zx tv ∧ SlotProgramsModel.Acc B ⟨t.VT, tv, pub⟩ t.NN (t.kid x) [] S
variable {t} (h : t.Ok)
include h
theorem regd {x} (b : t.bat x) : Regd t.NN t.VT (t.kid x) := have o := h.2.2 x b
  ModelParams.regd t.fd t.inj id Function.injective_id t.ro t.tbl (l := [x]) ⟨o.num.2.2.2.1, by rw [ns, o.good.num.2.2.2.2.1]; positivity, o.num.2.2.2.2, by simp⟩ o.lay.1 (List.forall_mem_singleton.2 o.lay.2) o.tag
theorem safe (x) : (t.p x).Safe (1 / 2 ^ 132) (t.Φ x) [] := by
  unfold p; split; swap; trivial
  have o := h.2.2 x ‹_›; have e := o.good.num.2.2.2.2.1
  refine IOP.Safe.mono (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by have := o.num.1; omega))) (fun T a _ y J m => ?_) (Rgs.clK_ok o.good le_rfl fun _ => ())
  rw [ns, e, pow_succ] at m
  obtain ⟨⟨s1, s2⟩, u⟩ := y J (by omega)
  rw [o.num.2.1] at s1 s2
  refine ⟨⟨_, fun i z k => (s1 i z k).trans ?_, s2⟩, fun c k => u c (k.trans_le o.num.2.2.1)⟩
  cases z with
  | pub j =>
    have w : ∀ i < (t.vk x).f.ns, (words dK0 (t.vk x).f a.1).getD i 0 = dK0 a.1 i := fun i t => by simp [words, R, t]
    rw [item, w _ (by rw [e, pow_succ]; omega), w _ (by rw [e, pow_succ]; omega)]
    match j, h.1.pub i j k with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  | _ => rfl
theorem Pass.ex {B x S} (fn : ∀ z y y', B (z, y) → B (z, y') → y = y') (a : t.Pass B x S) : ∃ o, Ex B t.NN x (t.p x) (t.NN.fd x) [] 0 [] [] o ∧ words dK0 (t.vk x).f o.1 = S := by
  obtain ⟨b, tv, pub, Z, fd, f, u, s, i, e⟩ := a
  obtain ⟨w, -⟩ | ⟨n, -⟩ := s; swap; exact absurd rfl n
  cases w; cases t.NN.fd_inj (a₂ := x) i
  have o := h.2.2 x b; obtain ⟨_, _, _, _, g⟩ := o.agr; have sp := o.shp
  simp only [shp, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at sp
  obtain ⟨v, m⟩ : ∃ v, .stm 1 v (t.vk x).f.ns ∈ (t.vk x).ref := by obtain ⟨i, m, k⟩ := sp.2; cases i <;> simp at k; exact ⟨_, k.1 ▸ k.2 ▸ m⟩
  obtain ⟨ρ, y, -, k⟩ := agree_sound (par := []) (cell_ex fn) Z g e
  obtain ⟨r, c⟩ := Vk.runK (C := cx0 1024 tv ρ y) o.good
  refine ⟨(y, r), by rw [p, if_pos b]; exact run_ex (cx0_std 1024 _ _ _) c (fun _ _ _ _ m => of_decide_eq_true (sp.1 _ m)) _ _ _ _ _ k, ?_⟩
  have s := hi_stm _ _ _ _ _ _ k m; have n := hi_len _ _ _ _ _ _ k m
  dsimp only at s n; rw [← s]; rw [← s, List.length_take] at n
  exact List.ext_getElem (by simp [words, R]; omega) fun i _ t => by
    have : i < (toQ y).length := by simp at t; omega
    simp [words, R, dK0, this]
omit h
abbrev Lg (t : Bt) := Finset (Rows.In × BlakeCipher.Cell t.π)
variable (t) in
/-- f J = the lanes of slot J, decoded from a transcript of format x that the log D accepts -/
def Dec (D : t.Lg) (x : Fin (t.n + 1)) (f : ℕ → ℕ → TowerField.K) : Prop := ∃ tr o, t.NN.fmt.Acc (· ∈ D) x (t.NN.ver t.p x) [] tr o ∧ f = t.ln x (t.NN.fmt.tabs (· ∈ D) x tr) o
variable (t) in
def Know (D : t.Lg) : Prop := ∀ x S, t.Pass (prim t.π (· ∈ D)) x S → ∃ f, t.Dec D x f ∧ ∀ J, 2 * J < t.ns x → t.Row RealK (item S J) (f J)
include h
theorem know {D : t.Lg} {F : Rows.In → BlakeCipher.Cell t.π} (fn : ∀ e ∈ D, F e.1 = e.2) (k : t.NN.Know t.p t.Φ D) : t.Know D := fun x S a => by
  obtain ⟨o, e, rfl⟩ := a.ex h fun z y y' ⟨e, m, u, v⟩ ⟨e', m', u', v'⟩ => (outp z.cv).injective (by rw [← v, ← v', ← fn e m, ← fn e' m', u, u'])
  obtain ⟨tr, a, f⟩ := k x o e; exact ⟨_, ⟨tr, o, a, rfl⟩, f⟩
theorem tagged : t.NN.Tagged rdOf := nf_tagged _ _ _ _ _ _ h.2.1.2
theorem hJ : t.π.J + 1 ≤ 2 ^ 40 := by have := h.2.1.1; show t.n * 2 ^ 22 + (2 ^ 22 - 1) + 1 ≤ _; omega
theorem c0 : t.π.C0.card ≤ 2 ^ 40 := (Finset.card_union_le _ _).trans ((add_le_add Finset.card_image_le Finset.card_image_le).trans (by have := h.2.1.1; rw [Finset.card_univ, Fintype.card_fin, Finset.card_range]; omega))
variable {β : Type} {Q : ℕ} (q0 : Q ≤ 2 ^ 129)
include q0
/-- The seal. G a random function: every seal that passes on logged calls decodes to leaves that pass on true calls of Keccak-f. -/
theorem step1G (A : OP Rows.In (Rows.In × BlakeCipher.Cell t.π) β) (hQ : ∀ ω, (A.calls ((idealG t.π).ans ω)).length ≤ Q) :
    (idealG t.π).Pr (fun ω => ¬ t.Know ((idealG t.π).log ω A ∅)) ≤ NF.b1 (1 / 2 ^ 132) (5 / 6) Q :=
  (Ideal.Pr_mono _ fun ω => mt (know h (Ideal.log_gr _ ω _ _ fun _ m => (Finset.notMem_empty _ m).elim))).trans (NF.knowG' (tagged h) (safe h) (by norm_num) (c0 h) q0 A hQ)
/-- The batch. The same with BLAKE3's cipher ideal, both directions. -/
theorem step1C (A : OP (Rows.In ⊕ (Rows.D × Rows.D) × Rows.Out) (Rows.In × BlakeCipher.Cell t.π) β) (hQ : ∀ ω, (A.calls ((ideal t.π (hJ h)).ans ω)).length ≤ Q) :
    (ideal t.π (hJ h)).Pr (fun ω => ¬ t.Know ((ideal t.π (hJ h)).log ω A ∅)) ≤ NF.b1 (1 / 2 ^ 132) (5 / 6) Q :=
  (Ideal.Pr_mono _ fun ω => mt (know h (Ideal.log_gr _ ω _ _ fun _ m => (Finset.notMem_empty _ m).elim))).trans (NF.knowC' (tagged h) (safe h) (by norm_num) (c0 h) q0 (hJ h) A hQ)
end Bt
open Bt
variable (t : Bt) (c : Ce)
/-- each item has a bare leaf (list L, true Keccak calls) or is a member of a seal of the list U that passes on the calls B -/
def T2 (P : SealedCell.Par) (B : Rows.In × Rows.Out → Prop) (L : List (Dg × (ℕ → TowerField.K))) (U : List (Fin (t.n + 1) × List Q)) (S : SealedCell.Qy → Prop) (s : SealedCell.Led) : Prop :=
  SealedCell.Led0 (SealedCell.real c.C fun _ _ _ => False) P c.hd S (fun y => (∃ ln, (y, ln) ∈ L ∧ t.Row RealK y ln) ∨ ∃ u ∈ U, t.Pass B u.1 u.2 ∧ ∃ J, 2 * J < t.ns u.1 ∧ y = item u.2 J) s
/-- the same chain passes L0 on true Keccak calls, with one decoded leaf a slot added -/
def GoodFrame (D : t.Lg) : Prop := ∀ P L U S s, T2 t c P (prim t.π (· ∈ D)) L U S s →
  ∃ L', L'.length ≤ (U.map fun u => t.ns u.1).sum ∧ (∀ y ∈ L', ∃ x f J, t.Dec D x f ∧ y.2 = f J) ∧ L0 t.toLf c P RealK (L ++ L') S s
variable {t}
theorem good2 {D} (k : t.Know D) : GoodFrame t c D := fun P L U S s a => by
  have : ∃ L' : List (Dg × (ℕ → TowerField.K)), L'.length ≤ (U.map fun u => t.ns u.1).sum ∧ (∀ y ∈ L', ∃ x f J, t.Dec D x f ∧ y.2 = f J) ∧
      ∀ u ∈ U, t.Pass (prim t.π (· ∈ D)) u.1 u.2 → ∀ J, 2 * J < t.ns u.1 → ∃ ln, (item u.2 J, ln) ∈ L' ∧ t.Row RealK (item u.2 J) ln := by
    clear a; induction U with
    | nil => exact ⟨[], le_rfl, nofun, nofun⟩
    | cons u U ih =>
      obtain ⟨W, a, b, e⟩ := ih
      by_cases r : t.Pass (prim t.π (· ∈ D)) u.1 u.2
      · obtain ⟨f, v, w⟩ := k _ _ r
        exact ⟨(List.range (t.ns u.1)).map (fun J => (item u.2 J, f J)) ++ W, by simpa using a, List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun J _ => ⟨_, f, J, v, rfl⟩, b⟩, List.forall_mem_cons.2
          ⟨fun _ J m => ⟨_, List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.2 (by omega))), w J m⟩, fun y m z J n => (e y m z J n).imp fun _ z => ⟨List.mem_append_right _ z.1, z.2⟩⟩⟩
      · exact ⟨W, a.trans (by simp), b, List.forall_mem_cons.2 ⟨fun z => (r z).elim, e⟩⟩
  exact this.imp fun W ⟨u, v, w⟩ => ⟨u, v, SealedCell.Led0.mono (fun _ => id) (by
    rintro _ (⟨_, m, r⟩ | ⟨x, m, r, J, n, rfl⟩)
    exacts [⟨_, List.mem_append_left _ m, r⟩, (w x m r J n).imp fun _ z => ⟨List.mem_append_right _ z.1, z.2⟩]) a⟩
/-- The seal's bound (step1G), restated for the chain: it also bounds the failure of GoodFrame. -/
theorem node_fail_bound (h : t.Ok) {β : Type} {Q : ℕ} (q0 : Q ≤ 2 ^ 129) (A : OP Rows.In (Rows.In × BlakeCipher.Cell t.π) β) (hQ : ∀ ω, (A.calls ((idealG t.π).ans ω)).length ≤ Q) :
    (idealG t.π).Pr (fun ω => ¬ GoodFrame t c ((idealG t.π).log ω A ∅)) ≤ NF.b1 (1 / 2 ^ 132) (5 / 6) Q := (Ideal.Pr_mono _ fun _ => mt (good2 c)).trans (step1G h q0 A hQ)
#print axioms node_fail_bound
#print axioms Bt.step1C
end TowerProofs.SliceQuantum
