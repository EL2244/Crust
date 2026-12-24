import TowerProofs.IopCompilation
/-! The induction for a signed (certified) oracle: every decoded call is in the log or is a forgery. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype
namespace TowerProofs
/-- One proof system of the evidence tree. G = gates: a call (or a part of a call) with its certificate, as a circuit holds it. -/
structure Node {In Out : Type} (σ : Sig In Out) (G : Type) where
  (X Msg S α W : Type)
  F : Fmt σ X Msg S
  ver : X → IOP Msg Out S α
  /-- the extractor reads the tables and the verifier's output -/
  E : X → List (Tab S) → α → W
  /-- the claims that the verifier exports in place of deciding them are true (no oracle) -/
  Tru : X → α → Prop
  /-- the circuit's rows hold, and the claims inherited from the children are true (no oracle) -/
  Valid : X → α → W → Prop
  gates : X → W → List G
structure Item {In Out G ι : Type} {σ : Sig In Out} (N : ι → Node σ G) where
  i : ι
  x : (N i).X
  tr : (N i).F.Tr
  a : (N i).α
structure Tree {In Out : Type} (σ : Sig In Out) (G : Type) where
  ι : Type
  N : ι → Node σ G
  /-- which system a coin input belongs to -/
  sep : In → ι
  /-- the oracle-free check of the certificate -/
  V : G → Prop
  /-- further facts on the log about an item -/
  Side : Log In Out → Item N → Prop
  /-- the LIVE children, read off the witness; the log fills in unread parts of coin cells -/
  kids : Log In Out → (it : Item N) → (N it.i).W → List (Item N)
namespace Tree
variable {In Out G : Type} {σ : Sig In Out} (t : Tree σ G)
/-- accepted with all calls in B, and the exported claims are true -/
def Ok (B : Log In Out) (it : Item t.N) : Prop :=
  (t.N it.i).F.Acc B it.x ((t.N it.i).ver it.x) [] it.tr it.a ∧ (t.N it.i).Tru it.x it.a ∧ t.Side B it
/-- straight-line extraction from the log -/
noncomputable def ext (B : Log In Out) (it : Item t.N) : (t.N it.i).W := (t.N it.i).E it.x ((t.N it.i).F.tabs B it.x it.tr) it.a
noncomputable def gs (B : Log In Out) (it : Item t.N) : List G := (t.N it.i).gates it.x (t.ext B it)
noncomputable def ks (B : Log In Out) (it : Item t.N) : List (Item t.N) := t.kids B it (t.ext B it)
def Val (B : Log In Out) (it : Item t.N) : Prop := (t.N it.i).Valid it.x it.a (t.ext B it)
/-- a derivation inside the log. Iss g: the call of the gate g was made through the certifying interface -/
inductive Der (B : Log In Out) (Iss : G → Prop) : Item t.N → Prop
  | mk {it} : t.Ok B it → t.Val B it → (∀ g ∈ t.gs B it, Iss g) → (∀ k ∈ t.ks B it, Der B Iss k) → Der B Iss it
/-- the extractor's walk down from it, through accepted items only, meets a valid certificate on a call that was not issued -/
inductive Forge (B : Log In Out) (Iss : G → Prop) : Item t.N → Prop
  | here {it g} : t.Ok B it → g ∈ t.gs B it → t.V g → ¬ Iss g → Forge B Iss it
  | down {it k} : t.Ok B it → (∀ g ∈ t.gs B it, Iss g) → k ∈ t.ks B it → Forge B Iss k → Forge B Iss it
variable [Fintype Out]
def Φ (i : t.ι) (x : (t.N i).X) (T : List (Tab (t.N i).S)) (a : (t.N i).α) : Prop := (t.N i).Tru x a → (t.N i).Valid x a ((t.N i).E x T a)
/-- The hypotheses on the proof systems. -/
structure GoodProof (ε : ℝ) : Prop where
  /-- round-by-round knowledge soundness of every IOP -/
  rbr : ∀ i x, ((t.N i).ver x).Safe ε (t.Φ i x) []
  /-- domain separation of coin inputs -/
  sep : ∀ i B x tr z, (t.N i).F.Chain B x tr z → t.sep z = i
  /-- the rows check every gate's certificate -/
  cert : ∀ i x a w, (t.N i).Valid x a w → ∀ g ∈ (t.N i).gates x w, t.V g
/-- Fn = a property of the log and the issued calls (part of a function, collision-free, issued calls are logged). -/
structure Good (ε : ℝ) (Fn : Log In Out → (G → Prop) → Prop) : Prop extends t.GoodProof ε where
  /-- circuit = check: rows and logged gates make every live child accepted, with true exports -/
  faith : ∀ B Iss it w, Fn B Iss → (t.N it.i).Valid it.x it.a w → t.Side B it → (∀ g ∈ (t.N it.i).gates it.x w, Iss g) → ∀ k ∈ t.kids B it w, t.Ok B k
def Bad (ε : ℝ) (B : Log In Out) (e : In × Out) : Prop := (t.N (t.sep e.1)).F.Bad ε (t.N _).ver (t.Φ _) B e
theorem bad_density {ε} (he : 0 ≤ ε) (B z) : (#{y | t.Bad ε B (z, y)} : ℝ) ≤ ε * Fintype.card Out := by
  convert (t.N (t.sep z)).F.bad_density (t.N _).ver (t.Φ _) he B z
  rfl
variable {t} {ε : ℝ} {Fn : Log In Out → (G → Prop) → Prop} {Iss : G → Prop} {Bad' : Log In Out → In × Out → Prop} {D : Finset (In × Out)}
theorem val_of_ok (g : t.GoodProof ε) (hb : ∀ B e, t.Bad ε B e → Bad' B e) (hD : ¬ σ.Rb Bad' D) {it} (o : t.Ok (· ∈ D) it) : t.Val (· ∈ D) it :=
  (t.N it.i).F.readout (Φ := t.Φ it.i) (fun B e b => hb B e (by
    obtain ⟨c, x, tr, h, r⟩ := b
    have := g.sep _ _ _ _ _ h
    unfold Bad; rw [this]; exact ⟨c, x, tr, h, r⟩)) hD (g.rbr _ _) o.1 o.2.1
/-- induction along any well-founded order that the live children descend -/
theorem der_or_forge_wf (g : t.Good ε Fn) (hb : ∀ B e, t.Bad ε B e → Bad' B e) (hD : ¬ σ.Rb Bad' D) (fn : Fn (· ∈ D) Iss)
    {r : Item t.N → Item t.N → Prop} (wf : WellFounded r)
    (hr : ∀ it, t.Ok (· ∈ D) it → t.Val (· ∈ D) it → (∀ g ∈ t.gs (· ∈ D) it, Iss g) → ∀ k ∈ t.ks (· ∈ D) it, r k it)
    (it) (o : t.Ok (· ∈ D) it) : t.Der (· ∈ D) Iss it ∨ t.Forge (· ∈ D) Iss it := by
  induction it using wf.induction with | _ it ih =>
  have v := val_of_ok g.toGoodProof hb hD o
  refine or_iff_not_imp_right.mpr fun n => ?_
  have h : ∀ x ∈ t.gs (· ∈ D) it, Iss x := fun x m => by_contra fun c => n (.here o m (g.cert _ _ _ _ v x m) c)
  exact .mk o v h fun k m => (ih k (hr it o v h k m) (g.faith _ _ _ _ fn v o.2.2 h k m)).resolve_right fun f => n (.down o h m f)
/-- the parent's rows force a lower rank on each live child -/
def Ranked (t : Tree σ G) (Fn : Log In Out → (G → Prop) → Prop) (rank : Item t.N → ℕ) : Prop :=
  ∀ B Iss it w, Fn B Iss → (t.N it.i).Valid it.x it.a w → (∀ g ∈ (t.N it.i).gates it.x w, Iss g) → ∀ k ∈ t.kids B it w, rank k < rank it
theorem der_or_forge (g : t.Good ε Fn) (hb : ∀ B e, t.Bad ε B e → Bad' B e) (hD : ¬ σ.Rb Bad' D) (fn : Fn (· ∈ D) Iss)
    {rank} (hr : t.Ranked Fn rank) (it) (o : t.Ok (· ∈ D) it) : t.Der (· ∈ D) Iss it ∨ t.Forge (· ∈ D) Iss it :=
  der_or_forge_wf g hb hD fn (InvImage.wf rank Nat.lt_wfRel.wf) (fun it _ v h k m => hr _ _ it _ fn v h k m) it o
omit [Fintype Out] in
/-- export semantics: a meaning that every valid step passes up holds of every derivation -/
theorem Der.mean {B : Log In Out} {Mean : Item t.N → Prop}
    (step : ∀ it w, (t.N it.i).Valid it.x it.a w → t.Side B it → (∀ g ∈ (t.N it.i).gates it.x w, Iss g) → (∀ k ∈ t.kids B it w, Mean k) → Mean it)
    {it} (d : t.Der B Iss it) : Mean it := by
  induction d with | mk o v h _ ih => exact step _ _ v o.2.2 h ih
/-- the forger's list: all gates down to depth n. It reads neither V nor the truth of any claim. -/
noncomputable def walk (t : Tree σ G) (B : Log In Out) : ℕ → Item t.N → List G
  | 0, it => t.gs B it
  | n + 1, it => t.gs B it ++ (t.ks B it).flatMap (walk t B n)
theorem Forge.walk (g : t.Good ε Fn) (hb : ∀ B e, t.Bad ε B e → Bad' B e) (hD : ¬ σ.Rb Bad' D) (fn : Fn (· ∈ D) Iss) {rank} (hr : t.Ranked Fn rank)
    {it} (f : t.Forge (· ∈ D) Iss it) : ∀ n, rank it ≤ n → ∃ x ∈ t.walk (· ∈ D) n it, t.V x ∧ ¬ Iss x := by
  induction f with
  | here _ m v i => exact fun n _ => ⟨_, by cases n; exacts [m, List.mem_append_left _ m], v, i⟩
  | down o h m _ ih =>
    intro n l
    have := hr _ _ _ _ fn (val_of_ok g.toGoodProof hb hD o) h _ m
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    obtain ⟨x, a, b⟩ := ih n (by omega)
    exact ⟨x, List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, m, a⟩), b⟩
end Tree

/-! Unbounded depth: acyclicity is a database property. -/
namespace Sig
variable {In Out G : Type} (σ : Sig In Out) (Hold : In × Out → G → Prop) (lst : Log In Out → In → Finset G)
/-- e' is shown by one of the gates that are listed below the input of e -/
def Edge (D : Finset (In × Out)) (e' e : In × Out) : Prop := e ∈ D ∧ e' ∈ D ∧ ∃ g ∈ lst (σ.Reach (· ∈ D) (σ.W e.1)) e.1, Hold e' g
def Rc (Bad : Log In Out → In × Out → Prop) (D : Finset (In × Out)) : Prop := σ.Rb Bad D ∨ ¬ WellFounded (σ.Edge Hold lst D)
noncomputable def L2 (D : Finset (In × Out)) (x : In) : Finset G := (insert x (D.image (·.1))).biUnion fun z => lst (σ.Reach (· ∈ D) (σ.W z)) z
variable {σ Hold lst}
theorem wf_insert {D : Finset (In × Out)} {n} (hy : σ.dg n ∉ σ.L1 D n.1) (h2 : ∀ g ∈ σ.L2 lst D n.1, ¬ Hold n g) :
    WellFounded (σ.Edge Hold lst (insert n D)) ↔ WellFounded (σ.Edge Hold lst D) := by
  constructor
  · exact Subrelation.wf fun ⟨a, b, g, m, h⟩ => ⟨mem_insert_of_mem a, mem_insert_of_mem b, g, by rwa [reach_insert hy (mem_insert_of_mem a)], h⟩
  intro wf
  have key : ∀ e' e, σ.Edge Hold lst (insert n D) e' e → e' ∈ D ∧ (e ∈ D → σ.Edge Hold lst D e' e) := by
    rintro e' e ⟨a, b, g, m, h⟩
    rw [reach_insert hy a] at m
    have : e' ∈ D := by
      rcases mem_insert.mp b with rfl | b
      · refine (h2 g (mem_biUnion.mpr ⟨e.1, ?_, m⟩) h).elim
        rcases mem_insert.mp a with rfl | a
        exacts [mem_insert_self _ _, mem_insert_of_mem (mem_image_of_mem _ a)]
      · exact b
    exact ⟨this, fun c => ⟨c, this, g, m, h⟩⟩
  have old : ∀ e, e ∈ D → Acc (σ.Edge Hold lst (insert n D)) e := fun e => by
    induction e using wf.induction with | _ e ih => exact fun c => ⟨_, fun e' r => ih e' ((key _ _ r).2 c) (key _ _ r).1⟩
  exact ⟨fun e => ⟨_, fun e' r => old e' (key _ _ r).1⟩⟩
theorem flipc {Bad} {D : Finset (In × Out)} {n} (hy : σ.dg n ∉ σ.L1 D n.1) (h2 : ∀ g ∈ σ.L2 lst D n.1, ¬ Hold n g) :
    σ.Rc Hold lst Bad (insert n D) ↔ σ.Rc Hold lst Bad D ∨ Bad (σ.Reach (· ∈ D) (σ.W n.1)) n := by
  rw [Rc, Rc, flip hy, wf_insert hy h2]; tauto
theorem not_rc_empty {Bad} : ¬ σ.Rc Hold lst Bad ∅ :=
  fun h => h.elim not_rb_empty fun n => n ⟨fun e => ⟨_, fun _ r => absurd r.1 (by simp)⟩⟩
theorem L2_card {k} (hk : ∀ B z, #(lst B z) ≤ k) (D x) : #(σ.L2 lst D x) ≤ (#D + 1) * k :=
  (card_biUnion_le_card_mul _ _ k fun _ _ => hk _ _).trans (Nat.mul_le_mul_right _ ((card_insert_le _ _).trans (Nat.succ_le_succ card_image_le)))
variable [Fintype Out]
theorem flipc_in {Bad} {p p' ε : ℝ} (hp : ∀ x d, (#{y | σ.dg (x, y) = d} : ℝ) ≤ p * Fintype.card Out)
    (hp' : ∀ x g, (#{y | Hold (x, y) g} : ℝ) ≤ p' * Fintype.card Out)
    (hB : ∀ B x, (#{y | Bad B (x, y)} : ℝ) ≤ ε * Fintype.card Out) {D} (hD : ¬ σ.Rc Hold lst Bad D) (x) :
    (#{y | σ.Rc Hold lst Bad (insert (x, y) D)} : ℝ) ≤ (ε + #(σ.L1 D x) * p + #(σ.L2 lst D x) * p') * Fintype.card Out := by
  have h3 : (#((σ.L2 lst D x).biUnion fun g => {y | Hold (x, y) g}) : ℝ) ≤ #(σ.L2 lst D x) * p' * Fintype.card Out := by
    refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
    rw [Nat.cast_sum, mul_assoc, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun g _ => hp' x g
  rw [add_mul, add_mul]
  refine le_trans ?_ (add_le_add (add_le_add (hB (σ.Reach (· ∈ D) (σ.W x)) x) (hit_card hp x (σ.L1 D x))) h3)
  rw [← Nat.cast_add, ← Nat.cast_add]
  refine Nat.cast_le.mpr ((card_le_card fun y m => ?_).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)))
  simp only [mem_filter, mem_univ, true_and, mem_union, mem_biUnion] at m ⊢
  by_contra c; push Not at c
  exact c.1.1 (((flipc (n := (x, y)) c.1.2 c.2).mp m).resolve_left hD)
end Sig
end TowerProofs
