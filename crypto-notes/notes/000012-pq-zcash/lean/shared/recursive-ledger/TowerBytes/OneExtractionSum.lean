import TowerBytes.IdealReadingsSum
/-! The sum with one extraction an object: the logs need hold only the calls that check what the named extractors xG, xH return, at most |list| batches and |list| (1 + nb) tables an object. -/
open Classical
namespace TowerProofs.ByteImages.FTwoLanes
open TowerProofs.BlakeCipher SlotProgramsModel SliceQuantum GSeal.ImagePinning Leaf Bt Nt TLanes TL Im
variable {σ τ ρ Ω : Type} [Fintype Ω] (i : (fam σ τ ρ).ι) (ptr pa)
noncomputable def xG (D : TShort.LgShort) (e : Ob) : TLanes.Lv × List (List Dg × ByteArray) := epsilon fun p => Got i D e p.1 p.2 ∧ (opn i.1).claim (fun y => ((fam σ τ ρ).t i).EvBase RealK p.1 y ∨ (opn i.1).EvC RealB p.2 y) e
def GotH (D : ((fam σ τ ρ).t i).toBt.Lg) (V : List (List Dg × ByteArray)) (L : TLanes.Lv) : Prop := let t := (fam σ τ ρ).t i
  L.length ≤ V.length * (opn i.1).nb ∧ ∀ y ∈ L, ∃ v ∈ V, ∃ f J, t.Dec D 0 f ∧ y = ((J % 2, item (wds v.1) J), t.lz (t.vk 0) (t.la 0) (t.em 0) f J)
noncomputable def xH (D : ((fam σ τ ρ).t i).toBt.Lg) (V : List (List Dg × ByteArray)) : TLanes.Lv := epsilon fun L => GotH i D V L ∧ ∀ y, (opn i.1).EvC (prim _ (· ∈ D)) V y → ((fam σ τ ρ).t i).EvBase RealK L y
def Holds1 (lf : List (ℕ × ByteArray)) (ev : List Ob) (DG : TShort.LgShort) (DH : ((fam σ τ ρ).t i).toBt.Lg) (DK : ((fam σ τ ρ).t i).LgK) : Prop := let I := opn i.1; let t := (fam σ τ ρ).t i
  (∀ b ∈ lf, ∀ c ∈ (I.leaf b).calls KeccakPerm.kL, KeccakPrograms.ByteWires.onL (FamilyFormats.prim _ (· ∈ DK)) c) ∧ ∀ e ∈ ev, (∀ c ∈ (chkAt i.1 ptr pa e).calls gB, GSeal.prim (· ∈ DG) c) ∧ let p := xG i DG e; let L := xH i DH p.2
    Got i DG e p.1 p.2 → (∀ v ∈ p.2, ∀ c ∈ (I.cli v.1 v.2).calls Rows.E, prim t.π (· ∈ DH) c) ∧ (GotH i DH p.2 L → ∀ y ∈ p.1 ++ L, ∀ c < (t.lf y.1.1).KP.ncall, RealK (KeccakPrograms.gate y.2 c) → FamilyFormats.prim _ (· ∈ DK) (KeccakPrograms.gate y.2 c))
attribute [local irreducible] opn gs tLanes pinF Cel Im.pre Im.chk chkAt Got in
theorem FinU {lf : Ω → List (ℕ × ByteArray)} {ev : Ω → List Ob} {DG : Ω → TShort.LgShort} {DH : Ω → ((fam σ τ ρ).t i).toBt.Lg} {DK : Ω → ((fam σ τ ρ).t i).LgK} (h : ∀ ω : Ω, Holds1 i ptr pa (lf ω) (ev ω) (DG ω) (DH ω) (DK ω))
    {a b c : ℝ} (ha : (pr fun ω => ¬ DownAImage σ τ ρ (DG ω)) ≤ a) (hb : (pr fun ω => ¬ (opn i.1).DownC ((fam σ τ ρ).t i) (DH ω)) ≤ b) (hc : (pr fun ω => ¬ DownKLeaf i (DK ω)) ≤ c) :
    (pr fun ω => ((opn i.1).block ((opn i.1).pre ptr pa) (lf ω) (ev ω)).run gB = true ∧ let e := fun y : SliceQuantum.Ty => ∃ w, DecK (hk i) (DK ω) y.1 w ∧ Cel (opn i.1) y.1 y.2 w
      ¬ ((∀ x ∈ lf ω, e (x.1, itemB x.2)) ∧ ∀ o ∈ ev ω, (opn i.1).claim e o)) ≤ a + (b + c) := by
  refine (pr_or fun ω ⟨r, n⟩ => by_contra fun z => n ?_).trans (add_le_add ha ((pr_or fun _ => id).trans (add_le_add hb hc)))
  simp only [not_or, not_not] at z
  obtain ⟨h1, h3⟩ := h ω
  refine ⟨((Fin.2.2.2 i).2.2 ptr pa _ _ r).1 _ h1 z.2.2, fun o m => ?_⟩
  obtain ⟨L, V, g⟩ := z.1 i ptr pa o ((chkAt_eq i.2.choose_spec.el.1).trans (run_of (chks_run _ _ (gd_ok (r ▸ run_runs gB _)).2 o m)) ▸ OP.runs_of_calls _ _ (h3 o m).1)
  have g : Got i _ o (xG i _ o).1 (xG i _ o).2 ∧ _ := epsilon_spec (p := fun p : TLanes.Lv × _ => Got i (DG ω) o p.1 p.2 ∧ (opn i.1).claim (fun y => ((fam σ τ ρ).t i).EvBase RealK p.1 y ∨ (opn i.1).EvC RealB p.2 y) o) ⟨(L, V), g⟩
  obtain ⟨u, w⟩ := (h3 o m).2 g.1
  have x : GotH i _ _ (xH i (DH ω) (xG i (DG ω) o).2) ∧ _ := epsilon_spec ((z.2.1 _).imp fun _ x => And.intro ⟨x.1, x.2.1⟩ x.2.2)
  obtain ⟨W, -, a, k⟩ := z.2.2 [] ((xG i (DG ω) o).1 ++ xH i (DH ω) (xG i (DG ω) o).2)
  refine g.2.mono fun y q => (k y (.inr ?_)).imp fun _ q => ⟨a _ q.1, q.2⟩
  obtain ⟨l, _, p, r⟩ : ((fam σ τ ρ).t i).EvBase RealK (_ ++ _) y := q.elim (fun ⟨l, _, p, r⟩ => ⟨l, _, List.mem_append_left _ p, r⟩) fun ⟨a, p, r, j⟩ =>
    have ⟨l, _, p, r⟩ := x.2 y ⟨a, p, run_of r ▸ OP.runs_of_calls _ _ (u a p), j⟩; ⟨l, _, List.mem_append_right _ p, r⟩
  exact ⟨l, _, p, r.1, fun i n => w x.1 _ p i n (r.2 i n)⟩
#print axioms FinU
end TowerProofs.ByteImages.FTwoLanes
