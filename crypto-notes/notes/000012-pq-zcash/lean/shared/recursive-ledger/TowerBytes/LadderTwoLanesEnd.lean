import TowerBytes.TwoLaneImageTest
/-! The ladder with two lanes, stated on the checks of bytes. -/
open Classical
namespace TowerProofs.ByteImages.FTwoLanes.Im
open TowerProofs.BlakeCipher SliceQuantum Leaf Bt Nt TLanes TL
variable (I : Im) (t : TLanes) (s : Fin t.m → GS)
/-- a bare leaf of the list lf passes on the calls K -/
def Bare (K : KeccakPerm.S × KeccakPerm.S → Prop) (lf : List (ℕ × ByteArray)) (y : SliceQuantum.Ty) : Prop := ∃ b ∈ lf, b.1 < 2 ∧ (I.leaf b).Runs (KeccakPrograms.ByteWires.onL K) true ∧ y = (b.1, itemB b.2)
/-- a block that passes on logged calls of G: its bare leaves pass, and its seals and tops have their claims met by decoded leaves L and decoded clients V in clear -/
def DownG (D : TShort.LgShort) : Prop := ∀ ptr pa lf ev, (I.block (I.pre ptr pa) lf ev).Runs (GSeal.prim (· ∈ D)) true → (∀ b ∈ lf, I.Bare RealK lf (b.1, itemB b.2)) ∧ ∃ (U : List t.St) (L : TLanes.Lv) (V : _),
  U.map (fun x => (x.i.1, x.nt, x.L)) = ev.map (fun e => (e.1, e.2.1, e.2.2.1)) ∧ (L.length ≤ (U.flatMap t.its).length ∧ ∀ y ∈ L, ∃ x ∈ U, (∃ z ∈ t.its x, (s x.i).R x.n x.L z y.1) ∧ ∃ f W J, t.DecLanes s D x f W ∧ y.2 = f J) ∧
  (V.length ≤ (U.map fun x => (t.gd x.i).mc).sum ∧ ∀ v ∈ V, v.1 ∈ U ∧ ∃ f W J, t.DecLanes s D v.1 f W ∧ v.2 = W J) ∧ ∀ o ∈ ev, I.claim (t.EvClient s RealB L V) o
variable {t} (h : t.Ok)
/-- leaves on bytes and leaf tables that pass on logged calls of Keccak-f decode to witnesses of their lane's cell circuit -/
def DownK (D : t.LgK) : Prop := ∀ lf (L : TLanes.Lv), ∃ W : List (ℕ × (ℕ → TowerField.K)), W.length ≤ lf.length + L.length ∧ (∀ w ∈ W, DecK h D w.1 w.2) ∧
  ∀ y, I.Bare (FamilyFormats.prim t.κ2 (· ∈ D)) lf y ∨ t.EvBase (FamilyFormats.prim t.κ2 (· ∈ D)) L y → ∃ w, (y.1, w) ∈ W ∧ (t.lf y.1).Cell y.2 w
variable {I}
theorem downK (k : ∀ j < 2, j < t.nL ∧ (t.lf j).KP = (I.kp j).P) {D} (d : Down0 h D) : I.DownK h D := fun lf L => by
  obtain ⟨L', a, -, b⟩ := TShort.pool (A := fun b => b.1 < 2 ∧ (I.leaf b).Runs (KeccakPrograms.ByteWires.onL (FamilyFormats.prim t.κ2 (· ∈ D))) true) (P := fun _ => True) (R := fun b l => t.EvBase (FamilyFormats.prim t.κ2 (· ∈ D)) l (b.1, itemB b.2)) (fun _ => 1)
    (fun b r => have ⟨ln, u⟩ := row_of (k _ r.1).2 r.2; ⟨[(_, ln)], le_rfl, fun _ _ => trivial, fun _ s => ⟨(k _ r.1).1, ln, s (.head _), u⟩⟩) lf
  refine (d (L' ++ L)).imp fun W c => ⟨c.1.trans (by simpa using a), c.2.1, fun y e => c.2.2 ⟨(· y), fun _ _ i => i y⟩ ?_⟩
  obtain ⟨_, m, u, v, rfl⟩ | ⟨u, _, m, r⟩ := e
  exacts [b _ (List.subset_append_left _ _) _ m ⟨u, v⟩, ⟨u, _, List.mem_append_right _ m, r⟩]
omit h
attribute [local irreducible] KeccakPrograms.ByteWires.cid nlOf opn in
/-- End. One test on the bytes m gives: the pin is G's digest of m, and the three steps on the checks that are read from m; both lanes share each ideal world. -/
theorem fin {σ τ ρ : Type} {m} {a : ListProofImage.Ad σ} {f} {aL : ℕ → AdL τ ρ} {row pin} (o : (opn m).ok a f aL row pin = true) : let I := opn m; let t := I.tLanes a f; let s := I.gs a f
    GSeal.ImagePinning.fdOf GSeal.ImagePinning.gB m = pin ∧ ∃ h : t.Ok, ∀ (β : Type) (Q : ℕ), Q ≤ 2 ^ 129 →
      (∀ A : OP _ _ β, (∀ ω, (A.calls (GSeal.ideal.ans ω)).length ≤ Q) → GSeal.ideal.Pr (fun ω => ¬ I.DownG t s (GSeal.ideal.log ω A ∅)) ≤ Q * (1 / 2 ^ 132) + Q ^ 2 / 2 ^ 257) ∧
      (∀ A : OP _ _ β, (∀ ω, (A.calls ((ideal t.π (TL.hJ h)).ans ω)).length ≤ Q) → (ideal t.π (TL.hJ h)).Pr (fun ω => ¬ t.Down1 s ((ideal t.π (TL.hJ h)).log ω A ∅)) ≤ NF.b1 (1 / 2 ^ 132) (5 / 6) Q) ∧
      (∀ A : OP _ _ β, (∀ ω, (A.calls ((FamilyFormats.ideal t.κ2 t.hK).ans ω)).length ≤ Q) → (FamilyFormats.ideal t.κ2 t.hK).Pr (fun ω => ¬ I.DownK h ((FamilyFormats.ideal t.κ2 t.hK).log ω A ∅)) ≤ t.wK * NF.b1 (1 / 2 ^ 132) (3 / 4) Q) := by
  intro I t s
  obtain ⟨p, r, h⟩ := ok_all o
  have k : ∀ j < 2, j < t.nL ∧ (t.lf j).KP = (I.kp j).P := fun | 0, l | 1, l => ⟨l, rfl⟩
  refine ⟨by rw [← p]; unfold opn; rfl, h.1, fun β Q q => have l := ladder h (β := β) q; ⟨fun A c => (Ideal.Pr_mono _ fun _ => mt fun d _ _ lf ev b => ?_).trans (l.1 A c), l.2.1,
    fun A c => (Ideal.Pr_mono _ fun _ => mt (downK _ k)).trans (l.2.2.1 A c)⟩⟩
  obtain ⟨x, b⟩ := GSeal.ImagePinning.gd_ok b; obtain ⟨U, v, w⟩ := chks_ok (f := f) r _ b; obtain ⟨L, V, y, z, g⟩ := d U
  refine ⟨fun c m => have := Bool.and_eq_true_iff.1 (List.all_eq_true.1 x c m); ⟨c, m, of_decide_eq_true this.1, KeccakPrograms.ByteWires.leafOk_runs this.2, rfl⟩, U, L, V, v, y, z, fun ⟨_, _, _, _⟩ m => ?_⟩
  obtain ⟨x, n, j⟩ := List.mem_map.1 (v ▸ List.mem_map_of_mem m); cases j
  exact cl_claim fun y m => (g ⟨fun _ c => c x, fun _ _ _ _ _ i => i x⟩ (fun _ => False) ⟨n, w x n⟩ y m).imp fun _ z => ⟨z.1, z.2.resolve_left id⟩
#print axioms fin
end TowerProofs.ByteImages.FTwoLanes.Im
