import TowerBytes.EndTheorem
/-! The sum. The three readings of real hashes as ideal ones stand as hypotheses a, b, c on the logs of one play. -/
open Classical
namespace TowerProofs.ByteImages.FTwoLanes
open TowerProofs.BlakeCipher SlotProgramsModel SliceQuantum GSeal.ImagePinning Bt Nt TLanes TL Im
variable {σ τ ρ Ω : Type} [Fintype Ω] (i : (fam σ τ ρ).ι) (ptr pa)
/-- each log holds the true calls that check what is decoded from the log above -/
def Holds (lf : List (ℕ × ByteArray)) (ev : List Ob) (DG : TShort.LgShort) (DH : ((fam σ τ ρ).t i).toBt.Lg) (DK : ((fam σ τ ρ).t i).LgK) : Prop := let I := opn i.1; let t := (fam σ τ ρ).t i
  let k := fun y : SliceQuantum.Ty × (ℕ → TowerField.K) => ∀ c < (t.lf y.1.1).KP.ncall, RealK (KeccakPrograms.gate y.2 c) → FamilyFormats.prim _ (· ∈ DK) (KeccakPrograms.gate y.2 c)
  (∀ b ∈ lf, ∀ c ∈ (I.leaf b).calls KeccakPerm.kL, KeccakPrograms.ByteWires.onL (FamilyFormats.prim _ (· ∈ DK)) c) ∧ (∀ f J y, t.Dec DH 0 f → k ((J % 2, y), t.lz (t.vk 0) (t.la 0) (t.em 0) f J)) ∧
  ∀ e ∈ ev, (∀ c ∈ (chkAt i.1 ptr pa e).calls gB, GSeal.prim (· ∈ DG) c) ∧ ∀ L V, Got i DG e L V → (∀ y ∈ L, k y) ∧ ∀ v ∈ V, ∀ c ∈ (I.cli v.1 v.2).calls Rows.E, prim t.π (· ∈ DH) c
attribute [local irreducible] opn gs tLanes pinF Cel Im.pre chkAt Got DownAImage DownKLeaf DownC Im.block in
theorem FinT {lf : Ω → List (ℕ × ByteArray)} {ev : Ω → List Ob} {DG : Ω → TShort.LgShort} {DH : Ω → ((fam σ τ ρ).t i).toBt.Lg} {DK : Ω → ((fam σ τ ρ).t i).LgK} (h : ∀ ω : Ω, Holds i ptr pa (lf ω) (ev ω) (DG ω) (DH ω) (DK ω)) {a b c : ℝ} (ha : (pr fun ω => ¬ DownAImage σ τ ρ (DG ω)) ≤ a) (hb : (pr fun ω => ¬ (opn i.1).DownC ((fam σ τ ρ).t i) (DH ω)) ≤ b) (hc : (pr fun ω => ¬ DownKLeaf i (DK ω)) ≤ c) :
    (pr fun ω => ((opn i.1).block ((opn i.1).pre ptr pa) (lf ω) (ev ω)).run gB = true ∧ let e := fun y : SliceQuantum.Ty => ∃ w, DecK (hk i) (DK ω) y.1 w ∧ Cel (opn i.1) y.1 y.2 w
      ¬ ((∀ x ∈ lf ω, e (x.1, itemB x.2)) ∧ ∀ o ∈ ev ω, (opn i.1).claim e o)) ≤ a + (b + c) := by
  refine (pr_or fun ω ⟨r, n⟩ => by_contra fun z => n ?_).trans (add_le_add ha ((pr_or fun _ => id).trans (add_le_add hb hc)))
  simp only [not_or, not_not] at z
  obtain ⟨p, q⟩ := (Fin.2.2.2 i).2.2 ptr pa _ _ r; obtain ⟨h1, h2, h3⟩ := h ω
  refine ⟨p _ h1 z.2.2, fun o m => ?_⟩
  obtain ⟨L, V, g, q⟩ := q o m _ (h3 o m).1 z.1; obtain ⟨L', -, d, q⟩ := q _ ((h3 o m).2 L V g).2 z.2.1
  exact q _ (List.forall_mem_append.2 ⟨((h3 o m).2 L V g).1, fun y u => have ⟨_, _, _, _, s, e⟩ := d y u; e ▸ h2 _ _ _ s⟩) z.2.2
/-- with the bounds of the three steps and a generic collision term the sum is below 1 at 0.567 x 2^128 calls (127.18 bits) -/
theorem sumT : let Q : ℝ := 0.567 * 2 ^ 128; Q * (1 / 2 ^ 132) + Q ^ 2 / 2 ^ 257 + (BlakeCipher.ρ ^ 2 * (Q * (1 / 2 ^ 132 + 1 / 2 ^ 215) + 5 / 6 * (2 ^ 40 + Q) ^ 2 / 2 ^ 256) + BlakeCipher.ρ ^ 2 * (Q * (1 / 2 ^ 132 + 1 / 2 ^ 132) + 5 / 6 * (2 ^ 40 + Q) ^ 2 / 2 ^ 256)) + Q ^ 2 / 2 ^ 257 < 1 := by
  simp only [BlakeCipher.ρ, show (257 : ℕ) = 256 + 1 from rfl, pow_succ _ 256]; norm_num
#print axioms FinT
end TowerProofs.ByteImages.FTwoLanes
