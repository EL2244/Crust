import LayoutCheckers.TableRelationEquivalence
import LayoutCheckers.CellsToOnTab
import LayoutCheckers.FileWitness
import FlatWalletOracleProof
/-! The closed theorems for the table read off a dump, ending in OnTab. -/
set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace LayoutChecks
open TowerField CompiledCircuits SampledLists SampledLists.BuiltInstances SampledLists.MaskedFront SampledLists.FlatSoundness SampledLists.Pt Fold PinProtocolCounts Module Finset
variable {F E X U ι J Ω : Type} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra Z2 F] [Algebra Z2 E] [Algebra F E]
  [IsScalarTower Z2 F E] [Fintype U] [DecidableEq U] [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] [Fintype Ω]
  {hc m n r q lh Cn id nT : ℕ} {sel : Bool} {c b : ByteArray} {D : ℕ → List (ℕ × K)} {H : ℕ → HB} {Y : Xp}
  (a : Aux E (Fin r × Fin (2 ^ m) × Fin n) sel (parse b).NI hc) (xs : X → ℕ → K)
  (S : Shape F E (GG sel) (Fin (parse b).RD) (Fin 64) (Fin 64) (Fin r) X U (parse b).NI hc m n)
  (ka : Basis (Fin 4) F E) (A : Fin q → Finset F) (r4 : Rows4 r lh)
variable (ι) in
open Classical in
/-- the top-level tree fl, with P as the leaf's claim of the extracted symbols -/
noncomputable def flP (P : X → (Fin r × Fin (2 ^ m) × Fin n → E) → Prop) (ξ s : Ω → J → E) (a0 : ℕ) (εp εg εQ : ℚ) : Pt Prop :=
  let D := S.fd ξ (fun ω j i => s ω j ^ (i.1 / 4) * ka ⟨i.1 % 4, by omega⟩)
    fun Q : ∀ s, A s => univ.image fun s => (Q s).1
  D.xp.ytree ι (ka.coord 0) (fun Q s => (Q s).1) r4.dig
    (r4.Bx D.xp fun ω j i => s ω j ^ (i / 4) * ka ⟨i % 4, by omega⟩) (fun _ => True) (4 * 2 ^ m * n + (q + 1) - 1) a0 εp
    ((8 * n + 2 : ℕ) / Fintype.card E) εg εQ (q / Fintype.card E) (6 / Fintype.card E) fun st good acc π =>
      let om := D.sym (Om D.P0.T D.P0.Xc D.t0 π)
      good → acc → P st om
variable (D H Y Cn id nT) in
def Fin0 (st : X) (om : Fin r × Fin (2 ^ m) × Fin n → E) : Prop :=
  OnTab (table Y nT) Y.NB id (Leaf.d4 (xs st) 0) (wit D H (ext b (parse b) sel Cn (cells _ a Cn (S.bits om))))
variable (D H Y Cn id nT) in
def Fin' (st : X) (om : Fin r × Fin (2 ^ m) × Fin n → E) : Prop := (S.τ st).Rel (S.bits om) om ∧ Fin0 Cn id nT D H Y a xs S st om
variable (c D H Y Cn id nT) in
/-- the four boolean tests, and the shape's table is the dump's -/
structure Ld : Prop where
  l : loads c Y nT = true
  h : leOk Cn D H c b sel id = true
  g : gateOk b (parse b) sel = true
  w : gwf b (parse b) sel = true
  t : ∀ st, S.τ st = tabOf b _ a Cn (xs st)
/-- any shape, with its table and public values replaced -/
noncomputable def shapeOf (Cn : ℕ) : Shape F E (GG sel) (Fin (parse b).RD) (Fin 64) (Fin 64) (Fin r) X U (parse b).NI hc m n :=
  { S with τ0 := tabOf b _ a Cn 0, pub := fun st l => (layOf b _ a Cn (xs st) l).pub }
theorem shapeOf_τ (st) : (shapeOf a xs S Cn).τ st = tabOf b _ a Cn (xs st) := rfl
theorem aux_ex {Pp : Type} [Nonempty Pp] (h : finrank Z2 E = 128) (l : ℕ) : Nonempty (Aux E Pp sel l hc) := by
  have N : ∀ k, Nu k := fun k => Fintype.equivFinOfCardEq (by simp)
  obtain ⟨x, hx⟩ := powers_ex (K := E)
  obtain ⟨nm⟩ : Nonempty (Nm l 6 ↪ Fin (l + 1) × Fin 8) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  have := fK_monic.finite_adjoinRoot
  obtain ⟨f⟩ : Nonempty (KK →ₐ[Z2] E) := FiniteField.nonempty_algHom_of_finrank_dvd (by
    rw [(AdjoinRoot.powerBasis' fK_monic).finrank, AdjoinRoot.powerBasis'_dim, fK_deg, h]; norm_num)
  have p := Classical.arbitrary Pp
  exact ⟨⟨N _, N _, N _, N _, N _, N _, _, nm, _, hx.comp _ (Fin.castLE_injective (by omega : 64 ≤ _)), f (AdjoinRoot.root fK),
    by simpa using congrArg f (root_adj fK dvd_rfl), fun _ => p, fun _ _ _ => p, fun _ _ => (p, p), fun _ _ => p, fun _ => (p, p), fun _ => (p, p)⟩⟩
variable {a xs S} (L : Ld Cn id nT c D H Y a xs S)
include L
theorem rel_onTab (st om) (h : (S.τ st).Rel (S.bits om) om) : Fin0 Cn id nT D H Y a xs S st om := by
  have w := L.h
  simp only [leOk, Bool.and_eq_true] at w
  exact fl_onTab L.l L.h L.g ((rel_iff a _ _ om w.1.1.1.1.1.2 (Bool.and_eq_true_iff.1 L.w).1).1 (L.t st ▸ h))
theorem fin_eq : Fin' Cn id nT D H Y a xs S = fun st om => (S.τ st).Rel (S.bits om) om :=
  funext₂ fun _ _ => propext (and_iff_left_of_imp (rel_onTab L _ _))
variable {N0 a0 w l0 l1 p : ℕ} {εQ e : ℚ} (hq : 0 < q) (hm : q + 1 ≤ 2 ^ m) (hr : r ≤ 4 * w)
  (hι : Fintype.card ι = N0) (hA : Pairwise fun s s' => Disjoint (A s) (A s'))
  (hQ : (((a0 - 1 : ℕ) : ℚ) / q) ^ q / ∏ s, ((A s).card : ℚ) ≤ εQ) (g : ℚ → ℕ) (he : 0 ≤ e)
  (hg : ∀ ε ∈ labels n q (1 / 2 ^ l0) (1 / 2 ^ l1) εQ, ε / 2 ^ g ε ≤ e) (Nn : Type)
include hq hm hr hι hA hQ he hg
theorem on_iid (C : CertI N0 (4 * 2 ^ m * n + (q + 1)) a0 32 4 1 w l0 l1 4 3 p (2 ^ 128 - 2 ^ 64)) {t v}
    (hv : SRVal _root_.id [grindL Nn True g (widen True (Fin p → E × E) (flP ι S ka A r4 (Fin' Cn id nT D H Y a xs S)
      (fun (ω : Fin p → Aset E × E) j => (ω j).1.1) (fun ω j => (ω j).2) a0 (1 / 2 ^ l0) (1 / 2 ^ l1) εQ)
      fun (ω : Fin p → Aset E × E) j => ((ω j).1.1, (ω j).2))] t v) : v ≤ t * e :=
  top_iid S ka A r4 hq hm hr hι hA hQ g he hg Nn C (by rw [fin_eq L] at hv; exact hv)
omit L in
/-- Theorem 7 joined to Lemma 6: the leaf claims a witness for the file, computed from the extracted symbols and the hints -/
theorem on_file (h : leOk Cn D H c b sel id = true) (gt : gateOk b (parse b) sel = true)
    (z : zeroOk D b = true) (wf : gw1 b (parse b) = true) (T : ∀ st, S.τ st = tabOf b _ a Cn (xs st))
    (C : CertI N0 (4 * 2 ^ m * n + (q + 1)) a0 32 4 1 w l0 l1 4 3 p (2 ^ 128 - 2 ^ 64)) {t v}
    (hv : SRVal _root_.id [grindL Nn True g (widen True (Fin p → E × E) (flP ι S ka A r4
      (fun st om => let W := wit D H (ext b (parse b) sel Cn (cells _ a Cn (S.bits om)))
        (S.τ st).Rel (S.bits om) om ∧ FileWit c id (xs st) W ∧ W 174 = 0#64 ∧ W 175 = 0#64)
      (fun (ω : Fin p → Aset E × E) j => (ω j).1.1) (fun ω j => (ω j).2) a0 (1 / 2 ^ l0) (1 / 2 ^ l1) εQ)
      fun (ω : Fin p → Aset E × E) j => ((ω j).1.1, (ω j).2))] t v) : v ≤ t * e := by
  have k : ∀ st om, (S.τ st).Rel (S.bits om) om → Rel b (parse b) sel Cn (cells _ a Cn (S.bits om)) (xs st) :=
    fun st om r => by
      have w := h
      simp only [leOk, Bool.and_eq_true] at w
      exact (rel_iff a _ _ om w.1.1.1.1.1.2 wf).1 (T st ▸ r)
  refine top_iid S ka A r4 hq hm hr hι hA hQ g he hg Nn C ?_
  rw [show (fun st om => let W := wit D H (ext b (parse b) sel Cn (cells _ a Cn (S.bits om)))
      (S.τ st).Rel (S.bits om) om ∧ FileWit c id (xs st) W ∧ W 174 = 0#64 ∧ W 175 = 0#64) =
      fun st om => (S.τ st).Rel (S.bits om) om from funext₂ fun st om => propext (and_iff_left_of_imp fun r =>
        ⟨file_sound h gt (k st om r), file_zero z (k st om r)⟩)] at hv
  exact hv
end LayoutChecks
#print axioms LayoutChecks.on_file
#print axioms LayoutChecks.on_iid
#print axioms LayoutChecks.aux_ex
