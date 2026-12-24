import Join.Theft
import Join.SevenRoundLeaf
import Join.ShortLink
import Join.CircuitRelation
import Ledger.ByteEncoding
/-! Theft in the mean over hm: system, ledger parameters and world may all depend on hm; the maps P, F, the cut and the
law of the ideal words do not. -/
open Classical
set_option linter.unusedSectionVars false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine WitnessLedger ApprovalProof ApprovalProof.Link
variable {L Key Acc : Type} [Field L] [Fintype L] [Fintype Key] [Fintype Acc] (Pk : Key → Fin 7 → L) (Fk : Key → Fin 3 → L)
  (cut : (Fin 3 → L) → Fin 3 → L)
abbrev Hm (L : Type) := Fin (7 + 3 - 1) → L
section
variable {S : Sys} [Fintype S.Salt] [Fintype S.Hash] [Nonempty S.Hash] {F : Fmt S} {is : F.Is} {P : Par S.Hash}
variable (Acc) in
/-- The link of the world is P k + hm Y, its key map is F, its ideal words are three distinct uniform blocks, cut. -/
structure World.Linked (X : World is P) (hm : Hm L) where
  ek : P.K → Key
  ey : P.Yt → Fin 3 → L
  ec : P.Pc → Fin 7 → L
  lk : ∀ k y, ec (P.Lk k y) = Pk (ek k) + hankel (.refl _) (.refl _) hm (ey y)
  onKey : ∀ z, ey (P.Fk z) = Fk (ek z)
  acc : X.U ↪ Acc
  blocks : X.Ω1 → Acc → Fin 3 ↪ L
  unif : Unif X.μ1 blocks
  ys : ∀ ω u, ey (X.ys ω u) = cut (blocks ω (acc u))
variable {Pk Fk cut}
theorem World.Linked.loose {X : World is P} {hm} (h : X.Linked Acc Pk Fk cut hm) : X.μ1.P (fun ω => X.Loose (X.ys ω)) ≤
    ClaimLayer.Pr fun Y : Acc → Fin 3 ↪ L => Short Pk Fk (fun u => cut (Y u)) (hankel (.refl _) (.refl _) hm) := by
  refine (Law.P_mono _ fun ω x => ?_).trans_eq (unif_pr h.unif _)
  obtain ⟨u, k, k', ⟨z, e⟩ | ⟨u', n, e⟩⟩ := x <;> replace e := congrArg h.ec e <;> simp only [h.lk, h.onKey, h.ys] at e
  exacts [.inl ⟨_, _, _, _, e⟩, .inr ⟨_, _, h.acc.injective.ne n.symm, _, _, e⟩]
end
theorem mean_pr {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] {ν : Law α} {c : α → γ} (u : Unif ν c) (E : β × γ → Prop) :
    ν.E (fun a => ClaimLayer.Pr fun b => E (b, c a)) = ClaimLayer.Pr E := by
  rw [ClaimLayer.Pr_prod]
  simp only [← unif_pr u, ClaimLayer.Pr_eq_sum, Law.P, Law.E, ind, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
variable {Pk Fk cut} {Ω : Type} [Fintype Ω] {ν : Law Ω} {hm : Ω → Hm L} {S : Ω → Sys} [∀ a, Fintype (S a).Salt]
  [∀ a, Fintype (S a).Hash] [∀ a, Nonempty (S a).Hash] {F : ∀ a, Fmt (S a)} {is : ∀ a, (F a).Is} {P : ∀ a, Par (S a).Hash}
/-- ν draws all constants of G''; the nine words hm are uniform under it. -/
theorem loose_mean (X : ∀ a, World (is a) (P a)) (h : ∀ a, (X a).Linked Acc Pk Fk cut (hm a)) (u : Unif ν hm)
    (hL : Fintype.card L = 2 ^ 128) (hK : Fintype.card Key = 2 ^ 256) (hU : Fintype.card Acc ≤ 2 ^ 254)
    (fib : ∀ y, (Finset.univ.filter fun x => cut x = y).card ≤ 256) :
    ν.E (fun a => (X a).μ1.P fun ω => (X a).Loose ((X a).ys ω)) ≤ Fintype.card Acc / 2 ^ 119 :=
  (ν.E_mono fun a => (h a).loose).trans ((mean_pr u fun z : (Acc → Fin 3 ↪ L) × Hm L =>
    Short Pk Fk (fun u => cut (z.1 u)) (hankel (.refl _) (.refl _) z.2)).trans_le (short_cut hL hK hK Pk Fk hU cut fib))
end LoggedLedger

namespace WitnessLedger.Real
open LoggedLedger LoggedLedger.Frame LoggedLedger.ApprovalProof TapeTheorems TapeTheorems.CompiledLine
variable {L : Type} [Field L] [Fintype L] (Z : Side L)
/-- arows: an opening in the circuit's maps is a witness of the ledger's approval relation. -/
theorem Side.arows {Kk Kz : Type} (eK : Wd 32 ≃ Kk) (eZ : Wd 32 ≃ Kz) {Pf : Kk → Fin 7 → L} {Ff : Kz → Fin 3 → L}
    (hP : ∀ k, Z.Pk k = Pf (eK k)) (hF : ∀ z, Z.rd (Z.Fk z) = Ff (eZ z)) (c : Fin 7 → L) :
    Z.par.Appr c ↔ ∃ k z, c = Pf k + full (fun (i : Fin 7) (j : Fin 3) => Z.hm ⟨i + j, by omega⟩) (Ff z) :=
  ⟨fun ⟨z, k, e⟩ => ⟨eK k, eZ z, by rw [← hP, ← hF]; exact e⟩, fun ⟨k, z, e⟩ => ⟨eZ.symm z, eK.symm k, by
    show c = Z.Pk _ + hankel (.refl _) (.refl _) Z.hm (Z.rd (Z.Fk _))
    rw [hP, hF, eK.apply_symm_apply, eZ.apply_symm_apply]; exact e⟩⟩
/-- The cut of the last byte, read in L^3. -/
def cutL (rd : Wd 48 ≃ (Fin 3 → L)) (x : Fin 3 → L) : Fin 3 → L := rd (z47 (rd.symm x))
theorem cutL_fib (rd : Wd 48 ≃ (Fin 3 → L)) (y) : (Finset.univ.filter fun x => cutL rd x = y).card ≤ 256 :=
  z47_fib _ rd.symm.injective _ fun _ ha _ hb => rd.injective ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm)
end WitnessLedger.Real
