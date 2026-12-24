import Shared.Complexity.Circuit.Gates
import Shared.Cryptography.Monotonic
import Shared.Cryptography.Pseudorandom.OracleCircuits

/-! # Relations among the notions of correctness and security for encryption -/

noncomputable section
namespace Cryptography
open Complexity

variable {PK SK M C K : Type} {S : ℕ} {ε δ : ℝ}

namespace Encryption

theorem CorrectForMostKeys.correct {E : Encryption PK SK M C} (h : E.CorrectForMostKeys δ) : E.Correct δ := fun m =>
  (E.gen.ex_le_add_pr (bad := fun k => ∃ m, E.error k m ≠ 0) le_rfl (fun _ => Law.pr_le_one _ _)
    fun _ good => (not_not.1 (not_exists.1 good m)).le).trans ((zero_add _).trans_le h)

variable [Bits PK] [Bits C]

theorem CPA.hides [Bits M] {E : Encryption PK SK M C} (h : E.CPA S ε) : E.Hides S ε :=
  fun m m' => h _ _ (IsProj.const m).hasCirc (IsProj.const m').hasCirc

/-- For one bit, it does not help to choose the messages after seeing the key. -/
theorem Hides.cpa {E : Encryption PK SK F2 C} (h : E.Hides (2 * S + 1) ε) : E.CPA S (2 * ε) := by
  have zero (m : PK → F2) (hm : HasCirc m S) : E.view m ≈[S, ε] E.view fun _ => 0 := fun D hD => by
    refine le_of_eq_of_le (congrArg abs ?_)
      (h 1 0 (fun p => m p.1 * D p) (((hm.comp_proj IsProj.id.fst).mul hD).mono (by omega)))
    simp only [view, Law.pr_bind, Law.pr_map, ← Law.ex_sub]
    refine E.gen.ex_congr fun k => ?_
    rcases F2.eq_zero_or_one (m k.1) with eq | eq <;> simp [eq]
  exact fun m m' hm hm' => two_mul ε ▸ (zero m hm).trans (zero m' hm').symm

/-- The first stage of the attacker keeps the public key as its state, and neither stage asks a query. -/
theorem CCA.cpa [Bits M] {E : Encryption PK SK M C} (h : E.CCA (2 * S) ε) : E.CPA S ε := fun m m' hm hm' D hD => by
  obtain ⟨G, run⟩ := hasCirc_iff_gates.1 hD
  let place := Finite.equivFin (Idx PK)
  let state (pk : PK) : Str (Nat.card (Idx PK)) := fun i => bit (place.symm i) pk
  let G' : Gates (Idx (Str (Nat.card (Idx PK)) × C)) (Idx F2) S :=
    G.rename (Sum.map (fun i => ⟨place i, ()⟩) id) id
  have same (pk : PK) (c : C) : G'.run (bits (state pk, c)) () = D (pk, c) := by
    rw [Gates.run_rename]
    refine Eq.trans (congrArg (G.run · ()) (funext fun i => ?_)) (congrFun (run (pk, c)) ())
    rcases i with i | i
    exacts [congrArg (bit · pk) (place.symm_apply_apply i), rfl]
  have choose : HasCirc (fun pk => (fun b : F2 => if b = 0 then m pk else m' pk, state pk)) (S + S + 0) :=
    (hm.prodMk hm').share (g := fun p => (fun b : F2 => if b = 0 then p.2.1 else p.2.2, state p.1))
      (IsProj.hasCirc <| .prodMk (.pi fun _ => .ite _ IsProj.id.snd.fst IsProj.id.snd.snd)
        (.pi fun _ => IsProj.id.fst.bit _))
  have guess : HasCirc (fun p : Str _ × C => G'.run (bits p) ()) S := hasCirc_iff_gates.2 ⟨G', fun _ => rfl⟩
  have close := h _ _ _ (choose.mono (by omega)).hasOracleCirc (guess.mono (by omega)).hasOracleCirc
  simpa only [ccaGame, view, Law.pr_bind, Law.pr_map, same, ite_true, one_ne_zero, ite_false] using close

end Encryption

theorem KEM.CCA.cpa [Bits PK] [Bits C] [Bits K] [Finite K] [Nonempty K] {E : KEM PK SK C K} (h : E.CCA S ε) :
    E.CPA S ε := fun D hD => by
  simpa only [KEM.ccaGame, KEM.session, Law.pr_bind, Law.pr_prod, Law.ex_map, Law.ex_bind, ite_true, one_ne_zero, ite_false,
    Law.map_const, Law.bind_pure_comp, Law.pr_map] using h _ hD.hasOracleCirc

theorem CCAEncryptionExists.encryptionExists {L : Level} [L.IsStandard] (h : CCAEncryptionExists L) :
    EncryptionExists L :=
  let ⟨p, s, c, E, efficient, secure⟩ := h
  ⟨p, s, c, E, efficient, Level.of_reduces secure <|
    .linear (by monotonic) (by monotonic) (.const 2) (.const 0) (.const 1) <| .of_forall fun _ _ _ _ h => by
      rw [Nat.cast_one, one_mul]
      exact ⟨h.1.correct, h.2.cpa.hides⟩⟩

end Cryptography
