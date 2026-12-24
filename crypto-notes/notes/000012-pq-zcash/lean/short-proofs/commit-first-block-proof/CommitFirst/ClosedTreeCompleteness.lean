import CommitFirst.ClosedFrontAdmission
import CommitFirst.ThreeTreeCompleteness
/-! Completeness of the closed tree: cells that meet RelF pass every check on coins that V does not refuse. -/
set_option autoImplicit false
set_option linter.deprecated false
namespace CommitFirst
open TowerField CompiledCircuits LayoutChecks SampledLists SampledLists.Pt
lemma celOf_onto {RD m n : ℕ} (cel : ℕ → K) (hs : ∀ j, 2 * (m * n) ≤ j / 1024 ∨ RD ≤ j % 1024 → cel j = 0#64) :
    ∃ β : Fin RD × Fin m × Fin n → Fin 128 → ZMod 2, celOf β = cel := by
  refine ⟨fun p u => if (cel (1024 * (2 * (m * p.2.2 + p.2.1) + u / 64) + p.1)).getLsbD (u % 64) then 1 else 0, funext fun j => ?_⟩
  unfold celOf; split
  · refine BitVec.eq_of_getLsbD_eq fun z l => ?_
    rw [mk64_bit _ l]
    simp only [Fin.val_ofNat, Nat.div_add_mod]
    rw [show 1024 * (2 * (j / 2048) + (64 * (j / 1024 % 2) + z) % 128 / 64) + j % 1024 = j by omega,
      show (64 * (j / 1024 % 2) + z) % 128 % 64 = z by omega]
    cases (cel j).getLsbD z <;> simp
  · next k =>
    refine (hs j (by_contra fun c => k ?_)).symm
    have : j / 2048 < m * n := by omega
    exact ⟨by omega, Nat.mod_lt _ (Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt this)), Nat.div_lt_of_lt_mul this⟩
variable {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra (ZMod 2) F] [Algebra (ZMod 2) E] [Algebra F E] [IsScalarTower (ZMod 2) F E]
  {l : List ℕ} {b : ByteArray} (V : Env F E (Fin 128) (shL l (parseF b))) (a : Ax E (parseF b).d.NI (shL l (parseF b)).CBn)
theorem fc_complete {lk r0} (H : (shL l (parseF b)).Cert) (k : (shL l (parseF b)).Kmid < 2 ^ 32) (w : wfF (parseF b) (cnOf l) r0 = true) (g : gwF b (parseF b).d = true)
    (hl : lkOk (parseF b) lk = true) (x cel : ℕ → K) (hs : ∀ j, cnOf l ≤ j / 1024 ∨ (parseF b).d.RD ≤ j % 1024 → cel j = 0#64)
    (R : RelF b (parseF b) (cnOf l) (vOf (cnOf l) lk cel) x) : Wins id ((t3 V a lk).tree (shL l (parseF b)).eps fun y g ac _ => g → y = x ∧ ac) := by
  have e : cnOf l = 2 * (2 ^ l[8]! * l[0]!) := Nat.mul_assoc ..
  unfold t3
  rw [e] at w hs R ⊢
  obtain ⟨β, rfl⟩ := celOf_onto cel hs
  refine V.complete H k x (fun p => V.L1.B.e.equivFun.symm (β p)) ?_
  simp only [Lv.tv, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  exact (front_sym a (e ▸ le_clog _) w g hl x β).2 R
end CommitFirst
#print axioms CommitFirst.fc_complete
