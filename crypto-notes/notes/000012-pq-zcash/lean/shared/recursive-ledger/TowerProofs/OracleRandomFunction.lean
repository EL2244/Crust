import TowerProofs.NodeTranscript
/-! The oracle G as a random function on calls (cv, constants, block), with the cells of the BLAKE3 layout. No inverse, no loss for sampling without replacement. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
namespace TowerProofs.BlakeCipher
open TowerField Rows
attribute [-instance] instDecidableEqD instDecidableEqIn instDecidableEqOut
variable (π : Par)
@[reducible] noncomputable def rfw : Pw (In ⊕ In) (Bn π) 1 (2 ^ 131) where
  Ω := In ⊕ In → Bn π
  fin := inferInstance
  fw ω z := ω z
  fwd D z y _ f := by
    have := (Nat.cast_le (α := ℝ)).mpr (rf_fresh D z f {y})
    rw [card_singleton, one_mul, Nat.cast_mul] at this
    rw [one_mul]
    refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card fun ω m => ?_)) (by positivity)) (this.trans (Nat.cast_le.mpr (card_le_card fun ω m => mf.mpr ⟨mem_univ _, (Ideal.mem_con _).mp m⟩)))
    have := (forall_mem_insert _ _ _).mp (mf.mp m).2
    exact mf.mpr ⟨(Ideal.mem_con _).mpr this.2, mem_singleton.mpr this.1⟩
noncomputable def twoG : (rfw π).Two In In := ⟨.inl, Sum.inl_injective, sq π, fun _ q => (own π q).1, fun _ _ _ _ => rfl⟩
/-- The model of G: forward calls only; each is answered with the whole cell -/
@[reducible] noncomputable def idealG := (twoG π).ideal
/-- the 64-byte output block of the call z -/
noncomputable def blkG (ω : (idealG π).Ω) (z : In) : Out := ω (.inl (own π z).1) (own π z).2
/-- it is a uniform function of z -/
theorem blkG_unif : IOP.Bal 1 (blkG π) :=
  (bal_restrict (V := Out) (fun z : In => ((Sum.inl (own π z).1 : In ⊕ In), (own π z).2)) fun _ _ e => own_inj π (Prod.ext (Sum.inl.inj (Prod.mk.inj e).1) (Prod.mk.inj e).2)).equiv (Equiv.curry _ _ _).symm (.refl _)
theorem showsG (ω z) : Shows π ((idealG π).ans ω z) (z, (outp z.cv).symm (blkG π ω z)) := ⟨rfl, ((outp z.cv).apply_symm_apply _).symm⟩
theorem lawG {ω B} (h : ∀ e, B e → (idealG π).Gr ω e) : Law π B := fun e e' m m' s => by
  rw [← h e' m']; rw [← h e m] at s ⊢; exact congrArg ω s
/-- what the log shows is G -/
theorem primG {ω B z y} (h : ∀ e, B e → (idealG π).Gr ω e) (m : prim π B (z, y)) : outp z.cv y = blkG π ω z := by
  obtain ⟨e, m, a, b⟩ := m; rw [← b, ← h e m, a]; rfl
theorem stepG (hJ : π.J + 1 ≤ 2 ^ 40) {Bad : Log In (Cell π) → In × Cell π → Prop} {ε : ℝ} (e0 : 0 ≤ ε)
    (hB : ∀ B x, (#{y | Bad B (x, y)} : ℝ) ≤ ε * Fintype.card (Cell π)) (hw : ∀ B e, Bad B e → (srt π e.1.ct).cl ≠ none) :
    (idealG π).Step ((sig π).Rb Bad) (2 ^ 130) (ε + 2 / 2 ^ 256) (3 / 2 ^ 256) := by
  have := (twoG π).step2 (R := (sig π).Rb Bad) (u := ε + 2 / 2 ^ 256) (v := 3 / 2 ^ 256) (m := 2 ^ 130) (by norm_num) le_rfl (by positivity) (by positivity) (fun q => .inl ⟨_, fun _ => rfl⟩) (fun D z n f => ?_) fun D z c j f h => ?_
  · simpa only [one_pow, one_mul] using this
  · have h1 := Sig.hit_card (wt π).hp z ((sig π).L1 D z)
    have h2 : (#((sig π).L1 D z) : ℝ) ≤ (2 : ℕ) + (3 : ℕ) * #D := by exact_mod_cast Sig.L1_card (wt π).hw (wt π).h0 D z
    have h3 := add_le_add (hB ((sig π).Reach (· ∈ D) ((sig π).W z)) z) (h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity)))
    rw [← Nat.cast_add] at h3
    refine le_trans (Nat.cast_le.mpr ((card_le_card fun c m => ?_).trans (card_union_le _ _))) (h3.trans (le_of_eq (by push_cast; ring)))
    simp only [mem_union, mf, mem_univ, true_and] at m ⊢
    exact or_iff_not_imp_right.mpr fun g => ((Sig.flip (n := (z, c)) g).mp (m.resolve_right fun l => g (late_L1 π hJ f l))).resolve_left n
  · have s : (srt π z.ct).cl = none := by
      obtain ⟨z', y, j⟩ := j
      rcases sq_cases π z' y with a | ⟨-, u, a, s, -⟩ <;> cases a.symm.trans j
      rw [s]; rfl
    exact ((Sig.flip (n := (z, c)) (L1_none π s f)).mp h).resolve_right fun b => hw _ _ b s
#print axioms stepG
#print axioms blkG_unif
end TowerProofs.BlakeCipher
