import HybridGames
/-! An instance of the chain of games: the attacker wins by solving SIS on the last key. -/
open scoped ENNReal Classical
open Matrix
namespace SoundnessGames
noncomputable section
variable {C : ℕ} {G n : Type} [NeZero C] [Fintype G] [Fintype n] (r2 : ℝ) (A : SisKey C G n → PMF (n → ℤ))
def direct : Sch C G n Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit (n → ℤ) where
  tr := PMF.pure ()
  fr := PMF.pure ()
  l2 := PMF.pure ((), ())
  l1 := PMF.pure ((), ())
  la := PMF.pure ((), ())
  lb := PMF.pure ((), ())
  lc := PMF.pure ((), ())
  A _ k := A k.2.2.2.2.2
  bad _ v := Sol r2 v.1.2.2.2.2.2 v.2
  dv _ v := v.2
  D2 _ _ := PMF.pure ()
  D1 _ _ _ := PMF.pure ()
  Good _ _ _ _ := True
  m2 _ := ()
  w2 _ := PMF.pure ()
  der2 _ _ := ()
  m1 _ := ()
  w1 _ := PMF.pure ()
  der1 _ _ := ()
  ma _ := ()
  mb _ := ()
  mc _ := ()
  F _ := 0
theorem Ex_unit (p : PMF Unit) (f : Unit → ℝ≥0∞) : Ex p f = f () := Ex_const p (f ())
theorem adv_unit (l : PMF (Unit × Unit)) (D : Unit → ℝ≥0∞) : Adv l D 0 := by
  have : Ex l (fun z => D z.2) = D () := Ex_const l (D ())
  simp [Adv, Ex_unit, this]
/-- All hypotheses of `games` hold with no loss but the guess of the multiplier, and the left side is A's success. -/
theorem direct_bound : (direct r2 A).pi = (Ex (U (SisKey C G n)) fun k => Ex (A k) fun d => ind (Sol r2 k d)) ∧
    (direct r2 A).pi ≤ Fintype.card (ZMod C)ˣ * (direct r2 A).sis r2 := by
  refine ⟨by simp only [Sch.pi, Sch.V0, Sch.V2, Sch.V1, Sch.Va, Sch.Vb, Sch.Vc, Ex_bind, Ex_map, Ex_unit]; rfl, ?_⟩
  have := games (direct r2 A) r2 1 1 0 0 0 0 0 0 (fun _ => True) (fun _ => True) (fun _ => True)
    (fun _ _ _ => by simp [Ex_unit, direct, ind]) (fun _ _ _ _ _ φ _ => by simp [Ex_unit]) (fun _ _ _ _ _ φ _ => by simp [Ex_unit])
    (fun x k o _ ⟨err, h1, h2⟩ _ => ⟨1, err, h1, by
      simp only [direct, Sch.crs, zero_mulVec, one_smul] at h2 ⊢
      linear_combination -h2⟩)
    (adv_unit _ _) (adv_unit _ _) (adv_unit _ _) (adv_unit _ _) (adv_unit _ _) (adv_unit _ _) (adv_unit _ _)
  simpa [ind, Ex_const] using this
/-- The norm bound matters: one row modulo 7, target 3, no columns. The only solutions have err = 4 mod 7. -/
theorem sol_needs_norm : ¬ Sol (C := 7) (G := Unit) (n := Empty) 9 (0, fun _ => 3) (fun _ => 0) ∧
    Sol (C := 7) (G := Unit) (n := Empty) 10 (0, fun _ => 3) (fun _ => 0) := by
  refine ⟨fun ⟨e, h1, h2⟩ => ?_, fun _ => -3, by norm_num, by funext _; simp⟩
  have h2 : ((e () + 3 : ℤ) : ZMod 7) = 0 := by simpa using congrFun h2 ()
  have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).1 h2
  have h1 : e () ^ 2 + 1 ≤ 9 := by
    simp only [Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h1
    exact_mod_cast h1
  have : -3 < e () := by nlinarith
  have : e () < 3 := by nlinarith
  omega
end
end SoundnessGames
#print axioms SoundnessGames.direct_bound
#print axioms SoundnessGames.sol_needs_norm
