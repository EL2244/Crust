import Vrf.Vole.Count.Proof.Many
import Vrf.Vole.Count.Proof.Even
import Vrf.Vole.Count.Proof.Final
import Vrf.Vole.Count.Proof.Random
/-! # The counts of openings hold -/
noncomputable section
namespace Vrf.Vole.Count
open Classical Common Qrom

theorem finite_leaf {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} : {u : Pt R X | isLeaf u}.Finite :=
  (Set.finite_range fun x : Spot X => Pt.leaf x.1 x.2.1.1 x.2.1.2 x.2.2).subset fun u h => by
    cases u <;> first | exact ⟨(_, ⟨_, _⟩, _), rfl⟩ | cases h
theorem finite_tree {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} [Finite X.N] :
    {u : Pt R X | isLeaf u || isNode u}.Finite :=
  (finite_leaf.union (Set.finite_range fun x : X.Salt × X.N × S.Seed => Pt.node x.1 x.2.1 x.2.2)).subset fun u h => by
    cases u <;> first | exact .inl rfl | exact .inr ⟨(_, _, _), rfl⟩ | cases h

theorem secondLemma : Openings ∧ HeavyRare ∧ Lemma2 := ⟨openings_le, heavyRare, lemma2⟩
theorem pointCounts : OnePoint ∧ Bridge ∧ Points ∧ FewPoints ∧ AtSets := ⟨onePoint, bridge, points_le, fewPoints, atSets⟩
theorem twigPlants : EvenMostly ∧ Twigs := ⟨evenMostly, twigs heavyRare evenMostly⟩
theorem firstLemma : Lemma1 := lemma1 twigPlants.2
theorem inRom : InRom := by
  intro α G Head Tail Pad Com _ _ _ _ _ dm ln z R see x check hH hC hτ hx hc o
  have one p j q d h (c : Counted Qrom.all o j q d h p) :
      (Env.random Pt.law).Pr (p >>= check) ≤ Core.work (j * q) d (h + (1 : ℕ)) * 2 ^ (-134 : ℤ) :=
    random_wins _ finite_tree hc (mul_nonneg (sq_nonneg _) (by positivity)) fun τ f =>
      (firstLemma _ α G Head Tail Pad Com dm ln z R τ id _ o see x f (fun u => by simp [o]) hH hC hτ hx).2.1 p j q d h c
  refine ⟨one, fun I RI E p h c => (rom_wins _ E (fun p c => one p 0 0 0 h c) c).trans_eq ?_⟩
  rw [Core.work, zpow_neg, zpow_ofNat, div_eq_mul_inv]
  simp [Real.sq_sqrt (show (0 : ℝ) ≤ h + 1 by positivity)]
theorem inRomMany : InRomMany := by
  intro α G Head Tail Pad Com _ _ _ _ _ dm ln z R see m check hH hC hτ hn hm hc o
  obtain ⟨x, hx, hc⟩ : ∃ x, (∀ i, Cap (2 ^ (G.n i + 1)) (Fintype.card Com) (x i)) ∧
      ∀ g y, True ∈ (fixed g (check y)).support → ∃ v ∈ see y, Spoilt x 64 (2 ^ (-6 : ℤ)) g v := hc.elim id fun hc => by
    choose x hx using fun i => exists_cap (G.n i + 1) (C := Fintype.card Com) (by exact_mod_cast Fintype.card_pos)
    exact ⟨x, hx, fun g y k => (hc g y k).imp fun v e => ⟨e.1, .inr e.2⟩⟩
  have one p j q d h (c : Counted Qrom.all o j q d h p) :
      (Env.random Pt.law).Pr (p >>= check) ≤ Core.work (j * q) d (h + m) * 2 ^ (-134 : ℤ) :=
    random_wins _ finite_tree hc (mul_nonneg (sq_nonneg _) (by positivity)) fun τ f =>
      ((firstLemma _ _ G Head Tail Pad Com dm ln z R τ id _ o id x f (fun u => by simp [o]) hH hC hτ
        fun i => ⟨hn i, hx i⟩).1.many hm).wins (by positivity) (by positivity) (fun _ => id) le_rfl c
  refine ⟨one, fun I RI E p h c => (rom_wins _ E (fun p c => one p 0 0 0 h c) c).trans_eq ?_⟩
  rw [Core.work, zpow_neg, zpow_ofNat, div_eq_mul_inv]
  simp [Real.sq_sqrt (show (0 : ℝ) ≤ h + m by positivity)]
theorem leavesInRom : LeavesInRom := by
  intro α S R X opened n check hn hc ε
  have one p j q d h (c : Counted Qrom.all isLeaf j q d h p) :
      (Env.random Pt.law).Pr (p >>= check) ≤ Core.work (j * q) d (h + (2 * n : ℕ)) * ε :=
    random_wins _ finite_leaf hc (mul_nonneg (sq_nonneg _) (by positivity)) fun τ f =>
      (leaves5b _ α S R X τ id _ isLeaf opened n f (fun _ => id) hn).2.1 p j q d h c
  refine ⟨one, fun I RI E p h c => (rom_wins _ E (fun p c => one p 0 0 0 h c) c).trans_eq ?_⟩
  simp [Core.work, Real.sq_sqrt (show (0 : ℝ) ≤ h + 2 * n by positivity)]
theorem sharedLeaves : Leaves5b ∧ LeavesInRom := ⟨leaves5b, leavesInRom⟩
end Vrf.Vole.Count
