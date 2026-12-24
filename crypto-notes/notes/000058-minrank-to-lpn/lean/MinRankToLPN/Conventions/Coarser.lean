import MinRankToLPN.Conventions.Robust

/-! # A power of the unit of size is as good a unit -/

noncomputable section
namespace MinRankToLPN
open PlainMinRank Filter

variable {l l' : Filter Scale}

instance [Regime l] : Regime (coarser l) where
  large n := eventually_coarser.2 <| (eventually_gt_atTop 0).mono fun _ pos =>
    (Regime.large (l := l) n).mono fun _ h => h.trans (Nat.le_self_pow pos.ne' _)
  power_of_two := eventually_coarser.2 (.of_forall fun c => Regime.power_of_two.mono fun s ⟨N, e⟩ => ⟨N * c, by rw [pow_mul, ← e]⟩)
  small := eventually_coarser.2 <| (eventually_gt_atTop 0).mono fun _ pos =>
    (Regime.small_of_le l).mono fun _ h => h _ (Nat.le_self_pow pos.ne' _)
  absorb_one {P} h := (eventually_coarser.1 h).mono fun c h => Regime.absorb c (P := fun s => P ⟨s.tests, s.q ^ c, s.ε⟩) h

instance [Robust l] : Robust (coarser l) where
  afterDegree d _ h := (eventually_coarser.1 h).mono fun _ h => Robust.afterDegree d h

theorem SquareRoot.coarser (root : SquareRoot l l') : SquareRoot (coarser l) (coarser l') where
  once h := (eventually_coarser.1 h).mono fun _ h => root.once h
  twice h := (eventually_coarser.1 h).mono fun _ h => root.twice h

theorem SupportLearningIsHard.coarser (hard : SupportLearningIsHard l) : SupportLearningIsHard (coarser l) := fun F => by
  refine eventually_coarser.2 ((eventually_gt_atTop 0).mono fun c pos => (hard (c * F)).mono fun s h => ?_)
  have le : s.q ≤ s.q ^ c := Nat.le_self_pow pos.ne' _
  rw [pow_mul] at h
  exact fun m b K r v hm hb hK hv hr half many wide =>
    h m b K r v hm hb hK hv (le.trans hr) half (le_trans (by gcongr) many) (le_trans (by gcongr) wide)

end MinRankToLPN
