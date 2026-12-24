import ThreeXors.IndependentFactors.Shifts.Hybrids.KeysReadByData
import ThreeXors.IndependentFactors.Shifts.Hybrids.OwnersOfKeys
import ThreeXors.IndependentFactors.Shifts.Hybrids.RedrawnKeysAreUniform
import ThreeXors.IndependentFactors.Shifts.Hybrids.WireValuesFromKeys
import ThreeXors.IndependentFactors.Shifts.NoiseFactors.ShownTablesLookUniform
import ThreeXors.IndependentFactors.Shifts.Reduction.SidesOfEncryptedTables

/-! # The hybrid for the noise factors

This is the case of the factor bundle in Lemma 27.13. The revealed tables of the noise factors depend only on the keys
of that bundle and on keys of larger rank (`lanes_dep`). When all other keys are fixed, they look like independent
uniform members of their spaces (`lanes_hide`). -/

noncomputable section

namespace Pke.IndependentFactors.Shift

open Pke.Keys Noise Finset Classical MvPolynomial Whole

variable {S : Whole} {s : ℕ} {ε : ℝ} {μ : Maps S s ε}

namespace Maps.Keys

variable {f : S.Fixed}

/-- As functions of the candidates, the coefficients and values of the branching programs depend only on keys that rank
above the factor bundle. -/
private theorem tabs_vals_congr {k k' : μ.Keys} (h : ∀ o, (S.R + 1) * S.passWidth < S.rank f.c o → k o = k' o) :
    k.tabs f = k'.tabs f ∧ k.vals f = k'.vals f := by
  have level : Agree f.c S.levelWidth k k' := fun o le => h o (lt_of_lt_of_le (Nat.lt_add_of_pos_right two_pos) le)
  have top : Agree f.c S.top k k' := fun o le => level o ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans le)
  constructor <;> funext ℓ
  · rw [tabs, sinkTable_congr level, data_congr top, tabs]
  · rw [vals, sinkTable_congr level, _root_.funext (wval_congr top ℓ), vals]

/-- The output of the factor bundle depends only on its own keys and on keys of larger rank. -/
theorem lanes_dep {k k' : μ.Keys}
    (h : ∀ o, o ∈ S.ownLanes ∨ (S.R + 1) * S.passWidth < S.rank f.c o → k o = k' o) : k.onLanes f = k'.onLanes f := by
  have own : k.lane = k'.lane :=
    Prod.ext (funext fun r => h _ (.inl (.inr ⟨r, rfl⟩))) (h (.inr (.inr ())) (.inl (.inl rfl)))
  obtain ⟨tabs, vals⟩ := tabs_vals_congr (f := f) fun o lt => h o (.inr lt)
  rw [onLanes, onLanes, own, tabs, vals]

/-- Drawing the keys of the factor bundle afresh gives the noise factors uniform keys. -/
private theorem law_lane (k : μ.Keys) : (law fun a => Keys.lane (replace k S.ownLanes a)) = unif μ.lane.Key := by
  let e : Option S.lanes.PRoot → S.Holder := fun o => o.elim (.inr (.inr ())) fun r => .inl (S.pRoot r)
  have inj : e.Injective := by
    rintro (_ | r) (_ | r') h
    exacts [rfl, (nomatch h), (nomatch h), congrArg some (pRoot_injective (Sum.inl.inj h))]
  have bij : Function.Bijective fun b : ∀ o, μ.HKey (e o) => ((fun r => b (some r), b none) : μ.lane.Key) :=
    Function.bijective_iff_has_inverse.2
      ⟨fun x o => Option.rec x.2 x.1 o, fun b => funext (Option.rec rfl fun _ => rfl), fun _ => rfl⟩
  exact (law_comp (law_replace k inj (Option.rec (.inl rfl) fun r => .inr ⟨r, rfl⟩)) _).trans (law_bijective bij)

/-- Lemma 27.13 for the factor bundle. This is Theorem 25.18, which applies because the wires have correct values for
all candidates (`Keys.lane_runs`). -/
theorem lanes_hide (hε : 0 ≤ ε) {s' : ℕ} (size : s' + 4 * S.lanes.count * 2 ^ S.n ≤ s) (k : μ.Keys) :
    (law fun a => Keys.onLanes (replace k S.ownLanes a) f) ≈[s', S.lanes.count * ε] unifIn S.lanes.space := by
  -- The output is a fixed function `G` of the keys of the noise factors, which reach the wires only through the
  -- candidates.
  let G (κ : μ.lane.Key) := μ.lane.shown κ f.c (k.tabs f (μ.lane.live κ f.c)) (k.vals f (μ.lane.live κ f.c))
  have eq (a) : Keys.onLanes (replace k S.ownLanes a) f = G (Keys.lane (replace k S.ownLanes a)) := by
    obtain ⟨tabs, vals⟩ := tabs_vals_congr (f := f) (k := replace k S.ownLanes a) (k' := k) fun o lt =>
      replace_of_notMem k a fun m => lt.ne' (rank_ownLanes f.c o m)
    rw [onLanes, tabs, vals]
  rw [law_congr eq, law_comp (law_lane k) G]
  exact μ.lane.hides S.lanes_good f.c _ _ _ (fun _ => k.lane_runs f) hε size

end Maps.Keys

end Pke.IndependentFactors.Shift
