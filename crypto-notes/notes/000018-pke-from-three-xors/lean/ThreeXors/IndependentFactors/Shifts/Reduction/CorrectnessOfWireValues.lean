import ThreeXors.IndependentFactors.Shifts.Identity.FiberSumsAndExpansions
import ThreeXors.IndependentFactors.Shifts.Reduction.EquationsOfWires
import ThreeXors.IndependentFactors.Shifts.Reduction.SidesOfEncryptedTables
import ThreeXors.IndependentFactors.Shifts.Reduction.WindowsOfPlantedTables

/-! # The values of the wires in the reduction (Lemmas 26.45 to 26.49)

Let the open data be active for the hidden bits (`Active`). Then the values of the wires satisfy the equations of the
circuit (`runs`) and of the branching programs of the noise factors (`lane_runs`). So a planted wire is a known
combination of the unknowns below it (`wval_eq_spread`), and the sinks can be absorbed by the tables f_g
(`frameIncrement_mem`). -/

noncomputable section

namespace Pke.IndependentFactors.Shift

open Pke.Keys Noise Finset Classical MvPolynomial

namespace Maps
variable {S : Whole} {s : ℕ} {ε : ℝ} (μ : Maps S s ε) (ω : μ.Coins) {y : S.Open} {c : S.Vec}

/-- The public tables of the first round are blind to their windows. -/
theorem data₁_mem (h : S.Active c y) (q j) : μ.data₁ ω y q j ∈ Bl (S.leafWin q.1.1) := by
  refine h.publicTables_mem (ct := fun q => μ.data₁ ω y q (.inr (.inr ()))) (fun q => ?_) q j
  simp only [data₁, slotPub, Sum.elim_inr]
  split
  next i β e => exact add_mem (e ▸ μ.sides_mem ω y (l := .tree i β) (e ▸ q.2.1) _) (h.pad q)
  · exact zero_mem _

/-- The wires have their intended values, for the ciphertexts of the reduction. -/
theorem values (h : S.Active c y) : S.Values c y ω.1
    (fun q => μ.sides ω y q.1.1 (q.1.1.sel.f (q.1.1.sel.vec q.1.2)) + y.2.2 q) (μ.wval ω y c) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ hl => μ.sides_mem ω y hl _, fun _ _ _ _ => rfl,
    fun q => add_mem (μ.sides_mem ω y q.2.1 _) (h.pad q), fun q e => by rw [e, q.2.1.isSel.f_vec_at]; rfl⟩

/-- The values of the wires satisfy the equations of the circuit (Lemma 26.46(b)). -/
theorem runs (h : S.Active c y) : (S.wires S.Γ).Runs c (μ.laneCoef ω y) fun g => μ.wval ω y c g.1 :=
  (μ.values ω h).runs h

/-- The wires that can be planted have the same edge tables in both rounds of encryption. -/
theorem coef_data₁ {g : Wire S.toSetting} (hg : g.OfTree) (e) :
    S.coef S.Γ (μ.data₁ ω y) g e = S.coef S.Γ (μ.data ω y) g e := by
  rcases g with _ | _ | ⟨_ | _ | _, _, _ | _, _⟩ <;> first | exact hg.elim | cases e <;> rfl

/-- Lemma 26.48: the value of a planted wire is a combination of values of unknowns, with coefficients known from the
first round. -/
theorem wval_eq_spread (h : S.Active c y) (x : S.Pl) {g} (hg : x.wire = some g) (T : Finset (Payee S.toSetting))
    (hT : ∀ π ∉ T, S.spread S.Γ (μ.data₁ ω y) g π = 0) :
    μ.wval ω y c g = ∑ π ∈ T, S.spread S.Γ (μ.data₁ ω y) g π * μ.unknownVal ω y c π := by
  -- On level 0 both sides are one hidden bit.
  by_cases zero : ∃ l b w, g = .slot l b 0 w
  · obtain ⟨l, b, w, rfl⟩ := zero
    simp only [Engine.spread, ite_mul, one_mul, zero_mul, sum_ite_eq'] at hT ⊢
    split_ifs with mem
    · rfl
    · exact (mul_one _).symm.trans (by rw [(ite_eq_left rfl).symm.trans (hT _ mem), mul_zero])
  -- Otherwise the coefficient of an unknown is the sum of the tables on the edges with these two tails.
  have spread (π) : S.spread S.Γ (μ.data₁ ω y) g π =
      ∑ e with Payee.pair (g.kid e) = π, S.coef S.Γ (μ.data ω y) g e := by
    simp only [← μ.coef_data₁ ω (x.ofTree hg), eq_comm (b := π)]
    unfold Engine.spread
    split
    exacts [(zero ⟨_, _, _, rfl⟩).elim, rfl]
  have level : g.level ≠ 0 := by
    have wire := x.isWire hg
    rcases g with ⟨i, β⟩ | _ | ⟨l, b, n, w⟩
    · have := wire.2
      simp only [Wire.level, Setting.L₀]
      omega
    · exact Nat.succ_ne_zero _
    · rintro rfl
      exact zero ⟨_, _, _, rfl⟩
  have kid (e z) : ((S.wires S.Γ).kid ⟨g, x.isWire hg⟩ e z).elim 1 (fun g => μ.wval ω y c g.1) =
      (g.kid e z).elim 1 (μ.wval ω y c) := by
    have key (o : Option (Wire S.toSetting)) (ho : ∀ g', o = some g' → g.kid e z = some g') :
        (o.pmap (fun g' h => (⟨g', S.isWire_kid (x.isWire hg) h⟩ : S.Wr)) ho).elim 1 (fun g => μ.wval ω y c g.1) =
          o.elim 1 (μ.wval ω y c) := by cases o <;> rfl
    exact key _ _
  -- So the claim is the equation of the wire, with its summands grouped by their tails.
  simp only [spread] at hT ⊢
  simp only [mul_comm _ (μ.unknownVal ω y c _)]
  rw [sum_mul_sum_fiber _ _ _ _ hT]
  refine ((μ.runs ω h).val_eq ⟨g, x.isWire hg⟩ level).trans (sum_congr rfl fun e _ => ?_)
  rw [kid, kid, mul_comm]
  rfl

/-- The known factor of a sink is blind to its output grid. -/
theorem sinkTable_mem (y : S.Open) (φ : S.Sink) : μ.sinkTable ω y φ ∈ Bl ((S.sinkOut φ).set S.σ) := by
  unfold sinkTable
  split_ifs
  exacts [one_mem_Bl, Bl.mono (μ.final_mem _ _ _ _ _ φ.1) (S.sinkOut_subset φ)]

/-- The branching programs of the noise factors are evaluated correctly. -/
theorem lane_runs (h : S.Active c y) : Lane.Setting.Runs (T := S.lanes) c
    (S.D.sinkValue (μ.sinkTable ω y) fun g => μ.wval ω y c g.1) (μ.lane.live (μ.laneKey ω) c) (μ.tabs ω y)
    (μ.vals ω y c) :=
  Lane.Data.runs (D := S.D) _ (μ.runs ω h) (μ.sinkTable_mem ω y) fun u _ _ => dite_eq_left u.1.2

/-- Lemma 26.49: the increment of a frame lies in the space S, so the free part of f_g can absorb it. -/
theorem frameIncrement_mem (h : S.Active c y) (g) : μ.frameIncrement ω y c g ∈ S.A.chart.S :=
  sum_mem fun φ _ => Sys.Bl_le_space (N := S.A) (s := .S) (o := .atom (.grid (S.sinkOut φ)))
    ⟨_, S.output_sinkOut φ, rfl⟩ Subset.rfl
    (Lane.Head.val_mem (B := S.D.below) (ρ := S.D.head φ) (x := none) (μ.runs ω h) (μ.sinkTable_mem ω y φ) trivial)

end Maps

end Pke.IndependentFactors.Shift
