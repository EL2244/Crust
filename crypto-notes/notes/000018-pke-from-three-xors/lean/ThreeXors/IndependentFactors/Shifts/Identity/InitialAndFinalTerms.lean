import ThreeXors.IndependentFactors.Shifts.Identity.FiberSumsAndExpansions
import ThreeXors.IndependentFactors.Shifts.Reduction.AggregatesCoinsAndTables

/-! # Initial terms, remainders and terminals (Lemma 27.5)

A polynomial in a category counts with the category's multiplier: two tables m_g and the value of the unknown. With
these, the initial terms add up to the hidden bit times the shift, plus the links (`sum_initial`). Neither moving a
remainder to the next pass (`descent_eq`) nor transferring a final table to the inputs (`sum_transfers`) changes its
value at the common zeros. A sink ends as a multiple of a single table m_g (`multiplier_mul_sink`). -/

noncomputable section

namespace Pke.IndependentFactors.Shift

open Pke.Keys Noise Finset Classical MvPolynomial

namespace Maps
variable {S : Whole} {s : ℕ} {ε : ℝ} (μ : Maps S s ε) (ω : μ.Coins) (y : S.Open) (c : S.Vec) (m₀ : S.Tb)

/-- The multiplier of a category: the tables m_g of its two frames times the value of its unknown. -/
noncomputable def multiplier (b : Bin S.toSetting) : S.Tb := μ.slotM ω m₀ b.slot * μ.unknownVal ω y c b.pay

private theorem sum_ite_irrel_zero {I M : Type} [Fintype I] [AddCommMonoid M] (p : Prop) [Decidable p] (f : I → M) :
    ∑ i, (if p then f i else 0) = if p then ∑ i, f i else 0 := by split_ifs <;> simp

/-- Two equal frames count as one, since a table is its own square. -/
theorem slotM_const (g : Frame) : μ.slotM ω m₀ (fun _ => g) = (μ.frames ω m₀).m g := Table.mul_self _

theorem frames_none : (μ.frames ω m₀).m none = m₀ := by simp [frames, BiasedNoise.Chart.Tables.withFrame]

theorem frames_of_ne {g : Frame} (h : g ≠ none) : (μ.frames ω m₀).m g = μ.given ω (.inl g) := by
  simp [frames, BiasedNoise.Chart.Tables.withFrame, h]

theorem junta_val_mul (a : S.Tb) (t : Sel S.toSetting) : μ.unknownVal ω y c (.sel t) * a = t.f c • a := rfl

/-- Lemma 27.5(a): the initial terms add up to the hidden bit at `v₀` times the shift, plus the links that depend on a
hidden bit. -/
theorem sum_initial (O : Owed S.toSetting) {T : Finset (Bin S.toSetting)} (hT : ∀ b ∉ T, S.start O b = 0) :
    ∑ b ∈ T, μ.multiplier ω y c m₀ b * S.ev ω.1 (S.start O b) =
      c S.v₀ • (m₀ * μ.shift ω none) +
      ∑ r, (μ.frames ω m₀).m (O.frame r) * (O.sel r).elim 0 (·.f c) • S.ev ω.1 (S.sym (O.root r, [])) := by
  -- Index the shift by `none` and the links by `some r`, with the category β and the polynomial a.
  let β : Option O.I → Bin S.toSetting := fun o => o.elim ⟨.inp, 0, 1, fun _ => none, .sel (.bit S.v₀)⟩
    fun r => ⟨.inp, 0, 1, fun _ => O.frame r, .sel ((O.sel r).getD ⟨∅, 0⟩)⟩
  let a : Option O.I → S.P := fun o => o.elim S.shiftP
    fun r => if O.sel r = none then 0 else S.sym (O.root r, [])
  have start (b) : S.ev ω.1 (S.start O b) = ∑ o with β o = b, S.ev ω.1 (a o) := by
    rw [← map_sum, Engine.start, sum_filter, sum_filter, Fintype.sum_option]
    refine congrArg _ (congrArg₂ _ (if_congr eq_comm rfl rfl) (sum_congr rfl fun r _ => ?_))
    simp only [β, a, Option.elim_some]
    obtain e | ⟨t, e⟩ := (O.sel r).eq_none_or_eq_some <;> simp [e, eq_comm]
  -- Sum over these indices. Each category has two equal frames, and a junta as its unknown.
  simp only [start]
  refine (sum_mul_sum_fiber univ β _ _ fun b hb => by rw [← start, hT b hb, map_zero]).trans ?_
  rw [Fintype.sum_option]
  refine congrArg₂ _ ?_ (sum_congr rfl fun r _ => ?_)
  · rw [multiplier, mul_assoc, ← mul_smul_comm]
    exact congrArg₂ _ ((μ.slotM_const ω m₀ none).trans (μ.frames_none ω m₀)) rfl
  · simp only [β, a, Option.elim_some, multiplier, slotM_const, mul_assoc, junta_val_mul]
    cases O.sel r <;> simp

/-- The table H'_g of the noise factors is its mask plus the links of the frame, each times its function of a hidden
bit. -/
theorem H_eq (g : Frame) :
    μ.lane.H (μ.laneKey ω) c g = μ.lane.maskH (μ.laneKey ω) g +
      ∑ r with S.owes.frame r = g, (S.owes.sel r).elim 1 (·.f c) • S.ev ω.1 (S.sym (S.owes.root r, [])) := by
  -- The table of a link is the value of its root.
  have root (r) : S.ev ω.1 (S.sym (S.owes.root r, [])) = μ.lane.root (μ.laneKey ω) r := by
    rw [Ledger.sym, dite_eq_left (S.isRoot_link r)]
    exact (eval_X _).trans (S.F.value_congr (Function.update_self (S.pRoot r) _ _).symm)
  refine (μ.lane.H_eq (μ.laneKey ω) c g).trans (congrArg _ ?_)
  rw [sum_filter, sum_filter, sum_filter]
  refine .trans ?_ (Fintype.sum_sum_type _).symm
  rw [Fintype.sum_prod_type (α₁ := S.lanes.Pair), Fintype.sum_prod_type (α₁ := S.lanes.Prim)]
  refine congrArg₂ _ (sum_congr rfl fun v _ => ?_) (sum_congr rfl fun u _ => ?_)
  -- A link of an edge name is multiplied by the bit that the edge reads.
  · rw [← sum_ite_irrel_zero]
    refine sum_congr rfl fun lam _ => if_congr .rfl (congrArg₂ _ ?_ (root (.inl (v, lam))).symm) rfl
    change (S.lanes.scal v.1 v.2).elim 1 c = ((S.lanes.scal v.1 v.2).map (Sel.bit (T := S.toSetting))).elim 1 (·.f c)
    cases S.lanes.scal v.1 v.2 <;> rfl
  -- Of the two links of an input name and a node pair, the hidden bit selects one.
  · rw [← sum_ite_irrel_zero, Fintype.sum_prod_type (α₁ := S.lanes.Core)]
    refine sum_congr rfl fun lam _ => ?_
    rw [sum_eq_single (c u.2) _ (by simp)]
    · exact if_congr .rfl ((root (.inr (u, lam, c u.2))).symm.trans (by simp)) rfl
    · exact fun e _ ne => by simp [ne.symm]

/-- At a common zero the copy of the dropped frame agrees with its table m_g, so a remainder keeps its value when it
moves to the next pass. -/
theorem descent_eq {x : S.X → F2} (hx : ∀ l, μ.seed ω y l x = 0) (u : S.Us) :
    (μ.slotM ω m₀ (fun _ => Engine.kept u.1.slot) * S.ev ω.1 (S.descent u)) x = μ.slotM ω m₀ u.1.slot x := by
  rw [slotM_const, Engine.descent, slotM, Engine.kept]
  by_cases h : u.1.pass = 0
  -- At pass 0 the frames differ, so the dropped one is not the special frame and has a copy.
  · have ne := u.2.slot.1 h
    have item : u.1.chain ≠ .item := fun e => (e ▸ u.2.stage : IsStage .item _)
    have copy (g) (hg : g ≠ none) : S.ev ω.1 (S.copyOf u.1.chain g) x = (μ.frames ω m₀).m g x := by
      have := hx (.inl (.copy ⟨_, item⟩ ⟨g, hg⟩))
      rw [seed, Sum.elim_inl, letterP, map_add, Pi.add_apply, CharTwo.add_eq_zero] at this
      exact this.trans (congrFun (μ.frames_of_ne ω m₀ hg).symm x)
    rw [ite_eq_left h, Engine.dropped]
    split_ifs with e
    · rw [Pi.mul_apply, copy _ (e ▸ ne), e, mul_comm, Pi.mul_apply]
    · rw [Pi.mul_apply, copy _ e, Pi.mul_apply]
  -- At later passes the two frames are equal.
  · have eq : u.1.slot false = u.1.slot true := not_not.1 (mt u.2.slot.2 h)
    rw [ite_eq_right h, map_one, mul_one, eq, Table.mul_self]
    split_ifs with e
    · rw [e]
    · rfl

/-- The selected candidate of a tree wire has the value of the wire. -/
private theorem ev_selected_candidate {j p a} {g : Option (Wire S.toSetting)} (h : S.OnSide (.tree j p) a g) :
    S.ev ω.1 (S.cand g ((S.candSel g).f c)) = g.elim 1 (μ.wval ω y c) := by
  obtain ⟨-, rfl⟩ | ⟨g, i, β, r, rfl, e, -⟩ := h
  · simp [Engine.cand, Engine.candSel]
  · simp only [Engine.cand, Engine.candSel, Option.bind_some, e, Option.elim_some]
    rw [S.ev_ex _ _ (by simp only [Setting.depth, Setting.d₀]; omega)]
    rcases g with _ | (_ | _ | _) | _ <;> cases e <;> rfl

/-- The transfers of a table `t` from a terminal of a tree, with their multipliers, add up to `t` times the multiplier
of the terminal. -/
theorem sum_transfers {T : Finset (Bin S.toSetting)} (φ : S.Fn) {j p} (h : φ.1.chain = .tree j p) (t : S.Tb)
    (hT : ∀ b ∉ T, C t * S.rideAt φ.1 b = 0) :
    ∑ b ∈ T, μ.multiplier ω y c m₀ b * S.ev ω.1 (C t * S.rideAt φ.1 b) =
      μ.multiplier ω y c m₀ (S.bin (.inr φ)) * t := by
  obtain ⟨⟨_, e, g | _, f, x⟩, valid⟩ := φ
  swap
  · cases h.symm.trans valid.pay.1
  obtain rfl : _ = Fam.tree j p := h
  -- There is one transfer for each pair of values of the two juntas.
  let β (i : F2 × F2) : Bin S.toSetting :=
    ⟨.inp, 0, max j.1 1 + 1, fun _ => f, .sel ((S.candSel (g false)).both i.1 (S.candSel (g true)) i.2)⟩
  have ride (b) : S.ev ω.1 (C t * S.rideAt ⟨.tree j p, e, .pair g, f, x⟩ b) =
      ∑ i with β i = b, t * S.ev ω.1 (S.cand (g false) i.1 * S.cand (g true) i.2) := by
    rw [map_mul, S.ev_C, ← mul_sum, ← map_sum, sum_filter, Fintype.sum_prod_type]
    simp only [Engine.rideAt, β, eq_comm]
  simp only [ride]
  refine (sum_mul_sum_fiber univ β _ _ fun b hb => by rw [← ride, hT b hb, map_zero]).trans ?_
  -- Only the actual pair has a nonzero unknown, and its candidates are the values of the two wires.
  rw [sum_eq_single ((S.candSel (g false)).f c, (S.candSel (g true)).f c) _ (by simp)]
  · simp only [β, multiplier, mul_assoc, junta_val_mul, map_mul, μ.ev_selected_candidate ω y c (valid.pay _).1,
      Sel.both, and_self, ite_true, one_smul]
    exact congrArg _ (mul_comm ..)
  · intro i _ ne
    simp only [β, multiplier, mul_assoc, junta_val_mul, Sel.both]
    rw [ite_eq_right fun e => ne (Prod.ext e.1.symm e.2.symm), zero_smul, mul_zero]

/-- A sink has no transfers. -/
theorem rideAt_sink (φ : S.Sink) (b) : S.rideAt φ.1.1 b = 0 := by
  unfold Engine.rideAt
  split
  next e _ => exact (φ.2 _ _ e).elim
  next => rfl

/-- The final table of a sink, with its multiplier, is m_g times the value of the sink. At the inputs the known mask Ψ
has to be added to that value. -/
theorem multiplier_mul_sink (φ : S.Sink) :
    μ.multiplier ω y c m₀ (S.bin (.inr φ.1)) * μ.fin ω y φ.1 =
      (μ.frames ω m₀).m φ.1.1.g * (S.D.sinkValue (μ.sinkTable ω y) (fun g => μ.wval ω y c g.1) φ +
        if φ.1.1.chain = .inp then (ω.2.2.2 φ.1 : S.Tb) else 0) := by
  -- The value of a sink is its known factor times the values of its two wires.
  have wire (a) : ((S.D.head φ).wire a).elim 1 (fun g => μ.wval ω y c g.1) =
      (S.sinkWire φ a).elim 1 (μ.wval ω y c) := by
    have key (o : Option (Wire S.toSetting)) (h : ∀ g, o = some g → S.IsWire g) :
        (o.pmap (fun g h' => (⟨g, h g h'⟩ : S.Wr)) fun _ h => h).elim 1 (fun g => μ.wval ω y c g.1) =
          o.elim 1 (μ.wval ω y c) := by cases o <;> rfl
    exact key _ fun _ => S.isWire_sink φ
  have root : S.D.sinkValue (μ.sinkTable ω y) (fun g => μ.wval ω y c g.1) φ = μ.sinkTable ω y φ *
      ((S.sinkWire φ false).elim 1 (μ.wval ω y c) * (S.sinkWire φ true).elim 1 (μ.wval ω y c)) := by
    rw [← wire, ← wire]
    rfl
  rw [root, multiplier, mul_assoc]
  refine congrArg₂ _ (μ.slotM_const ω m₀ _) ?_
  obtain ⟨⟨⟨h, e, g | t, f, x⟩, valid⟩, sink⟩ := φ
  -- At the gates, that is the final table times the value of the unknown.
  · have ne : h ≠ .inp := by rintro rfl; exact (valid.pay false).1
    simp only [sinkTable, ne, ite_false, add_zero]
    exact mul_comm ..
  -- At the inputs, it is Ψ plus the final table times the value of the junta.
  · obtain rfl : h = .inp := valid.pay.1
    obtain rfl : e = 0 := valid.stage
    simp only [sinkTable, ite_true, Engine.sinkWire, Bool.cond_false, Bool.cond_true, Option.elim, one_mul, mul_one,
      wval, sides, valid, dite_true]
    rw [add_right_comm, Table.add_self, zero_add]
    rfl

end Maps

end Pke.IndependentFactors.Shift
