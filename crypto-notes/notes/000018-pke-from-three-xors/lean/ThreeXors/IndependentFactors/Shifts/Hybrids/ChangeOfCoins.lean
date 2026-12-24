import ThreeXors.IndependentFactors.Shifts.Hybrids.OrderOfHybrids
import ThreeXors.IndependentFactors.Shifts.Reduction.SidesOfEncryptedTables

/-! # New coins

This is Step 1 in the proof of Theorem 27.8. In place of the masks Ψ and the dummy pads, we take as coins the selected
sides Ψᶜ of the split final tables and the ciphertexts of the inactive pairs. The change is a permutation (Lemma 27.9),
so the new coins are uniform and independent of the keys. Once they are fixed, every table of the reduction equals its
counterpart in `RevealedTablesFromKeys`, a function of the keys alone (`law_shown`). -/

noncomputable section

namespace Pke.IndependentFactors.Shift.Maps

open Pke.Keys Noise Finset Classical MvPolynomial

variable {S : Whole} {s : ℕ} {ε : ℝ} (μ : Maps S s ε)

/-- The keys among the coins of the reduction. -/
def keys (ω : μ.Coins) : μ.Keys
  | .inl r => ω.1 r
  | .inr (.inl x) => ω.2.1 x.1 x.2
  | .inr (.inr _) => ω.2.2.1

/-- Sorts the coins and dummy pads into the part that will be fixed and the keys. -/
def regroup : μ.Coins × S.Idle ≃ (S.Halves × S.Idle) × μ.Keys where
  toFun p := ((p.1.2.2.2, p.2), μ.keys p.1)
  invFun p := ((p.2.roots, p.2.shares, p.2 (.inr (.inr ())), p.1.1), p.1.2)
  left_inv _ := rfl
  right_inv _ := Prod.ext rfl (funext (by rintro (_ | _ | _) <;> rfl))

variable (y : S.Open) (c : S.Vec) (p : μ.Coins × S.Idle)

/-- The open data `y`, with the dummy pads of `p` at the inactive pairs: ξ[pad'] in the paper. -/
noncomputable abbrev withDummyPads : S.Open := (y.1, y.2.1, S.idle c y.2.2 p.2)

/-- The tables Ψᶜ: the mask of a terminal, plus its final table if its junta is 1. -/
noncomputable def halves : S.Halves := fun φ =>
  p.1.2.2.2 φ + S.side c φ.1.pay • ⟨μ.fin p.1 (μ.withDummyPads y c p) φ, μ.final_mem _ _ _ _ _ φ⟩

/-- The ciphertexts under the dummy pads. Only those of the inactive pairs are used. -/
noncomputable def dummyCiphertexts : S.Idle := fun q =>
  ⟨_, μ.sides_mem p.1 (μ.withDummyPads y c p) q.2.1 (q.1.1.sel.f (q.1.1.sel.vec q.1.2))⟩ + p.2 q

/-- The change of coins, which keeps the keys. -/
noncomputable def changeCoins : μ.Coins × S.Idle :=
  ((p.1.1, p.1.2.1, p.1.2.2.1, μ.halves y c p), μ.dummyCiphertexts y c p)

/-- Lemma 27.9. The old coins are recovered in three steps: the dummy pads at the leaves of trees, which determine the
final tables; then the masks Ψ; then the other dummy pads. -/
theorem changeCoins_injective : (μ.changeCoins y c).Injective := by
  rintro ⟨⟨k, κ, o, W⟩, u⟩ ⟨⟨k', κ', o', W'⟩, u'⟩ e
  simp only [changeCoins, Prod.mk.injEq] at e
  obtain ⟨⟨rfl, rfl, rfl, half⟩, other⟩ := e
  -- A ciphertext gives its dummy pad as soon as the two sides of its leaf are known.
  have cancel (q : S.Tri) (e : ∀ z, μ.sides (k, κ, o, W) (μ.withDummyPads y c ((k, κ, o, W), u)) q.1.1 z =
      μ.sides (k, κ, o, W') (μ.withDummyPads y c ((k, κ, o, W'), u')) q.1.1 z) : u q = u' q := by
    have := congrArg Subtype.val (congrFun other q)
    simp only [dummyCiphertexts, Submodule.coe_add, e] at this
    exact Subtype.ext (add_left_cancel this)
  -- At the leaves of trees the sides depend only on the keys. This gives the public tables Δ₁.
  have data : μ.data₁ (k, κ, o, W) (μ.withDummyPads y c ((k, κ, o, W), u)) =
      μ.data₁ (k, κ, o, W') (μ.withDummyPads y c ((k, κ, o, W'), u')) := by
    funext q
    have := cancel q
    obtain ⟨⟨_ | _ | _, b⟩, hq⟩ := q
    · simp only [data₁, Whole.idle, this fun _ => rfl]
    all_goals rfl
  -- They determine the final tables, and so the masks Ψ.
  obtain rfl : W = W' := _root_.funext fun φ => by
    have := congrFun half φ
    simp only [halves, fin, data] at this
    exact add_right_cancel this
  -- Now the sides of all leaves are known.
  refine Prod.ext rfl (funext fun q => cancel q fun z => ?_)
  cases q.1.1 <;> simp only [sides, fin, data]

variable {y c} (h : S.Active c y)

/-- The new coins, together with the hidden bits and the open data. -/
noncomputable abbrev fixed : S.Fixed := ⟨c, y, h, μ.halves y c p, μ.dummyCiphertexts y c p⟩

/-- The candidates Θᶜ of the noise factors that the hidden bits select. -/
noncomputable abbrev selected (c : S.Vec) : S.lanes.Live := μ.lane.live (μ.laneKey p.1) c

/-- The table T^Θ of a leaf, at the selected candidates, is the side that its junta selects. -/
theorem live_eq (l) :
    (μ.keys p.1).live (μ.fixed p h) (μ.selected p c) l = μ.sides p.1 (μ.withDummyPads y c p) l (l.sel.f c) := by
  cases l <;> rfl

/-- The two definitions of the ciphertexts agree. The lemmas that follow carry this through the tables that are computed
from the ciphertexts. -/
theorem ct_eq (q) : (μ.keys p.1).ct (μ.fixed p h) (μ.selected p c) q =
    μ.sides p.1 (μ.withDummyPads y c p) q.1.1 (q.1.1.sel.f (q.1.1.sel.vec q.1.2)) + S.idle c y.2.2 p.2 q := by
  unfold Keys.ct Whole.idle
  split_ifs with e
  · rw [live_eq, e, q.2.1.isSel.f_vec_at]
  · rfl

theorem data_eq : (μ.keys p.1).data (μ.fixed p h) (μ.selected p c) = μ.data p.1 (μ.withDummyPads y c p) :=
  funext fun q => congrArg (slotPub _ _) (μ.ct_eq p h q)

theorem data₁_eq : (μ.keys p.1).data₁ (μ.fixed p h) = μ.data₁ p.1 (μ.withDummyPads y c p) := by
  funext q
  have := μ.ct_eq p h q
  obtain ⟨⟨_ | _ | _, b⟩, hq⟩ := q
  exacts [congrArg (slotPub _ _) this, rfl, rfl]

theorem wval_eq : (μ.keys p.1).wval (μ.fixed p h) (μ.selected p c) = μ.wval p.1 (μ.withDummyPads y c p) c := by
  funext g
  cases g
  exacts [rfl, μ.live_eq p h _, by simp only [Keys.wval, wval, data_eq]]

theorem sinkTable_eq : (μ.keys p.1).sinkTable (μ.fixed p h) = μ.sinkTable p.1 (μ.withDummyPads y c p) := by
  funext φ
  simp only [Keys.sinkTable, sinkTable, Keys.fin, data₁_eq]
  rfl

theorem onLanes_eq : (μ.keys p.1).onLanes (μ.fixed p h) =
    μ.lane.shown (μ.laneKey p.1) c (μ.tabs p.1 (μ.withDummyPads y c p)) (μ.vals p.1 (μ.withDummyPads y c p) c) := by
  change μ.lane.shown (μ.laneKey p.1) c ((μ.keys p.1).tabs _ (μ.selected p c))
    ((μ.keys p.1).vals _ (μ.selected p c)) = _
  simp only [Keys.tabs, Keys.vals, data_eq, wval_eq, sinkTable_eq]
  rfl

variable {μ} in
/-- The wire of a planting is 1, a tree wire or a tree gate, so its value does not depend on the candidates of the noise
factors. -/
theorem Keys.wval_planted (k : μ.Keys) (f : S.Fixed) (ℓ ℓ') (x : S.Pl) :
    x.wire.elim 1 (k.wval f ℓ) = x.wire.elim 1 (k.wval f ℓ') := by
  have tree (i β) : k.wval f ℓ (treeWire i β) = k.wval f ℓ' (treeWire i β) := by
    unfold treeWire
    split_ifs <;> rfl
  obtain ⟨u, ty, ⟨⟨Y, g | s⟩, hy⟩, a, K⟩ := x
  · change (g a).elim _ _ = (g a).elim _ _
    have side : S.OnSide u.1.chain a (g a) := (hy.pay a).1
    generalize u.1.chain = ch, g a = g' at side
    cases ch
    any_goals exact side.elim
    · obtain rfl | ⟨i, β, b, e, w, rfl⟩ := side <;> rfl
    · obtain ⟨-, rfl⟩ | ⟨g', i, β, c, rfl, e, -⟩ := side
      · rfl
      · rcases g' with _ | (_ | _ | _) | _ <;> cases e <;> rfl
  · exact tree ..

theorem hat_eq : (μ.keys p.1).hat (μ.fixed p h) = μ.hat p.1 (μ.withDummyPads y c p) c := by
  funext x
  rw [Keys.hat, Keys.wval_planted _ _ 0 (μ.selected p c), wval_eq]
  rfl

theorem firstAggregatePoly_eq :
    (μ.keys p.1).firstAggregatePoly (μ.fixed p h) = μ.letterP p.1 (μ.withDummyPads y c p) := by
  funext l
  cases l <;> simp only [Keys.firstAggregatePoly, letterP, Keys.dat, data₁_eq] <;> rfl

/-- The revealed tables depend on the masks Ψ and the dummy pads only through the new coins. -/
theorem keys_shown : (μ.keys p.1).shown (μ.fixed p h) = μ.shown p.1 (μ.withDummyPads y c p) c := by
  funext j
  rcases j with (_ | _) | (_ | _ | _ | _) | (_ | _) | _ | _ | _ <;>
    simp only [Keys.shown, onLanes_eq, hat_eq, firstAggregatePoly_eq] <;> rfl

/-- With uniform dummy pads, the revealed tables are distributed as if the new coins and the keys were drawn uniformly
and independently. -/
theorem law_shown {y : S.Open} {c : S.Vec} (h : S.Active c y) :
    (law fun p : μ.Coins × S.Idle => μ.shown p.1 (y.1, y.2.1, S.idle c y.2.2 p.2) c) =
      law fun p : (S.Halves × S.Idle) × μ.Keys => p.2.shown ⟨c, y, h, p.1.1, p.1.2⟩ :=
  (law_congr fun p => (μ.keys_shown p h).symm).trans <| law_comp (law_bijective
    (μ.regroup.bijective.comp (Finite.injective_iff_bijective.1 (μ.changeCoins_injective y c))))
    fun p => p.2.shown ⟨c, y, h, p.1.1, p.1.2⟩

end Pke.IndependentFactors.Shift.Maps
