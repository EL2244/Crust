import MappingClasses.Closed.Realization.Systole.Flows

/-!
# A shortest axis is simple

On a hyperbolic surface, a closed geodesic that crosses itself contains a shorter loop. We have no invariant metric, but
we have an invariant family of lines, and we measure a translation by the number of lines that it passes.

A line is only a pair of points of the circle, so there are no segments to cut and paste. Instead we count, with signs,
the lines that separate two pairs of points. This count `κ` obeys the identities of the logarithm of the cross ratio,
and the usual inequality between lengths follows from these alone.
-/

noncomputable section

namespace MappingClasses

open Equiv Filter

namespace Systole

open Singular

variable {β : Type} [LinearOrder β] {G : Subgroup (Perm β)} {Λ : Set (β × β)} {D : β × β} {γ φ : Perm β}
  {a b c d e s t u v z : β}

/-- The lines of `Λ` that have `a` and `c` on their left, but not `b` and `d`. -/
def separators (Λ : Set (β × β)) (a c b d : β) : Set (β × β) :=
  {D ∈ Λ | Ccw D.1 a D.2 ∧ Ccw D.1 c D.2 ∧ ¬ Ccw D.1 b D.2 ∧ ¬ Ccw D.1 d D.2}

/-- `Λ` is a locally finite family of lines that the group `G` preserves. -/
structure IsGrid (G : Subgroup (Perm β)) (Λ : Set (β × β)) : Prop where
  order : ∀ γ ∈ G, PreservesOrder γ
  map : ∀ γ ∈ G, ∀ D ∈ Λ, (γ D.1, γ D.2) ∈ Λ
  swap : ∀ D ∈ Λ, (D.2, D.1) ∈ Λ
  finite : ∀ a c b d, a ≠ c → b ≠ d → (separators Λ a c b d).Finite

/-! ## The cross ratio -/

/-- This is `1` if `z` lies on the left of the line, and `0` otherwise. -/
def onLeft (D : β × β) (z : β) : ℤ := open Classical in if Ccw D.1 z D.2 then 1 else 0

/-- What the line `D` contributes to the cross ratio. -/
def share (Λ : Set (β × β)) (a b c d : β) (D : β × β) : ℤ :=
  open Classical in if D ∈ Λ then (onLeft D a - onLeft D b) * (onLeft D c - onLeft D d) else 0

/-- The signed number of lines that separate `a` from `b`, and also `c` from `d`. -/
def crossRatio (Λ : Set (β × β)) (a b c d : β) : ℤ := ∑ᶠ D, share Λ a b c d D

local notation "κ" => crossRatio Λ

theorem crossRatio_comm : κ a b c d = κ c d a b := finsum_congr fun D => by simp only [share, mul_comm]

theorem crossRatio_swap : κ a b d c = -κ a b c d := by
  rw [crossRatio, crossRatio, ← finsum_neg_distrib]
  exact finsum_congr fun D => by unfold share; split_ifs <;> ring

theorem share_nonneg (h : Linked a d b c) (D : β × β) : 0 ≤ share Λ a b c d D := by
  have : ¬ ((Ccw D.1 a D.2 ↔ Ccw D.1 d D.2) ∧ (Ccw D.1 b D.2 ↔ Ccw D.1 c D.2) ∧ ¬ (Ccw D.1 a D.2 ↔ Ccw D.1 b D.2)) := by
    by_picture [h]
  unfold share onLeft
  split_ifs <;> simp_all

theorem crossRatio_nonneg (h : Linked a d b c) : 0 ≤ κ a b c d := finsum_nonneg (share_nonneg h)

namespace IsGrid

variable (grid : IsGrid G Λ)
include grid

theorem finite_support (ne : (c ≠ a ∧ c ≠ b) ∧ d ≠ a ∧ d ≠ b) : (Function.support (share Λ a b c d)).Finite := by
  refine (((grid.finite c a d b ne.1.1 ne.2.2).union (grid.finite d b c a ne.2.2 ne.1.1)).union
    ((grid.finite d a c b ne.2.1 ne.1.2).union (grid.finite c b d a ne.1.2 ne.2.1))).subset fun D h => ?_
  simp only [Function.mem_support, share, onLeft] at h
  split_ifs at h <;> simp_all [separators]

theorem map_crossRatio (hγ : γ ∈ G) : κ (γ a) (γ b) (γ c) (γ d) = κ a b c d := by
  rw [crossRatio, ← finsum_comp_equiv (γ.prodCongr γ)]
  refine finsum_congr fun D => ?_
  have mem : (γ D.1, γ D.2) ∈ Λ ↔ D ∈ Λ := ⟨fun h => by simpa using grid.map _ (inv_mem hγ) _ h, grid.map γ hγ D⟩
  show share Λ _ _ _ _ (γ D.1, γ D.2) = _
  have left (z : β) : onLeft (γ D.1, γ D.2) (γ z) = onLeft D z := by rw [onLeft, (grid.order γ hγ).ccw_iff, onLeft]
  rw [share, mem, left, left, left, left, share]

theorem crossRatio_add (a b c d e : β) (ne : (c ≠ a ∧ c ≠ b) ∧ (d ≠ a ∧ d ≠ b) ∧ e ≠ a ∧ e ≠ b) :
    κ a b c d + κ a b d e = κ a b c e := by
  rw [crossRatio, crossRatio, ← finsum_add_distrib (grid.finite_support ⟨ne.1, ne.2.1⟩) (grid.finite_support ne.2)]
  exact finsum_congr fun D => by unfold share; split_ifs <;> ring

theorem crossRatio_cycle (a b c d : β) (h : Linked a b c d) : κ a b c d + κ a c d b = κ a d c b := by
  rw [crossRatio, crossRatio,
    ← finsum_add_distrib (grid.finite_support (by by_picture [h])) (grid.finite_support (by by_picture [h]))]
  exact finsum_congr fun D => by unfold share; split_ifs <;> ring

/-! ## Lengths

The length of a translation `γ` from `u` to `v` is `κ v u (γ z) z`, for any third point `z`. -/

/-- Each application of a translation adds its length to the position of a point along the axis. -/
theorem crossRatio_zpow (hγ : γ ∈ G) (flows : Flows γ u v) (hz : z ≠ v ∧ z ≠ u) (hc : c ≠ v ∧ c ≠ u)
    (hd : d ≠ v ∧ d ≠ u) (k : ℤ) : κ v u ((γ ^ k) c) d = κ v u c d + κ v u (γ z) z * k := by
  have off {c : β} (hc : c ≠ v ∧ c ≠ u) (k : ℤ) : (γ ^ k) c ≠ v ∧ (γ ^ k) c ≠ u :=
    ⟨flows.zpow_sink k ▸ (γ ^ k).injective.ne hc.1, flows.zpow_source k ▸ (γ ^ k).injective.ne hc.2⟩
  have step (k : ℤ) : κ v u ((γ ^ (k + 1)) c) d = κ v u ((γ ^ k) c) d + κ v u (γ z) z := by
    have image := grid.map_crossRatio hγ (a := v) (b := u) (c := (γ ^ k) c) (d := z)
    rw [flows.source, flows.sink, ← Perm.mul_apply, ← zpow_one_add, add_comm] at image
    have hγz : γ z ≠ v ∧ γ z ≠ u := by simpa using off hz 1
    have := grid.crossRatio_add v u _ _ _ ⟨off hc (k + 1), hγz, hz⟩
    have := grid.crossRatio_add v u _ _ _ ⟨off hc (k + 1), hz, hd⟩
    have := grid.crossRatio_add v u _ _ _ ⟨off hc k, hz, hd⟩
    omega
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [step, ih]; ring
  | pred k ih =>
    rw [← sub_add_cancel (-k : ℤ) 1, step] at ih
    linear_combination ih

/-- If a geodesic from `s` to `t` crosses its image under `φ`, then the length of `φ` is at most the distance, along the
geodesic, from its preimage to its image. -/
theorem length_le (hφ : φ ∈ G) (flows : Flows φ u v) (crosses : Linked s t (φ s) (φ t)) :
    κ v u (φ s) s ≤ |κ t s (φ s) (φ⁻¹ s)| := by
  have forwards {φ : Perm β} {u v : β} (hφ : φ ∈ G) (flows : Flows φ u v) (moves : Linked v s u (φ s))
      (ahead : Linked t (φ⁻¹ s) v (φ s)) : κ v u (φ s) s ≤ κ t s (φ s) (φ⁻¹ s) := by
    have back := flows.inv.moves s
    have image := grid.map_crossRatio hφ (a := v) (b := s) (c := u) (d := φ⁻¹ s)
    rw [flows.source, flows.sink, show φ (φ⁻¹ s) = s from φ.apply_symm_apply s] at image
    calc κ v u (φ s) s = κ v s (φ s) u + κ v (φ s) u s := (grid.crossRatio_cycle _ _ _ _ moves.swap_right).symm
      _ = κ v s (φ s) (φ⁻¹ s) := image ▸ grid.crossRatio_add _ _ _ _ _ (by by_picture [moves, back])
      _ ≤ κ t v (φ s) (φ⁻¹ s) + κ v s (φ s) (φ⁻¹ s) := le_add_of_nonneg_left (crossRatio_nonneg ahead)
      _ = κ t s (φ s) (φ⁻¹ s) := by
        simpa only [crossRatio_comm (a := φ s)] using
          grid.crossRatio_add (φ s) (φ⁻¹ s) t v s (by by_picture [moves, back, ahead])
  have moves {z : β} (ne : φ z ≠ z) := flows.moves z (fun eq => ne (eq ▸ flows.source)) fun eq => ne (eq ▸ flows.sink)
  have hs := moves (z := s) (by by_picture [crosses])
  have back : Linked u s v (φ⁻¹ s) := by by_picture [hs, flows.inv.moves s]
  have order : Ccw u s (φ t) ↔ Ccw u (φ⁻¹ s) t := by simp [← flows.order.ccw_iff (z := t), flows.source]
  have order' : Ccw u (φ t) s ↔ Ccw u t (φ⁻¹ s) := by simp [← flows.order.ccw_iff (y := t), flows.source]
  obtain ahead | behind : Linked t (φ⁻¹ s) v (φ s) ∨ Linked t (φ s) u (φ⁻¹ s) := by
    by_picture [hs, crosses, moves (z := t), back, order, order']
  · exact (forwards hφ flows hs ahead).trans (le_abs_self _)
  have le := forwards (inv_mem hφ) flows.inv back behind
  rw [← grid.map_crossRatio hφ, flows.source, flows.sink, show φ (φ⁻¹ s) = s from φ.apply_symm_apply s, inv_inv,
    crossRatio_swap, crossRatio_comm, crossRatio_swap, neg_neg, crossRatio_comm, crossRatio_swap (a := t)] at le
  exact le.trans (neg_le_abs _)

/-- If the axis of `γ` crosses one of its images, then it does so under a shorter translation. -/
theorem exists_shorter (hγ : γ ∈ G) (flows : Flows γ s t) (hz : z ≠ t ∧ z ≠ s) (pos : 0 < κ t s (γ z) z) (hφ : φ ∈ G)
    (crosses : Linked s t (φ s) (φ t)) :
    ∃ ψ ∈ G, Linked s t (ψ s) (ψ t) ∧ ∀ u v, Flows ψ u v → κ v u (ψ s) s < κ t s (γ z) z := by
  obtain ⟨k, hk⟩ : ∃ k, k = -(κ t s (φ s) (φ⁻¹ s) / κ t s (γ z) z) := ⟨_, rfl⟩
  have mem := mul_mem (zpow_mem hγ k) hφ
  have crosses' : Linked s t ((γ ^ k * φ) s) ((γ ^ k * φ) t) := by
    simpa only [flows.zpow_source, flows.zpow_sink, Perm.mul_apply] using (flows.order.zpow k).linked crosses
  have back : Linked (φ⁻¹ s) (φ⁻¹ t) s t := by simpa using (grid.order φ hφ).inv.linked crosses
  refine ⟨_, mem, crosses', fun u v flows' => (grid.length_le mem flows' crosses').trans_lt ?_⟩
  rw [mul_inv_rev, ← zpow_neg, Perm.mul_apply, Perm.mul_apply, flows.zpow_source,
    grid.crossRatio_zpow hγ flows hz (by by_picture [crosses]) (by by_picture [back]), hk, mul_neg, ← sub_eq_add_neg,
    ← Int.emod_def, abs_of_nonneg (Int.emod_nonneg _ pos.ne')]
  exact Int.emod_lt_of_pos _ pos

end IsGrid

/-! ## Passing to ever shorter translations

The lines need not fill the surface, so the length can drop to zero. But the axes stay within the subsurface that the
lines fill, and there an axis of length zero is a boundary line. -/

/-- No line crosses the geodesic from `a` to `b`. -/
def Uncrossed (Λ : Set (β × β)) (a b : β) : Prop := ∀ D ∈ Λ, ¬ Linked a b D.1 D.2

/-- The geodesic from `u` to `v` stays within the subsurface that the lines fill. -/
def Confined (Λ : Set (β × β)) (u v : β) : Prop := ∀ a b, Uncrossed Λ a b → ¬ Linked a b u v

namespace IsGrid

variable (grid : IsGrid G Λ)
include grid

theorem map_uncrossed (hγ : γ ∈ G) (h : Uncrossed Λ a b) : Uncrossed Λ (γ a) (γ b) := fun D hD linked =>
  h _ (grid.map _ (inv_mem hγ) D hD) (by simpa using (grid.order γ hγ).inv.linked linked)

theorem map_confined (hγ : γ ∈ G) (h : Confined Λ u v) : Confined Λ (γ u) (γ v) := fun _ _ free linked =>
  h _ _ (grid.map_uncrossed (inv_mem hγ) free) (by simpa using (grid.order γ hγ).inv.linked linked)

variable [CompactCircle β]

/-- No line crosses the axis of a translation of length zero. -/
theorem uncrossed (hγ : γ ∈ G) (flows : Flows γ u v) (hz : z ≠ v ∧ z ≠ u) (zero : κ v u (γ z) z ≤ 0) :
    Uncrossed Λ u v := by
  have half (D) (hD : D ∈ Λ) (front : Ccw D.1 v D.2) : ¬ Ccw D.2 u D.1 := fun back => by
    obtain ⟨k, passes⟩ := flows.exists_passes hz.2 hz.1 front back
    have moves := flows.moves z hz.2 hz.1
    have := (single_le_finsum ((γ ^ k) D.1, (γ ^ k) D.2) (grid.finite_support (by by_picture [moves]))
      (share_nonneg moves)).trans zero
    simp [share, onLeft, passes, grid.map _ (zpow_mem hγ k) D hD] at this
  intro D hD
  have other : Ccw D.2 v D.1 → ¬ Ccw D.1 u D.2 := half _ (grid.swap D hD)
  by_picture [half D hD, other]

/-- If a confined geodesic crosses its image under `φ`, then the axis of `φ` is confined. For the images of the geodesic
form a chain between the two ends of the axis. -/
theorem confined (hφ : φ ∈ G) (flows : Flows φ u v) (crosses : Linked s t (φ s) (φ t)) (h : Confined Λ s t) :
    Confined Λ u v := fun a b free linked => by
  have limit {φ : Perm β} {u v : β} (hφ : φ ∈ G) (flows : Flows φ u v) (crosses : Linked s t (φ s) (φ t))
      (side : Ccw a v b ∨ Ccw b v a) : Ccw a v b ↔ Ccw a s b ∨ Ccw a t b := by
    have same (n : ℕ) : Ccw a ((φ ^ n) s) b ∨ Ccw a ((φ ^ n) t) b ↔ Ccw a s b ∨ Ccw a t b := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [← ih, pow_succ, Perm.mul_apply, Perm.mul_apply]
        by_picture [(flows.order.pow n).linked crosses, grid.map_confined (pow_mem hφ n) h a b free,
          grid.map_confined (pow_mem hφ n) (grid.map_confined hφ h) a b free]
    have converges {z : β} (ne : φ z ≠ z) :=
      flows.converges (z := z) (fun eq => ne (eq ▸ flows.source)) fun eq => ne (eq ▸ flows.sink)
    have ne : φ s ≠ s ∧ φ t ≠ t := by by_picture [crosses]
    obtain side | side := side
    all_goals
      obtain ⟨n, near⟩ := ((converges ne.1 _ _ side).and (converges ne.2 _ _ side)).exists
      rw [← same n]
      by_picture [side, near]
  have back : Linked s t (φ⁻¹ s) (φ⁻¹ t) := by simpa using flows.order.inv.linked crosses.symm
  have := (limit hφ flows crosses (by by_picture [linked])).trans
    (limit (inv_mem hφ) flows.inv back (by by_picture [linked])).symm
  by_picture [linked, this]

/-- In a group of translations, one of which has a line as its axis, some axis crosses none of its images. -/
theorem exists_simple_axis (translations : ∀ φ ∈ G, φ ≠ 1 → ∃ u v, Flows φ u v) (hγ : γ ∈ G) (flows : Flows γ s t)
    (line : (s, t) ∈ Λ) : ∃ γ ∈ G, ∃ u v, Flows γ u v ∧ ∀ φ ∈ G, ¬ Linked u v (φ u) (φ v) := by
  replace line : Confined Λ s t := fun _ _ free => free _ line
  obtain ⟨z, hz⟩ : ∃ z, z ≠ t ∧ z ≠ s := (CompactCircle.dense flows.ne).imp fun z h => ⟨h.ne₂₃, h.ne₁₂.symm⟩
  obtain ⟨n, short⟩ : ∃ n : ℕ, κ t s (γ z) z ≤ n := ⟨_, Int.self_le_toNat _⟩
  induction n using Nat.strong_induction_on generalizing γ s t z with | _ n ih => ?_
  by_contra none
  refine none ⟨γ, hγ, s, t, flows, fun φ hφ crosses => none ?_⟩
  have pos : 0 < κ t s (γ z) z :=
    lt_of_not_ge fun zero => grid.map_confined hφ line s t (grid.uncrossed hγ flows hz zero) crosses
  obtain ⟨ψ, hψ, crosses, shorter⟩ := grid.exists_shorter hγ flows hz pos hφ crosses
  have ne : ψ s ≠ s := by by_picture [crosses]
  obtain ⟨u, v, flows⟩ := translations ψ hψ fun eq => ne (eq ▸ rfl)
  have := shorter u v flows
  exact ih (n - 1) (by omega) hψ flows (grid.confined hψ flows crosses line) s
    ⟨fun eq => ne (eq ▸ flows.sink), fun eq => ne (eq ▸ flows.source)⟩ (by omega)

end IsGrid

end Systole

end MappingClasses
