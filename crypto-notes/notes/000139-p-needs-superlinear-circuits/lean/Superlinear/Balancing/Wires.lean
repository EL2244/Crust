import Superlinear.Balancing.Links

/-! # Evening out the loads of the wires (Lemmas 12.3 and 12.4)

If no node is heavy, the detours along short walks cause no congestion. Every wire is spread over at least half of its
parts. A middle link carries parts of the wires of one walk, and it is used only if their loads add up to little. An
outer link carries one part of each wire at a node, and the load of a node is small. -/

noncomputable section
namespace Superlinear.Network
open Complexity Finset Translations Function Walks
variable {G Δ : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Bits Δ] {N : Network G Δ} {D R M : ℕ} [NeZero D]
  [NeZero R]

namespace Ports
variable (P : N.Ports (Fin D)) (A : Translations G Δ) {δ : Δ}

/-- The parts of the wire `w` whose walks are good. -/
abbrev goodParts (R M : ℕ) (δ : Δ) (w : N.Wire × G) : Finset (Fin R × (Fin R → Fin D)) :=
  good P.rot (P.loadAt A δ) R M (P.socket (w, false))

theorem bitsOfPart_eq (y) : (P.detours A R M).bitsOfPart A δ y =
    (range (N.load y.1.1 (A.act y.1.2 δ))).filter (deal (P.goodParts A R M δ y.1) · = y.2) := by
  simp only [Detours.bitsOfPart, goodParts, good_shift]

/- No node has more than `M` bits, and no wire has more than `R` times its share of `M`. -/
variable (light : ∀ a u, N.nodeLoad A u (A.act a δ) ≤ M) (thin : ∀ e δ, D * N.load e δ ≤ R * M)
include light thin

theorem many_goodParts (w : N.Wire × G) : R * D ^ R ≤ 2 * (P.goodParts A R M δ w).card := by
  simpa only [Fintype.card_fin] using many_good (fun v => (P.sum_loadAt A δ v).trans_le (light _ _)) P.rot_rot
    (P.loadAt_rot A δ) (R := R) (h := P.socket (w, false)) (by simpa using thin _ _)

theorem goodParts_pos (w : N.Wire × G) : 0 < (P.goodParts A R M δ w).card :=
  Nat.pos_of_mul_pos_left <|
    (Nat.mul_pos (NeZero.pos R) (Nat.pow_pos (NeZero.pos D))).trans_le (P.many_goodParts A light thin w)

/-- A part gets at most twice its fair share of the bits of its wire, and one more. -/
theorem card_bitsOfPart (y) (side : Bool) :
    R * D ^ R * ((P.detours A R M).bitsOfPart A δ y).card ≤ 2 * P.loadAt A δ (P.socket (y.1, side)) + R * D ^ R := by
  rw [bitsOfPart_eq, loadAt_socket]
  refine (Nat.mul_le_mul_left _ (card_dealt (P.goodParts_pos A light thin y.1) _ _)).trans ?_
  rw [Nat.mul_succ]
  refine Nat.add_le_add_right ((Nat.mul_le_mul_right _ (P.many_goodParts A light thin y.1)).trans ?_) _
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left 2 (Nat.mul_div_le _ _)

/-- The load of a middle link, times the number of parts. -/
theorem load_middle (x : State (N.Node × G) (Fin D) R) :
    ∑ y ∈ (P.detours A R M).users (linkAt none x), R * D ^ R * ((P.detours A R M).bitsOfPart A δ y).card ≤
      4 * R * (2 * M + R * D ^ R * D) := by
  by_cases isGood : D * walkLoad P.rot (P.loadAt A δ) (List.finRange R) x ≤ 4 * (R * M)
  · refine (sum_le_sum fun y _ => P.card_bitsOfPart A light thin y false).trans
      ((P.sum_users_middle A x fun h => 2 * P.loadAt A δ h + R * D ^ R).trans ?_)
    simp only [sum_add_distrib, sum_const, ← mul_sum, ← walkLoad_eq_sum, card_univ, Fintype.card_fin, smul_eq_mul]
    linarith [Nat.zero_le (D * (R * (R * D ^ R)))]
  · -- No bit is dealt to a walk that is not good.
    refine (sum_eq_zero fun y uses => mul_eq_zero_of_right _ ?_).trans_le (Nat.zero_le _)
    rw [bitsOfPart_eq, card_eq_zero, filter_eq_empty_iff]
    intro i _ dealt
    have := (mem_filter.1 (deal_mem (P.goodParts_pos A light thin y.1) i)).2
    exact isGood (by rwa [dealt, P.uses_middle A uses, Fintype.card_fin] at this)

/-- The load of an outer link, times the number of parts. -/
theorem load_outer (t : Fin R) (side : Bool) (x : State (N.Node × G) (Fin D) R) :
    ∑ y ∈ (P.detours A R M).users (linkAt (some (t, side)) x), R * D ^ R * ((P.detours A R M).bitsOfPart A δ y).card ≤
      1 * (2 * M + R * D ^ R * D) := by
  refine (sum_le_sum fun y _ => P.card_bitsOfPart A light thin y side).trans
    ((P.sum_users_end A t side x fun h => 2 * P.loadAt A δ h + R * D ^ R).trans ?_)
  simp only [sum_add_distrib, sum_const, ← mul_sum, card_univ, Fintype.card_fin, smul_eq_mul, sum_loadAt]
  linarith [light x.1.2 x.1.1]

theorem uncongested : (P.detours A R M).Uncongested A δ := by
  refine fun l => (Nat.le_div_iff_mul_le (Nat.mul_pos (NeZero.pos R) (Nat.pow_pos (NeZero.pos D)))).2 ?_
  rw [Nat.mul_comm _ (R * D ^ R), mul_sum]
  obtain ⟨⟨_ | ⟨t, side⟩, v, η⟩, a⟩ := l
  exacts [P.load_middle A light thin ((v, a), η), P.load_outer A light thin t side ((v, a), η)]

end Ports

/-- **Lemmas 12.3 and 12.4.** Take a network of degree `D` in which no wire has more than `R` times its share of `M`
bits. On the data for which no node has more than `M` bits, it has the value of a static network with as many nodes. The
new degree `B` may be any number that is large enough, and the new load `u` must give a node room for `48 * M` bits. -/
theorem balance_wires {B : ℕ} (large : 36 * (R * D ^ R * D) ≤ B) (c : ℕ) :
    ∃ c', ∀ {k l r M u : ℕ} {Δ : Type} [Bits Δ] (A : Translations (Word k) Δ) (N : Network (Word k) Δ),
      N.Tame l r c → 0 < r → N.DegreeAtMost D → (∀ e δ, D * N.load e δ ≤ R * M) → 0 < u → u ≤ l → 48 * M ≤ B * u →
      ∃ N' : Network (Word k) Δ, Fintype.card N'.Node = Fintype.card N.Node ∧ N'.DegreeAtMost B ∧ N'.IsStatic u ∧
        N'.Tame l r c' ∧ ∀ δ, (∀ a v, N.nodeLoad A v (A.act a δ) ≤ M) → N.contraction A δ = N'.contraction A δ := by
  obtain ⟨c₁, bounds⟩ : ∃ c₁, c + B + R * D ^ R * (R * c) + D * R ≤ c₁ := ⟨_, le_rfl⟩
  refine ⟨c₁ + (c₁ * (c₁ * (c₁ + c₁)) + c₁ * c₁) + 1, ?_⟩
  intro k l r M u Δ _ A N tame r0 degree thin u0 thinner room
  obtain ⟨P⟩ := DegreeAtMost.nonempty_ports (N := N) (Fin D) (by rwa [Fintype.card_fin])
  -- Half of the room at a node is for the bits, and the other half for rounding.
  have degree' : ((P.detours A R M).network A u).DegreeAtMost B := fun v => by
    have count := P.detours_degree A (R := R) (M := M) u0 v
    generalize Finset.card _ = ends at count ⊢
    exact Nat.le_of_mul_le_mul_left (by linarith only [count, room, Nat.mul_le_mul_right u large]) u0
  have tame' := Detours.network_tame (c := c₁) (tame.mono (by omega)) (degree'.mono (by omega))
    (fun e => (P.part_reads A tame.load_reads e).mono (by omega)) (fun l => (P.card_users A l).trans (by omega))
    thinner r0
  exact ⟨(P.detours A R M).network A u, rfl, degree', fun _ _ => rfl, tame',
    fun δ light => (P.uncongested A light thin).contraction_eq u0⟩

end Superlinear.Network
