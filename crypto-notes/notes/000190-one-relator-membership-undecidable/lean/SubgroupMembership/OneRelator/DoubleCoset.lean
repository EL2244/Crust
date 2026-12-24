import SubgroupMembership.OneRelator.Action
import SubgroupMembership.OneRelator.Orbit

/-!
# The double coset (Theorem 5.1)

A network is described by a finite drawing, with loops that set the two speeds on each line and with one arrow for each
wire. Let `K` be the subgroup of this drawing. The relations repeat the arrows, so that `t` moves the cosets of `K` as `θ`
moves the points. Hence `a ^ (N - 1)` lies in `K⟨t⟩` if the orbit of the base point visits `N`. The action of the network
shows that otherwise it does not.
-/

namespace SubgroupMembership.OneRelator

open Complexity

/-- The double coset `K⟨t⟩`. -/
def doubleCoset (K : Subgroup BKS) : Set BKS := {g | ∃ h ∈ K, ∃ j : ℤ, g = h * t ^ j}

variable {net : Network} {x y : net.Point} {l l' L : net.Line}

/-! ## The drawing -/

/-- The element that adds 1 on the line `l`. -/
def z (l : net.Line) : BKS := if net.outs l = 1 then a else b

/-- The way to a point from the point 1 of its line. -/
def way (x : net.Point) : BKS := z x.1 ^ (x.2 - 1)

variable (net) in
/-- The drawing has the point 1 of each line. Its loops say how far `a` and `b` move, as in (5.1), and its other arrows
go along a line to a port, through the wire, and back along the next line, as in (5.2). -/
def drawing : Drawing BKS net.Line :=
  (Set.range fun l => (l, z l ^ net.outs l * a⁻¹, l)) ∪ (Set.range fun l => (l, z l ^ net.ins l * b⁻¹, l)) ∪
  ⋃ (l) (l') (r : Fin (net.outs l)) (r' : Fin (net.ins l')) (_ : net.Wire (l, r) (l', r')),
    {(l, way (l, r) * t * (way (l', r'))⁻¹, l')}

theorem drawing_finite : (drawing net).Finite := by
  refine ((Set.finite_range _).union (Set.finite_range _)).union ?_
  iterate 5 refine Set.finite_iUnion fun _ => ?_
  exact Set.finite_singleton _

/-- The drawing forces `g` to take the point `x` to the point `y`. -/
def Forced (x : net.Point) (g : BKS) (y : net.Point) : Prop := Path (drawing net) x.1 (way x * g * (way y)⁻¹) y.1

theorem Forced.trans {u : net.Point} {g h : BKS} (first : Forced x g u) (second : Forced u h y) : Forced x (g * h) y := by
  simpa [Forced, mul_assoc] using Path.trans first second

/-- A speed that is drawn at one point of a line holds all along it. -/
theorem forced_speed {g : BKS} {m : ℕ} (commute : Commute (z l) g) (arrow : (l, z l ^ m * g⁻¹, l) ∈ drawing net)
    {N N' : ℤ} (k : ℤ) (eq : N + m * k = N') : Forced (l, N) (g ^ k) (l, N') := by
  have loop := zpow_mem (mem_loops.2 (.arrow arrow)) (-k)
  have : way (l, N) * g ^ k * (way (l, N'))⁻¹ = (z l ^ m * g⁻¹) ^ (-k) := by
    rw [(commute.pow_left m).inv_right.mul_zpow, way, way, mul_assoc, ← (commute.zpow_zpow _ k).inv_left.eq, ← mul_assoc,
      ← zpow_sub, ← zpow_natCast (z l), ← zpow_mul, inv_zpow', neg_neg, ← eq]
    congr 2
    ring
  rwa [← this] at loop

/-- The relation `at = tb` repeats the arrow of a wire for every value. -/
theorem forced_step (step : net.Step x y) : Forced x t y := by
  obtain ⟨⟨l, N⟩, l', N'⟩ := x, y
  obtain ⟨wire, (value : N / net.outs l = N' / net.ins l')⟩ := step
  have port (N : ℤ) {m : ℕ} (pos : 0 < m) : ∃ r : Fin m, N % m = r := by
    have := Int.emod_nonneg N (b := m) (by omega)
    have := Int.emod_lt_of_pos N (b := m) (by omega)
    exact ⟨⟨(N % m).toNat, by omega⟩, by dsimp only; omega⟩
  obtain ⟨r, hr⟩ := port N (net.outs_pos l)
  obtain ⟨r', hr'⟩ := port N' (net.ins_pos l')
  have back : Forced (l, N) (a ^ (-(N / net.outs l))) (l, r) :=
    forced_speed (by unfold z; split_ifs; exacts [.refl a, commute_a_b.symm]) (.inl (.inl ⟨l, rfl⟩)) _
      (by rw [← hr, Int.emod_def]; ring)
  have across : Forced (l, r) t (l', r') :=
    .arrow (.inr (by simp only [Set.mem_iUnion]; exact ⟨l, l', r, r', hr ▸ hr' ▸ wire, rfl⟩))
  have forth : Forced (l', r') (b ^ (N / net.outs l)) (l', N') :=
    forced_speed (by unfold z; split_ifs; exacts [commute_a_b, .refl b]) (.inl (.inr ⟨l', rfl⟩)) _
      (by rw [← hr', value, Int.emod_add_mul_ediv])
  simpa [(SemiconjBy.zpow_right a_mul_t.symm _).eq] using back.trans (across.trans forth)

theorem forced_reaches (h : net.Reaches x y) : ∃ j : ℤ, Forced x (t ^ j) y := by
  induction h with
  | refl => exact ⟨0, by simpa [Forced] using .refl _⟩
  | tail _ step ih => exact ih.elim fun j h => ⟨j + 1, zpow_add_one t j ▸ h.trans (forced_step step)⟩

/-! ## The action contains the drawing -/

namespace Completes

variable {ρ : RightAction BKS (net.Point × ℤ)} (h : Completes net ρ)
include h

theorem act_z (l : net.Line) (N k : ℤ) : act ρ ((l, N), 0) (z l ^ k) = ((l, N + k), 0) := by
  refine (act_zpow (line := fun N => ((l, N), 0)) (d := 1) (fun N => ?_) N k).trans (by simp)
  by_cases one : net.outs l = 1
  · simp [z, one, h.act_a]
  · simp [z, one, h.act_b, show net.ins l = 1 by have := net.type l; omega]

theorem loops_le (L : net.Line) : loops (drawing net) L ≤ stabilizer ρ ((L, 1), 0) := by
  refine fun g path => Path.act_eq path (fun l => ((l, 1), 0)) fun p g q arrow => ?_
  simp only [drawing, Set.mem_union, Set.mem_iUnion] at arrow
  obtain (⟨l, ⟨⟩⟩ | ⟨l, ⟨⟩⟩) | ⟨l, l', r, r', wire, ⟨⟩⟩ := arrow
  · rw [act_mul, act_inv_eq_iff, ← zpow_natCast (z _), h.act_z, h.act_a]
  · rw [act_mul, act_inv_eq_iff, ← zpow_natCast (z _), h.act_z, h.act_b]
  · have port {m : ℕ} (r : Fin m) : (r : ℤ) % m = r ∧ (r : ℤ) / m = 0 :=
      ⟨Int.emod_eq_of_lt (by omega) (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega)⟩
    simp only [act_mul, act_inv_eq_iff, way, h.act_z, add_sub_cancel]
    exact h.act_t (by simpa only [Network.Step, Network.inValue, Network.outValue, port, and_true] using wire)

/-- An orbit of `θ` that has a beginning is invariant under the powers of `t`. -/
theorem reaches_act (begins : ∀ u, ¬net.Step u x) (j : ℤ) : net.Reaches x (act ρ (x, 0) (t ^ j)).1 := by
  have invariant (u) : net.Reaches x (act ρ u t).1 ↔ net.Reaches x u.1 := by
    obtain step | stay := h.step_or_stay u
    · refine ⟨fun reaches => ?_, (·.tail step)⟩
      obtain eq | ⟨v, reaches, step'⟩ := reaches.cases_tail
      · exact (begins _ (eq ▸ step)).elim
      · exact (step'.unique step).2 rfl ▸ reaches
    · rw [stay]
  induction j using Int.induction_on with
  | zero => simpa using .refl
  | succ j ih => rwa [zpow_add_one, act_mul, invariant]
  | pred j ih => rwa [← invariant, ← act_mul, ← zpow_add_one, sub_add_cancel]

end Completes

/-! ## The theorem -/

/-- Equation (5.3). -/
theorem mem_doubleCoset_iff {S : Set ℤ} (lists : net.Lists L S) (N : ℤ) :
    a ^ (N - 1) ∈ doubleCoset (loops (drawing net) L) ↔ N ∈ S := by
  have main : z L = a := ite_eq_left lists.outs_eq
  rw [← lists.reaches_iff]
  constructor
  · rintro ⟨k, hk, j, eq⟩
    obtain ⟨ρ, h⟩ := exists_action net
    have : act ρ ((L, 1), 0) (t ^ j) = ((L, N), 0) := by
      rw [← mem_stabilizer.1 (h.loops_le L hk), ← act_mul, ← eq, ← main, h.act_z, add_sub_cancel]
    simpa only [this] using h.reaches_act lists.begins j
  · intro reaches
    obtain ⟨j, forced⟩ := forced_reaches reaches
    exact ⟨_, Path.symm forced, j, by simp [way, main]⟩

/-- For every set that a program lists, starting from 0, there is a finitely generated subgroup `K` such that
`a ^ (2 ^ n - 1)` lies in `K⟨t⟩` exactly if `n` is in the set. -/
theorem exists_doubleCoset {x : ℕ → ℕ} (hx : Computable x) (inj : x.Injective) (first : x 0 = 0) :
    ∃ K : Subgroup BKS, K.FG ∧ ∀ n : ℕ, a ^ (2 ^ n - 1) ∈ doubleCoset K ↔ n ∈ Set.range x := by
  obtain ⟨net, L, lists⟩ := Network.exists_lists hx inj first
  refine ⟨loops (drawing net) L, loops_fg drawing_finite L, fun n => ?_⟩
  rw [← zpow_natCast a, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_one, mem_doubleCoset_iff lists]
  exact exists_congr fun i => Int.natCast_inj.trans (Nat.pow_right_inj Nat.one_lt_two)

/-- **Theorem 5.1.** -/
theorem exists_undecidable_doubleCoset : ∃ K : Subgroup BKS, K.FG ∧ HasUndecidableMembership (doubleCoset K) := by
  obtain ⟨x, hx, inj, first, hard⟩ := exists_undecidable_listing
  obtain ⟨K, fg, mem_iff⟩ := exists_doubleCoset hx.computable inj first
  refine ⟨K, fg, .of_reduction hard PresentedGroup.of (fun n => .replicate (2 ^ n - 1) (0, true))
    (by computable) fun n => ?_⟩
  rw [← mem_iff]
  simp [a]

end SubgroupMembership.OneRelator
