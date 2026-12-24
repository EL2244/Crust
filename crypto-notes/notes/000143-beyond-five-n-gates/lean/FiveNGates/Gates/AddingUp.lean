import FiveNGates.Gates.Census
import FiveNGates.Gates.OneCoded
import FiveNGates.Kernel.Concentration

/-!
# Adding up (Section 9.5)

A party holds its moved region of the kernel, whatever has its home there, and all the inner gates with their inputs.
Each edge of the kernel costs it the charge `P_uv`, less a fraction `P` of the saving. An edge into an inner gate costs
nothing, and that pays for the saving that is lost there. Summing over the edges, the directions cancel and the gain
from the moves appears.
-/

noncomputable section

namespace FiveNGates.Snipping

open Finset Classical

variable {n : ℕ} {D : Drawing n} {K : Snipping D} {C : Circuit D} {k ρ : ℝ} {X : RandomRegions K.Vertex k} {ς : Bool}
  {c : K.Edge ⊕ K.Leaf → ℝ} {code : Code C} {x : Fin n}

/-! ## The hidden bits, in terms of the kernel -/

theorem tail_notMem_shared (e : K.Edge) : D.tail e ∉ K.shared := by
  rintro ⟨_, ⟨gate, x, hx, rfl⟩, eq | eq⟩
  · exact (e.2 x hx).1 (Drawing.tail_eq_input.1 eq.symm).symm
  · obtain ⟨g, h⟩ | ⟨_, h⟩ := K.gate_or_fork hx
    · have exit : K.exit x = .gate g := Drawing.tail_eq_gate.1 ((K.tail_exit hx).trans h)
      exact (e.2 x hx).2 (exit.trans (Drawing.tail_eq_gate.1 (eq ▸ h)).symm)
    · rwa [h] at gate

theorem head_mem_shared (e : K.Edge) : D.head e ∈ K.shared ↔ K.IsInner (D.head e) := by
  refine ⟨?_, fun ⟨x, hx, eq⟩ => ⟨.input x, ⟨?_, x, hx, rfl⟩, .inr eq⟩⟩
  · rintro ⟨_, ⟨-, x, hx, rfl⟩, eq⟩
    exact ⟨x, hx, eq.resolve_left (D.head_ne_input _ x).symm⟩
  · obtain ⟨g, h⟩ := D.exists_gate_of_head_eq (e.2 x hx).1 eq
    simp [h]

theorem head_input_mem_shared (hx : x ∈ K.inputs) : D.head (.input x) ∈ K.shared ↔ .input x ∈ K.shared := by
  constructor <;> rintro ⟨_, ⟨gate, y, hy, rfl⟩, eq | eq⟩
  · exact (D.head_ne_input _ y eq.symm).elim
  · exact ⟨.input x, ⟨eq ▸ gate, x, hx, rfl⟩, .inl rfl⟩
  · exact ⟨.input y, ⟨gate, y, hy, rfl⟩, .inr (by rw [Vertex.input.inj eq])⟩
  · exact (D.head_ne_input _ x eq).elim

theorem vertex_notMem_shared (z : K.Vertex) : z.1 ∉ K.shared := by
  rintro ⟨_, ⟨-, y, hy, rfl⟩, eq⟩
  exact not_or.2 (z.2 y hy) eq

/-- An input counts if the party holds its home, and only the edges that do not enter an inner gate are ever sent. -/
theorem le_hiddenBits_region (R : Set K.Vertex) {ℓ : D.Wire → ℝ} (exit : ∀ x ∈ K.inputs, ℓ (K.exit x) = 1) :
    ∑ x ∈ K.inputs, ind (K.home (.input x) ∈ R) -
      ∑ e : K.Edge, ind (¬K.IsInner (D.head e)) * (ind (K.home (D.tail e) ∈ R ∧ K.home (D.head e) ∉ R) * ℓ e) ≤
        D.hiddenBits (K.region K.shared R) ℓ := by
  have edge (e : K.Edge) : ind (D.Leaves (K.region K.shared R) e) =
      ind (¬K.IsInner (D.head e)) * ind (K.home (D.tail e) ∈ R ∧ K.home (D.head e) ∉ R) := by
    simp only [← ind_and, Drawing.Leaves, mem_region, tail_notMem_shared, head_mem_shared]
    exact ind_congr (by tauto)
  -- The input of an inner gate is always held, but is paid back on the exit unless the party holds its home.
  have input (x) (hx : x ∈ K.inputs) : ind (K.home (.input x) ∈ R) = ind (.input x ∈ K.region K.shared R) -
      (ind (D.Leaves (K.region K.shared R) (.input x)) * ℓ (.input x) +
        ind (D.Leaves (K.region K.shared R) (K.exit x)) * ℓ (K.exit x)) := by
    by_cases h : .input x ∈ K.shared <;> by_cases h' : K.home (.input x) ∈ R <;>
      simp [Drawing.Leaves, K.tail_exit hx, K.head_exit hx, K.home_inner hx, exit x hx, head_input_mem_shared hx,
        vertex_notMem_shared, h, h']
  rw [Drawing.hiddenBits, K.sum_wire, sum_congr rfl input, sum_sub_distrib]
  simp only [edge, mul_assoc]
  linarith [sum_le_sum_of_subset_of_nonneg (subset_univ K.inputs) fun x _ _ =>
    ind_nonneg (.input x ∈ K.region K.shared R)]

/-! ## Step 1: one piece -/

variable (X ς c) in
/-- The charge `P_uv` for an edge of the kernel. -/
def charge (e : K.Edge) : ℝ := X.charge ς (c (.inl e)) (K.home (D.tail e)) (K.home (D.head e))

variable (X ς c) in
/-- On an edge with the charge `P_uv ≥ P` we use the fraction `P / P_uv` of the saving, and elsewhere none. -/
def fraction (w : D.Wire) : ℝ :=
  if h : K.IsEdge w then if sendRate ≤ charge X ς c ⟨w, h⟩ then sendRate / charge X ς c ⟨w, h⟩ else 0 else 0

theorem sendRate_pos : 0 < sendRate := by norm_num [sendRate]

theorem fraction_mem (w : D.Wire) : 0 ≤ fraction X ς c w ∧ fraction X ς c w ≤ 1 := by
  unfold fraction
  split_ifs with _ le
  · exact ⟨div_nonneg sendRate_pos.le (sendRate_pos.le.trans le), (div_le_one (sendRate_pos.trans_le le)).2 le⟩
  all_goals norm_num

variable (X ς c code) in
/-- The code that party `ς` uses. -/
def partyCode : Code C := code.dilute (fraction X ς c) fraction_mem

theorem bits_partyCode (t : BitString n) (w : D.Wire) :
    (partyCode X ς c code).bits t w = 1 - fraction X ς c w * (1 - code.bits t w) := rfl

theorem bits_partyCode_mem (modest : code.IsModest) (t : BitString n) (w : D.Wire) :
    0 ≤ (partyCode X ς c code).bits t w ∧ (partyCode X ς c code).bits t w ≤ 4 := by
  obtain ⟨zero, one⟩ := fraction_mem (X := X) (ς := ς) (c := c) w
  rw [bits_partyCode]
  constructor <;>
    linarith [mul_nonneg zero (modest.bounded t w).1, mul_le_mul_of_nonneg_left (modest.bounded t w).2 zero]

/-- The inequality (9.3), as a bound on what the party expects to send on one edge. -/
theorem IsModified.cost_le (modified : K.IsModified C) (modest : code.IsModest)
    (moved : X.IsMoved K.kernel (C.kind ·) ς ρ c) (t : BitString n) (e : K.Edge) :
    ind (¬K.IsInner (D.head e)) *
        (X.sends ς (K.home (D.tail e)) (K.home (D.head e)) * (partyCode X ς c code).bits t e) ≤
      charge X ς c e - sendRate * (if K.IsInner (D.head e) then 1 / 2 else 1 - code.bits t e) +
        ind (K.IsInner (D.head e)) * (X.holds ς (K.home (D.head e)) - (ρ + 0.001)) := by
  by_cases inner : K.IsInner (D.head e)
  · -- Nothing is sent, and the charge is at least about `P`.
    have cut := moved.le_cut (.inl e)
    have tail := moved.le_holds (K.home (D.tail e))
    have head := moved.le_holds (K.home (D.head e))
    simp only [inner, not_true, ind_true, ind_false, ite_true, charge, RandomRegions.charge]
    simp only [sendRate, pairRate] at cut tail head ⊢
    linarith
  -- Only the edges at AND gates are coded, and their charge is at least `P`.
  have realized : charge X ς c e * fraction X ς c e * (1 - code.bits t e) = sendRate * (1 - code.bits t e) := by
    by_cases and : C.IsAnd (D.tail e) ∨ C.IsAnd (D.head e)
    · have le : sendRate ≤ charge X ς c e := moved.le_charge (.inl e) (and.imp modified.kind_home modified.kind_home)
      simp only [fraction, dite_eq_left e.2, ite_eq_left le, mul_div_cancel₀ _ (sendRate_pos.trans_le le).ne']
    · simp [modest.away t e (not_or.1 and).2 (not_or.1 and).1]
  have sends : X.sends ς (K.home (D.tail e)) (K.home (D.head e)) ≤ charge X ς c e := moved.sends_le (.inl e)
  simp only [inner, not_false_eq_true, ind_true, ind_false, ite_false, one_mul]
  refine (mul_le_mul_of_nonneg_right sends (bits_partyCode_mem modest t e).1).trans ?_
  rw [bits_partyCode]
  linarith

/-- The inequality (9.3), summed over the pieces. -/
theorem IsModified.le_ex_hiddenBits (modified : K.IsModified C) (modest : code.IsModest)
    (moved : X.IsMoved K.kernel (C.kind ·) ς ρ c) (t : BitString n) :
    (∑ z : K.Vertex, (z.1.indegree - z.1.outdegree) * X.holds ς z - ∑ e : K.Edge, c (.inl e)) / 2 +
        sendRate * ∑ w, (1 - code.bits t w) + K.innerGates * (ρ + 0.001) ≤
      X.law.ex fun R => D.hiddenBits (K.region K.shared (R ς)) ((partyCode X ς c code).bits t) := by
  have exit (x) (hx : x ∈ K.inputs) : (partyCode X ς c code).bits t (K.exit x) = 1 := by
    simp [bits_partyCode, fraction, show ¬K.IsEdge (K.exit x) from fun h => (h x hx).2 rfl]
  refine le_trans ?_ (X.law.ex_mono fun R => le_hiddenBits_region (R ς) exit)
  have pieces := sum_le_sum fun e (_ : e ∈ univ) => modified.cost_le modest moved t e
  have flow := K.sum_edge_flow (X.holds ς)
  have saving := mul_le_mul_of_nonneg_left (modified.saving_le modest t) sendRate_pos.le
  rw [sum_add_distrib, K.sum_edge_into_inner fun z => X.holds ς z - (ρ + 0.001), sum_sub_distrib, ← mul_sum] at pieces
  generalize ∑ z : K.Vertex, (z.1.indegree - z.1.outdegree) * X.holds ς z = signs at flow ⊢
  simp only [charge, RandomRegions.charge, ← sum_div, mul_sub (ind _), sub_mul, one_mul, sum_sub_distrib,
    sum_add_distrib, ← sum_mul] at pieces flow
  simp only [Law.ex_sub, Law.ex_sum, Law.ex_const_mul, Law.ex_mul_const, ex_ind, innerGates]
  simp only [RandomRegions.holds, RandomRegions.sends] at pieces flow
  linarith

/-! ## Step 2: the sum -/

/-- Holding every vertex with probability `ρ` is worth `ρ` for each input on an inner fork. The rest is due to the
moves. -/
theorem sum_sign_mul_holds (moved : X.IsMoved K.kernel (C.kind ·) ς ρ c) :
    ∑ z : K.Vertex, (z.1.indegree - z.1.outdegree) * X.holds ς z =
      ∑ z : K.Vertex, (C.kind z).sign * (X.holds ς z - ρ) + 2 * (#K.inputs - K.innerGates) * ρ := by
  rw [← K.sum_sign, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  by_cases other : C.kind z = .other
  · simp [moved.holds_other z other]
  · have : (C.kind z).sign = z.1.indegree - z.1.outdegree := by
      revert other
      cases z.1 <;> simp +contextual [Circuit.kind, Kind.sign, Vertex.indegree, Vertex.outdegree] <;> norm_num
    rw [this]
    ring

/-- **Where 5.23 comes from.** With at most `5.23 n` gates, on an input where the code achieves the saving (9.1), each
party expects to have `3 · 10⁻⁵ n` hidden bits. -/
theorem IsModified.expects_hiddenBits (modified : K.IsModified C) (modest : code.IsModest)
    (moved : X.IsMoved K.kernel (C.kind ·) ς ρ c) (size : D.size ≤ 5.23 * (n : ℝ))
    (leaves : Fintype.card K.Leaf ≤ (n : ℝ) / 10 ^ 7)
    (wires : 0.9999 * n ≤ 0.50001 * C.externalCount + cutRate / 2 * C.childCount) {t : BitString n}
    (saving : 0.126 * n + 0.0496 * (C.externalCount - 2 * n) ≤ ∑ w, (1 - code.bits t w)) :
    3 * n / 10 ^ 5 ≤ X.law.ex fun R => D.hiddenBits (K.region K.shared (R ς)) ((partyCode X ς c code).bits t) := by
  refine le_trans ?_ (modified.le_ex_hiddenBits modest moved t)
  rw [sum_sign_mul_holds moved]
  -- The gain of the moves, with the numbers of XOR gates and of forks put in.
  have gain := moved.gain
  rw [modified.sum_xor, K.sum_fork, sum_sub_distrib, sum_const, card_univ, Fintype.card_sum, Fintype.sum_sum_type c,
    nsmul_eq_mul, Nat.cast_add] at gain
  have boundary := modified.sum_boundary_le
  have loops : 0 ≤ ∑ z : K.Leaf, c (.inr z) := sum_nonneg fun z _ => le_trans (by norm_num [sendRate]) (moved.le_cut _)
  have inputs := mul_le_mul_of_nonneg_left moved.le_rho (#K.inputs).cast_nonneg
  have inner : 0 ≤ K.innerGates := sum_ind_nonneg _ _
  have children : 0 ≤ C.childCount := sum_ind_nonneg _ _
  -- For either party, what is left is a linear inequality between the counts.
  cases ς <;>
    simp only [cutRate, sendRate, pairRate, starRate, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true,
      ite_false] at gain wires ⊢ <;>
    linarith [K.card_edge, K.card_leaf, K.card_inputs, D.card_fork, C.externalCount_add_childCount, C.childCount_le,
      (#K.inputsᶜ).cast_nonneg (α := ℝ), (Fintype.card D.Sink).cast_nonneg (α := ℝ)]

end FiveNGates.Snipping
