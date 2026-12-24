import CircularFlows.Counterexamples.Wheel
import CircularFlows.Sharpness.Complete

/-! # The gadget

The complete graph on 4k vertices has no modulo (2k + 1)-orientation. Its degrees are odd, so 2k of its vertices would each
have a net outflow of at least 2k + 1, or each that much inflow, and their cut is 2k edges short of carrying it. The gadget
adds triangles, and paths between two terminals, that raise every degree but do not make up this shortfall. -/

namespace CircularFlows.Counterexample
open CircularFlows Finset

variable {n q d : ℕ} (corner : Fin q → Fin 3 → Fin n) (port : Fin d → Fin n)

/-- The edges of a complete graph and of `q` triangles. -/
abbrev CoreEdge (n q : ℕ) := {p : Fin n × Fin n // p.1 < p.2} ⊕ Fin q × Fin 3

/-- The complete graph on `n` vertices, with `q` additional triangles. -/
def core : Multigraph (Fin n) (CoreEdge n q) where
  tail := Sum.elim (completeGraph n).tail fun p => corner p.1 p.2
  head := Sum.elim (completeGraph n).head fun p => corner p.1 (p.2 + 1)

/-- The core, with `d` paths of two edges. The path `j` leads from the entry through the vertex `port j` to the exit. -/
def gadget : Multigraph (Bool ⊕ Fin n) (CoreEdge n q ⊕ Fin d ⊕ Fin d) where
  tail := Sum.elim (fun e => .inr ((core corner).tail e)) (Sum.elim (fun _ => entry) fun j => .inr (port j))
  head := Sum.elim (fun e => .inr ((core corner).head e)) (Sum.elim (fun j => .inr (port j)) fun _ => exit)

/-- The corners of each triangle are distinct, so are the ports, and together they cover all the vertices. -/
structure IsLayout : Prop where
  corner_injective : ∀ a, (corner a).Injective
  port_injective : port.Injective
  covers : ∀ v, (∃ a j, corner a j = v) ∨ ∃ j, port j = v

/-- Put the triangles on the first vertices, and the ports on the last. -/
theorem exists_layout (triangles : 3 * q ≤ n) (ports : d ≤ n) (enough : n ≤ 3 * q + d) :
    ∃ (corner : Fin q → Fin 3 → Fin n) (port : Fin d → Fin n), IsLayout corner port := by
  refine ⟨fun a j => ⟨3 * a + j, by omega⟩, fun j => ⟨n - d + j, by omega⟩, fun a j j' => ?_, fun j j' => ?_, fun v => ?_⟩
    <;> simp only [Fin.ext_iff]
  · omega
  · omega
  · by_cases low : v.val < 3 * q
    · exact .inl ⟨⟨v / 3, by omega⟩, ⟨v % 3, by omega⟩, Nat.div_add_mod _ _⟩
    · exact .inr ⟨⟨v - (n - d), by omega⟩, by dsimp only; omega⟩

/-! ## Cuts -/

theorem card_cut_core (S : Finset (Fin n)) :
    #((core corner).cut S) = #S * (n - #S) + 2 * #{a | (∃ j, corner a j ∈ S) ∧ ∃ j, corner a j ∉ S} := by
  rw [← Complete.card_cut, Multigraph.card_cut, Multigraph.card_cut, Fintype.sum_sum_type, Fintype.sum_prod_type,
    card_filter, mul_sum]
  refine congrArg _ (sum_congr rfl fun a _ => ?_)
  have triangle : ∀ T : Finset (Fin 3),
      (∑ j, if j ∈ T ↔ j + 1 ∉ T then 1 else 0) = 2 * if (∃ j, j ∈ T) ∧ ∃ j, j ∉ T then 1 else 0 := by decide
  have := triangle {j | corner a j ∈ S}
  simp only [mem_filter, mem_univ, true_and] at this
  exact this

theorem card_cut_gadget (S : Finset (Bool ⊕ Fin n)) :
    #((gadget corner port).cut S) = #((core corner).cut {v | .inr v ∈ S}) +
      ∑ j, ((if entry ∈ S ↔ .inr (port j) ∉ S then 1 else 0) + if .inr (port j) ∈ S ↔ exit ∉ S then 1 else 0) := by
  rw [Multigraph.card_cut, Multigraph.card_cut, Fintype.sum_sum_type, Fintype.sum_sum_type (α₁ := Fin d), sum_add_distrib]
  simp only [mem_filter, mem_univ, true_and]
  rfl

/-- A cut between the terminals meets each of the `d` paths. -/
theorem le_card_cut_of_separates (S : Finset (Bool ⊕ Fin n)) (separates : entry ∈ S ↔ exit ∉ S) :
    d ≤ #((gadget corner port).cut S) := by
  rw [card_cut_gadget, sum_congr rfl (g := fun _ => 1) fun j _ => by grind]
  simp

variable {corner port}

theorem IsLayout.isLoopless (layout : IsLayout corner port) : (gadget corner port).IsLoopless := by
  rintro ((p | ⟨a, j⟩) | j | j)
  · exact Sum.inr_injective.ne p.2.ne
  · exact Sum.inr_injective.ne ((layout.corner_injective a).ne ((by decide : ∀ j : Fin 3, j ≠ j + 1) j))
  · exact Sum.inl_ne_inr
  · exact Sum.inr_ne_inl

/-- The cut of all the inner vertices has `2 d` edges, and that of any other nonempty set of them has more than `n`. -/
theorem IsLayout.le_card_cut (layout : IsLayout corner port) (five : 5 ≤ n) (two : 2 ≤ d) (S : Finset (Bool ⊕ Fin n))
    (c : Fin n) (no_entry : entry ∉ S) (no_exit : exit ∉ S) (hc : .inr c ∈ S) :
    min (n + 1) (2 * d) ≤ #((gadget corner port).cut S) := by
  obtain ⟨T, hT⟩ : ∃ T : Finset (Fin n), ∀ v, .inr v ∈ S ↔ v ∈ T := ⟨S.toRight, by simp⟩
  have size : #((gadget corner port).cut S) = #((core corner).cut T) + 2 * #{j | port j ∈ T} := by
    simp [card_cut_gadget, hT, no_entry, no_exit, sum_add_distrib, two_mul]
  rw [size, card_cut_core]
  rw [hT] at hc
  have pos : 0 < #T := card_pos.2 ⟨c, hc⟩
  have rest : #T + #Tᶜ = n := by simp
  rw [show n - #T = #Tᶜ by omega]
  obtain all | one | all_but_one | middle : #Tᶜ = 0 ∨ #T = 1 ∨ #Tᶜ = 1 ∨ 2 ≤ #T ∧ 2 ≤ #Tᶜ := by omega
  · obtain rfl : T = univ := by simpa using all
    simp
  · -- A single vertex has `n - 1` edges in the complete graph, and two more as a corner or a port.
    obtain ⟨v, rfl⟩ := card_eq_one.1 one
    rw [one] at rest ⊢
    obtain ⟨a, j, rfl⟩ | ⟨j, rfl⟩ := layout.covers v
    · have other := (layout.corner_injective a).ne ((by decide : ∀ j : Fin 3, j + 1 ≠ j) j)
      have : 0 < #{b | (∃ i, corner b i ∈ ({corner a j} : Finset _)) ∧ ∃ i, corner b i ∉ ({corner a j} : Finset _)} :=
        card_pos.2 ⟨a, mem_filter.2 ⟨mem_univ _, ⟨j, by simp⟩, j + 1, by simpa⟩⟩
      omega
    · have : 0 < #{i | port i ∈ ({port j} : Finset _)} := card_pos.2 ⟨j, by simp⟩
      omega
  · -- One of any two ports lies in `T`.
    have : 0 < #{j | port j ∈ T} := card_pos.2 <| by
      by_contra no
      have outside (j) : port j ∈ Tᶜ := mem_compl.2 fun h => no ⟨j, by simpa⟩
      have same := card_le_one.1 all_but_one.le _ (outside ⟨0, by omega⟩) _ (outside ⟨1, two⟩)
      exact zero_ne_one (congrArg Fin.val (layout.port_injective same))
    rw [all_but_one] at rest ⊢
    omega
  · have : n + 1 ≤ #T * #Tᶜ := by nlinarith only [middle.1, middle.2, rest, five]
    omega

/-! ## The current that it cannot carry -/

variable (corner port)

theorem boundary_gadget_inner (σ : CoreEdge n q ⊕ Fin d ⊕ Fin d → ℤ) (v : Fin n) :
    (gadget corner port).boundary σ (.inr v) = (core corner).boundary (fun e => σ (.inl e)) v +
      ∑ j, if port j = v then σ (.inr (.inr j)) - σ (.inr (.inl j)) else 0 := by
  rw [Multigraph.boundary_eq, Multigraph.boundary_eq, Fintype.sum_sum_type, Fintype.sum_sum_type (α₁ := Fin d),
    ← sum_add_distrib]
  refine congrArg₂ _ (sum_congr rfl fun e _ => ?_) (sum_congr rfl fun j _ => ?_)
  · simp [gadget]
  · by_cases h : port j = v <;> simp [gadget, h, neg_add_eq_sub]

/-- **The gadget cannot carry `d - 2 i`.** That would leave only `i` edges at each terminal pointing backwards, so the paths
could move at most `2 i` units between the vertices of the core. The triangles move at most `2 q`. -/
theorem gadget_cannotCarry {k i : ℕ} (corner : Fin q → Fin 3 → Fin (4 * k)) (port : Fin d → Fin (4 * k))
    (short : q + i < k) (few : d ≤ 2 * k + i) : CannotCarry (gadget corner port) (2 * k + 1) (d - 2 * i) := by
  intro σ unit balanced carries
  -- By parity and size, the current is exactly `d - 2 i`, at both terminals.
  have exactly {a : Fin d → ℤ} (unit : ∀ j, a j = 1 ∨ a j = -1) (dvd : ((2 * k + 1 : ℕ) : ℤ) ∣ ∑ j, a j - (d - 2 * i)) :
      ∑ j, a j = d - 2 * i := by
    have parity : 2 ∣ ∑ j, a j - d := by simpa using sum_signs_parity unit univ
    have upper : ∑ j, a j ≤ ∑ _ : Fin d, 1 := sum_le_sum fun j _ => by have := unit j; omega
    have lower : ∑ _ : Fin d, -1 ≤ ∑ j, a j := sum_le_sum fun j _ => by have := unit j; omega
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at upper lower
    obtain ⟨z, hz⟩ := dvd
    have : z < 2 := lt_of_mul_lt_mul_left (a := ((2 * k + 1 : ℕ) : ℤ)) (by omega) (by omega)
    have : -2 < z := lt_of_mul_lt_mul_left (a := ((2 * k + 1 : ℕ) : ℤ)) (by omega) (by omega)
    obtain rfl | rfl | rfl : z = -1 ∨ z = 0 ∨ z = 1 := by omega
    all_goals omega
  have at_entry : (gadget corner port).boundary σ entry = ∑ j, σ (.inr (.inl j)) := by
    simp [Multigraph.boundary_eq, gadget]
  have at_exit : (gadget corner port).boundary σ exit = -∑ j, σ (.inr (.inr j)) := by
    simp [Multigraph.boundary_eq, gadget]
  have enters := exactly (fun _ => unit _) (at_entry ▸ carries)
  have leaves := exactly (fun j => unit (.inr (.inr j))) <| by
    obtain ⟨z, hz⟩ := dvd_sub carries (dvd_entry_add_exit balanced)
    exact ⟨z, by linear_combination hz + at_exit⟩
  -- The inner vertices have odd degrees, so half of them have a large net outflow or inflow.
  have nonzero (v) : (gadget corner port).boundary σ (.inr v) ≠ 0 := by
    have odd := (core corner).boundary_parity (fun e => unit (.inl e)) v
    have even : 2 ∣ ∑ j, if port j = v then σ (.inr (.inr j)) - σ (.inr (.inl j)) else 0 :=
      dvd_sum fun j _ => by have := unit (.inr (.inr j)); have := unit (.inr (.inl j)); omega
    rw [card_cut_core, card_singleton] at odd
    rw [boundary_gadget_inner]
    omega
  obtain ⟨S, half, large⟩ := exists_half_large (s := 2 * k) (by simp; omega) nonzero balanced
  simp only [boundary_gadget_inner, sum_add_distrib] at large
  rw [sum_comm] at large
  simp only [sum_ite_eq] at large
  -- That is more than the core and the paths can carry.
  have through_core (S : Finset (Fin (4 * k))) :
      ∑ v ∈ S, (core corner).boundary (fun e => σ (.inl e)) v ≤ #((core corner).cut S) := by
    simpa using (core corner).sum_boundary_le (f := fun e => σ (.inl e)) (c := fun _ => 1)
      (fun e => by obtain h | h := unit (.inl e) <;> simp [h]) S
  have outward := through_core S
  have inward := through_core Sᶜ
  have total := sum_add_sum_compl S ((core corner).boundary fun e => σ (.inl e))
  have triangles : #{a | (∃ j, corner a j ∈ S) ∧ ∃ j, corner a j ∉ S} ≤ q := by simpa using card_le_univ (α := Fin q) _
  have through_paths : |∑ j, if port j ∈ S then σ (.inr (.inr j)) - σ (.inr (.inl j)) else 0| ≤ 2 * i := by
    have upper : (∑ j, if port j ∈ S then σ (.inr (.inr j)) - σ (.inr (.inl j)) else 0) ≤ ∑ j, (1 - σ (.inr (.inl j))) :=
      sum_le_sum fun j _ => by have := unit (.inr (.inr j)); have := unit (.inr (.inl j)); omega
    have lower : ∑ j, (σ (.inr (.inr j)) - 1) ≤ ∑ j, if port j ∈ S then σ (.inr (.inr j)) - σ (.inr (.inl j)) else 0 :=
      sum_le_sum fun j _ => by have := unit (.inr (.inr j)); have := unit (.inr (.inl j)); omega
    simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at upper lower
    exact abs_le.2 (by omega)
  rw [Multigraph.sum_boundary_univ] at total
  rw [Multigraph.cut_compl] at inward
  rw [card_cut_core, half, show 4 * k - 2 * k = 2 * k by omega] at outward inward
  rw [le_abs, ← Nat.cast_mul, Nat.mul_succ] at large
  rw [abs_le] at through_paths
  omega

end CircularFlows.Counterexample
