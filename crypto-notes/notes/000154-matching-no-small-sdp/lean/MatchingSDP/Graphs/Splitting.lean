import MatchingSDP.Graphs.Contraction

/-!
# Lowering the degree to three (Proposition 6.2)

Each vertex of a graph of maximum degree `Δ` is replaced by a path on `2Δ + 1` vertices, and its edges are attached to
every other vertex of the path, one to each. A perfect matching extends by edges of the paths.

We lay the paths end to end, and let the last one run on until there are `n` vertices. This takes the place of the
paper's padding by disjoint edges, and makes the new graph a Hamiltonian path with disjoint chords. So that they can be
computed, the graphs have numbers for vertices, and of a graph on `ℕ` only an initial segment is used.
-/

noncomputable section

namespace MatchingSDP

open Finset Classical

/-- The subgraph on the vertices `0, …, n - 1`. -/
abbrev initial (Γ : SimpleGraph ℕ) (n : ℕ) : SimpleGraph (Fin n) := Γ.comap Fin.val

namespace Splitting

variable (Γ : SimpleGraph ℕ) (l Δ : ℕ)

/-- The vertex on the path of `u` to which the edge `uv` is attached. -/
def port (u v : ℕ) : ℕ := u * (2 * Δ + 1) + 2 * #{w ∈ range v | Γ.Adj u w}

/-- The path `0, 1, 2, …`, with a chord for each edge among the first `l` vertices of `Γ`. -/
def graph : SimpleGraph ℕ :=
  .fromRel fun x y => x + 1 = y ∨ ∃ u < l, ∃ v < l, Γ.Adj u v ∧ x = port Γ Δ u v ∧ y = port Γ Δ v u

variable {Γ l Δ} {n : ℕ}

theorem port_lt_port {u v w : ℕ} (adj : Γ.Adj u v) (lt : v < w) : port Γ Δ u v < port Γ Δ u w := by
  have : #{x ∈ range v | Γ.Adj u x} < #{x ∈ range w | Γ.Adj u x} :=
    card_lt_card ((ssubset_iff_of_subset (by grind)).2 ⟨v, by grind⟩)
  unfold port; omega

/-- The ports of `u` lie on its path. -/
theorem port_div (degree : ∀ u, (initial Γ l).degree u ≤ Δ) {u v : ℕ} (hu : u < l) (hv : v < l) :
    port Γ Δ u v / (2 * Δ + 1) = u := by
  have : #{w ∈ range v | Γ.Adj u w} ≤ Δ := by
    refine le_trans (card_le_card fun w hw => ?_) (card_image_le (f := Fin.val) |>.trans (degree ⟨u, hu⟩))
    exact mem_image.2 ⟨⟨w, by grind⟩, by simpa using (mem_filter.1 hw).2, rfl⟩
  exact Nat.div_eq_of_lt_le (Nat.le_add_right ..) (by rw [port, Nat.succ_mul u]; omega)

/-- Different edges have different ports. -/
theorem port_injective (degree : ∀ u, (initial Γ l).degree u ≤ Δ) {u v u' v' : ℕ} (hu : u < l) (hv : v < l)
    (hu' : u' < l) (hv' : v' < l) (adj : Γ.Adj u v) (adj' : Γ.Adj u' v') (eq : port Γ Δ u v = port Γ Δ u' v') :
    u = u' ∧ v = v' := by
  obtain rfl : u = u' := by rw [← port_div degree hu hv, eq, port_div degree hu' hv']
  exact ⟨rfl, le_antisymm (not_lt.1 fun lt => (port_lt_port adj' lt).ne' eq)
    (not_lt.1 fun lt => (port_lt_port adj lt).ne eq)⟩

/-- A vertex has two neighbors on the path, and at most one chord. -/
theorem degree_le_three (degree : ∀ u, (initial Γ l).degree u ≤ Δ) (x : Fin n) :
    (initial (graph Γ l Δ) n).degree x ≤ 3 := by
  obtain ⟨z, chord⟩ : ∃ z, ∀ u < l, ∀ v < l, Γ.Adj u v → x = port Γ Δ u v → port Γ Δ v u = z := by
    by_cases h : ∃ u < l, ∃ v < l, Γ.Adj u v ∧ x = port Γ Δ u v
    · obtain ⟨u, hu, v, hv, adj, eq⟩ := h
      refine ⟨port Γ Δ v u, fun u' hu' v' hv' adj' eq' => ?_⟩
      obtain ⟨rfl, rfl⟩ := port_injective degree hu hv hu' hv' adj adj' (eq.symm.trans eq')
      rfl
    · exact ⟨0, by grind⟩
  refine (card_le_card_of_injOn (t := {x.val - 1, x.val + 1, z}) Fin.val (fun y hy => ?_) Fin.val_injective.injOn).trans
    card_le_three
  rw [mem_coe, SimpleGraph.mem_neighborFinset] at hy
  simp only [SimpleGraph.comap_adj, graph, SimpleGraph.fromRel_adj] at hy
  grind [Γ.adj_symm]

/-- The partner of `x` when a path is paired off on both sides of its vertex `a`. -/
def beside (a x : ℕ) : ℕ := if x < a ↔ (x + a) % 2 = 0 then x + 1 else x - 1

/-- Let the Hamiltonian path of `H` be cut into intervals of odd length, one for each vertex `u` of `G`. If `H` joins
the intervals as a perfect matching of `G` does, at vertices `exit u` that leave an even number on both sides, then this
extends to a perfect matching of `H`. -/
theorem exists_extension {V : Type} {G : SimpleGraph V} {H : SimpleGraph ℕ} {m : V → V} (pairing : IsPairing G m)
    (owner : ℕ → V) (start exit stop : V → ℕ) (path : ∀ x, H.Adj x (x + 1)) (chord : ∀ u, H.Adj (exit u) (exit (m u)))
    (interval : ∀ u x, x < n ∧ owner x = u ↔ start u ≤ x ∧ x < stop u)
    (position : ∀ u, start u ≤ exit u ∧ exit u < stop u ∧ (start u + exit u) % 2 = 0 ∧ (exit u + stop u) % 2 = 1) :
    ∃ m' exit', IsPairing (initial H n) m' ∧ Contracts (fun x : Fin n => owner x) m' m exit' := by
  let mate (x : ℕ) := if x = exit (owner x) then exit (m (owner x)) else beside (exit (owner x)) x
  have at_exit (u : V) : exit u < n ∧ owner (exit u) = u := (interval ..).2 ⟨(position u).1, (position u).2.1⟩
  have mate_exit (u : V) : mate (exit u) = exit (m u) := by simp [mate, at_exit]
  have along (x : Fin n) (ne : x ≠ exit (owner x)) :
      (mate x < n ∧ owner (mate x) = owner x) ∧ mate (mate x) = x ∧ (mate x = x + 1 ∨ mate x + 1 = x) := by
    have := position (owner x)
    have := (interval (owner x) x).1 ⟨x.2, rfl⟩
    have step : mate x = beside (exit (owner x)) x := ite_eq_right ne
    have same := (interval (owner x) (mate x)).2 (by rw [step, beside]; split_ifs <;> omega)
    have back : mate (mate x) = beside (exit (owner x)) (mate x) :=
      (ite_eq_right (by rw [same.2, step, beside]; split_ifs <;> omega)).trans (by rw [same.2])
    refine ⟨same, ?_⟩
    rw [back, step, beside, beside]
    split_ifs <;> omega
  clear_value mate
  have lt (x : Fin n) : mate x < n := by
    by_cases eq : x = exit (owner x)
    · rw [eq, mate_exit]; exact (at_exit _).1
    · exact (along x eq).1.1
  refine ⟨fun x => ⟨mate x, lt x⟩, fun u => ⟨exit u, (at_exit u).1⟩, ⟨fun x => ?_, fun x => Fin.ext ?_⟩,
    fun u => (at_exit u).2, fun u => Fin.ext (mate_exit u), fun x ne => (along x fun eq => ne (Fin.ext eq)).1.2⟩
  · show H.Adj x (mate x)
    by_cases eq : x = exit (owner x)
    · rw [eq, mate_exit]; exact chord _
    · rcases (along x eq).2.2 with next | previous
      · exact next ▸ path x
      · simpa only [previous] using (path (mate x)).symm
  · show mate (mate x) = x
    by_cases eq : x = exit (owner x)
    · rw [eq, mate_exit, mate_exit, pairing.involutive]
    · exact (along x eq).2.1

/-- **Proposition 6.2.** The slack matrix of a graph is a submatrix of that of the split graph. -/
theorem psdRankAtLeast {ε s : ℝ} (h : PsdRankAtLeast (slackMatrix (initial Γ l) ε) s)
    (degree : ∀ u, (initial Γ l).degree u ≤ Δ) (pos : 0 < l) (even_l : Even l) (even_n : Even n)
    (room : l * (2 * Δ + 1) ≤ n) : PsdRankAtLeast (slackMatrix (initial (graph Γ l Δ) n) ε) s := by
  let owner (x : ℕ) : Fin l := ⟨min (x / (2 * Δ + 1)) (l - 1), by omega⟩
  have fits (u : Fin l) : u * (2 * Δ + 1) + (2 * Δ + 1) ≤ n :=
    (Nat.succ_mul ..).ge.trans ((Nat.mul_le_mul_right _ u.2).trans room)
  have div_eq (u x : ℕ) : (u ≤ x / (2 * Δ + 1) ↔ u * (2 * Δ + 1) ≤ x) ∧
      (x / (2 * Δ + 1) < u + 1 ↔ x < u * (2 * Δ + 1) + (2 * Δ + 1)) :=
    ⟨Nat.le_div_iff_mul_le (Nat.succ_pos _), by rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos _), Nat.succ_mul u]⟩
  refine h.of_contraction (fun x => owner x) fun m pairing => exists_extension pairing owner
    (start := fun u => u * (2 * Δ + 1)) (exit := fun u => port Γ Δ u (m u))
    (stop := fun u => if u + 1 = l then n else u * (2 * Δ + 1) + (2 * Δ + 1))
    (fun x => ⟨by omega, .inl (.inl rfl)⟩) (fun u => ?chord) (fun u x => ?interval) fun u => ?position
  case chord =>
    have adj : Γ.Adj u (m u) := pairing.adj u
    rw [pairing.involutive]
    exact ⟨fun eq => adj.ne (port_injective degree u.2 (m u).2 (m u).2 u.2 adj adj.symm eq).1,
      .inl (.inr ⟨u, u.2, m u, (m u).2, adj, rfl, rfl⟩)⟩
  case interval =>
    have := fits u; have := div_eq u x
    simp only [owner, Fin.ext_iff]
    split_ifs <;> omega
  case position =>
    have := fits u; have := div_eq u (port Γ Δ u (m u)); have := port_div degree u.2 (m u).2
    have : u * (2 * Δ + 1) = 2 * (u * Δ) + u := by ring
    rw [Nat.even_iff] at even_l even_n
    simp only [port] at *
    split_ifs <;> omega

end Splitting

end MatchingSDP
