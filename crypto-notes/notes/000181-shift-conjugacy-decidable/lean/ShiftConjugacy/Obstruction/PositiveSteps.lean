import ShiftConjugacy.Obstruction.Regrouping
/-!
# The sign-gyration number of a step with non-negative matrices

It is that of the graphs of R and S, once their vertices have been numbered. The numbers of such a step have class 0 in
the obstruction group, because a conjugacy can turn and exchange only the orbits that exist.
-/
namespace ShiftConjugacy.SignGyration
open Finset SymbolicDynamics.FullShift
variable {E F ι κ μ : Type} [Edges E] [Edges F] [Fintype ι] [Fintype κ] [Fintype μ]

instance : Edges (Edge ℕ) := ⟨Edge.src, Edge.tgt, Edge.num, Edge.ext, ⟨⟨0, 0, 0⟩⟩⟩

open Classical in
/-- The graph of `R`, with its rows numbered by `a` and its columns by `b`. -/
noncomputable def graph (a : ι ↪ ℕ) (b : κ ↪ ℕ) (R : Matrix ι κ ℕ) : Finset (Edge ℕ) :=
  (univ.sigma fun p : ι × κ => range (R p.1 p.2)).image fun e => ⟨a e.1.1, b e.1.2, e.2⟩

/-- The sign-gyration number modulo k of the conjugacy of the step RS → SR, when `a` numbers the vertices of RS and `b`
those of SR. -/
noncomputable def natClass (k : ℕ) (a : ι ↪ ℕ) (b : κ ↪ ℕ) (R : Matrix ι κ ℕ) (S : Matrix κ ι ℕ) : ZMod k :=
  graphClass k (graph a b R) (graph b a S)

variable {a : ι ↪ ℕ} {b : κ ↪ ℕ} {c : μ ↪ ℕ} {R : Matrix ι κ ℕ} {G : Finset E} {H : Finset F} {k j : ℕ}

theorem mem_graph {e : Edge ℕ} : e ∈ graph a b R ↔ ∃ i j, e.src = a i ∧ e.tgt = b j ∧ e.num < R i j := by
  simp only [graph, mem_image, mem_sigma, mem_univ, true_and, mem_range]
  exact ⟨fun ⟨p, h, e⟩ => e ▸ ⟨_, _, rfl, rfl, h⟩,
    fun ⟨i, j, hi, hj, h⟩ => ⟨⟨(i, j), e.num⟩, h, Edge.ext hi.symm hj.symm rfl⟩⟩

/-- `R` counts the edges of `G`. -/
def Counts (a : ι ↪ ℕ) (b : κ ↪ ℕ) (R : Matrix ι κ ℕ) (G : Finset E) : Prop :=
  ∀ f : ℕ → ℕ → ℕ, ∑ e ∈ G, f (src e) (tgt e) = ∑ i, ∑ j, R i j * f (a i) (b j)

theorem counts_graph : Counts a b R (graph a b R) := fun f => by
  classical
  rw [graph, sum_image, sum_sigma, Fintype.sum_prod_type]
  · simp [src, tgt]
  · rintro ⟨⟨i, j⟩, n⟩ - ⟨⟨i', j'⟩, n'⟩ - h
    simp_all

theorem Counts.sameCounts (h : Counts a b R G) (h' : Counts a b R H) : SameCounts G H :=
  fun f => (h f).trans (h' f).symm

/-- The product of the matrices counts the edges of the product of the graphs. -/
theorem Counts.concat {S : Matrix κ μ ℕ} (h : Counts a b R G) (h' : Counts b c S H) :
    Counts a c (R * S) (concat G H) := by
  classical
  intro f
  rw [SignGyration.concat, sum_filter, sum_product]
  refine (h fun u v => ∑ e ∈ H, if v = src e then f u (tgt e) else 0).trans (sum_congr rfl fun i _ => ?_)
  simp only [Matrix.mul_apply, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [h' fun u v => if b j = u then f (a i) v else 0, sum_comm]
  simp [mul_sum, mul_assoc]

/-- The triangle identity, for matrices. -/
theorem natClass_triangle (a : ι ↪ ℕ) (b : κ ↪ ℕ) (c : μ ↪ ℕ) (R : Matrix ι κ ℕ) (R' : Matrix κ μ ℕ)
    (S : Matrix μ ι ℕ) :
    natClass k a c (R * R') S = natClass k a b R (R' * S) + natClass k b c R' (S * R) := by
  refine Eq.trans ?_ ((graphClass_triangle (graph a b R) (graph b c R') (graph c a S)).trans (congrArg₂ _ ?_ ?_))
  · exact graphClass_congr (counts_graph.sameCounts (counts_graph.concat counts_graph)) fun _ => rfl
  all_goals exact graphClass_congr (fun _ => rfl) ((counts_graph.concat counts_graph).sameCounts counts_graph)

/-! ## Missing orbits contribute nothing -/

/-- The periodic paths of the graph of A are the periodic points of X_A, with their vertices numbered. -/
theorem card_cycles_graph (a : ι ↪ ℕ) (A : Matrix ι ι ℕ) (hj : 0 < j) :
    #(cycles (graph a a A) j) = Nat.card {x // x ∈ edgeShift A ∧ leastPeriod x = j} := by
  let φ (e : Edge ι) : Edge ℕ := ⟨a e.src, a e.tgt, e.num⟩
  have inj : Function.Injective (fun x : ℤ → Edge ι => φ ∘ x) := Function.Injective.comp_left fun e f h =>
    Edge.ext (a.injective (Edge.mk.inj h).1) (a.injective (Edge.mk.inj h).2.1) (Edge.mk.inj h).2.2
  have period (x : ℤ → Edge ι) : Period (φ ∘ x) j ↔ leastPeriod x = j :=
    (period_congr (x := x) (y := φ ∘ x) fun i => inj.eq_iff (a := shift i x)).trans ⟨Period.least, .mk hj⟩
  rw [← Nat.card_eq_finsetCard]
  refine (Nat.card_congr (.ofBijective (fun x => ⟨φ ∘ x.1, mem_cycles.2 ⟨fun s =>
    ⟨mem_graph.2 ⟨_, _, rfl, rfl, (x.2.1 s).1⟩, congrArg a (x.2.1 s).2⟩, (period _).2 x.2.2⟩⟩)
    ⟨fun x y h => Subtype.ext (inj (congrArg Subtype.val h)), ?_⟩)).symm
  rintro ⟨y, hy⟩
  obtain ⟨path, p⟩ := mem_cycles.1 hy
  choose u v hu hv lt using fun s => mem_graph.1 (path s).1
  have e : φ ∘ (fun s => ⟨u s, v s, (y s).num⟩) = y := funext fun s => Edge.ext (hu s).symm (hv s).symm rfl
  exact ⟨⟨fun s => ⟨u s, v s, (y s).num⟩, fun s => ⟨lt s, a.injective ((hv s).symm.trans ((path s).2.trans (hu _)))⟩,
    (period _).1 (e ▸ p)⟩, Subtype.ext e⟩

/-- So there are o_j base points of length j. -/
theorem Counts.card_bases {A : Matrix ι ι ℕ} (h : Counts a a A G) (j : ℕ) :
    #(bases j (cycles G j) (reading name)) = orbitCount A j := by
  classical
  rcases j.eq_zero_or_pos with rfl | hj
  · rw [orbitCount, Nat.div_zero]
    exact card_eq_zero.2 (filter_false_of_mem fun x hx _ => lt_irrefl _ (mem_cycles.1 hx).2.pos)
  obtain ⟨φ, r⟩ := (h.sameCounts counts_graph).exists_renames
  have bij := r.recodes.bijOn_cycles j
  rw [orbitCount, ← card_cycles_graph a A hj, ← card_nbij _ bij.1 bij.2.1 bij.2.2,
    (reads_reading label_injective.injOn j).card_eq, Nat.mul_div_cancel_left _ hj]

/-- **The numbers of a non-negative step have class 0.** -/
theorem ob_natClass (a : ι ↪ ℕ) (b : κ ↪ ℕ) (R : Matrix ι κ ℕ) (S : Matrix κ ι ℕ) {q : ℕ}
    (hq : ∀ k, q ≤ k → 0 < orbitCount (R * S) k) : Ob.mk (orbitCount (R * S)) (fun k => natClass k a b R S) = 0 := by
  have count := ((counts_graph (a := a) (b := b) (R := R)).concat (counts_graph (b := a) (R := S))).card_bases
  simp only [natClass, graphClass, recodingClass]
  generalize concat (graph a b R) (graph b a S) = G at count
  rw [Ob.mk_congr (s := ∑ j ∈ range q, sign j (cycles G j) (reading name) (reading name ∘ regroup) (halfTurns j))]
  · -- An odd permutation of the orbits of length j needs two of them, and then s_j is a relation of the group.
    change Ob.mkHom _ _ = 0
    rw [map_sum]
    exact sum_eq_zero fun j _ =>
      (map_sign _).trans (sign_eq_zero fun two => Ob.mk_halfTurns (two.trans_eq (count j)))
  · -- At a missing period there is no orbit to turn, so only the signs are left.
    intro m pos missing
    have small : m < q := not_le.1 fun h => (hq m h).ne' missing
    rw [signGyration, gyration, card_eq_zero.1 ((count m).trans missing), sum_empty, zero_add, Finset.sum_apply]
    refine (sum_subset (s₂ := range q) (fun j hj => by rw [mem_range] at hj ⊢; omega) fun j _ hj => ?_).trans
      (sum_congr rfl fun j _ => (map_sign (w := halfTurns j) (Pi.evalAddMonoidHom ZMod m)).symm)
    exact sign_eq_zero fun _ => halfTurns_eq_zero (by rw [mem_range] at hj; omega)

end ShiftConjugacy.SignGyration
