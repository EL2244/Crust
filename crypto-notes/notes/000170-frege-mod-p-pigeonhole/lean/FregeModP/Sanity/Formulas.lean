import FregeModP.Background.Clauses
import FregeModP.Definitions.Tseitin
/-! # The formulas say what they should, and are unsatisfiable exactly when they should be -/
noncomputable section
namespace FregeModP
open ProofSystems Finset
variable {V E ι : Type} {m n q N : ℕ}

section
variable {x : V → Bool} {S : Finset V}

theorem holds_append {Φ Ψ : CNF V} : CNF.Holds (Φ ++ Ψ) x ↔ Φ.Holds x ∧ Ψ.Holds x := List.forall_mem_append

theorem holds_forEach [Fintype ι] {Φ : ι → CNF V} : (forEach Φ).Holds x ↔ ∀ i, (Φ i).Holds x := by
  simp only [CNF.Holds, mem_forEach]
  grind

theorem holds_atLeastOne : (atLeastOne S).Holds x ↔ ∃ v ∈ S, x v := by simp [CNF.Holds, Clause.Holds, atLeastOne]

theorem holds_atMostOne : (atMostOne S).Holds x ↔ ∀ v ∈ S, ∀ w ∈ S, x v → x w → v = w := by
  simp only [CNF.Holds, atMostOne, List.forall_mem_map, mem_toList, mem_offDiag, Prod.forall, Clause.Holds,
    List.exists_mem_cons_iff]
  grind

end

/-! ## Pigeonhole principles -/

section
variable {x : Cell m n → Bool}

theorem holds_PHP : (PHP m n).Holds x ↔ (∀ i, ∃ j, x (i, j)) ∧ ∀ j i i', x (i, j) → x (i', j) → i = i' := by
  simp only [PHP, holds_append, holds_forEach, holds_atLeastOne, holds_atMostOne, mem_row, mem_column, Prod.exists,
    Prod.forall, Prod.mk.injEq]
  exact and_congr (by simp) (by grind)

theorem holds_FPHP : (FPHP m n).Holds x ↔ (PHP m n).Holds x ∧ ∀ i j j', x (i, j) → x (i, j') → j = j' := by
  simp only [FPHP, holds_append, holds_forEach, holds_atMostOne, mem_row, Prod.forall, Prod.mk.injEq]
  exact and_congr_right' (by grind)

theorem holds_ontoFPHP : (ontoFPHP m n).Holds x ↔ (FPHP m n).Holds x ∧ ∀ j, ∃ i, x (i, j) := by
  simp [ontoFPHP, holds_append, holds_forEach, holds_atLeastOne]

end

theorem PHP_satisfiable_iff : (PHP m n).Satisfiable ↔ m ≤ n := by
  refine ⟨fun ⟨x, holds⟩ => ?_, fun le => ⟨fun e => e.2 = e.1.castLE le, by simp +contextual [holds_PHP]⟩⟩
  obtain ⟨seated, alone⟩ := holds_PHP.1 holds
  choose hole sits using seated
  simpa using Fintype.card_le_of_injective hole fun i i' same => alone _ i i' (sits i) (same ▸ sits i')

theorem FPHP_satisfiable_iff : (FPHP m n).Satisfiable ↔ m ≤ n :=
  ⟨fun ⟨x, holds⟩ => PHP_satisfiable_iff.1 ⟨x, (holds_FPHP.1 holds).1⟩,
    fun le => ⟨fun e => e.2 = e.1.castLE le, by simp +contextual [holds_FPHP, holds_PHP]⟩⟩

theorem ontoFPHP_satisfiable_iff : (ontoFPHP m n).Satisfiable ↔ m = n := by
  simp only [CNF.Satisfiable, holds_ontoFPHP, holds_FPHP]
  constructor
  · rintro ⟨x, ⟨seated, single⟩, occupied⟩
    choose pigeon sits using occupied
    refine le_antisymm (PHP_satisfiable_iff.1 ⟨x, seated⟩) ?_
    simpa using Fintype.card_le_of_injective pigeon fun j j' same => single _ j j' (sits j) (same ▸ sits j')
  · rintro rfl
    exact ⟨fun e => e.1 = e.2, by simp +contextual [holds_PHP]⟩

/-! ## Counting principles -/

theorem holds_count {x : Block q N → Bool} : (Count q N).Holds x ↔ ∀ z, ∃! A : Block q N, z ∈ A.1 ∧ x A := by
  simp only [Count, holds_forEach, holds_append, holds_atLeastOne, holds_atMostOne, mem_filter_univ, ExistsUnique]
  exact forall_congr' fun z => by grind

theorem count_satisfiable_iff : (Count q N).Satisfiable ↔ q ∣ N := by
  simp only [CNF.Satisfiable, holds_count]
  constructor
  · rintro ⟨x, holds⟩
    have partition : (univ : Finset (Fin N)) = ({A | x A} : Finset (Block q N)).biUnion Subtype.val :=
      (eq_univ_of_forall fun z => (holds z).exists.elim fun A h => mem_biUnion.2 ⟨A, by simp [h.2], h.1⟩).symm
    rw [← card_fin N, partition, card_biUnion]
    · exact dvd_sum fun A _ => by simp
    · exact fun A hA A' hA' ne => disjoint_left.2 fun z h h' =>
        ne ((holds z).unique ⟨h, by simpa using hA⟩ ⟨h', by simpa using hA'⟩)
  · rintro ⟨k, rfl⟩
    have name : Fin q × Fin k ≃ Fin (q * k) := finProdFinEquiv
    obtain ⟨block, mem⟩ : ∃ block : Fin k → Block q (q * k), ∀ z t, z ∈ (block t).1 ↔ (name.symm z).2 = t :=
      ⟨fun t => ⟨(univ ×ˢ {t}).map name.toEmbedding, by simp⟩, fun z t => by
        simp only [mem_map_equiv, mem_product, mem_univ, mem_singleton, true_and]⟩
    refine ⟨fun A => ∃ t, A = block t, fun z => ⟨block (name.symm z).2, by simp [mem], fun A ⟨hA, chosen⟩ => ?_⟩⟩
    obtain ⟨t, rfl⟩ := of_decide_eq_true chosen
    rw [(mem z t).1 hA]

/-! ## Tseitin formulas -/

section
open Classical
variable [Fintype V] [Fintype E] {G : Multigraph V E}

theorem IsTseitin.unsatisfiable {w : ℕ} {Φ : CNF (E × Fin w)} (h : IsTseitin q G Φ) : ¬Φ.Satisfiable := by
  obtain ⟨code, charge, clauses, nonzero, union, -, meaning⟩ := h
  rintro ⟨x, holds⟩
  choose y encodes flows using fun z => (meaning z x).1 fun C hC => holds C ((union C).2 ⟨z, hC⟩)
  -- The two ends of an edge read the same flow, so it cancels in the sum of the outflows.
  have same (e) : y (G.tail e) e = y (G.head e) e :=
    code.injective <| funext fun i =>
      (encodes _ e (Sym2.mem_mk_left ..) i).symm.trans (encodes _ e (Sym2.mem_mk_right ..) i)
  refine nonzero ?_
  simp only [← flows, outflow, sum_sub_distrib, sum_filter, sum_comm (γ := V)]
  simp [same]

/-- Every graph carries a Tseitin formula, of linear size if the degree is bounded. Write flows in unary, and forbid
each wrong local assignment by a clause. -/
theorem exists_isTseitin [Nonempty V] (hq : 2 ≤ q) {Δ : ℕ} (few : ∀ z, #{e | z ∈ G.ends e} ≤ Δ) :
    ∃ Φ : CNF (E × Fin q), IsTseitin q G Φ ∧ Φ.size ≤ Fintype.card V * (2 ^ (Δ * q) * (Δ * q)) := by
  have : Fact (1 < q) := ⟨hq⟩
  obtain ⟨code⟩ : Nonempty (ZMod q ↪ (Fin q → Bool)) :=
    ⟨fun a i => a.val = i, fun a b same => ZMod.val_injective q (by simpa using congrFun same ⟨b.val, b.val_lt⟩)⟩
  let charge : V → ZMod q := Pi.single (Classical.arbitrary V) 1
  let Right (z) (x : E × Fin q → Bool) :=
    ∃ y : E → ZMod q, (∀ e, z ∈ G.ends e → ∀ i, x (e, i) = code (y e) i) ∧ outflow G y z = charge z
  let near (z) : Finset (E × Fin q) := {v | z ∈ G.ends v.1}
  let forbid (z) (x : E × Fin q → Bool) : Clause (E × Fin q) := (near z).toList.map fun v => (v, !x v)
  have forbid_holds (z x x') : (forbid z x).Holds x' ↔ ∃ v, z ∈ G.ends v.1 ∧ x' v = !x v := by
    simp only [forbid, near, Clause.Holds, List.mem_map, exists_exists_and_eq_and, mem_toList, mem_filter_univ]
  let clauses (z) := ((univ.filter fun x => ¬Right z x).image (forbid z)).toList
  refine ⟨forEach clauses, ⟨code, charge, clauses, by simp [charge], fun _ => mem_forEach, fun z => ?_, fun z x => ?_⟩,
    ?_⟩
  · simp +contextual only [clauses, forbid, near, forall_mem_image, List.forall_mem_map, mem_toList, mem_filter,
      implies_true]
  · simp only [CNF.Holds, clauses, forall_mem_image, mem_toList, mem_filter_univ, forbid_holds]
    refine ⟨fun h => by_contra fun wrong => by simpa using h wrong, fun ⟨y, encodes, flow⟩ x' wrong => ?_⟩
    by_contra! same
    exact wrong ⟨y, fun e he i => by simpa [encodes e he i, eq_comm] using same (e, i) he, flow⟩
  · have width (z) : #(near z) ≤ Δ * q := by
      rw [show near z = ({e | z ∈ G.ends e} : Finset E) ×ˢ univ by ext; simp [near], card_product, card_fin]
      exact Nat.mul_le_mul_right q (few z)
    -- A clause is determined by the set of variables near `z` that it forbids to be true.
    have number (z) : (clauses z).length ≤ 2 ^ #(near z) := by
      rw [length_toList, ← card_powerset]
      refine (card_le_card fun C hC => ?_).trans (card_image_le (f := fun T => forbid z (· ∈ T)))
      obtain ⟨x, -, rfl⟩ := mem_image.1 hC
      exact mem_image.2 ⟨{v ∈ near z | x v}, mem_powerset.2 (filter_subset ..),
        List.map_congr_left fun v hv => by simp [mem_toList.1 hv]⟩
    rw [size_forEach]
    refine (sum_le_card_nsmul _ _ (2 ^ (Δ * q) * (Δ * q)) fun z _ => ?_).trans (by simp)
    refine (List.sum_le_length_nsmul _ (Δ * q) (List.forall_mem_map.2 fun C hC => ?_)).trans ?_
    · obtain ⟨x, -, rfl⟩ := mem_image.1 (mem_toList.1 hC)
      simpa [forbid] using width z
    · rw [List.length_map]
      exact Nat.mul_le_mul_right _ ((number z).trans (Nat.pow_le_pow_right two_pos (width z)))

/-- A vertex of the grid lies on at most four edges. -/
theorem few_edges_of_grid {G : Multigraph (Fin N × Fin N) E} (simple : G.IsSimple) (eq : G.toSimpleGraph = grid N)
    (z : Fin N × Fin N) : #{e | z ∈ G.ends e} ≤ 4 := by
  let coordinates (w : Fin N × Fin N) := (w.1.val, w.2.val)
  have injective : coordinates.Injective := Fin.val_injective.prodMap Fin.val_injective
  refine (card_le_card_of_injOn (fun e => (G.ends e).map coordinates) (fun e he => ?_)
    ((Sym2.map.injective injective).comp simple.2).injOn).trans (card_le_four
      (a := s(coordinates z, (z.1 + 1, z.2))) (b := s(coordinates z, (z.1 - 1, z.2)))
      (c := s(coordinates z, (z.1, z.2 + 1))) (d := s(coordinates z, (z.1, z.2 - 1))))
  have adj : (grid N).Adj (G.tail e) (G.head e) := eq ▸ ⟨⟨e, rfl⟩, simple.1 e⟩
  simp only [grid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, Fin.ext_iff] at adj
  simp only [coe_filter_univ, Set.mem_ofPred_eq, Multigraph.ends, Sym2.mem_iff] at he
  rcases he with rfl | rfl <;> simp [Multigraph.ends, coordinates] <;> omega

end

/-- Orient each edge from its smaller end. -/
theorem exists_orientation [Fintype V] (H : SimpleGraph V) :
    ∃ (E : Type) (_ : Fintype E) (G : Multigraph V E), G.IsSimple ∧ G.toSimpleGraph = H := by
  classical
  have rank := Fintype.equivFin V
  refine ⟨{e : V × V // H.Adj e.1 e.2 ∧ rank e.1 < rank e.2}, inferInstance, ⟨(·.1.1), (·.1.2)⟩, ⟨?_, ?_⟩, ?_⟩
  · exact fun e same => e.2.2.ne (congrArg rank same)
  · rintro ⟨⟨u, v⟩, _, lt⟩ ⟨⟨u', v'⟩, _, lt'⟩ same
    rcases Sym2.eq_iff.1 same with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [rfl, absurd lt lt'.not_gt]
  · ext u v
    refine ⟨fun ⟨⟨e, ends⟩, _⟩ => ?_, fun adj => ?_⟩
    · rcases Sym2.eq_iff.1 ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [e.2.1, e.2.1.symm]
    · have ne := adj.ne
      rcases lt_or_gt_of_ne (rank.injective.ne ne) with lt | lt
      exacts [⟨⟨⟨(u, v), adj, lt⟩, rfl⟩, ne⟩, ⟨⟨⟨(v, u), adj.symm, lt⟩, Sym2.eq_swap⟩, ne⟩]

theorem isMinor_self (H : SimpleGraph V) : IsMinor H H :=
  ⟨fun a => {a}, fun a => .of_subsingleton, by simp, by simp⟩

/-- A graph is not a minor of a graph with fewer vertices. -/
theorem IsMinor.card_le {W : Type} [Fintype V] [Fintype W] {H : SimpleGraph W} {G : SimpleGraph V} (h : IsMinor H G) :
    Fintype.card W ≤ Fintype.card V := by
  obtain ⟨branch, connected, disjoint, -⟩ := h
  have point (a) : branch a := (connected a).nonempty.some
  exact Fintype.card_le_of_injective (fun a => (point a).1) fun a b same => by_contra fun ne =>
    Set.disjoint_left.1 (disjoint a b ne) (point a).2 ((show (point a).1 = point b from same) ▸ (point b).2)

theorem grid_connected : (grid (N + 1)).Connected :=
  (SimpleGraph.pathGraph_connected N).boxProd (SimpleGraph.pathGraph_connected N)

/-- The grid itself meets the hypotheses of Theorem 12.2, with a formula whose size is linear in the number of
vertices. -/
theorem tseitin_on_grid (hq : 2 ≤ q) (N : ℕ) :
    ∃ (E : Type) (_ : Fintype E) (G : Multigraph (Fin (N + 1) × Fin (N + 1)) E) (Φ : CNF (E × Fin q)),
      G.IsSimple ∧ G.toSimpleGraph = grid (N + 1) ∧
      G.toSimpleGraph.Connected ∧ IsMinor (grid (N + 1)) G.toSimpleGraph ∧ IsTseitin q G Φ ∧
      Φ.size ≤ (N + 1) ^ 2 * (2 ^ (4 * q) * (4 * q)) := by
  obtain ⟨E, _, G, simple, eq⟩ := exists_orientation (grid (N + 1))
  obtain ⟨Φ, tseitin, small⟩ := exists_isTseitin hq fun z => by convert few_edges_of_grid simple eq z
  exact ⟨E, _, G, Φ, simple, eq, eq ▸ grid_connected, eq ▸ isMinor_self _, tseitin, by simpa [sq] using small⟩

end FregeModP
