import AdviceCollisions.Reduction.SmallRange
import AdviceCollisions.Reduction.Trace

/-!
# Short blocks (Step 2 of Section 5.2)

The theorem allows blocks of any length, but a query must fit in few qubits. So we map the blocks to a small set of short blocks,
and let all blocks with the same image behave alike. The trace of `E ^ k` has degree at most `4 k T` in the blocks, so half of its
mean survives.
-/

noncomputable section
namespace AdviceCollisions
open Matrix Shared.Quantum
variable {V Block Short α : Type} {S T k : ℕ}

/-! ## The experiment, block by block -/

/-- Everything that belongs to one block: its tag, its column of the filler, and its column of the table. -/
abbrev Column (V : Type) := Bool × (V → V) × (V → Option V)

/-- A function of the table, the filler and the tags, as a function of the columns. -/
def ofColumns (Φ : (V × Block → Option V) → (V × Block → V) → (Block → Bool) → α) (c : Block → Column V) : α :=
  Φ (fun x => (c x.2).2.2 x.1) (fun x => (c x.2).2.1 x.1) fun m => (c m).1

variable (V) in
/-- The law of one column. -/
def randomColumn [Fintype V] [Nonempty V] (q : ℝ) : Law (Column V) :=
  (unif Bool).prod (((unif V).iid V).prod ((blankWith V q).iid V))

/-- The columns are independent. -/
theorem meanOverTables_eq [Fintype V] [Nonempty V] [Fintype Block] (q : ℝ)
    (Φ : (V × Block → Option V) → (V × Block → V) → (Block → Bool) → ℝ) :
    meanOverTables q Φ = ((randomColumn V q).iid Block).ex (ofColumns Φ) := by
  have columns {α : Type} (μ : Law α) (Ψ : (V × Block → α) → ℝ) :
      (μ.iid (V × Block)).ex Ψ = ((μ.iid V).iid Block).ex fun c => Ψ fun x => c x.2 x.1 :=
    (ex_iid_comp μ Prod.swap_injective Ψ).symm.trans (ex_iid_rows μ _)
  simp only [meanOverTables, randomColumn, ex_iid_prod, unif_fun, columns, ofColumns]

/-! ## The degree of the trace -/

theorem walk_congr {table table' : V × Block → Option V} {message : List Block}
    (same : ∀ m ∈ message, ∀ v, table (v, m) = table' (v, m)) (v : V) : walk table v message = walk table' v message := by
  induction message generalizing v with
  | nil => rfl
  | cons m rest ih =>
    exact congrArg₂ Option.bind (same m List.mem_cons_self v) (funext (ih fun m' mem => same m' (List.mem_cons_of_mem m mem)))

/-- Whether a collision is shown depends only on the columns of its blocks. -/
theorem exists_readsOnly_shows [DecidableEq Block] (salt : V) (messages : List Block × List Block) :
    ∃ blocks : Finset Block, blocks.card ≤ 2 * T ∧
      ReadsOnly (fun c : Block → Column V => c) blocks (ofColumns fun table _ tag => Shows T table tag salt messages) := by
  refine ⟨(messages.1.take T ++ messages.2.take T).toFinset, (List.toFinset_card_le _).trans (by simp; omega), ?_⟩
  suffices carry : ∀ c c' : Block → Column V, (∀ m ∈ (messages.1.take T ++ messages.2.take T).toFinset, c m = c' m) →
      ofColumns (fun table _ tag => Shows T table tag salt messages) c →
        ofColumns (fun table _ tag => Shows T table tag salt messages) c' from
    fun c c' same => propext ⟨carry c c' same, carry c' c fun m mem => (same m mem).symm⟩
  rintro c c' same ⟨first, second, different, v, left, right⟩
  simp only [List.take_of_length_le first, List.take_of_length_le second, List.mem_toFinset, List.mem_append, or_imp,
    forall_and] at same
  have tags {m : List Block} (h : ∀ b ∈ m, c b = c' b) : (m.map fun b => (c b).1) = m.map fun b => (c' b).1 :=
    List.map_congr_left fun b mem => by rw [h b mem]
  have walks {m : List Block} (h : ∀ b ∈ m, c b = c' b) :
      walk (fun x => (c x.2).2.2 x.1) salt m = walk (fun x => (c' x.2).2.2 x.1) salt m :=
    walk_congr (fun b mem _ => by simp only [h b mem]) salt
  exact ⟨first, second, tags same.1 ▸ tags same.2 ▸ different, v, walks same.1 ▸ left, walks same.2 ▸ right⟩

theorem degreeIn_proj {ι C : Type} [Fintype ι] [DecidableEq ι] {good : (Block → C) → ι → Prop} {d : ℕ}
    (h : ∀ i, ∃ blocks : Finset Block, blocks.card ≤ d ∧ ReadsOnly (fun c : Block → C => c) blocks (good · i)) :
    DegreeIn (fun c : Block → C => c) d fun c => proj (good c) := by
  refine .matrix fun i j => ?_
  obtain ⟨blocks, few, reads⟩ := h i
  refine .reads blocks few fun c c' same => ?_
  simp only [proj, diagonal_apply]
  rw [show good c i = good c' i from reads c c' same]

namespace Adversary
variable [Fintype V] [DecidableEq V] [AddCommGroup V] [Fintype Block] [DecidableEq Block] (A : Adversary V Block S T)

/-- A run makes `T` queries, checks `2 T` blocks, and undoes its `T` queries. -/
theorem degreeIn_run (salt : V) :
    DegreeIn (fun c : Block → Column V => c) (4 * T) (ofColumns fun table filler tag => A.run table filler tag salt) := by
  classical
  have oracle : DegreeIn (fun c : Block → Column V => c) 1 (ofColumns fun table filler _ => standardOracle (fill table filler)) :=
    (degreeIn_standardOracle fun H : V × Block → V => H).comp (g := ofColumns fun table filler _ => fill table filler) (m := 1)
      fun x => ⟨{x.2}, by simp, fun c c' same => by
        simp only [ofColumns, fill, show c x.2 = c' x.2 from same _ (Finset.mem_singleton_self _)]⟩
  have forward := ((A.algorithm salt).degreeIn_isometry oracle).mono (A.queries_le salt)
  have check := degreeIn_proj fun z : A.Output × (A.algorithm salt).Discarded =>
    exists_readsOnly_shows (T := T) salt (A.messages z.1)
  exact ((forward.conjTranspose.matrix_mul check).matrix_mul forward).mono (by omega)

theorem degreeIn_moment (k : ℕ) : DegreeIn (fun c : Block → Column V => c) (4 * T * k) (ofColumns (A.moment k)) := by
  have mean : DegreeIn (fun c : Block → Column V => c) (4 * T) (ofColumns A.meanRun) :=
    (DegreeIn.sum fun salt _ => (A.degreeIn_run salt).map ((unif V).mass salt • ·) (smul_add _)).congr fun _ =>
      (averageState_eq_sum _ _).symm
  have power : DegreeIn (fun c : Block → Column V => c) (4 * T * k) fun c => ofColumns A.meanRun c ^ k := by
    induction k with
    | zero => exact (DegreeIn.const 1).congr fun _ => (pow_zero _).symm
    | succ k ih => exact (ih.matrix_mul mean).congr fun _ => (pow_succ _ k).symm
  exact power.map (fun E => E.trace.re) fun _ _ => by rw [trace_add, Complex.add_re]

/-- **Step 2.** At the cost of a factor of two, we may shorten the blocks, and fix the filler and the tags. -/
theorem exists_shorten [Fintype Short] [Nonempty Short] (q : ℝ) (large : (8 * k * T) ^ 3 ≤ Fintype.card Short) :
    ∃ (shorten : Block → Short) (filler : V × Block → V) (tag : Short → Bool), meanOverTables q (A.moment k) ≤
      2 * ((blankWith V q).iid (V × Short)).ex fun table => A.moment k (table ∘ Prod.map id shorten) filler (tag ∘ shorten) := by
  obtain ⟨shorten, half⟩ := exists_small_range (R := Short) (randomColumn V q) (A.degreeIn_moment k)
    (fun _ => A.moment_nonneg k _ _ _) (Eq.trans_le (by ring) large)
  have short : mergedMean (randomColumn V q) (ofColumns (A.moment k)) shorten = meanOverTables q fun table filler tag =>
      A.moment k (table ∘ Prod.map id shorten) (filler ∘ Prod.map id shorten) (tag ∘ shorten) := by
    rw [meanOverTables_eq]
    rfl
  rw [← meanOverTables_eq, short] at half
  obtain ⟨⟨tag, filler⟩, best⟩ := ((unif (Short → Bool)).prod (unif (V × Short → V))).exists_ex_le fun ω =>
    ((blankWith V q).iid (V × Short)).ex fun table =>
      A.moment k (table ∘ Prod.map id shorten) (ω.2 ∘ Prod.map id shorten) (ω.1 ∘ shorten)
  exact ⟨shorten, filler ∘ Prod.map id shorten, tag, half.trans (mul_le_mul_of_nonneg_left best zero_le_two)⟩

end Adversary
end AdviceCollisions
