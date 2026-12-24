import RandomWiring.Wiring.Searches

/-!
# A double path as a seed

We condition on the wires of one double path, which serves both gadgets. If its neighbourhood is a forest, then it meets
no other double path of the same length.
-/

namespace RandomWiring
open Finset Exploration

variable {a h : ℕ} {W : Wiring a h} {route : Route a}

/-- A small set of wires without dead ends cannot lead from the seed into a forest. -/
theorem Exploration.Seed.IsForest.mem_ports {B : Seed a h} {R : ℕ} (forest : B.IsForest (B.ball R) W)
    {Z : Finset (Socket a h)} (closed : MateClosed W Z) (continues : ∀ x ∈ Z, ∃ q, q ≠ x.2 ∧ (x.1, q) ∈ Z)
    (small : #Z ≤ R) {x : Socket a h} (mem : x ∈ Z) (initial : x.1 ∈ B.columns) : x ∈ B.ports := by
  by_contra free
  have walk (n : ℕ) : ∃ α : Address a h, B.Starts α ∧ α.length = n ∧ α.arrival W ∈ Z := by
    induction n with
    | zero => exact ⟨.root x, ⟨initial, free⟩, rfl, closed mem⟩
    | succ n ih =>
      obtain ⟨α, starts, rfl, mem⟩ := ih
      obtain ⟨q, ne, mem⟩ := continues _ mem
      obtain ⟨s, rfl⟩ := exists_leave ne
      exact ⟨α.step s, starts, rfl, closed mem⟩
  choose α starts length arrives using walk
  have near (n) (mem : n ∈ range (R + 1)) : α n ∈ B.ball R :=
    Seed.mem_ball.2 ⟨starts n, (length n).trans_le (Nat.le_of_lt_succ (mem_range.1 mem))⟩
  have many := card_le_card_of_injOn (s := range (R + 1)) (t := Z) (fun n => (α n).arrival W) (fun n _ => arrives n)
    fun n mem n' mem' same => (length n).symm.trans
      ((congrArg Address.length ((forest _ (near n' mem')).2 _ (near n mem)
        (congrArg Prod.fst same))).trans (length n'))
  rw [card_range] at many
  omega

namespace Outline
variable (c : Outline h route)

/-- The columns of the two paths, and the ports that they use. -/
def seed : Seed a h where
  columns := (univ ×ˢ range (c.length + 1)).image fun x => c.column x.1 x.2
  ports := (univ ×ˢ range c.length).biUnion fun x =>
    {(c.column x.1 x.2, .inr (c.output x.1 x.2)), (c.column x.1 (x.2 + 1), .inl (c.input x.1 (x.2 + 1)))}
  column_mem x mem := by
    obtain ⟨⟨p, k⟩, lt, ends⟩ := mem_biUnion.1 mem
    have lt : k < c.length := mem_range.1 (mem_product.1 lt).2
    rw [mem_insert, mem_singleton] at ends
    obtain rfl | rfl := ends
    · exact mem_image.2 ⟨(p, k), mem_product.2 ⟨mem_univ _, mem_range.2 (Nat.lt_succ_of_lt lt)⟩, rfl⟩
    · exact mem_image.2 ⟨(p, k + 1), mem_product.2 ⟨mem_univ _, mem_range.2 (Nat.succ_lt_succ lt)⟩, rfl⟩

theorem mem_columns {y : Fin h} : y ∈ c.seed.columns ↔ ∃ p k, k ≤ c.length ∧ y = c.column p k := by
  simp only [seed, mem_image, mem_product, mem_univ, true_and, mem_range, Prod.exists, Nat.lt_succ_iff, eq_comm]

theorem mem_ports {y : Fin h} {q : Port a} : (y, q) ∈ c.seed.ports ↔ c.Uses y q := by
  simp only [seed, Uses, mem_biUnion, mem_product, mem_univ, true_and, mem_range, Prod.exists, mem_insert,
    mem_singleton, Prod.mk.injEq]

theorem column_mem (p : Fin 2) {k : ℕ} (le : k ≤ c.length) : c.column p k ∈ c.seed.columns :=
  c.mem_columns.2 ⟨p, k, le, rfl⟩

theorem output_mem (p : Fin 2) {k : ℕ} (lt : k < c.length) : (c.column p k, .inr (c.output p k)) ∈ c.seed.ports :=
  c.mem_ports.2 ⟨p, k, lt, .inl ⟨rfl, rfl⟩⟩

theorem input_mem (p : Fin 2) {k : ℕ} (lt : k < c.length) :
    (c.column p (k + 1), .inl (c.input p (k + 1))) ∈ c.seed.ports :=
  c.mem_ports.2 ⟨p, k, lt, .inr ⟨rfl, rfl⟩⟩

theorem card_columns_le : #c.seed.columns ≤ 2 * (c.length + 1) := card_image_le.trans (by simp)

theorem card_ports_le : #c.seed.ports ≤ 4 * c.length :=
  (card_biUnion_le_card_mul _ _ 2 fun _ _ => card_le_two).trans (by simp; omega)

theorem source_eq (p p' : Fin 2) : c.column p 0 = c.column p' 0 :=
  (c.column_eq_iff p p' 0 0 (Nat.zero_le _) (Nat.zero_le _)).2 (by simp)

theorem sink_eq (p p' : Fin 2) : c.column p c.length = c.column p' c.length :=
  (c.column_eq_iff p p' _ _ le_rfl le_rfl).2 (by simp)

/-- A double path has no dead ends. -/
theorem continues : ∀ x ∈ c.seed.ports, ∃ q, q ≠ x.2 ∧ (x.1, q) ∈ c.seed.ports := by
  rintro ⟨y, q⟩ mem
  have other : ∀ p : Fin 2, ∃ p' : Fin 2, p'.val ≠ p.val := by decide
  obtain ⟨p, k, lt, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := c.mem_ports.1 mem <;> obtain ⟨p', ne⟩ := other p
  · cases k with
    | zero =>
      refine ⟨.inr (c.output p' 0), fun same => ne ?_, c.source_eq p' p ▸ c.output_mem p' lt⟩
      rw [← c.output_source, ← c.output_source, Sum.inr.inj same]
    | succ k => exact ⟨_, Sum.inl_ne_inr, c.input_mem p (Nat.lt_of_succ_lt lt)⟩
  · obtain last | lt' : k + 1 = c.length ∨ k + 1 < c.length := by omega
    · have mem := c.input_mem p' lt
      rw [last] at mem ⊢
      refine ⟨.inl (c.input p' c.length), fun same => ne ?_, c.sink_eq p' p ▸ mem⟩
      rw [← c.input_sink, ← c.input_sink, Sum.inl.inj same]
    · exact ⟨_, Sum.inr_ne_inl, c.output_mem p lt'⟩

/-- The outputs that a double path uses at one of its nodes. -/
theorem of_output_mem {p : Fin 2} {k : ℕ} {i : Fin a} (lt : k < c.length)
    (mem : (c.column p k, .inr i) ∈ c.seed.ports) : k = 0 ∨ i = c.output p k := by
  obtain ⟨p', k', lt', ⟨same, port⟩ | ⟨-, ⟨⟩⟩⟩ := c.mem_ports.1 mem
  obtain ⟨rfl, rfl | zero | last⟩ := (c.column_eq_iff _ _ _ _ lt.le lt'.le).1 same
  exacts [.inr (Sum.inr.inj port), .inl zero, absurd last lt.ne]

end Outline

namespace DoublePath
variable (path : DoublePath W route)

theorem mate_input (p : Fin 2) {k : ℕ} (lt : k < path.length) :
    W.mate (path.column p (k + 1), .inl (path.input p (k + 1))) = (path.column p k, .inr (path.output p k)) :=
  congrArg output (path.wire p k lt)

theorem mateClosed : MateClosed W path.seed.ports := by
  rintro ⟨y, q⟩ mem
  obtain ⟨p, k, lt, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := path.mem_ports.1 mem
  · rw [Wiring.mate_symm (path.mate_input p lt)]
    exact path.input_mem p lt
  · rw [path.mate_input p lt]
    exact path.output_mem p lt

theorem agree_iff {W' : Wiring a h} : Agree path.seed.ports W W' ↔ path.Present W' := by
  refine ⟨fun agree p k lt => output_injective ((agree (path.input_mem p lt)).trans (path.mate_input p lt)), ?_⟩
  rintro wire ⟨y, q⟩ mem
  have mate' (p k) (lt : k < path.length) := mate_input ⟨path.toOutline, wire⟩ p lt
  obtain ⟨p, k, lt, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := path.mem_ports.1 mem
  · exact (Wiring.mate_symm (mate' p k lt)).trans (Wiring.mate_symm (path.mate_input p lt)).symm
  · exact (mate' p k lt).trans (path.mate_input p lt).symm

/-- The same double path in another wiring that has its wires. -/
def transfer {W' : Wiring a h} (agree : Agree path.seed.ports W W') : DoublePath W' route :=
  ⟨path.toOutline, path.agree_iff.1 agree⟩

/-- A double path that is surrounded by a forest meets no other double path of its length. -/
theorem eq_of_meet (path' : DoublePath W route) (length : path'.length = path.length)
    (forest : path.seed.IsForest (path.seed.ball (4 * path.length)) W) {p₀ : Fin 2} {k₀ : ℕ} (le : k₀ ≤ path'.length)
    (meet : path'.column p₀ k₀ ∈ path.seed.columns) (p : Fin 2) {k : ℕ} (lt : k < path.length) :
    (path'.column p k, path'.output p k) = (path.column p k, path.output p k) := by
  -- At a common node, the second double path can use only the ports of the first.
  have stays {x} (mem : x ∈ path'.seed.ports) (initial : x.1 ∈ path.seed.columns) : x ∈ path.seed.ports :=
    forest.mem_ports path'.mateClosed path'.continues (length ▸ path'.card_ports_le) mem initial
  have source_mem : path'.column p₀ 0 ∈ path.seed.columns := by
    induction k₀ with
    | zero => exact meet
    | succ k₀ ih =>
      have mem := path.mateClosed (stays (path'.input_mem p₀ le) meet)
      rw [path'.mate_input p₀ le] at mem
      exact ih (Nat.le_of_succ_le le) (path.seed.column_mem _ mem)
  -- Only the source uses two outputs, so the sources agree.
  have source : path'.column p 0 = path.column p 0 := by
    have uses (p' : Fin 2) : (path'.column p 0, .inr (path'.output p' 0)) ∈ path.seed.ports :=
      stays (path'.source_eq p' p ▸ path'.output_mem p' (by omega)) (path'.source_eq p₀ p ▸ source_mem)
    obtain ⟨p₁, k₁, lt₁, ⟨same, port⟩ | ⟨-, ⟨⟩⟩⟩ := path.mem_ports.1 (uses 0)
    obtain rfl | port' := path.of_output_mem lt₁ (same ▸ uses 1)
    · exact same.trans (path.source_eq p₁ p)
    · simpa [path'.output_source] using congrArg Fin.val ((Sum.inr.inj port).trans port'.symm)
  induction k with
  | zero => exact Prod.ext source (Fin.ext ((path'.output_source p).trans (path.output_source p).symm))
  | succ k ih =>
    have column : path'.column p (k + 1) = path.column p (k + 1) := congrArg Prod.fst (W.injective
      ((path'.wire p k (by omega)).trans ((ih (by omega)).trans (path.wire p k (by omega)).symm)))
    have uses := stays (path'.output_mem p (k := k + 1) (by omega)) (column ▸ path.column_mem p lt.le)
    exact Prod.ext column ((path.of_output_mem lt (column ▸ uses)).resolve_left k.succ_ne_zero)

end DoublePath
end RandomWiring
