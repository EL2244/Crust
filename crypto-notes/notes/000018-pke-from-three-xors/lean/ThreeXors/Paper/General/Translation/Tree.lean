import ThreeXors.Paper.General.Segments
import ThreeXors.Definitions.GeneralTheorem

/-! # The tree, written in plain numbers

The working definitions write a step as a number and an increasing list of numbers, and a choice of columns as one
number for each node and coordinate. The nodes, paths and sets are the same. -/

namespace ThreeXors.Paper.PadTree
variable {t : PadTree}

/-! ## Segments -/

theorem start_eq (t : PadTree) : ∀ r, Generic.start t.κ t.ω r = t.start r
  | 0 => rfl
  | r + 1 => by rw [Generic.start, start, start_eq t r]

theorem columns_eq (t : PadTree) (r : ℕ) : Generic.columns t.κ t.ω t.z r = t.columns r := by
  rw [Generic.columns, start_eq, columns]

theorem in_iff {r : ℕ} {x : Fin t.n} : Generic.In t.κ t.ω t.z r x ↔ ∃ h, x ∈ t.segment ⟨r, h⟩ := by
  simp only [Generic.In, start_eq]
  exact exists_prop.symm

/-! ## Steps and nodes -/

/-- A step in plain numbers. -/
def code (τ : t.Step) : ℕ × List ℕ := (τ.1, (τ.2.val.map Fin.valEmbedding).sort)

theorem mem_code {τ : t.Step} {c : Fin (t.columns τ.1)} : c.val ∈ (code τ).2 ↔ c ∈ τ.2.val := by
  simp [code, Fin.val_inj]

theorem code_injective : (code (t := t)).Injective := by
  rintro ⟨r, T⟩ ⟨r', T'⟩ same
  obtain rfl : r = r' := Fin.ext (congrArg Prod.fst same)
  obtain rfl : T = T' := Subtype.ext <| Finset.ext fun c =>
    (mem_code (τ := ⟨r, T⟩)).symm.trans (same ▸ mem_code (τ := ⟨r, T'⟩))
  rfl

theorem exists_step {r : ℕ} {T : List ℕ} (hr : r < segments t.κ) (increasing : T.Pairwise (· < ·))
    (length : T.length = t.z) (small : ∀ c ∈ T, c < t.columns r) : ∃ τ : t.Step, code τ = (r, T) := by
  refine ⟨⟨⟨r, hr⟩, T.toFinset.attachFin (by simpa using small), ?_⟩, congrArg (r, ·) ?_⟩
  · rw [Finset.card_attachFin, List.toFinset_card_of_nodup increasing.nodup, length]
  · rw [Finset.map_valEmbedding_attachFin]
    exact (List.toFinset_sort _ increasing.nodup).2 (increasing.imp le_of_lt)

theorem cons_suffix_code {σ : ℕ × List ℕ} {l : Generic.Steps} {ν : List t.Step} :
    σ :: l <:+ ν.map code ↔ ∃ τ μ, τ :: μ <:+ ν ∧ code τ = σ ∧ μ.map code = l := by
  refine ⟨fun h => ?_, fun ⟨τ, μ, suffix, head, tail⟩ => head ▸ tail ▸ suffix.map code⟩
  obtain ⟨_, suffix, same⟩ := List.suffix_map_iff.1 h
  obtain ⟨τ, μ, rfl, codes⟩ := List.map_eq_cons_iff.1 same.symm
  exact ⟨τ, μ, suffix, codes⟩

/-- The working definitions compare tiers without subtracting. -/
theorem tierAfter_sub_tier (r : Fin (segments t.κ)) (ν : List t.Step) : t.tierAfter ν - t.tier r =
    Generic.tiers t.κ - (Generic.tier t.κ r + (ν.map code).length / Generic.steps t.κ + 1 : ℕ) := by
  simp only [tierAfter, tier, tiers, stepsPerTier, Generic.tiers, Generic.tier, Generic.steps, List.length_map]
  push_cast
  ring

theorem isNode_code {ν : List t.Step} : Generic.IsNode t.κ t.ω t.z (ν.map code) ↔ t.IsNode ν := by
  refine and_congr ?_ ⟨fun h τ μ suffix => ?_, fun h r T l suffix => ?_⟩
  · rw [← List.nodup_map_iff Fin.val_injective, List.map_map, List.map_map]
    rfl
  · have := (h τ.1 (code τ).2 (μ.map code) (suffix.map code)).2.2.2
    have := tierAfter_sub_tier τ.1 μ
    omega
  · obtain ⟨τ, μ, taken, ⟨⟩, rfl⟩ := cons_suffix_code.1 suffix
    have := h τ μ taken
    have := tierAfter_sub_tier τ.1 μ
    exact ⟨(Finset.sortedLT_sort _).pairwise, by simpa using τ.2.2, by simp [columns_eq], by omega⟩

theorem isNode_iff {l : Generic.Steps} : Generic.IsNode t.κ t.ω t.z l ↔ ∃ ν, t.IsNode ν ∧ ν.map code = l := by
  refine ⟨fun node => ?_, fun ⟨ν, node, same⟩ => same ▸ isNode_code.2 node⟩
  obtain ⟨ν, rfl⟩ : l ∈ Set.range (List.map (code (t := t))) := by
    rw [Set.range_list_map]
    rintro ⟨r, T⟩ mem
    obtain ⟨later, μ, rfl⟩ := List.append_of_mem mem
    obtain ⟨increasing, length, small, tier⟩ := node.2 r T μ (List.suffix_append ..)
    have below : Generic.tier t.κ r < Generic.tiers t.κ := tier ▸ Nat.lt_succ_of_le (Nat.le_add_right ..)
    exact exists_step (Nat.lt_mul_of_div_lt below (by omega)) increasing length (t.columns_eq r ▸ small)
  exact ⟨ν, isNode_code.1 node, rfl⟩

/-! ## Columns, paths and sets -/

/-- The two choices of columns are the same. -/
def Columns.Agree (col : t.Columns) (number : Generic.Steps → Fin t.n → ℕ) : Prop :=
  ∀ μ r (x : t.segment r), number (μ.map code) x = col μ r x

/-- Each coordinate's number is that of a column of its segment. -/
def InRange (t : PadTree) (number : Generic.Steps → Fin t.n → ℕ) : Prop :=
  ∀ μ (x : Fin t.n) r, Generic.In t.κ t.ω t.z r x → number μ x < Generic.columns t.κ t.ω t.z r

variable {col : t.Columns} {number : Generic.Steps → Fin t.n → ℕ}

theorem InRange.exists_columns (h : t.InRange number) : ∃ col : t.Columns, col.Agree number :=
  ⟨fun μ r x => ⟨number (μ.map code) x, t.columns_eq r ▸ h _ x r (in_iff.2 ⟨r.2, x.2⟩)⟩, fun _ _ _ => rfl⟩

theorem Columns.exists_numbers (col : t.Columns) : ∃ number, t.InRange number ∧ col.Agree number := by
  choose segmentOf mem unique using t.existsUnique_segment
  obtain ⟨node, inverse⟩ := (code_injective (t := t)).list_map.hasLeftInverse
  refine ⟨fun l x => col (node l) (segmentOf x) ⟨x, mem x⟩, fun l x r inside => ?_, fun μ r ⟨x, inside⟩ => ?_⟩
  · obtain ⟨_, inside⟩ := in_iff.1 inside
    obtain rfl : r = segmentOf x := congrArg Fin.val (unique x _ inside)
    exact t.columns_eq _ ▸ Fin.is_lt _
  · obtain rfl := unique x r inside
    simp only [inverse μ]

theorem Columns.Agree.path_iff (agree : col.Agree number) (ν : List t.Step) (x : Fin t.n) :
    Generic.path t.κ t.ω t.z number (ν.map code) x ↔ x ∈ path col ν := by
  constructor
  · rintro ⟨r, T, l, suffix, inside, picked⟩
    obtain ⟨τ, μ, taken, ⟨⟩, rfl⟩ := cons_suffix_code.1 suffix
    obtain ⟨_, inside⟩ := in_iff.1 inside
    exact ⟨τ, μ, taken, inside, mem_code.1 (agree μ τ.1 ⟨x, inside⟩ ▸ picked)⟩
  · rintro ⟨τ, μ, suffix, inside, picked⟩
    exact ⟨τ.1, (code τ).2, μ.map code, suffix.map code, in_iff.2 ⟨τ.1.2, inside⟩,
      agree μ τ.1 ⟨x, inside⟩ ▸ mem_code.2 picked⟩

theorem Columns.Agree.nodeSet_iff (agree : col.Agree number) (ν : List t.Step) (x : Fin t.n) :
    Generic.setOf t.κ t.ω t.z number (ν.map code) x ↔ x ∈ nodeSet col ν := by
  refine or_congr (agree.path_iff ν x) ⟨fun ⟨r, inside, lower⟩ => ?_, fun ⟨r, inside, lower⟩ => ?_⟩
  · obtain ⟨hr, inside⟩ := in_iff.1 inside
    have := tierAfter_sub_tier ⟨r, hr⟩ ν
    exact ⟨_, inside, by simp only at this; omega⟩
  · have := tierAfter_sub_tier r ν
    exact ⟨r, in_iff.2 ⟨r.2, inside⟩, by omega⟩

end ThreeXors.Paper.PadTree
