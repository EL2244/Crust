import WalkingOut.Oracle.Forest.Restrictions

/-!
# Revealing after each query (Section 10.3)

After a query we *reveal* the label that it asks about, with all the nodes above it, and the cell that it asks for.
Without collisions, this adds at most `T + 1` labels to the restriction. Every configuration in the resulting `[ρ]`
gives the same answers and reveals the same `ρ`, so the distribution given the history is `P_ρ`.
-/

noncomputable section
namespace WalkingOut.Oracle.Forest
open Finset
open scoped Classical
variable {W : Forest} {ρ : W.Restriction} {x x' : W.Config} {L L' : List W.Query} {q : W.Query} {h a b : W.Label}
  {c d : W.Cell}

/-- The labels on the paths from the roots down to `h`, and `h` itself. -/
inductive Above (x : W.Config) (h : W.Label) : W.Label → Prop
  | self : Above x h h
  | parent {c : W.Cell} : IsNode x c → Above x h (child x c) → Above x h (W.parent c)

/-- The cells that a query reveals. -/
def Reveals (x : W.Config) (q : W.Query) (c : W.Cell) : Prop :=
  q = .inl c ∨ IsNode x c ∧ Above x (subject q) (child x c)

theorem Reveals.above : Reveals x q c → Above x (subject q) (W.parent c)
  | .inl asked => asked ▸ .self
  | .inr ⟨node, above⟩ => .parent node above

/-- The restriction that the queries `L` reveal. -/
def reveal (L : List W.Query) (x : W.Config) : W.Restriction where
  cells := {c | ∃ q ∈ L, Reveals x q c}
  labels := {h | ∃ q ∈ L, Above x (subject q) h}
  values := patch {c | ∃ q ∈ L, Reveals x q c} x W.blank
  parent_mem c mem :=
    let ⟨q, asked, reveals⟩ := (mem_filter_univ c).1 mem
    (mem_filter_univ _).2 ⟨q, asked, reveals.above⟩

theorem mem_cells_reveal : c ∈ (reveal L x).cells ↔ ∃ q ∈ L, Reveals x q c := mem_filter_univ c

theorem mem_labels_reveal : h ∈ (reveal L x).labels ↔ ∃ q ∈ L, Above x (subject q) h := mem_filter_univ h

theorem holds_reveal (L : List W.Query) (x : W.Config) : (reveal L x).Holds x where
  agrees j fixed := (patch_fix fixed j.2).symm
  closed _ node mem :=
    let ⟨q, asked, above⟩ := mem_labels_reveal.1 mem
    mem_cells_reveal.2 ⟨q, asked, .inr ⟨node, above⟩⟩

/-! ## A query reveals one label and one cell for each clock -/

theorem Above.clock_le (above : Above x h a) : W.clock a ≤ W.clock h := by
  induction above with
  | self => rfl
  | parent _ _ ih => exact (clock_parent_lt x _).le.trans ih

theorem Above.clock_ne (above : Above x h (child x c)) : W.clock (W.parent c) ≠ W.clock h :=
  ((clock_parent_lt x c).trans_le above.clock_le).ne

theorem Above.unique (distinct : CollisionFree x) (above : Above x h a) (above' : Above x h b)
    (clocks : W.clock a = W.clock b) : a = b := by
  induction above generalizing b with
  | self =>
    cases above' with
    | self => rfl
    | parent _ below => exact absurd clocks.symm below.clock_ne
  | parent node below ih =>
    cases above' with
    | self => exact absurd clocks below.clock_ne
    | parent node' below' =>
      rw [distinct _ _ node.1 node.2 node'.2 (ih below' (by rw [clock_child, clock_child, clocks]))]

theorem Reveals.unique (distinct : CollisionFree x) (reveals : Reveals x q c) (reveals' : Reveals x q d)
    (clocks : W.clock (W.parent c) = W.clock (W.parent d)) : c = d := by
  obtain rfl | ⟨node, above⟩ := reveals
  · obtain same | ⟨-, above'⟩ := reveals'
    exacts [Sum.inl.inj same, absurd clocks.symm above'.clock_ne]
  · obtain rfl | ⟨node', above'⟩ := reveals'
    · exact absurd clocks above.clock_ne
    · exact distinct _ _ node.1 node.2 node'.2 (above.unique distinct above' (by rw [clock_child, clock_child, clocks]))

/-- If each query reveals at most one thing at each clock, then each reveals at most `T + 1` things. -/
private theorem card_le_of_one_per_clock {A : Type} {s : Finset A} {R : W.Query → A → Prop} (place : A → W.Label)
    (covered : ∀ a ∈ s, ∃ q ∈ L, R q a)
    (unique : ∀ q a b, R q a → R q b → W.clock (place a) = W.clock (place b) → a = b) : #s ≤ L.length * (W.T + 1) :=
  calc #s ≤ #(L.toFinset ×ˢ Iic W.T) :=
        card_le_card_of_forall_subsingleton (fun a p => R p.1 a ∧ W.clock (place a) = p.2)
          (fun a mem => let ⟨q, asked, reveals⟩ := covered a mem
            ⟨(q, W.clock (place a)), by simp [asked, W.clock_le], reveals, rfl⟩)
          fun p _ a ⟨_, reveals, clock⟩ b ⟨_, reveals', clock'⟩ =>
            unique p.1 a b reveals reveals' (clock.trans clock'.symm)
    _ ≤ L.length * (W.T + 1) := by simpa using L.toFinset_card_le

theorem size_reveal_le (distinct : CollisionFree x) (L : List W.Query) : (reveal L x).size ≤ L.length * (W.T + 1) :=
  max_le (card_le_of_one_per_clock W.parent (fun _ => mem_cells_reveal.1) fun _ _ _ => Reveals.unique distinct)
    (card_le_of_one_per_clock id (fun _ => mem_labels_reveal.1) fun _ _ _ => Above.unique distinct)

/-! ## The restriction determines the history -/

theorem Above.mem_labels (holds : ρ.Holds x) (mem : h ∈ ρ.labels) (above : Above x h a) : a ∈ ρ.labels := by
  induction above with
  | self => exact mem
  | parent node _ ih => exact ρ.parent_mem _ (holds.closed _ node ih)

/-- The nodes above a revealed label are the same in all the configurations of `[ρ]`. -/
theorem IsNode.transfer (holds : ρ.Holds x) (holds' : ρ.Holds x') (node : IsNode x c) (mem : child x c ∈ ρ.labels) :
    IsNode x' c ∧ child x' c = child x c :=
  let ⟨fixed, covered⟩ := holds.last_step node.2 fun _ => mem
  ⟨⟨node.1, holds.reach holds' covered node.2⟩, holds.child_eq holds' fixed⟩

theorem Above.transfer (holds : ρ.Holds x) (holds' : ρ.Holds x') (mem : h ∈ ρ.labels) (above : Above x h a) :
    Above x' h a := by
  induction above with
  | self => exact .self
  | parent node below ih =>
    obtain ⟨node', same⟩ := node.transfer holds holds' (below.mem_labels holds mem)
    exact .parent node' (same ▸ ih)

theorem Reveals.transfer (holds : ρ.Holds x) (holds' : ρ.Holds x') (mem : subject q ∈ ρ.labels) :
    Reveals x q c → Reveals x' q c :=
  Or.imp_right fun ⟨node, above⟩ =>
    let ⟨node', same⟩ := node.transfer holds holds' (above.mem_labels holds mem)
    ⟨node', same ▸ above.transfer holds holds' mem⟩

/-- Every configuration in the revealed `[ρ]` gives the same answers. -/
theorem answer_eq_of_holds (holds' : (reveal L x).Holds x') (asked : q ∈ L) : answer x' q = answer x q := by
  have holds := holds_reveal L x
  obtain c | ⟨h, θ⟩ := q
  · exact Prod.ext (holds.child_eq holds' (.inl (mem_cells_reveal.2 ⟨_, asked, .inl rfl⟩))) rfl
  · have covered : (reveal L x).Covers h := fun _ => mem_labels_reveal.2 ⟨_, asked, .self⟩
    have same (t : ℕ) : HeightLe x' h t ↔ HeightLe x h t := ⟨holds'.height holds covered, holds.height holds' covered⟩
    simp only [answer, answerWith, same]

/-- It also reveals the same restriction, now and at every earlier time. -/
theorem reveal_eq_of_holds (holds' : (reveal L x).Holds x') (earlier : L' ⊆ L) : reveal L' x' = reveal L' x := by
  have holds := holds_reveal L x
  have mem {q} (asked : q ∈ L') : subject q ∈ (reveal L x).labels := mem_labels_reveal.2 ⟨q, earlier asked, .self⟩
  have cells : (reveal L' x').cells = (reveal L' x).cells := filter_congr fun _ _ => exists_congr fun _ =>
    and_congr_right fun asked => ⟨.transfer holds' holds (mem asked), .transfer holds holds' (mem asked)⟩
  have labels : (reveal L' x').labels = (reveal L' x).labels := filter_congr fun _ _ => exists_congr fun _ =>
    and_congr_right fun asked => ⟨.transfer holds' holds (mem asked), .transfer holds holds' (mem asked)⟩
  have fewer {c} (mem : c ∈ (reveal L' x).cells) : c ∈ (reveal L x).cells :=
    let ⟨q, asked, reveals⟩ := mem_cells_reveal.1 mem
    mem_cells_reveal.2 ⟨q, earlier asked, reveals⟩
  exact Restriction.ext cells labels <| (congrArg (patch · x' W.blank) cells).trans <|
    mix_congr (fun j fixed => holds.value_eq holds' (fixed.imp_left fewer) j.2) _

/-- **The distribution given the history is `P_ρ`:** the configurations that reveal `ρ` are those of `[ρ]`. -/
theorem reveal_eq_iff : reveal L x' = reveal L x ↔ (reveal L x).Holds x' :=
  ⟨fun same => same ▸ holds_reveal L x', fun holds => reveal_eq_of_holds holds (List.Subset.refl L)⟩

end WalkingOut.Oracle.Forest
