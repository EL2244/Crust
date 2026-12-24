import SubgroupMembership.Decidable.Extension

/-!
# Saturating a finite drawing

Within a clique, the labels of the arrows that are forced between two points form a coset of a lattice. The algorithm
keeps points that span each of these cosets. In every round it reverses arrows, composes arrows, and passes each coset on
to the other cliques by intersecting it with their coordinates. It adds no points to the drawing, so there are finitely
many cosets, and they must stop growing.
-/

noncomputable section

namespace SubgroupMembership.Chordal

open Classical Complexity

variable {V Q : Type}

variable (V Q) in
/-- A finite drawing on the points `Q`, with vectors as labels. -/
abbrev Arrows : Type := List (Q × (V → ℤ) × Q)

variable {Γ : SimpleGraph V} {R : Q → (V → ℤ) → Q → Prop} {D D' : Arrows V Q} {C : Finset V} {p q : Q} {x : V → ℤ}

/-- Every arrow of the list is an arrow of `R`. -/
def Contains (R : Q → (V → ℤ) → Q → Prop) (D : Arrows V Q) : Prop := ∀ e ∈ D, R e.1 e.2.1 e.2.2

/-- Saturating the drawing forces the points `p` and `q` to coincide. -/
def Identifies (Γ : SimpleGraph V) (D : Arrows V Q) (p q : Q) : Prop :=
  ∀ R, IsSaturated Γ R → (∀ r, R r 0 r) → Contains R D → R p 0 q

/-- The labels in `ℤ^C` of the arrows from `p` to `q`. -/
def labels (D : Arrows V Q) (C : Finset V) (p q : Q) : List (V → ℤ) :=
  (D.filter fun e => e.1 = p ∧ e.2.2 = q ∧ Supported C e.2.1).map fun e => e.2.1

theorem mem_labels : x ∈ labels D C p q ↔ (p, x, q) ∈ D ∧ Supported C x := by
  simp only [labels, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨by rintro ⟨e, ⟨mem, rfl, rfl, h⟩, rfl⟩; exact ⟨mem, h⟩, fun h => ⟨_, ⟨h.1, rfl, rfl, h.2⟩, rfl⟩⟩

/-- With some labels in a clique, a saturated drawing has all that they span. -/
theorem IsSaturated.of_spans (sat : IsSaturated Γ R) (contains : Contains R D) (clique : Γ.IsClique C)
    (h : Spans (labels D C p q) x) : R p x q := by
  have within {x} (h : Spans (labels D C p q) x) := h.supported fun s hs => (mem_labels.1 hs).2
  induction h using affineSpan_induction' with
  | mem _ h => exact contains _ (mem_labels.1 h).1
  | smul_vsub_vadd c x hx y hy z hz ix iy iz =>
    -- go out along one arrow and back along another, as often as `c` says
    have detour {x y} (hx : Supported C x) (hy : Supported C y) (ix : R p x q) (iy : R p y q) {z} (hz : Supported C z) :
        R p z q → R p (x - y + z) q := sat.trans clique (hx.sub hy) hz (sat.trans clique hx hy.neg ix (sat.symm iy))
    have stays (c : ℤ) := (((within hx).sub (within hy)).smul c).add (within hz)
    rw [vsub_eq_sub, vadd_eq_add]
    induction c using Int.induction_on with
    | zero => simpa using iz
    | succ c ih => convert detour (within hx) (within hy) ix iy (stays _) ih using 1; module
    | pred c ih => convert detour (within hy) (within hx) iy ix (stays _) ih using 1; module

/-- A loop with the label `0` can be added at every point. -/
theorem IsSaturated.add_loops (sat : IsSaturated Γ R) : IsSaturated Γ fun p x q => p = q ∧ x = 0 ∨ R p x q where
  symm := Or.imp (fun h => ⟨h.1.symm, neg_eq_zero.2 h.2⟩) sat.symm
  trans clique hx hy := by
    rintro (⟨rfl, rfl⟩ | first) second
    · simpa using second
    rcases second with ⟨rfl, rfl⟩ | second
    · exact .inr (by simpa using first)
    · exact .inr (sat.trans clique hx hy first second)

/-! ## One round -/

/-- What one round of the algorithm achieves in passing from `D` to `D'`. -/
structure IsRound (Γ : SimpleGraph V) (D D' : Arrows V Q) : Prop where
  keeps : D ⊆ D'
  reverses {p q : Q} {x : V → ℤ} : (p, x, q) ∈ D → (q, -x, p) ∈ D'
  composes {C : Finset V} {p q r : Q} {x y : V → ℤ} :
    Γ.IsClique C → x ∈ labels D C p q → y ∈ labels D C q r → (p, x + y, r) ∈ D'
  restricts {C C' : Finset V} {p q : Q} {x : V → ℤ} :
    Γ.IsClique C → Spans (labels D C p q) x → Supported C' x → Spans (labels D' C' p q) x
  forced {R : Q → (V → ℤ) → Q → Prop} : IsSaturated Γ R → Contains R D → Contains R D'

/-- The arrow is nothing new: in every coordinate subspace that contains its label, the present labels span it. -/
def Known (D : Arrows V Q) (p : Q) (x : V → ℤ) (q : Q) : Prop := ∀ C, Supported C x → Spans (labels D C p q) x

/-- When a round finds nothing new, the known arrows are saturated. -/
theorem IsRound.isSaturated (round : IsRound Γ D D') (stable : Contains (Known D) D') : IsSaturated Γ (Known D) where
  symm h C hC := (h C (by simpa using hC.neg)).map (-·) fun s hs =>
    stable _ (round.reverses (mem_labels.1 hs).1) C (mem_labels.1 hs).2.neg
  trans {C p x q y r} clique hx hy first second C' hC' := by
    have sum : Spans (labels D C p r) (x + y) := (first C hx).map (· + y) fun s hs => (second C hy).map (s + ·) fun t ht =>
      stable _ (round.composes clique hs ht) C ((mem_labels.1 hs).2.add (mem_labels.1 ht).2)
    exact (round.restricts clique sum hC').trans fun s hs => stable _ (mem_labels.1 hs).1 C' (mem_labels.1 hs).2

variable [Fintype V]

/-- Sooner or later a round finds nothing new. -/
theorem exists_last_round (D : ℕ → Arrows V Q) (round : ∀ t, IsRound Γ (D t) (D (t + 1))) :
    ∃ t, Contains (Known (D t)) (D (t + 1)) := by
  have grows {C p q i j} (le : i ≤ j) : labels (D i) C p q ⊆ labels (D j) C p q := by
    induction le with
    | refl => exact List.Subset.refl _
    | step _ ih => exact fun x h => mem_labels.2 ((mem_labels.1 (ih h)).imp_left ((round _).keeps ·))
  obtain ⟨P, ends⟩ : ∃ P : Finset Q, ∀ t, Contains (fun p _ q => p ∈ P ∧ q ∈ P) (D t) := by
    refine ⟨(D 0).toFinset.biUnion fun e => {e.1, e.2.2}, fun t => ?_⟩
    induction t with
    | zero => intro e he; constructor <;> exact Finset.mem_biUnion.2 ⟨e, List.mem_toFinset.2 he, by simp⟩
    | succ t ih => exact (round t).forced ⟨And.symm, fun _ _ _ h h' => ⟨h.1, h'.2⟩⟩ ih
  choose last spans using fun s : Finset V × Q × Q => exists_stable (fun t => labels (D t) s.1 s.2.1 s.2.2) grows
  refine ⟨(Finset.univ ×ˢ P ×ˢ P).sup last, fun ⟨p, x, q⟩ mem C hC => ?_⟩
  exact (spans (C, p, q) _ x (mem_labels.2 ⟨mem, hC⟩)).trans fun s hs =>
    .mem (grows (Finset.le_sup (by simpa using ends _ _ mem)) hs)

/-! ## The algorithm -/

variable [Coded V] [Coded Q] (Γ)

theorem exists_round : ∃ round : Arrows V Q → Arrows V Q, TuringComputable round ∧ ∀ D, IsRound Γ D (round D) := by
  obtain ⟨restrict, _, spec⟩ := exists_restrict (V := V)
  have := isDecidable_mem (V := V)
  obtain ⟨cliques, mem_cliques⟩ : ∃ l : List (Finset V), ∀ C, C ∈ l ↔ Γ.IsClique C :=
    ⟨(allOf (Finset V)).filter fun C => Γ.IsClique C, by simp⟩
  let reversed (D : Arrows V Q) : Arrows V Q := D.map fun e => (e.2.2, fun v => -e.2.1 v, e.1)
  let composed (D : Arrows V Q) : Arrows V Q := cliques.flatMap fun C => D.flatMap fun e =>
    (D.filter fun e' => e.2.2 = e'.1 ∧ Supported C e.2.1 ∧ Supported C e'.2.1).map fun e' =>
      (e.1, fun v => e.2.1 v + e'.2.1 v, e'.2.2)
  let restricted (D : Arrows V Q) : Arrows V Q := cliques.flatMap fun C => (allOf (Finset V)).flatMap fun C' =>
    D.flatMap fun e => (restrict (C', labels D C e.1 e.2.2)).map fun x => (e.1, x, e.2.2)
  refine ⟨fun D => D ++ (reversed D ++ (composed D ++ restricted D)),
    by unfold reversed composed restricted labels Supported; computable, fun D => ?_⟩
  beta_reduce
  generalize eq : D ++ (reversed D ++ (composed D ++ restricted D)) = D'
  have mem (a) := (congrArg (a ∈ ·) eq).to_iff
  simp only [reversed, composed, restricted, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
    decide_eq_true_eq, mem_cliques, mem_allOf, true_and] at mem
  refine ⟨fun a h => (mem a).1 (.inl h), fun h => (mem _).1 (.inr (.inl ⟨_, h, rfl⟩)), fun clique hx hy => ?_,
    fun {C C' p q x} clique h hC' => ?_, fun sat contains a ha => ?_⟩
  · rw [mem_labels] at hx hy
    exact (mem _).1 (.inr (.inr (.inl ⟨_, clique, _, hx.1, _, ⟨hy.1, rfl, hx.2, hy.2⟩, rfl⟩)))
  · obtain ⟨y, hy⟩ := h.exists_mem
    exact ((spec C' _ x).2 ⟨h, hC'⟩).trans fun s hs => .mem <| mem_labels.2
      ⟨(mem _).1 (.inr (.inr (.inr ⟨C, clique, C', _, (mem_labels.1 hy).1, s, hs, rfl⟩))), ((spec ..).1 (.mem hs)).2⟩
  · rcases (mem a).2 ha with old | ⟨e, he, rfl⟩ | ⟨C, clique, e, he, e', ⟨he', meet, hx, hy⟩, rfl⟩ |
      ⟨C, clique, C', e, -, x, hx, rfl⟩
    · exact contains a old
    · exact sat.symm (contains e he)
    · exact sat.trans clique hx hy (contains e he) (meet ▸ contains e' he')
    · exact sat.of_spans contains clique ((spec ..).1 (.mem hx)).1

/-- **It is decidable whether saturation identifies two points.** -/
theorem isDecidable_identifies : IsDecidable {s : Arrows V Q × Q × Q | Identifies Γ s.1 s.2.1 s.2.2} := by
  obtain ⟨round, _, spec⟩ := exists_round (Q := Q) Γ
  have rounds (D : Arrows V Q) (t : ℕ) : IsRound Γ (round^[t] D) (round^[t + 1] D) :=
    (Function.iterate_succ_apply' round t D).symm ▸ spec _
  have ends (D : Arrows V Q) := exists_last_round (round^[·] D) (rounds D)
  have := isDecidable_mem (V := V)
  have := isDecidable_spans (V := V)
  obtain ⟨last, _, stable⟩ : ∃ last : Arrows V Q → ℕ, TuringComputable last ∧
      ∀ D, Contains (Known (round^[last D] D)) (round^[last D + 1] D) :=
    IsDecidable.exists_computable (q := fun D t => Contains (Known (round^[t] D)) (round^[t + 1] D))
      (by unfold Contains Known labels Supported; computable) ends
  refine IsDecidable.congr (A := {s | s.2.1 = s.2.2 ∨ Spans (labels (round^[last s.1] s.1) ∅ s.2.1 s.2.2) 0})
    (by unfold labels Supported; computable) fun ⟨D, p, q⟩ => ⟨fun h => ?_, ?_⟩
  · have kept (t : ℕ) : D ⊆ round^[t] D :=
      t.rec (List.Subset.refl D) fun t ih => List.Subset.trans ih (rounds D t).keeps
    exact (h _ ((rounds D _).isSaturated (stable D)).add_loops (fun _ => .inl ⟨rfl, rfl⟩)
      fun e he => .inr fun C hC => .mem (mem_labels.2 ⟨kept _ he, hC⟩)).imp And.left (· ∅ .zero)
  · rintro (eq | spans) R sat refl contains
    · exact eq ▸ refl _
    · have forced (t : ℕ) : Contains R (round^[t] D) := t.rec contains fun t => (rounds D t).forced sat
      exact sat.of_spans (forced _) (by simp) spans

end SubgroupMembership.Chordal
