import QuantumIdealCipher.Chains.Extensions

/-! # The stages of the closure procedure

The procedure of Definition 10.10 completes long chains until there are none. While it runs, every round entry has a
known point or lies on a cycle that has been completed. So a cycle that is still incomplete has gained at most one entry
at each end of its chain. It follows that every stage is admissible, and that the last is closed. -/

noncomputable section
namespace QuantumIdealCipher.Database
variable {net : Network} {V : Type} [AddCommGroup V] [Module F2 V] {F : Oracle net.roundShape V} {A : Database net V}
  {Z : Cycle F} {R : Set (net.Round V)} {H : Set (net.Cipher V)} {j : Fin net.r}

/-- The cycle has a chain in the database, with at least one entry. -/
structure Anchors (A : Database net V) (Z : Cycle F) : Prop where
  touches : Z.Touches A.space
  nonempty : (A.chain Z).first.val ≠ (A.chain Z).last.val

/-- `R` arises from the round entries of `A` by answering known points and completing chains. -/
structure GrowsTo (A : Database net V) (F : Oracle net.roundShape V) (R : Set (net.Round V)) : Prop where
  admissible : A.Admissible F
  base : A.rounds ⊆ R
  mem : R ⊆ F.entries
  origin : ∀ w ∈ R, (∃ back, (w.point back).In A.space) ∨ ∃ Z ∈ cycles F R, A.Anchors Z ∧ ∃ j, Z.round j = w

/-- The database with the round entries `R` added, and then all long chains completed. -/
@[reducible] def closure (A : Database net V) (F : Oracle net.roundShape V) (R : Set (net.Round V)) : Database net V :=
  A.add (generated F R) ((·.cipher) '' cycles F (generated F R))

theorem le_closure_space {K : Submodule F2 V} (le : K ≤ A.space) : K ≤ (A.closure F R).space := le.trans le_add_space

theorem Admissible.growsTo (h : A.Admissible F) : A.GrowsTo F A.rounds :=
  ⟨h, subset_rfl, h.rounds_mem, fun w hw => .inl ⟨false, (h.rounds_in w hw).point false⟩⟩

theorem Admissible.anchors_of_cipher (h : A.Admissible F) (mem : Z.cipher ∈ A.ciphers) : A.Anchors Z := by
  have := net.bounds
  have hZ := h.touches_of_cipher mem
  have := (h.isChain hZ).cipher mem
  exact ⟨hZ, by omega⟩

namespace GrowsTo

theorem derived (g : A.GrowsTo F R) : Derived F A.space R := fun w hw =>
  (g.origin w hw).imp_right fun ⟨Z, complete, anchors, onCycle⟩ => ⟨Z, ⟨complete, anchors.touches⟩, onCycle⟩

theorem subset_extend (g : A.GrowsTo F R) : R ⊆ (A.extend F).rounds := g.derived.subset g.mem

theorem finite (g : A.GrowsTo F R) : R.Finite :=
  (roundsOf_finite (touching_finite g.admissible.fg)).subset g.subset_extend

/-! ## The two kinds of step (Lemma 10.9) -/

/-- Answering a known point. -/
theorem insert (g : A.GrowsTo F R) {z : Point net.roundShape V} (hz : z.In A.space) :
    A.GrowsTo F (insert (F.entryAt z) R) where
  admissible := g.admissible
  base _ hw := .inr (g.base hw)
  mem := Set.insert_subset (F.entryAt_mem z) g.mem
  origin := by
    rintro w (rfl | hw)
    · exact .inl ⟨z.back, by rwa [F.entryAt_matches z]⟩
    · exact (g.origin w hw).imp_right fun ⟨Z, complete, rest⟩ => ⟨Z, fun j => .inr (complete j), rest⟩

/-- Completing some chains. -/
theorem union (g : A.GrowsTo F R) {𝒵 : Set (Cycle F)} (anchors : ∀ Z ∈ 𝒵, A.Anchors Z) :
    A.GrowsTo F (R ∪ roundsOf 𝒵) where
  admissible := g.admissible
  base _ hw := .inl (g.base hw)
  mem := Set.union_subset g.mem (roundsOf_subset.2 fun Z _ => Z.round_mem)
  origin := by
    rintro w (hw | ⟨Z, hZ, onCycle⟩)
    · exact (g.origin w hw).imp_right fun ⟨Z, complete, rest⟩ => ⟨Z, fun j => .inl (complete j), rest⟩
    · exact .inr ⟨Z, fun j => .inr ⟨Z, hZ, j, rfl⟩, anchors Z hZ, onCycle⟩

/-! ## What the stages look like -/

/-- An entry that is not next to the chain appears only when the chain is completed. -/
theorem complete_of_far (g : A.GrowsTo F R) (hZ : Z.Touches A.space) (mem : Z.round j ∈ R)
    (far : ¬ (A.chain Z).NearRound j) : Z ∈ cycles F R ∧ A.Anchors Z := by
  obtain ⟨back, point⟩ | ⟨Z', complete, anchors, j', same⟩ := g.origin _ mem
  · exact (far (g.admissible.near_of_point hZ point)).elim
  · obtain rfl := Cycle.position_eq same
    obtain rfl : Z' = Z := g.admissible.interior_private hZ anchors.touches far same
    exact ⟨complete, anchors⟩

theorem near_of_incomplete (g : A.GrowsTo F R) (hZ : Z.Touches A.space) (incomplete : Z ∉ cycles F R)
    (mem : Z.round j ∈ R) : (A.chain Z).NearRound j :=
  by_contra fun far => incomplete (g.complete_of_far hZ mem far).1

/-- A window has grown from a chain with an entry, since a lone vertex gains only the two entries beside it. -/
theorem anchors_of_window (g : A.GrowsTo F R) (window : Z.HasWindow R) : A.Anchors Z := by
  have := net.bounds
  have hZ := g.admissible.touches_of_window (window.mono g.subset_extend)
  obtain ⟨s, window⟩ := window
  refine ⟨hZ, fun empty => ?_⟩
  have beside (j) (lt : j < net.r) (inside : net.InWindow s j) : j = (A.chain Z).first ∨ j + 1 = (A.chain Z).first := by
    have : (A.chain Z).NearRound j :=
      by_contra fun far => (g.complete_of_far hZ (window ⟨j, lt⟩ inside) far).2.nonempty empty
    omega
  have := beside s s.2 (by omega)
  by_cases fits : s + 2 < net.r
  · have := beside (s + 2) fits (by omega)
    omega
  · have := beside 0 (by omega) (by omega)
    omega

theorem anchors (g : A.GrowsTo F R) (complete : Z ∈ cycles F R) : A.Anchors Z :=
  g.anchors_of_window (hasWindow_of_mem_cycles complete)

/-- The procedure can be run to its end. -/
protected theorem generated (g : A.GrowsTo F R) : A.GrowsTo F (generated F R) := by
  let 𝒵 := {Z ∈ cycles F (generated F R) | A.Anchors Z}
  have next : A.GrowsTo F (R ∪ roundsOf 𝒵) := g.union fun _ hZ => hZ.2
  have inside : R ∪ roundsOf 𝒵 ⊆ generated F R := Set.union_subset subset_generated (roundsOf_subset.2 fun _ hZ => hZ.1)
  have saturated : Saturated F (R ∪ roundsOf 𝒵) := fun Z window j =>
    .inr ⟨Z, ⟨saturated_generated Z (window.mono inside), next.anchors_of_window window⟩, j, rfl⟩
  rwa [Set.Subset.antisymm inside (generated_subset Set.subset_union_left saturated)] at next

/-- Once the long chains of `A` itself are complete, no incomplete cycle has more than five entries (for Even–Mansour,
four). -/
theorem wholeOrShort (g : A.GrowsTo F R) (old : ∀ Z : Cycle F, Z.HasWindow A.rounds → Z ∈ cycles F R) (Z : Cycle F) :
    Z.WholeOrShort R := by
  have := net.bounds
  refine or_iff_not_imp_left.2 fun incomplete => ?_
  by_cases hZ : Z.Touches A.space
  · have short := Arc.short_of_no_window (g.admissible.isChain hZ).round (mt (old Z) incomplete)
    obtain ⟨α, prolongs⟩ := (A.chain Z).exists_prolonged
    refine ⟨α, by omega, fun j mem => ?_⟩
    have near := g.near_of_incomplete hZ incomplete mem
    omega
  · obtain complete | ⟨α, short, within⟩ := g.admissible.closed_extend.tame Z
    · exact (hZ (cipher_mem_extend.1 complete.cipher)).elim
    · exact ⟨α, short, fun j mem => within.round j (g.subset_extend mem)⟩

theorem admissible_add (g : A.GrowsTo F R) (old : ∀ Z : Cycle F, Z.HasWindow A.rounds → Z ∈ cycles F R)
    (asked : Asked F (A.space ⊔ spanOf R) H) : (A.add R H).Admissible F :=
  ⟨g.admissible.toPresents.add g.base g.mem g.derived asked, fun Z _ => g.wholeOrShort old Z⟩

/-- The closure procedure ends in a closed presentation. -/
theorem closed_add (g : A.GrowsTo F R) (saturated : Saturated F R) : (A.add R ((·.cipher) '' cycles F R)).Closed F := by
  have asked : Asked F (A.space ⊔ spanOf R) ((·.cipher) '' cycles F R) := by
    rintro _ ⟨Z, complete, rfl⟩
    have known : Z.In (A.space ⊔ spanOf R) := Cycle.in_of_rounds fun j => (in_spanOf (complete j)).mono le_sup_right
    exact ⟨Z.cipher_mem, false, known.cipher.point false⟩
  exact {
    toAdmissible := g.admissible_add (fun Z window => saturated Z (window.mono g.base)) asked
    saturated
    cipher Z complete := .inr ⟨Z, complete, rfl⟩ }

theorem closed_closure (g : A.GrowsTo F R) : (A.closure F R).Closed F := g.generated.closed_add saturated_generated

end GrowsTo
end QuantumIdealCipher.Database
