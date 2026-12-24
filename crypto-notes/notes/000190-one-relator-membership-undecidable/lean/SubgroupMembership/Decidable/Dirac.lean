import SubgroupMembership.Background.ArtinGroups

/-!
# Dirac's lemma

Every finite set of vertices of a chordal graph has a simplicial vertex, one whose neighbours in the set form a clique.
-/

namespace SubgroupMembership.Chordal

open Relation
open SimpleGraph (cycleGraph)

variable {V : Type} {Γ : SimpleGraph V} {u x y z : V} {k : ℕ}

/-- The vertices are equal or adjacent. -/
def Near (Γ : SimpleGraph V) (x y : V) : Prop := x = y ∨ Γ.Adj x y

theorem Near.refl (x : V) : Near Γ x x := .inl rfl

theorem Near.symm (h : Near Γ x y) : Near Γ y x := h.imp Eq.symm .symm

/-- An induced cycle is recognized by which of its vertices are near each other. -/
theorem isIndContained_of_near {n : ℕ} (long : 4 ≤ n) (g : ℕ → V)
    (h : ∀ i j, i < j → j < n → (Near Γ (g i) (g j) ↔ j = i + 1 ∨ i = 0 ∧ j + 1 = n)) :
    (cycleGraph n).IsIndContained Γ := by
  have near {i j} (hi : i < n) (hj : j < n) :
      Near Γ (g i) (g j) ↔ i = j ∨ j = i + 1 ∨ i = j + 1 ∨ i = 0 ∧ j + 1 = n ∨ j = 0 ∧ i + 1 = n := by
    rcases lt_trichotomy i j with lt | rfl | lt
    · rw [h i j lt hj]; omega
    · simp [Near.refl]
    · rw [show Near Γ (g i) (g j) ↔ Near Γ (g j) (g i) from ⟨.symm, .symm⟩, h j i lt hi]; omega
  have inj {i j} (hi : i < n) (hj : j < n) (eq : g i = g j) : i = j := by
    have same (l) (hl : l < n) := (eq ▸ near hi hl).symm.trans (near hj hl)
    have := same 0
    have := same i
    have := same (i + 1)
    have := same (j + 1)
    omega
  refine ⟨⟨fun i => g i, fun i j eq => Fin.ext (inj i.2 j.2 eq)⟩, fun {i j} => ?_⟩
  rw [cycle_adj]
  constructor
  · intro adj
    have := (near i.2 j.2).1 (.inr adj)
    have : i.val ≠ j.val := fun eq => adj.ne (congrArg g eq)
    omega
  · exact fun adj => ((near i.2 j.2).2 (by omega)).resolve_left fun eq => adj.1 (inj i.2 j.2 eq)

/-- A walk of `k` steps from `x` to `y` whose inner vertices are not near `u`. -/
def Detour (Γ : SimpleGraph V) (u x y : V) (k : ℕ) : Prop :=
  ∃ f : ℕ → V, f 0 = x ∧ f k = y ∧ (∀ i < k, Near Γ (f i) (f (i + 1))) ∧ ∀ i < k, i ≠ 0 → ¬Near Γ u (f i)

theorem Detour.nil : Detour Γ u x x 0 := ⟨fun _ => x, rfl, rfl, nofun, nofun⟩

theorem Detour.extend (h : Detour Γ u x y k) (far : k ≠ 0 → ¬Near Γ u y) (near : Near Γ y z) :
    Detour Γ u x z (k + 1) := by
  obtain ⟨f, first, last, steps, inner⟩ := h
  exact ⟨fun i => if i ≤ k then f i else z, by simpa, by simp, by grind, by grind⟩

/-- Two neighbours of `u` that are joined by a detour are adjacent: otherwise `u` and a shortest detour would form an
induced cycle. -/
theorem Detour.near (chordal : IsChordal Γ) (h : Detour Γ u x y k) (hx : Near Γ u x) (hy : Near Γ u y) : Near Γ x y := by
  induction k using Nat.strong_induction_on with | _ k ih =>
  obtain ⟨f, rfl, rfl, steps, inner⟩ := h
  by_contra apart
  have no_chord (i d) (le : i + d + 2 ≤ k) : ¬Near Γ (f i) (f (i + d + 2)) := fun chord => by
    refine apart (ih (k - (d + 1)) (by omega) ⟨fun t => f (if t ≤ i then t else t + (d + 1)), by simp,
      congrArg f (by split_ifs <;> omega), fun t ht => ?_, fun t ht pos => inner _ ?_ ?_⟩)
    · dsimp only
      split_ifs
      · exact steps t (by omega)
      · rwa [show t = i by omega, show i + 1 + (d + 1) = i + d + 2 by omega]
      · omega
      · rw [Nat.add_right_comm t 1]; exact steps _ (by omega)
    all_goals split_ifs <;> omega
  have long : 2 ≤ k := by
    rcases k with _ | _ | k
    exacts [(apart (.refl _)).elim, (apart (steps 0 Nat.one_pos)).elim, by omega]
  refine chordal (k + 2) (by omega)
    (isIndContained_of_near (by omega) (fun i => if i ≤ k then f i else u) fun i j lt hj => ?_)
  rw [ite_eq_left (show i ≤ k by omega)]
  split_ifs with le
  · refine ⟨fun near => by_contra fun no => no_chord i (j - i - 2) (by omega) ?_, fun h => ?_⟩
    · rwa [show i + (j - i - 2) + 2 = j by omega]
    · rw [show j = i + 1 by omega]; exact steps i (by omega)
  · refine ⟨fun near => by_contra fun no => inner i (by omega) (by omega) near.symm, fun h => ?_⟩
    rcases show i = 0 ∨ i = k by omega with rfl | rfl
    exacts [hx.symm, hy.symm]

/-- Remove the neighbourhood of `u` from `S`, and let `D` be the component of `w` in what is left. The vertices that
border on `D` form a clique. -/
theorem exists_component (chordal : IsChordal Γ) {S : Finset V} {u w : V} (hw : w ∈ S) (far : ¬Near Γ u w) :
    ∃ D : Set V, w ∈ D ∧ (∀ d ∈ D, ¬Near Γ u d) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ∉ D → y ∉ D → ∀ a ∈ D, ∀ b ∈ D, Near Γ a x → Near Γ b y → Near Γ x y := by
  let Left (a : V) : Prop := a ∈ S ∧ ¬Near Γ u a
  let Edge (a b : V) : Prop := Near Γ a b ∧ Left a ∧ Left b
  have back {d} (h : ReflTransGen Edge w d) : Left d ∧ ReflTransGen Edge d w := by
    induction h with
    | refl => exact ⟨⟨hw, far⟩, .refl⟩
    | tail _ e ih => exact ⟨e.2.2, .head ⟨e.1.symm, e.2.2, e.2.1⟩ ih.2⟩
  have border {x a} (hx : x ∈ S) (out : ¬ReflTransGen Edge w x) (ha : ReflTransGen Edge w a) (near : Near Γ a x) :
      Near Γ u x := by_contra fun no => out (ha.tail ⟨near, (back ha).1, hx, no⟩)
  refine ⟨{d | ReflTransGen Edge w d}, .refl, fun d hd => (back hd).1.2, fun x hx y hy outx outy a ha b hb ax by' => ?_⟩
  have detour {c} (h : ReflTransGen Edge a c) : ∃ k, Detour Γ u x c k := by
    induction h with
    | refl => exact ⟨1, Detour.nil.extend (absurd rfl) ax.symm⟩
    | tail _ e ih => exact ih.elim fun k h => ⟨k + 1, h.extend (fun _ => e.2.1.2) e.1⟩
  obtain ⟨k, h⟩ := detour ((back ha).2.trans hb)
  exact (h.extend (fun _ => (back hb).1.2) by').near chordal (border hx outx ha ax) (border hy outy hb by')

/-- The form of the lemma that suits induction: the simplicial vertex can be found outside any given clique `K`. -/
theorem exists_simplicial_outside (chordal : IsChordal Γ) (S : Finset V) (K : Set V)
    (clique : ∀ x ∈ K, ∀ y ∈ K, Near Γ x y) (proper : ∃ w ∈ S, w ∉ K) :
    ∃ v ∈ S, v ∉ K ∧ ∀ x ∈ S, ∀ y ∈ S, Near Γ v x → Near Γ v y → Near Γ x y := by
  classical
  induction S using Finset.strongInduction generalizing K with | _ S ih =>
  by_cases complete : ∀ x ∈ S, ∀ y ∈ S, Near Γ x y
  · exact proper.imp fun v hv => ⟨hv.1, hv.2, fun x hx y hy _ _ => complete x hx y hy⟩
  -- some vertex is near all of `K` but not near all of `S`
  obtain ⟨u, hu, w, hw, far, covers⟩ : ∃ u ∈ S, ∃ w ∈ S, ¬Near Γ u w ∧ ∀ x ∈ S, x ∈ K → Near Γ u x := by
    by_cases central : ∀ x ∈ S, x ∈ K → ∀ y ∈ S, Near Γ x y
    · simp only [not_forall] at complete
      obtain ⟨u, hu, w, hw, far⟩ := complete
      exact ⟨u, hu, w, hw, far, fun x hx hK => (central x hx hK u hu).symm⟩
    · simp only [not_forall] at central
      obtain ⟨u, hu, hK, w, hw, far⟩ := central
      exact ⟨u, hu, w, hw, far, fun x _ => clique u hK x⟩
  -- pass to the component of `w` together with its border
  obtain ⟨D, hwD, farD, border⟩ := exists_component chordal hw far
  let S' := S.filter fun x => ∃ d ∈ D, Near Γ d x
  have mem {x} : x ∈ S' ↔ x ∈ S ∧ ∃ d ∈ D, Near Γ d x := Finset.mem_filter
  obtain ⟨v, hv, inside, simplicial⟩ := ih S'
    (Finset.filter_ssubset.2 ⟨u, hu, fun ⟨d, hd, near⟩ => farD d hd near.symm⟩) {x | x ∈ S' ∧ x ∉ D}
    (fun x hx y hy =>
      let ⟨xS, a, ha, ax⟩ := mem.1 hx.1
      let ⟨yS, b, hb, by'⟩ := mem.1 hy.1
      border x xS y yS hx.2 hy.2 a ha b hb ax by')
    ⟨w, mem.2 ⟨hw, w, hwD, .refl w⟩, fun h => h.2 hwD⟩
  have hvD : v ∈ D := by_contra fun no => inside ⟨hv, no⟩
  exact ⟨v, (mem.1 hv).1, fun hK => farD v hvD (covers v (mem.1 hv).1 hK), fun x hx y hy vx vy =>
    simplicial x (mem.2 ⟨hx, v, hvD, vx⟩) y (mem.2 ⟨hy, v, hvD, vy⟩) vx vy⟩

/-- **Dirac's lemma.** Some vertex of `S` lies in only one maximal clique `K` of `S`. -/
theorem exists_simplicial (chordal : IsChordal Γ) {S : Finset V} (nonempty : S.Nonempty) :
    ∃ K ⊆ S, Γ.IsClique K ∧ ∃ v ∈ K, ∀ C ⊆ S, Γ.IsClique C → v ∈ C → C ⊆ K := by
  classical
  obtain ⟨v, hv, -, simplicial⟩ := exists_simplicial_outside chordal S ∅ nofun (nonempty.imp fun _ h => ⟨h, id⟩)
  refine ⟨S.filter (Near Γ v), Finset.filter_subset _ _, fun x hx y hy ne => ?_, v, Finset.mem_filter.2 ⟨hv, .refl v⟩,
    fun C sub clique hC x hx => Finset.mem_filter.2 ⟨sub hx, or_iff_not_imp_left.2 (clique hC hx)⟩⟩
  rw [Finset.mem_coe, Finset.mem_filter] at hx hy
  exact (simplicial x hx.1 y hy.1 hx.2 hy.2).resolve_left ne

end SubgroupMembership.Chordal
