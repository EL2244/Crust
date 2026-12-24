import SymmetricActions.Rotation.Pigeonhole

/-! # A rotation that holds one more point still (Lemma 10.6)

The cells are arranged in a square. Inside each row, the pigeonhole principle gives a symmetry that holds `v` still and moves
one of the clusters `u'` to a cluster of that row. Applied once more, to these clusters, it gives a symmetry that moves one of
the clusters `u` to one of them, say `β`. The two supports meet only in `β`, so the commutator is a rotation. This replaces the
three nested rounds of the paper. -/

noncomputable section
namespace SymmetricActions
open Equiv Complexity Formula

section Points
variable {n ζ r w : ℕ}

/-- The cluster lies in the cell. -/
def Fits (β : Cluster n ζ) (V : Finset (Fin n)) : Prop := Function.Injective β ∧ ∀ k, β k ∈ V

instance (β : Cluster n ζ) (V : Finset (Fin n)) : Decidable (Fits β V) := Classical.propDecidable _

/-- Lemma 7.4(b), for clusters. -/
theorem commutator_eq_rotation {u u' β : Cluster n ζ} {θ θ' : Perm (Fin n)} (hu : Apart β u) (hu' : Apart β u') (h : Apart u u')
    (move : ∀ k, θ (u k) = β k) (move' : ∀ k, θ' (u' k) = β k) (meet : ∀ x, (∀ k, β k ≠ x) → θ x = x ∨ θ' x = x) :
    θ⁻¹ * θ'⁻¹ * θ * θ' = rotation β u u' := by
  have out {x} (h : ∀ k, u k ≠ x) := meet (θ x) fun k eq => h k (θ.injective ((move k).trans eq))
  have out' {x} (h : ∀ k, u' k ≠ x) := meet (θ' x) fun k eq => h k (θ'.injective ((move' k).trans eq))
  simp only [θ.injective.eq_iff, θ'.injective.eq_iff] at out out'
  refine Equiv.ext fun x => Perm.inv_eq_iff_eq.2 (Perm.inv_eq_iff_eq.2 (show θ (θ' x) = θ' (θ (rotation β u u' x)) from ?_))
  by_cases hβ : ∃ k, β k = x
  · obtain ⟨k, rfl⟩ := hβ
    rw [rotation_apply_first hu hu', move]
    exact (out' (hu'.symm.ne · k)).resolve_right fun eq => hu'.ne k k (θ'.injective (eq.trans (move' k).symm))
  by_cases hx : ∃ k, u k = x
  · obtain ⟨k, rfl⟩ := hx
    rw [rotation_apply_second hu' h, (meet _ (hu.ne · k)).resolve_left (move k ▸ hu.ne k k),
      (meet _ (hu'.ne · k)).resolve_right (move' k ▸ hu'.ne k k), move, move']
  by_cases hx' : ∃ k, u' k = x
  · obtain ⟨k, rfl⟩ := hx'
    rw [rotation_apply_third hu h, move']
    exact ((out (hu.symm.ne · k)).resolve_left fun eq => hu.ne k k (θ.injective (eq.trans (move k).symm))).symm
  rw [not_exists] at hβ hx hx'
  rw [rotation_apply_of_ne hβ hx hx']
  have := meet x hβ
  have := out hx
  have := out' hx'
  clear out out' meet
  grind only

/-- An imitation of the rotation `(u i, β, u none)` moves `u i` to `β`, and moves no other point of the slot of `β`. -/
theorem Imitates.moves {κ : Type} {place : κ → Fin r × Fin w} {u : Option (Fin r) → Cluster n ζ} {β : κ → Cluster n ζ} {o : κ}
    {θ : Perm (Fin n)} (h : Imitates place (fun o => rotation (u (some (place o).1)) (β o) (u none)) o θ)
    (named : ∀ i j, i ≠ j → Apart (u i) (u j)) (fresh : ∀ i o, Apart (u i) (β o))
    (slots : ∀ o' k l, β o' k = β o l → place o' = place o) :
    (∀ k, θ (u (some (place o).1) k) = β o k) ∧
      ∀ x, (∀ i k, u i k ≠ x) → (∀ k, β o k ≠ x) → (∀ o' k, β o' k = x → place o' = place o) → θ x = x := by
  constructor
  · intro k
    have first := rotation_apply_first (fresh (some (place o).1) o) (named _ none nofun) k
    refine (h _ (fun o' lt => ?_) fun o' ne => ?_).trans first
    · exact rotation_apply_of_ne ((named _ _ (by simpa using lt.ne')).ne · k) ((fresh _ _).symm.ne · k)
        ((named none (some (place o).1) nofun).ne · k)
    · simp only [first]
      exact rotation_apply_of_ne ((fresh _ _).ne · k) (fun l eq => ne (slots _ _ _ eq)) ((fresh _ _).ne · k)
  · intro x hu hβ others
    have other (o') (ne : place o' ≠ place o) : rotation (u (some (place o').1)) (β o') (u none) x = x :=
      rotation_apply_of_ne (hu _) (fun k eq => ne (others o' k eq)) (hu _)
    have own : rotation (u (some (place o).1)) (β o) (u none) x = x := rotation_apply_of_ne (hu _) hβ (hu _)
    exact (h x (fun o' lt => other o' fun eq => (eq ▸ lt).false) fun o' ne => by simpa only [own] using other o' ne).trans own

/-- Two lists of clusters and a square of cells, all disjoint and all inside `F`. -/
structure Square {X : Type} (F : Finset (Fin n)) (u u' : Option (Fin r) → Cluster n ζ) (V : X × X → Finset (Fin n)) : Prop where
  first : ∀ i j, i ≠ j → Apart (u i) (u j)
  second : ∀ i j, i ≠ j → Apart (u' i) (u' j)
  both : ∀ i j, Apart (u i) (u' j)
  outside : ∀ x i k, u i k ∉ V x ∧ u' i k ∉ V x
  cells : ∀ x y p, p ∈ V x → p ∈ V y → x = y
  inside : ∀ p ∉ F, (∀ i k, u i k ≠ p) ∧ (∀ i k, u' i k ≠ p) ∧ ∀ x, p ∉ V x

theorem Square.fresh {X : Type} {F} {u u' : Option (Fin r) → Cluster n ζ} {V : X × X → Finset (Fin n)} {β x}
    (h : Square F u u' V) (fits : Fits β (V x)) (i) : Apart (u i) β ∧ Apart (u' i) β :=
  ⟨⟨(h.both i i).left, fits.1, fun k l eq => (h.outside x i k).1 (eq ▸ fits.2 l)⟩,
    (h.both i i).right, fits.1, fun k l eq => (h.outside x i k).2 (eq ▸ fits.2 l)⟩

end Points

variable {α : Type} {e : α → Tree} {n ζ w : α → ℕ} {r : ℕ}

@[ptime] theorem pdec_fits {β : ∀ a, Cluster (n a) (ζ a)} {V : ∀ a, Finset (Fin (n a))} (hβ : PTime e β) (hV : PTime e V) :
    PDec e fun a => Fits (β a) (V a) :=
  have := hβ.listed
  show PDec e fun a => (∀ k l, β a k = β a l → k = l) ∧ ∀ k, β a k ∈ V a by writable

/-- A level and a slot. -/
abbrev Place (r w : ℕ) : Type := Fin r × Fin (w + 1)

variable {F T : ∀ a, Finset (Fin (n a))} {E : ∀ a, Fin r → Finset (Fin (n a))} {v : ∀ a, Fin (n a)} {Γ : ∀ a, Formula (n a)}
  {u u' : ∀ a, Option (Fin r) → Cluster (n a) (ζ a)} {V : ∀ a, Place r (w a) × Place r (w a) → Finset (Fin (n a))}
  {Φ : ∀ a, Cluster (n a) (ζ a) → Formula (n a)}
  (hn : PTime e n) (hF : PTime e F) (hv : PTime e v) (hΓ : PTime e Γ) (hw : PTime e w) (hu' : PTime e u') (hV : PTime e V)
  (hΦ : PTime e Φ) (hT : Few e T) (many : ∀ a, n a < (w a + 1) ^ r) (square : ∀ a, Square (F a) (u a) (u' a) (V a))
  (offer : ∀ a x, Entails (Γ a) (⋁ β : {β // Fits β (V a x)}, Φ a β.1))
  (second : ∀ a β i, Entails (Φ a β) (arrow (F a) (rotation (u' a (some i)) β (u' a none)) (still (T a))))
include hn hF hv hΓ hw hu' hV hΦ hT many square offer second

/-- In each row `x`, some symmetry `θ` moves some `u' j` to a cluster `β` of the row, and moves only points of `u'` and of the row. -/
theorem exists_row_moves : ∃ R : ∀ a, Finset (Place r (w a) × Cluster (n a) (ζ a) × Fin r × Perm (Fin (n a))), PTime e R ∧
    (∀ a x β j θ, (x, β, j, θ) ∈ R a → (∃ y, Fits β (V a (x, y))) ∧ (∀ k, θ (u' a (some j) k) = β k) ∧
      ∀ p, (∀ i k, u' a i k ≠ p) → (∀ y, p ∉ V a (x, y)) → θ p = p) ∧
    Derives e Γ fun a => ⋀ x, ⋁ o : {o : R a // o.1.1 = x},
      Φ a o.1.1.2.1 ⋏ arrow (F a) o.1.1.2.2.2 (still (insert (v a) (T a))) := by
  have hC := hΦ.listed
  have := hT.ptime
  obtain ⟨Θ, hΘ, imitates, h⟩ := exists_imitation (e := ext e fun a => Place r (w a))
    (κ := fun p => {o : Place r (w p.1) × Cluster (n p.1) (ζ p.1) // Fits o.2 (V p.1 (p.2, o.1))}) (place := fun _ o => o.1.1)
    (g := fun p o => rotation (u' p.1 (some o.1.1.1)) o.1.2 (u' p.1 none)) (Φ := fun p o => Φ p.1 o.1.2) (E := fun p _ => T p.1)
    hn.weaken hF.weaken hv.weaken hΓ.weaken hw.weaken (by writable) (by writable) (by writable)
    (fun p o => mem_inside.2 fun x out => have ⟨_, hu, hV⟩ := (square p.1).inside x out
      rotation_apply_of_ne (hu _) (fun k eq => hV _ (eq ▸ o.2.2 k)) (hu _))
    (fun p y => (offer p.1 (p.2, y)).trans (.cases fun β => .any ⟨⟨(y, β.1), β.2⟩, rfl⟩ .rfl))
    (fun _ => hT.pull _ ptree_ext) (fun _ => monotone_const) (fun _ _ => second ..) fun p => many p.1
  obtain ⟨R, hR, mem⟩ : ∃ R : ∀ a, Finset (Place r (w a) × Cluster (n a) (ζ a) × Fin r × Perm (Fin (n a))), PTime e R ∧
      ∀ a z, z ∈ R a ↔ ∃ x, ∃ o ∈ Θ ⟨a, x⟩, (x, o.1.1.2, o.1.1.1.1, o.2) = z :=
    ⟨fun a => Finset.univ.biUnion fun x => (Θ ⟨a, x⟩).image fun o => (x, o.1.1.2, o.1.1.1.1, o.2),
      .biUnion (by writable) (.image hΘ (by writable)),
      by simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, implies_true]⟩
  refine ⟨R, hR, fun a x β j θ hz => ?_, .all hΓ (by writable) (h.weaken fun p => .cases fun o =>
    .any ⟨⟨_, (mem _ _).2 ⟨p.2, o.1, o.2, rfl⟩⟩, rfl⟩ .rfl)⟩
  obtain ⟨x, ⟨o, θ⟩, ho, ⟨⟩⟩ := (mem _ _).1 hz
  obtain ⟨move, fix⟩ := (imitates _ _ ho).moves (square a).second (fun i o => ((square a).fresh o.2 i).2)
    fun o' k l eq => (Prod.mk.inj ((square a).cells _ _ _ (o'.2.2 k) (eq ▸ o.2.2 l))).2
  exact ⟨⟨_, o.2⟩, move, fun p named row => fix p named (fun k eq => row _ (eq ▸ o.2.2 k))
    fun o' k eq => (row _ (eq ▸ o'.2.2 k)).elim⟩

/-- **The rule `Model.link` has a derivation.** -/
theorem derives_link (hu : PTime e u) (few : ∀ i, Few e (E · i)) (grows : ∀ a, Monotone (E a)) (within : ∀ a i, E a i ⊆ T a)
    (first : ∀ a β i, Entails (Φ a β) (arrow (F a) (rotation (u a (some i)) β (u a none)) (still (E a i)))) :
    Derives e Γ fun a => ⋁ β : {β // ∃ x, Fits β (V a x)}, Φ a β.1 ⋏
      ⋁ i : Fin r × Fin r, arrow (F a) (rotation β.1 (u a (some i.1)) (u' a (some i.2))) (still (insert (v a) (E a i.1))) := by
  have hC := hΦ.listed
  have := hT.ptime
  have hE : PTime e E := .pi_const fun i => (few i).ptime
  obtain ⟨R, hR, rows, h⟩ := exists_row_moves hn hF hv hΓ hw hu' hV hΦ hT many square offer second
  choose fits move fix using fun a (o : R a) => rows a o.1.1 o.1.2.1 o.1.2.2.1 o.1.2.2.2 o.2
  choose y fits using fits
  obtain ⟨Θ, hΘ, imitates, h'⟩ := exists_imitation (κ := fun a => R a) (place := fun _ o => o.1.1)
    (g := fun a o => rotation (u a (some o.1.1.1)) o.1.2.1 (u a none))
    (Φ := fun a o => Φ a o.1.2.1 ⋏ arrow (F a) o.1.2.2.2 (still (insert (v a) (T a))))
    hn hF hv h.target hw (by writable) (by writable) (by writable)
    (fun a o => mem_inside.2 fun x out => have ⟨hu, _, hV⟩ := (square a).inside x out
      rotation_apply_of_ne (hu _) (fun k eq => hV _ (eq ▸ (fits a o).2 k)) (hu _))
    (fun _ x => .at' x) few grows (fun _ _ => Entails.left.trans (first ..)) many
  have row {a} (o : R a) {x y k} (mem : o.1.2.1 k ∈ V a (x, y)) : o.1.1 = x :=
    (Prod.mk.inj ((square a).cells _ _ _ ((fits a o).2 k) mem)).1
  have moves a (z : Θ a) := (imitates a _ z.2).moves (square a).first (fun i o => ((square a).fresh (fits a o) i).1)
    fun o' k l eq => row o' (eq ▸ (fits a _).2 l)
  refine (h.trans h').trans (.any_elim (by writable) (by writable) ?_)
  refine .weaken (.and (.entails fun _ => Entails.left.trans .left) (.commutator (.entails fun _ => .right)
    (.entails fun _ => Entails.left.trans .right) ?_ ?_ fun _ => Finset.insert_subset_insert _ (within ..))) ?_
  · refine fun ⟨a, z⟩ => mem_inside.2 fun x out => ?_
    obtain ⟨hu, -, hV⟩ := (square a).inside x out
    exact (moves a z).2 x hu (fun k eq => hV _ (eq ▸ (fits a _).2 k)) fun o k eq => (hV _ (eq ▸ (fits a o).2 k)).elim
  · exact fun p => mem_inside.2 fun x out => have ⟨_, hu, hV⟩ := (square p.1).inside x out; fix _ _ x hu fun _ => hV _
  · rintro ⟨a, z⟩
    dsimp only
    rw [commutator_eq_rotation ((square a).fresh (fits a z.1.1) _).1.symm ((square a).fresh (fits a z.1.1) _).2.symm
      ((square a).both _ _) (moves a z).1 (move a z.1.1) fun x hx => ?_]
    · exact .any ⟨_, _, fits a z.1.1⟩ (.and .left (.any (z.1.1.1.1.1, z.1.1.1.2.2.1) .right))
    by_cases named : ∃ i k, u' a i k = x
    · obtain ⟨i, k, rfl⟩ := named
      exact .inl ((moves a z).2 _ (fun _ _ => ((square a).both _ _).ne _ _) hx fun o l eq =>
        (((square a).fresh (fits a o) i).2.ne k l eq.symm).elim)
    by_cases own : ∃ y, x ∈ V a (z.1.1.1.1, y)
    · obtain ⟨y, mem⟩ := own
      exact .inl ((moves a z).2 x (fun i k eq => ((square a).outside _ i k).1 (eq ▸ mem)) hx fun o k eq => row o (eq ▸ mem))
    · exact .inr (fix a _ x (fun i k eq => named ⟨i, k, eq⟩) (not_exists.1 own))

end SymmetricActions
