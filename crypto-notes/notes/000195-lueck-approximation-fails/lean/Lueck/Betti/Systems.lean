import Lueck.Betti.Counting
import Lueck.Nullity.Basic
import Shared.Algebra.Groups.FreeGroup

/-!
# Breaking a matrix into short equations

A row of the matrix has many terms, with coefficients, and translates the unknowns by long words. We give every linear
form in finitely many translates of the unknowns a name, and treat the names as new unknowns. The equations then say
only that names add up, that a name vanishes, or that one name is the translate of another by a single generator. Over
the prime field there are finitely many names, and an additive function of them is linear.
-/

noncomputable section

open Module

namespace Lueck

/-- A system of short equations over the free group on `S`. Each equation says that the alternating sum of three terms
is zero. A term is a name, translated by at most one letter. -/
structure System (S : Type) where
  Name : Type
  Equation : Type
  [finite_name : Finite Name]
  [fintype : Fintype Equation]
  name : Equation → Fin 3 → Name
  letter : Equation → Fin 3 → Option S

attribute [instance] System.finite_name System.fintype

variable {S : Type}

/-- A word of at most one letter. -/
@[simp] def word : Option S → FreeGroup S
  | none => 1
  | some s => .of s

/-- The terms of the equations on the cover with sheets `Q`. The solutions there are `cocycles k (A.terms φ)`. -/
def System.terms (A : System S) {Q : Type} [Group Q] (φ : FreeGroup S →* Q) (x : Q × A.Equation) (i : Fin 3) :
    Q × A.Name := (x.1 * φ (word (A.letter x.2 i)), A.name x.2 i)

/-- The word can be reached from 1 by adding and deleting letters on the left, without leaving `Ω`. -/
inductive ReachedIn (Ω : Finset (FreeGroup S)) : FreeGroup S → Prop
  | one : ReachedIn Ω 1
  | add {s ω} : ω ∈ Ω → .of s * ω ∈ Ω → ReachedIn Ω ω → ReachedIn Ω (.of s * ω)
  | delete {s ω} : ω ∈ Ω → .of s * ω ∈ Ω → ReachedIn Ω (.of s * ω) → ReachedIn Ω ω

/-- Every finite subset of a free group lies in a finite connected one, which consists of the suffixes of its words. -/
theorem exists_connected (T : Finset (FreeGroup S)) : ∃ Ω, 1 ∈ Ω ∧ T ⊆ Ω ∧ ∀ ω ∈ Ω, ReachedIn Ω ω := by
  classical
  let Ω := (insert 1 T).biUnion fun g => g.toWord.tails.toFinset.image FreeGroup.mk
  have mem {ω} : ω ∈ Ω ↔ ∃ g ∈ insert 1 T, ∃ w, w <:+ g.toWord ∧ FreeGroup.mk w = ω := by
    simp only [Ω, Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset, List.mem_tails]
  have contains : insert 1 T ⊆ Ω := fun g hg => mem.2 ⟨g, hg, _, List.suffix_refl _, FreeGroup.mk_toWord⟩
  refine ⟨Ω, contains (Finset.mem_insert_self _ _), (Finset.subset_insert _ _).trans contains, fun ω hω => ?_⟩
  obtain ⟨g, hg, w, suffix, rfl⟩ := mem.1 hω
  induction w with
  | nil => exact .one
  | cons l w ih =>
    have shorter := (List.suffix_cons l w).trans suffix
    have hw := mem.2 ⟨g, hg, w, shorter, rfl⟩
    obtain ⟨s, _ | _⟩ := l
    · have back : .of s * FreeGroup.mk ((s, false) :: w) = FreeGroup.mk w := FreeGroup.mk_cancel [] w s true
      exact .delete hω (back ▸ hw) (back ▸ ih shorter hw)
    · exact .add (s := s) hw hω (ih shorter hw)

/-- Every matrix over the group algebra of a free group over `Fₚ` has, on every cover, as many independent solutions
as one system of short equations. -/
theorem exists_system {p : ℕ} [Fact p.Prime] [Fintype S] {I J : Type} [Fintype I] [Fintype J]
    (M : Matrix I J (MonoidAlgebra (ZMod p) (FreeGroup S))) :
    ∃ A : System S, Nonempty A.Equation ∧ ∀ (N : Subgroup (FreeGroup S)) [N.Normal],
      finrank (ZMod p) (cocycles (ZMod p) (A.terms (QuotientGroup.mk' N))) = nullity M N := by
  classical
  obtain ⟨Ω, one_mem, contains, connected⟩ :=
    exists_connected (Finset.univ.biUnion fun z : I × J => (M z.1 z.2).coeff.support)
  -- A name is a linear form in the translates `ω fⱼ` of the unknowns, for `ω` in `Ω`.
  let Name := J × Ω → ZMod p
  let row (i : I) : Name := fun z => (M i z.1).coeff z.2
  let unit (j : J) (ω : Ω) : Name := Pi.single (j, ω) 1
  let A : System S :=
    { Name, Equation := Name × Name ⊕ I ⊕ J × {z : S × Ω // .of z.1 * z.2.val ∈ Ω}
      name := Sum.elim (fun (v, w) => ![v, v + w, w]) <| Sum.elim (fun i => ![row i, 0, 0])
        fun (j, z) => ![unit j z.1.2, unit j ⟨_, z.2⟩, 0]
      letter := Sum.elim (fun _ _ => none) <| Sum.elim (fun _ _ => none) fun (_, z) => ![some z.1.1, none, none] }
  refine ⟨A, ⟨.inl 0⟩, fun N _ => ?_⟩
  let Z : Submodule (ZMod p) ((FreeGroup S ⧸ N) × Name → ZMod p) := cocycles _ (A.terms (QuotientGroup.mk' N))
  have short {Φ} : Φ ∈ Z ↔ ∀ g, (∀ v w, Φ (g, v) + Φ (g, w) = Φ (g, v + w)) ∧ (∀ i, Φ (g, row i) = 0) ∧
      ∀ j (s : S) ω h h', Φ (g * FreeGroup.of s, unit j ⟨ω, h⟩) + Φ (g, 0) = Φ (g, unit j ⟨.of s * ω, h'⟩) :=
    mem_cocycles_three.trans (by simp [A, System.terms])
  let value (f : J → FreeGroup S ⧸ N → ZMod p) (x : (FreeGroup S ⧸ N) × Name) := x.2 ⬝ᵥ fun z => f z.1 (x.1 * z.2.val)
  have value_unit (f g j ω) : value f (g, unit j ω) = f j (g * ω.val) := by simp [value, unit]
  have equations {f} : f ∈ kernel M N ↔ ∀ i g, value f (g, row i) = 0 := by
    refine mem_kernel.trans (forall₂_congr fun i g => Eq.congr_left (.trans ?_ (Fintype.sum_prod_type _).symm))
    exact Finset.sum_congr rfl fun j _ =>
      (pair_eq_sum (fun γ h => contains (Finset.mem_biUnion.2 ⟨(i, j), Finset.mem_univ _, h⟩)) _).trans
        (Finset.sum_coe_sort Ω _).symm
  let name : kernel M N →ₗ[ZMod p] Z :=
    { toFun f := ⟨value f, short.2 fun g => ⟨fun _ _ => (add_dotProduct ..).symm, fun i => equations.1 f.2 i g,
        by simp only [value_unit]; simp [value, mul_assoc]⟩⟩
      map_add' _ _ := Subtype.ext (funext fun x => dotProduct_add x.2 _ _)
      map_smul' a _ := Subtype.ext (funext fun x => dotProduct_smul a x.2 _) }
  refine (LinearEquiv.ofBijective name ⟨fun f f' h => ?_, fun ⟨Φ, hΦ⟩ => ?_⟩).finrank_eq.symm
  · have h : value f = value f' := congrArg Subtype.val h
    exact Subtype.ext (funext₂ fun j g => by simpa [value_unit] using congrFun h (g, unit j ⟨1, one_mem⟩))
  -- Conversely, a solution of the short equations is determined by its values on the names of the unknowns.
  choose additive vanishes link using short.1 hΦ
  let form (g) : Name →ₗ[ZMod p] ZMod p :=
    (AddMonoidHom.mk' (fun v => Φ (g, v)) fun v w => (additive g v w).symm).toZModLinearMap p
  simp only [show ∀ g, Φ (g, 0) = 0 from fun g => map_zero (form g), add_zero] at link
  let f (j g) := Φ (g, unit j ⟨1, one_mem⟩)
  have translates (j ω) (reached : ReachedIn Ω ω) : ∀ h g, Φ (g, unit j ⟨ω, h⟩) = f j (g * ω) := by
    induction reached with
    | one => simp [f]
    | add h h' _ ih => exact fun _ g => by rw [← link _ _ _ _ h, ih]; simp [mul_assoc]
    | @delete s ω h h' _ ih =>
      exact fun _ g => by rw [← inv_mul_cancel_right g (FreeGroup.of s), link _ _ _ _ _ h', ih]; simp [mul_assoc]
  have same : value f = Φ := funext fun (g, v) => by
    refine .trans ?_ (congrArg (form g) (pi_eq_sum_univ' v)).symm
    simp only [map_sum, map_smul]
    exact Finset.sum_congr rfl fun z _ => congrArg _ (translates z.1 z.2 (connected _ z.2.2) z.2.2 g).symm
  exact ⟨⟨f, equations.2 fun i g => same ▸ vanishes g i⟩, Subtype.ext same⟩

end Lueck
