import ThreeXors.IndependentFactors.ShallowCircuit.ProgramsCarryingTables
import ThreeXors.ThinTables.Tables.ScalingAndMixing

/-! # Affine forms in the wires

Definition 16.15 and Lemmas 16.16 and 16.18. A reduction does not know the hidden bits, but it can write expressions
that are affine in unknown wires, with known tables as coefficients (`Form`). One of them indicates that two hidden bits
have given values (`Form.ind`). What is attached to the indicators of the opposite values reaches the coefficients of
the input wires through a bijection, the change of origin (`center`), and so can mask them. -/

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.Keys

open Classical

variable {X V W W' : Type}

/-- An affine form in the wires `W` (Definition 16.15), with tables as coefficients. The constant term is at `none`. -/
abbrev Form (X W : Type) : Type := Option W → Table X

namespace Form

/-- Evaluation of a form at given values of the wires. -/
def eval [Fintype W] (val : W → Table X) : Form X W →ₗ[Table X] Table X where
  toFun f := f none + ∑ u, f (some u) * val u
  map_add' f g := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring
  map_smul' a f := by simp [mul_add, Finset.mul_sum, mul_assoc]

/-- The form [u] of a single wire, or the constant form [1] for `none`. -/
noncomputable def unit (u : Option W) : Form X W := Pi.single u 1

/-- The same form with its wires renamed by `ι`. -/
noncomputable def lift [Fintype W] (ι : W → W') : Form X W →ₗ[Table X] Form X W' where
  toFun f := ∑ u, f u • unit (u.map ι)
  map_add' f g := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a f := by simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul, RingHom.id_apply]

/-- The indicator χ of Definition 16.15: a form in the input wires whose value is 1 exactly if the two hidden bits of
`p` have the values `b`. -/
noncomputable def ind (p : V × V) (b : F2 × F2) : Form X (V × V) :=
  unit (some p) + (b.2 + 1) • unit (some (p.1, p.1)) + (b.1 + 1) • unit (some (p.2, p.2)) +
    ((b.1 + 1) * (b.2 + 1)) • unit none

theorem unit_apply (u u' : Option W) [Decidable (u' = u)] : (unit u : Form X W) u' = if u' = u then 1 else 0 := by
  simp only [unit, Pi.single_apply]
  congr

section
variable [Fintype W] [Fintype W'] {val : W → Table X} {val' : W' → Table X}

omit [Fintype W'] in
theorem eval_apply (f : Form X W) : eval val f = f none + ∑ u, f (some u) * val u := rfl

@[simp] theorem eval_unit_none : eval val (unit none) = 1 := by
  simp [eval_apply, unit_apply]

@[simp] theorem eval_unit_some (u : W) : eval val (unit (some u)) = val u := by
  simp [eval_apply, unit_apply]

theorem eval_lift (ι : W → W') (f : Form X W) : eval val' (lift ι f) = eval (val' ∘ ι) f := by
  simp [lift, eval_apply f]

omit [Fintype W'] in
/-- An injective renaming keeps the coefficients. -/
theorem lift_apply {ι : W → W'} (h : Function.Injective ι) (f : Form X W) (u : Option W) :
    lift ι f (u.map ι) = f u := by
  simp [lift, unit_apply, (Option.map_injective h).eq_iff, -Fintype.sum_option]

omit [Fintype W'] in
/-- A renamed form does not read the wires outside the range of the renaming. -/
theorem lift_apply_of_notMem {ι : W → W'} (f : Form X W) {u : W'} (h : u ∉ Set.range ι) : lift ι f (some u) = 0 := by
  have ne (v : W) : u ≠ ι v := fun e => h ⟨v, e.symm⟩
  simp [lift, unit_apply, ne]

end

/-- Every coefficient of an indicator form is a constant table. -/
theorem exists_ind_eq (p : V × V) (b : F2 × F2) (u : Option (V × V)) : ∃ a : F2, (ind p b : Form X _) u = a • 1 := by
  have unit_mem (u') : (unit u' : Form X _) u ∈ (1 : Sub X) := by
    rw [unit_apply]
    split_ifs
    exacts [Submodule.one_le.1 le_rfl, zero_mem _]
  have mem : (ind p b : Form X _) u ∈ (1 : Sub X) :=
    add_mem (add_mem (add_mem (unit_mem _) (Submodule.smul_mem _ _ (unit_mem _)))
      (Submodule.smul_mem _ _ (unit_mem _))) (Submodule.smul_mem _ _ (unit_mem _))
  simpa only [Submodule.mem_one, Algebra.algebraMap_eq_smul_one, eq_comm] using mem

end Form

/-- The active value of the pair `p`: the values of its two hidden bits. -/
def liveAt (c : V → F2) (p : V × V) : F2 × F2 := (c p.1, c p.2)

/-- The opposite value of the pair `p`: both hidden bits flipped. -/
def oppositeAt (c : V → F2) (p : V × V) : F2 × F2 := (c p.1 + 1, c p.2 + 1)

/-- The value of an input wire: the product of its two hidden bits, as a constant table. -/
def inputValue (c : V → F2) (p : V × V) : Table X := fun _ => c p.1 * c p.2

variable [Fintype V]

/-- Lemma 16.16(a): the indicator is 1 at the active value and 0 at the others. -/
theorem Form.eval_ind (c : V → F2) (p : V × V) (b : F2 × F2) :
    Form.eval (inputValue c) (Form.ind p b : Form X _) = if b = liveAt c p then 1 else 0 := by
  have key : ∀ a b : F2 × F2, a.1 * a.2 + (b.2 + 1) * (a.1 * a.1) + (b.1 + 1) * (a.2 * a.2) + (b.1 + 1) * (b.2 + 1) =
      if b = a then 1 else 0 := by decide
  funext x
  refine .trans (by simp [Form.ind, inputValue, liveAt]) ((key (liveAt c p) b).trans ?_)
  split_ifs <;> rfl

section Center
variable {R M : Type} [CommRing R] [Algebra F2 R] [AddCommGroup M] [Module R M] [Module F2 M] [IsScalarTower F2 R M]

variable (R) in
/-- The change of origin (Definition 16.15): the coefficients of a quadratic polynomial once `c` is taken as the origin,
without the constant term. The diagonal entries are the linear coefficients. -/
noncomputable def center (c : V → F2) : (V × V → M) →ₗ[R] V × V → M where
  toFun T p := if p.1 = p.2 then T p + ∑ v with v ≠ p.1, c v • (T (p.1, v) + T (v, p.1)) else T p
  map_add' T T' := funext fun p => by
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
    split_ifs <;> abel
  map_smul' a T := funext fun p => by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_ite, smul_add, Finset.smul_sum, smul_comm a]

/-- The change of origin keeps the quadratic coefficients. -/
theorem center_of_ne (c : V → F2) (T : V × V → M) {p : V × V} (h : p.1 ≠ p.2) : center R c T p = T p :=
  ite_eq_right h

/-- The change of origin adds a combination of quadratic coefficients to each linear one. -/
theorem center_diag (c : V → F2) (T : V × V → M) (u : V) :
    center R c T (u, u) = T (u, u) + ∑ v, c v • (T (u, v) + T (v, u)) := by
  refine (ite_eq_left rfl).trans (congrArg _ (Finset.sum_filter_of_ne fun v _ h e => h ?_))
  rw [e, ZModModule.add_self, smul_zero]

/-- Lemma 16.16(b): the change of origin is an involution. -/
theorem center_center (c : V → F2) (T : V × V → M) : center R c (center R c T) = T := by
  funext ⟨u, u'⟩
  by_cases h : u = u'
  · subst h
    have off (v) : center R c T (u, v) + center R c T (v, u) = T (u, v) + T (v, u) := by
      by_cases e : u = v
      · simp only [e, ZModModule.add_self]
      · rw [center_of_ne c T e, center_of_ne c T (Ne.symm e)]
    simp only [center_diag c (center R c T), off, center_diag c T, add_add_cancel_right]
  · rw [center_of_ne c _ h, center_of_ne c _ h]

/-- Lemma 16.16(b): the change of origin keeps the coefficients in any subspace that contains them all. -/
theorem center_mem (c : V → F2) {S : Submodule F2 M} {T : V × V → M} (h : ∀ p, T p ∈ S) (p : V × V) :
    center R c T p ∈ S := by
  change ite _ _ _ ∈ S
  split_ifs
  exacts [add_mem (h p) (sum_mem fun v _ => S.smul_mem _ (add_mem (h _) (h _))), h p]

end Center

section Opposite
variable {M : Type} [AddCommGroup M] [Module (Table X) M] [Module F2 M] [IsScalarTower F2 (Table X) M]

/-- Lemma 16.16(c): attach `ζ p` to the indicator of the opposite value of each pair `p`. The coefficients of the sum at
the input wires are `ζ` after the change of origin. -/
theorem sum_opposite_eq_center (c : V → F2) (ζ : V × V → M) :
    (fun u => ∑ p, (Form.ind p (oppositeAt c p) : Form X _) (some u) • ζ p) = center (Table X) c ζ := by
  funext ⟨u, u'⟩
  simp only [Form.ind, oppositeAt, add_add_cancel_right, Pi.add_apply, Pi.smul_apply, Form.unit_apply, add_smul,
    smul_assoc, Finset.sum_add_distrib]
  by_cases h : u = u'
  · subst h
    simp [center_diag, Fintype.sum_prod_type, Finset.sum_add_distrib, add_assoc]
  · have ne (v) : ¬(u = v ∧ u' = v) := fun e => h (e.1.trans e.2.symm)
    simp [center_of_ne c ζ (p := (u, u')) h, ne]

end Opposite

namespace Wiring
variable {Car : Type} {w : Wiring Car} [Fintype X] {win : Car → Finset X} {κ : w.Coef X V} {c : V → F2}
  {val : w.Wire V → Table X} {out : Car → Table X}

omit [Fintype X] in
/-- The two definitions of the value of a form agree. -/
theorem Form.eval_eq (f : w.Form X V) (val : w.Wire V → Table X) : f.eval val = Keys.Form.eval val f := rfl

/-- The item, if any, to which a wire belongs. -/
def wireItem (w : Wiring Car) : w.Wire V → Option Car := Sum.elim (fun _ => none) w.item

/-- The induction step of Lemma 16.18: if the gates of smaller rank are blind to their windows, then an admissible form
has a value blind to the window of its item. -/
private theorem Runs.eval_mem_of_lt (h : Runs win κ c val out) {f : w.Form X V} {i : Option Car} {r : ℕ∞}
    (hf : f.On win i r) (below : ∀ γ, (w.rank γ : ℕ∞) < r → val (.inr γ) ∈ Bl ((w.item γ).elim Finset.univ win)) :
    f.eval val ∈ Bl (i.elim Finset.univ win) := by
  refine add_mem (hf.mem _) (sum_mem ?_)
  rintro (p | γ) -
  · exact Bl.mul (hf.mem _) (h.input p ▸ const_mem_Bl _)
  · by_cases h0 : f (some (.inr γ)) = 0
    · simp [h0]
    · exact Bl.mul (hf.mem _) ((hf.gate γ h0).1 ▸ below γ (hf.gate γ h0).2)

/-- Lemma 16.18: the value of each wire is blind to the window of its item, and is a constant if there is no item. -/
theorem Runs.val_mem (h : Runs win κ c val out) (u : w.Wire V) :
    val u ∈ Bl ((w.wireItem u).elim Finset.univ win) := by
  obtain p | γ := u
  · exact h.input p ▸ const_mem_Bl _
  · induction γ using (measure w.rank).wf.induction with
    | h γ ih =>
      have below (γ') (lt : (w.rank γ' : ℕ∞) < w.rank γ) := ih γ' (ENat.natCast_lt_natCast.1 lt)
      exact h.gate γ ▸ Bl.mul (h.eval_mem_of_lt (h.left γ) below)
        (Bl.mono (h.eval_mem_of_lt (h.right γ) below) (Finset.subset_univ _))

/-- Lemma 16.18: the value of an admissible form is blind to the window of its item. -/
theorem Runs.eval_mem (h : Runs win κ c val out) {f : w.Form X V} {i : Option Car} {r : ℕ∞} (hf : f.On win i r) :
    f.eval val ∈ Bl (i.elim Finset.univ win) :=
  h.eval_mem_of_lt hf fun γ _ => h.val_mem (.inr γ)

/-- Lemma 16.18: the output of an item is blind to its window. -/
theorem Runs.out_mem (h : Runs win κ c val out) (i : Car) : out i ∈ Bl (win i) :=
  h.out i ▸ h.eval_mem (h.last i)

end Wiring

end Pke.Keys
