import BeyondAlekhnovich.Garbling.Hiding
import BeyondAlekhnovich.Conventions.Hybrid

/-!
# Uniformity spreads from the inputs through the gates (Step 3 of Lemma 10.3)
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity Cryptography Filter Shared

variable {I Γ A : ℕ → Type} [∀ n, Fintype (I n)] [PolyCard I] [∀ n, Fintype (Γ n)] [PolyCard Γ]
  {X : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, Module F2 (X n)] [∀ n, Bits (X n)] [hX : PolySpace X]
  {Y : ℕ → Type} [∀ n, AddCommGroup (Y n)] [∀ n, Module F2 (Y n)] [∀ n, Bits (Y n)] [hY : PolySpace Y]
  {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module F2 (V n)] [∀ n, Bits (V n)] [∀ n, Finite (V n)] [hV : PolySpace V]

/-- Let every input and every gate have a pad of its own. Let the coefficient of each wire be the `Y` of its pad, plus
`cross` terms that come from the pads of later gates, plus a function `f` of the lists of the input pads. Then all the
coefficients look uniform, even given the lists of the gate pads. -/
theorem coefficients_look_uniform {input : ∀ n, Law (A n)} {list : ∀ n, A n → X n} {out : ∀ n, A n → V n}
    {gate : ∀ n, Law (Y n × V n)} (hinput : LooksUniformGiven fun n => (input n).map fun a => (list n a, out n a))
    (hgate : LooksUniformGiven gate) (f : ∀ n, (I n → X n) → I n ⊕ Γ n → V n) (hf : ∀ n, IsAffine (f n))
    (level : ∀ n, Γ n → ℕ) (cross : ∀ n, (Γ n → Y n × V n) → I n ⊕ Γ n → V n)
    (later : ∀ n y y' w, (∀ w', level n w < level n w' → y w' = y' w') → cross n y (.inr w) = cross n y' (.inr w)) :
    Indistinguishable
      (fun n => ((gate n).iid (Γ n)).bind fun y => ((input n).iid (I n)).map fun u => (fun w => (y w).1, fun x =>
        Sum.elim (fun v => out n (u v)) (fun w => (y w).2) x + cross n y x + f n (fun v => list n (u v)) x))
      fun n => (((gate n).map Prod.fst).iid (Γ n)).prod (unif (I n ⊕ Γ n → V n)) := by
  have := hV.linear
  -- The coefficients of the inputs become uniform, and hide what the gates have added to them.
  have inputs := (hinput.triangular_own (ι := I) (fun _ _ => 0) (fun _ _ _ => 0) fun _ _ _ _ _ => rfl).one_time_pad
    (X := fun n => (Γ n → Y n) × (I n ⊕ Γ n → V n)) (fun n => (gate n).iid (Γ n)) (fun n y v => cross n y (.inl v))
    (f := fun n y p => (fun w => (y w).1, Sum.elim p.2 (fun w => (y w).2 + cross n y (.inr w)) + f n p.1))
    fun _ => polySize_of_affine fun n =>
      .prodMk (.const _) (.add (affine_sumElim IsAffine.id.snd (.const _)) ((hf n).comp IsAffine.id.fst))
  refine (Indistinguishable.of_eq fun n => ?_).trans (inputs.trans ?_)
  · simp only [Law.map_map]
    refine Law.bind_congr _ fun y => Law.map_congr _ fun u => congrArg (Prod.mk _) ?_
    funext x
    rcases x with v | w <;> simp
  -- Then the same happens at the gates, in their order.
  have gates := LooksUniformGiven.triangular_own (coins := gate) (own := fun _ y => y.1) (out := fun _ y => y.2)
    (hgate.of_eq fun _ => Law.map_id _) level (fun n y w => cross n y (.inr w)) later
  refine (Indistinguishable.bind _ (g := fun n p => ((((gate n).map Prod.fst).iid (Γ n)).prod (unif (Γ n → V n))).map
    fun q => (q.1, Sum.elim p.2 q.2 + f n p.1)) fun p _ => ?_).trans (.of_eq fun n => Law.ext' fun φ => ?_)
  · refine (Indistinguishable.map gates (f := fun n q => (q.1, Sum.elim (p n).2 q.2 + f n (p n).1))
      (polySize_of_affine fun n => .prodMk IsAffine.id.fst
        (.add (affine_sumElim (.const _) IsAffine.id.snd) (.const _)))).trans (.of_eq fun n => ?_)
    simp only [Law.iid, Law.pi_map, Law.map_map]
  · have uniform (l : Γ n → Y n) (c : I n ⊕ Γ n → V n) :
        ((unif (I n → V n)).ex fun U => (unif (Γ n → V n)).ex fun U' => φ (l, Sum.elim U U' + c)) =
          (unif (I n ⊕ Γ n → V n)).ex fun U => φ (l, U) := by
      rw [← ex_unif_comp (law_add_right c), ← ex_unif_equiv (Equiv.sumArrowEquivProdArrow (I n) (Γ n) (V n)).symm,
        ex_unif_pair]
      rfl
    simp only [Law.ex_bind, Law.ex_map, Law.ex_prod, Law.ex_comm (unif (I n → V n)) (Law.pi _), uniform, Law.ex_const]

end BeyondAlekhnovich
