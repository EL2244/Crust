import ThreeXors.IndependentFactors.Rows.CombinationsOfColumns
import ThreeXors.IndependentFactors.Rows.RowsWithRevealedFactors
import Foundations.Prob.SharedCirc
import Foundations.Prob.Transpose

/-! # Gluing copies of the rows

Lemma 20.13. If the rows look uniform even when their own factors at the columns are revealed, then the same such
factors can be used in many independent copies of the rows. Take one copy for each value of the coordinates in a set Σ
(`Sg`), and glue the copies into one table. The result is again a pseudorandom family of rows. It depends on Σ, although
its own factors at the columns are blind to Σ. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.IndependentFactors

open Pke.Keys

section Tables
variable {X : Type} [DecidableEq X] {Sg W : Finset X}

/-- Gluing: at the point x, the table takes its value from the copy that the coordinates of x in `Sg` select. This
respects sums and products. -/
private def glue (Sg : Finset X) : ((Sg → F2) → Table X) →+* Table X where
  toFun f x := f (Sg.restrict (π := fun _ => F2) x) x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

omit [DecidableEq X] in
/-- Gluing only selects bits, so it takes no gates. -/
private theorem isProj_glue [Finite X] : IsProj (glue Sg) :=
  show IsProj fun (f : (Sg → F2) → Table X) x => f (Sg.restrict (π := fun _ => F2) x) x by fun_prop

/-- Gluing tables blind to `W` gives a table blind to `W \ Sg`. -/
private theorem glue_mem {f : (Sg → F2) → Table X} (hf : ∀ σ, f σ ∈ Bl W) : glue Sg f ∈ Bl (W \ Sg) :=
  fun x x' e => by
    have same : Sg.restrict (π := fun _ => F2) x = Sg.restrict (π := fun _ => F2) x' :=
      funext fun c => e c (by simp)
    exact (hf _ x x' fun c hc => e c (by simp [hc])).trans (congrArg (f · x') same)

/-- Gluing, as a map from tables blind to `W` to a table blind to `W \ Sg`. -/
private def glueBl (Sg : Finset X) (f : (Sg → F2) → Bl W) : Bl (W \ Sg) :=
  ⟨glue Sg fun σ => f σ, glue_mem fun σ => (f σ).2⟩

/-- Every table arises by gluing its restrictions to the values of the coordinates in `Sg`. -/
private theorem glueBl_surjective (h : Sg ⊆ W) : Function.Surjective (glueBl (W := W) Sg) := fun g =>
  ⟨fun σ => ⟨fun x => g.1 (Sg.piecewise (fun c => if hc : c ∈ Sg then σ ⟨c, hc⟩ else 0) x),
      Bl.mono (Bl.comp_piecewise g.2 Sg _) (Finset.union_sdiff_of_subset h).ge⟩,
    Subtype.ext (funext fun x => congrArg g.1 (funext fun c => by by_cases hc : c ∈ Sg <;> simp [hc]))⟩

/-- Gluing independent uniform tables gives a uniform table. -/
private theorem law_glueBl [Finite X] (h : Sg ⊆ W) : law (glueBl (W := W) Sg) = unif (Bl (W \ Sg)) :=
  law_of_surjective (AddMonoidHom.mk' (glueBl Sg) fun _ _ => rfl) (glueBl_surjective h)

end Tables

variable {X Name Col Mask I : Type} [Fintype X] [DecidableEq X] [Fintype Name] [Fintype Col] [Fintype Mask] [Fintype I]
  {G : Rows X Name Col Mask} {Sg : Finset X} {n s s' : ℕ} {ε : ℝ}

/-- The coins of one copy: everything except the own factors at the columns. -/
private abbrev Rows.Coins (G : Rows X Name Col Mask) (I Ω : Type) : Type :=
  (Ω × ∀ w, Bl (G.common (.inr w))) × (I → ∀ m, Bl (G.mask m)) × (I → ∀ y, Bl (G.own (.inl y)))

/-- One copy of the rows, with `T` as the own factors at the columns. -/
private def Rows.sample (G : Rows X Name Col Mask) {Ω : Type} (A : Ω → Name → Table X) (T : Col → I → Table X)
    (k : G.Coins I Ω) (i : I) : Table X :=
  ∑ m, (k.2.1 i m : Table X) + ∑ y, (k.2.2 i y : Table X) * A k.1.1 y + ∑ w, (k.1.2 w : Table X) * T w i

omit [DecidableEq X] in
/-- For fixed coins, a copy is a constant plus a combination of the columns `T`, so it has a small circuit. -/
private theorem Rows.hasCirc_sample {Ω : Type} (A : Ω → Name → Table X) (k : G.Coins I Ω) :
    HasCirc (fun T => G.sample A T k) ((Fintype.card Col + 1) * (Fintype.card I * 2 ^ Fintype.card X)) := by
  classical
  let c (i : I) : Table X := ∑ m, (k.2.1 i m : Table X) + ∑ y, (k.2.2 i y : Table X) * A k.1.1 y
  refine ((((IsProj.const c).hasCirc (s := 0)).add
    (hasCirc_const_comb (fun w => (k.1.2 w : Table X)) IsProj.id)).congr fun T => funext fun i => ?_).mono ?_
  · simp only [sample, comb, c, Pi.add_apply c, Finset.sum_apply i, Pi.smul_apply, smul_eq_mul]
  · simp [Nat.add_mul]

/-- Gluing the tables of all copies gives coins for the scheme with `Sg` removed from its windows. -/
private def Rows.glueCoins (G : Rows X Name Col Mask) (Sg : Finset X) {Ω : Type} (k : (Sg → F2) → G.Coins I Ω) :
    (G.erase Sg).Coins I ((Sg → F2) → Ω) :=
  ((fun σ => (k σ).1.1, fun w => glueBl Sg fun σ => (k σ).1.2 w),
    fun i m => glueBl Sg fun σ => (k σ).2.1 i m, fun i y => glueBl Sg fun σ => (k σ).2.2 i y)

/-- The glued coins are uniform. -/
private theorem Rows.law_glueCoins {Ω : Type} [Finite Ω] [Nonempty Ω] (common : ∀ y, Sg ⊆ G.common y)
    (own : ∀ y, Sg ⊆ G.own (.inl y)) (mask : ∀ m, Sg ⊆ G.mask m) :
    law (G.glueCoins (I := I) (Ω := Ω) Sg) = unif _ :=
  law_family_pair (law_family_pair law_id (law_family_pi fun w => law_glueBl (common (.inr w))))
    (law_family_pair (law_family_pi fun _ => law_family_pi fun m => law_glueBl (mask m))
      (law_family_pi fun _ => law_family_pi fun y => law_glueBl (own y)))

omit [Fintype X] [Fintype I] in
/-- Gluing the copies gives the rows of the glued coins. -/
private theorem Rows.glue_sample {Ω : Type} (A : Ω → Name → Table X) (T : Col → I → Table X)
    (k : (Sg → F2) → G.Coins I Ω) (i : I) : (glue Sg fun σ => G.sample A T (k σ) i) =
      (G.erase Sg).sample (fun ω y => glue Sg fun σ => A (ω σ) y) T (G.glueCoins Sg k) i :=
  funext fun x => by simp [glue, sample, glueCoins, glueBl, Finset.sum_apply]

/-- Puts the own factors at the columns back among the other coins of the rows. -/
private def Rows.join (G : Rows X Name Col Mask) (Sg : Finset X) (I Ω : Type) :
    (Col → I → Bl G.base) × (G.erase Sg).Coins I Ω ≃ (Ω × ∀ w, Bl ((G.erase Sg).common (.inr w))) ×
      (I → ∀ m, Bl ((G.erase Sg).mask m)) × (I → ∀ y, Bl ((G.erase Sg).own y)) where
  toFun p := (p.2.1, p.2.2.1, fun i y => y.rec (p.2.2.2 i) fun w => p.1 w i)
  invFun q := (fun w i => q.2.2 i (.inr w), q.1, q.2.1, fun i y => q.2.2 i (.inl y))
  left_inv _ := rfl
  right_inv _ := Prod.ext rfl (Prod.ext rfl (funext₂ fun _ y => by cases y <;> rfl))

/-- The rows of the scheme with `Sg` removed are distributed as the glued copies. -/
private theorem Rows.law_glue_sample {Ω : Type} [Finite Ω] [Nonempty Ω] (A : Ω → Name → Table X)
    (common : ∀ y, Sg ⊆ G.common y) (own : ∀ y, Sg ⊆ G.own (.inl y)) (mask : ∀ m, Sg ⊆ G.mask m) :
    (law fun (p : (((Sg → F2) → Ω) × ∀ w, Bl ((G.erase Sg).common (.inr w))) × (I → ∀ m, Bl ((G.erase Sg).mask m)) ×
        (I → ∀ y, Bl ((G.erase Sg).own y))) i => ∑ m, (p.2.1 i m : Table X) + ∑ y, (p.2.2 i y : Table X) *
          y.elim (fun y => glue Sg fun σ => A (p.1.1 σ) y) fun w => (p.1.2 w : Table X)) =
      law fun (p : (Col → I → Bl G.base) × ((Sg → F2) → G.Coins I Ω)) i =>
        glue Sg fun σ => G.sample A (fun w i => p.1 w i) (p.2 σ) i := by
  simp only [glue_sample]
  rw [law_comp_snd (fun _ => law_glueCoins common own mask) fun (p : (Col → I → Bl G.base) × _) =>
    (G.erase Sg).sample (fun ω y => glue Sg fun σ => A (ω σ) y) (fun w i => p.1 w i) p.2,
    ← law_equiv (G.join Sg I _)]
  refine law_congr fun p => funext fun i => ?_
  simp only [sample, join, Fintype.sum_sum_type, add_assoc, mul_comm (p.1 _ i : Table X), Equiv.coe_fn_mk,
    Sum.elim_inl, Sum.elim_inr]

/-- **Lemma 20.13,** for any scheme whose windows contain `Sg`. If it is strongly pseudorandom, then the scheme with
`Sg` removed is pseudorandom. The copies are replaced by uniform tables one at a time. -/
theorem Rows.Shown.glue (h : G.Shown I s ε) (base : Sg ⊆ G.base) (common : ∀ y, Sg ⊆ G.common y)
    (own : ∀ y, Sg ⊆ G.own (.inl y)) (mask : ∀ m, Sg ⊆ G.mask m) (points : 2 ^ Fintype.card X ≤ n)
    (rows : Fintype.card I ≤ n) (cols : Fintype.card Col + 1 ≤ n) (hs : s' + n ^ 4 ≤ s) :
    (G.erase Sg).Plain I s' (n * ε) := by
  obtain ⟨Ω, _, _, A, hA, h⟩ := h
  -- There are at most `n` copies, and all of them together have a small circuit.
  have values : Fintype.card (Sg → F2) ≤ n := by
    simpa using (Nat.pow_le_pow_right two_pos (Finset.card_le_univ Sg)).trans points
  have size : Fintype.card (Sg → F2) * ((Fintype.card Col + 1) * (Fintype.card I * 2 ^ Fintype.card X)) ≤ n ^ 4 :=
    (Nat.mul_le_mul values (Nat.mul_le_mul cols (Nat.mul_le_mul rows points))).trans_eq (by ring)
  -- Each copy looks uniform given the shared own factors, so all copies look jointly uniform.
  have copies := Indist.sharedKey_circ (ι := Sg → F2) (s' := s')
    (key := fun (T : Col → I → Bl G.base) w i => (T w i : Table X)) (X := fun _ => G.sample A)
    (Y := fun _ _ (t : I → Bl G.base) i => (t i : Table X)) (fun _ => h) (fun _ => G.hasCirc_sample A)
    (fun _ _ => (IsProj.const _).hasCirc) (by omega)
  -- Gluing turns the copies into the rows of the new scheme, and uniform tables into uniform tables.
  have glued := copies.map_proj (f := fun p i => IndependentFactors.glue Sg fun σ => p.2 σ i)
    (.pi fun i => isProj_glue.comp (by fun_prop))
  refine ⟨(Sg → F2) → Ω, inferInstance, inferInstance, fun ω y => IndependentFactors.glue Sg fun σ => A (ω σ) y,
    fun ω y => glue_mem fun σ => hA _ y, ?_⟩
  convert glued.mono le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 values) h.nonneg) using 1
  · exact law_glue_sample A common own mask
  · exact (law_comp (law_family_pi fun _ => law_glueBl base) _).symm.trans (law_snd _).symm

end Pke.IndependentFactors
