import PlantedXor.ChosenCiphertexts.Efficiency
import PlantedXor.Hybrids.Many

/-!
# A sealed seed is hidden from the punctured key

This is the proof of Theorem 10.2 once more. The punctured key has no secrets for the extra rows that the tag selects, so
these rows look uniform. Then the whole array is uniform, and Bob's noisy sum of its columns looks uniform too.
-/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Finset

set_option synthInstance.maxSize 2048

/-- Two independent samples for each index, drawn as a selected one and another one. -/
theorem iid_pairs {A ι : Type} [Finite ι] (μ : Law A) (τ : ι → F2) :
    (μ.iid F2).iid ι =
      (μ.iid ι).bind fun selected => (μ.iid ι).map fun other p b => if b = τ p then selected p else other p := by
  have pair (c : F2) : μ.iid F2 = (μ.prod μ).map fun y b => if b = c then y.1 else y.2 := by
    have both : (univ : Finset F2) = {c, c + 1} := by decide +revert
    let split : A × A ≃ (F2 → A) :=
      { toFun y b := if b = c then y.1 else y.2
        invFun f := (f c, f (c + 1))
        left_inv y := by simp
        right_inv f := funext fun b => by by_cases h : b = c <;> simp [h, F2.add_one_eq_of_ne (a := b)] }
    refine Law.eq_map_of_mass_equiv split fun y => ?_
    rw [Law.mass_pi, Law.mass_prod, both]
    simp [split]
  rw [Law.iid, funext fun p => pair (τ p), Law.pi_map, Law.pi_prod]
  rfl

namespace Shape
variable (S : Shape) (secret : Law (Str S.J))

/-- The public rows, the punctured secrets, and the sealed seed. -/
def sealedView (τ : S.Tag) (x : S.Seed) : Law ((S.PublicRows × S.Trapdoors) × S.Sealed) :=
  (S.keys secret).bind fun k => (S.sealSeed secret k.1 τ x).map fun C => ((k.1, S.puncture k.2 τ), C)

/-- The square array, the selected extra rows, and the rows for the seed. -/
abbrev Parts : Type := ((Fin S.J → S.Row) × (S.Extra → S.Row)) × (Fin S.t × Fin S.t → S.Row)

/-- The view is completed with the extra rows that are not selected, and their secrets. -/
def complete (τ : S.Tag) (A : S.Parts) (C : S.Sealed) : Law ((S.PublicRows × S.Trapdoors) × S.Sealed) :=
  ((S.keyRow secret A.1.1).iid S.Extra).map fun other =>
    (((A.1.1, fun p b => if b = τ p.1 then A.1.2 p else (other p).1, A.2), fun p _ => (other p).2), C)

/-- The view, given the square array and the selected extra rows. -/
def givenRows (τ : S.Tag) (x : S.Seed) (A : (Fin S.J → S.Row) × (S.Extra → S.Row)) :
    Law ((S.PublicRows × S.Trapdoors) × S.Sealed) :=
  (unif (Fin S.t × Fin S.t → S.Row)).bind fun U =>
    (S.columnSum secret (S.stack A.1 A.2 U)).bind fun column => S.complete secret τ (A, U) (column + S.message x)

theorem sealedView_eq (τ : S.Tag) (x : S.Seed) : S.sealedView secret τ x =
    ((unif (Fin S.J → S.Row)).bind fun T => ((secret.bind fun z => noisySum S.r T z).iid S.Extra).map fun B => (T, B)).bind
      (S.givenRows secret τ x) := by
  have rows (T) : (secret.bind fun z => noisySum S.r T z).iid S.Extra =
    ((S.keyRow secret T).iid S.Extra).map fun B p => (B p).1 := Law.pi_map (fun _ => S.keyRow secret T) fun _ y => y.1
  unfold sealedView puncture
  simp only [keys, sealSeed, array, givenRows, rows, iid_pairs _ fun p : S.Extra => τ p.1, Law.bind_bind, Law.map_bind,
    Law.map_map, add_eq_left, one_ne_zero, ↓reduceIte, apply_ite Prod.fst]
  exact Law.bind_congr _ fun T => Law.bind_congr _ fun selected =>
    (Law.bind_comm _ _ _).trans (Law.bind_congr _ fun U => Law.bind_comm _ _ _)

/-- Uniform parts make a uniform array. -/
def partsEquiv : S.Parts ≃ (S.Rows → S.Row) where
  toFun A := S.stack A.1.1 A.1.2 A.2
  invFun A := ((fun i => A (.inl (.inl i)), fun p => A (.inl (.inr p)) - Pi.single p.2 1), fun i => A (.inr i))
  left_inv A := by simp [stack]
  right_inv A := funext <| by rintro ((i | p) | i) <;> simp [stack]

/-- An array and a sum of its rows, read as parts and a sum of their columns. -/
def asColumns {m : ℕ} (φ : S.Rows ≃ Fin m) : (Fin S.J → Fin m → Square S.n) ≃ S.Parts :=
  ((Equiv.piComm _).trans (φ.symm.arrowCongr (.refl _))).trans S.partsEquiv.symm

theorem columnSum_eq {m : ℕ} (φ : S.Rows ≃ Fin m) (T : Fin S.J → Fin m → Square S.n) :
    S.columnSum secret (S.partsEquiv (S.asColumns φ T)) =
      secret.bind fun z => (noisySum S.r T z).map fun row ρ => row (φ ρ) := by
  rw [asColumns, Equiv.trans_apply, Equiv.apply_symm_apply, columnSum, Law.iid,
    ← Law.pi_map_comp (fun _ : Fin m => noise S.n S.r) φ.injective]
  rfl

/-- `noisyRows`, with any law of secrets. -/
def rowsWith (m : ℕ) : Law ((Fin S.J → Fin m → Square S.n) × (Fin m → Square S.n)) :=
  (unif _).bind fun T => (secret.bind fun z => noisySum S.r T z).map fun row => (T, row)

end Shape

variable {D : ℕ} {α : Type} [Setting D α]

/-- **The sealed seed is hidden.** -/
theorem sealedView_alike {S : α → Shape} {secret : ∀ a, Law (Str (S a).J)} (hS : PTime code S)
    (hsecret : PSample code secret) (rows : (fun a => (S a).rowsWith (secret a) (S a).J) ≈ₕ fun _ => unif _)
    (columns : (fun a => (S a).rowsWith (secret a) (Fintype.card (S a).Rows)) ≈ₕ fun _ => unif _) :
    Hybrid (fun a (x : (S a).Tag × (S a).Seed) => (S a).sealedView (secret a) x.1 x.2)
      fun a x => (unif ((S a).Parts × (S a).Sealed)).bind fun y => (S a).complete (secret a) x.1 y.1 y.2 := by
  have approx := hsecret.approx
  have complete : Sampled₃ fun a τ A C => (S a).complete (secret a) τ A C := PSample.approx (by polytime)
  have given : Sampled₂ fun a (x : (S a).Tag × (S a).Seed) A => (S a).givenRows (secret a) x.1 x.2 A := by
    have column : Sampled fun a A => (S a).columnSum (secret a) A := PSample.approx (by ptime)
    fast
  obtain ⟨φ, hφ, -⟩ := Listed.exists_equivFin (e := code) (ι := fun a => (S a).Rows) (by ptime)
  have hφ := hφ.unlam
  have alice := Hybrid.iid_given (J := fun a => (S a).Extra) (fun a T => (secret a).bind fun z => noisySum (S a).r T z)
    (fun a _ => unif (S a).Row) (Hybrid.congr rows (fun _ _ => rfl) fun _ _ => unif_prod.symm)
  refine Hybrid.trans (K' := fun a x => (unif _).bind ((S a).givenRows (secret a) x.1 x.2))
    (Hybrid.use alice _ (.of_forall fun a x => (S a).sealedView_eq _ _ _) (.of_forall fun a x => ?_) given) ?_
  · beta_reduce
    rw [unif_prod, unif_fun (S a).Extra]
  have parts : Fast fun a T => (S a).asColumns (φ a) T := by
    show Fast fun a (T : Fin (S a).J → Fin (Fintype.card (S a).Rows) → Square (S a).n) =>
      ((fun i j => T j (φ a (.inl (.inl i))), fun p => (fun j => T j (φ a (.inl (.inr p)))) - Pi.single p.2 1),
        fun i j => T j (φ a (.inr i)))
    fast
  refine Hybrid.use columns (fun a x y => (S a).complete (secret a) x.1 ((S a).asColumns (φ a) y.1)
    ((fun ρ => y.2 (φ a ρ)) + (S a).message x.2)) (.of_forall fun a x => ?_) (.of_forall fun a x => ?_)
  · have uniform := congrArg (·.bind fun A => ((S a).columnSum (secret a) ((S a).partsEquiv A)).bind
      fun column => (S a).complete (secret a) x.1 A (column + (S a).message x.2))
      (unif_prod_unif.trans (law_bijective ((S a).asColumns (φ a)).bijective).symm)
    simp only [law_bind, Shape.columnSum_eq] at uniform
    exact uniform
  · exact congrArg (·.bind fun y => (S a).complete (secret a) x.1 y.1 y.2) (law_bijective (((S a).asColumns (φ a)).prodCongr
      (((φ a).symm.arrowCongr (.refl _)).trans (.addRight ((S a).message x.2)))).bijective).symm

end PlantedXor
