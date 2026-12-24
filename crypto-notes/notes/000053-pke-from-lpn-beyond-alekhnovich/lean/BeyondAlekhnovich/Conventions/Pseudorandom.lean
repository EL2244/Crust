import BeyondAlekhnovich.Conventions.Sizes

/-!
# Pseudorandomness given a public string

The notion of Section 9.1, and the facts about it from which the rules of Lemma 9.1 follow.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity Cryptography Filter Shared

section
variable {X V : ℕ → Type} [∀ n, Bits (X n)] [∀ n, Bits (V n)] [∀ n, Finite (V n)] [∀ n, Nonempty (V n)]

/-- The ensemble `ν` is pseudorandom. -/
def LooksUniform (ν : ∀ n, Law (V n)) : Prop := Indistinguishable ν fun n => unif (V n)

/-- For `(π, Y)` drawn from `μ`, the element `Y` is pseudorandom given `π`. -/
def LooksUniformGiven (μ : ∀ n, Law (X n × V n)) : Prop :=
  Indistinguishable μ fun n => ((μ n).map Prod.fst).prod (unif (V n))

namespace LooksUniformGiven
variable {μ ν : ∀ n, Law (X n × V n)}

theorem of_indist {ρ : ∀ n, Law (X n)} (h : Indistinguishable μ fun n => (ρ n).prod (unif (V n))) :
    LooksUniformGiven μ :=
  h.reduce (.const 0) (.const 2) (.of_forall fun _ _ _ h => h.prod_map_fst.mono le_rfl (by push_cast; linarith))

theorem congr (h : LooksUniformGiven ν) (e : Indistinguishable μ ν) : LooksUniformGiven μ := of_indist (e.trans h)

theorem of_eq (h : LooksUniformGiven ν) (e : ∀ n, μ n = ν n) : LooksUniformGiven μ := h.congr (.of_eq e)

/-- Coins that are drawn first may be fixed. -/
theorem bind {A : ℕ → Type} (ρ : ∀ n, Law (A n)) {μ : ∀ n, A n → Law (X n × V n)}
    (h : ∀ a : ∀ n, A n, (∀ n, a n ∈ (ρ n).support) → LooksUniformGiven fun n => μ n (a n)) :
    LooksUniformGiven fun n => (ρ n).bind (μ n) :=
  of_indist ((Indistinguishable.bind ρ (g := fun n a => ((μ n a).map Prod.fst).prod (unif (V n))) h).trans
    (.of_eq fun _ => Law.bind_prod_left ..))

end LooksUniformGiven

theorem LooksUniform.given [∀ n, Finite (X n)] [∀ n, Nonempty (X n)] {μ : ∀ n, Law (X n × V n)} (h : LooksUniform μ) :
    LooksUniformGiven μ :=
  .of_indist (Indistinguishable.trans h (.of_eq fun _ => unif_prod_unif.symm))

/-- An event of negligible probability can be removed. -/
theorem exists_indist_of_negligible {μ : ∀ n, Law (X n)} {P : ∀ n, X n → Prop} {ε : ℕ → ℝ} (hε : Negligible ε)
    (h : ∀ᶠ n in atTop, ((μ n).pr fun x => ¬P n x) ≤ ε n) :
    ∃ ν : ∀ n, Law (X n), Indistinguishable ν μ ∧ ∀ᶠ n in atTop, ∀ x ∈ (ν n).support, P n x := by
  refine ⟨fun n => (μ n).cond (P n), .of_close hε.polynomially (h.mono fun n h => ((close_cond _ _).mono h).symm), ?_⟩
  filter_upwards [h, hε.abs_le_inv_pow 1, eventually_gt_atTop 1] with n h small hn x hx
  have : (1 : ℝ) / n ^ 1 < 1 := by
    rw [pow_one, div_lt_one (by positivity)]
    exact_mod_cast hn
  rw [Law.pr_not] at h
  exact ((Law.mem_support_cond (by linarith [le_abs_self (ε n)])).1 hx).2

end

/-- A surjective affine map sends a uniform vector to a uniform vector. -/
theorem law_affine {V W : Type} [AddCommGroup V] [Module F2 V] [Finite V] [AddCommGroup W] [Module F2 W] [Finite W]
    {Λ : V →ₗ[F2] W} (h : Function.Surjective Λ) (c : W) : (law fun v => Λ v + c) = unif W :=
  (law_comp (law_of_surjective Λ.toAddMonoidHom h) (· + c)).trans (law_add_right c)

variable {X : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, Module F2 (X n)] [∀ n, Bits (X n)] [hX : PolySpace X]
  {Y : ℕ → Type} [∀ n, AddCommGroup (Y n)] [∀ n, Module F2 (Y n)] [∀ n, Bits (Y n)] [hY : PolySpace Y]
  {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module F2 (V n)] [∀ n, Bits (V n)] [∀ n, Finite (V n)] [hV : PolySpace V]
  {W : ℕ → Type} [∀ n, AddCommGroup (W n)] [∀ n, Module F2 (W n)] [∀ n, Bits (W n)] [∀ n, Finite (W n)] [hW : PolySpace W]

omit [∀ n, Module F2 (X n)] in
/-- Part of the public string may be dropped, a function of it may be added to the pseudorandom element, and a
surjective linear map may be applied to that element. -/
theorem LooksUniformGiven.transform {μ : ∀ n, Law (X n × V n)} (h : LooksUniformGiven μ) {d : ℕ}
    (f : ∀ n, X n → Y n) (g : ∀ n, X n → W n) (Λ : ∀ n, V n →ₗ[F2] W n) (hf : ∀ n, DegLE (f n) d)
    (hg : ∀ n, DegLE (g n) d) (onto : ∀ᶠ n in atTop, Function.Surjective (Λ n)) :
    LooksUniformGiven fun n => (μ n).map fun x => (f n x.1, Λ n x.2 + g n x.1) := by
  have := hV.linear
  have efficient : PolySize fun n (x : X n × V n) => (f n x.1, Λ n x.2 + g n x.1) :=
    polySize_of_degLE (d := d + 1) fun n => degLE_pair (((hf n).comp_affine IsAffine.id.fst).mono (by omega))
      ((((degLE_of_affine IsAffine.id.snd).linearMap (Λ n)).mono (by omega)).add
        (((hg n).comp_affine IsAffine.id.fst).mono (by omega)))
  refine .of_indist (ρ := fun n => (μ n).map fun x => f n x.1)
    ((Indistinguishable.map h efficient).trans (.of_eventuallyEq (onto.mono fun n onto => Law.ext' fun φ => ?_)))
  simp only [Law.ex_map, Law.ex_prod]
  exact Law.ex_congr _ fun x => ex_unif_comp (law_affine onto (g n x.1)) fun w => φ (f n x.1, w)

omit [∀ n, Module F2 (X n)] hX [∀ n, AddCommGroup (X n)] in
/-- A pseudorandom one-time pad hides any message `m a`, even from someone who knows `a`. -/
theorem LooksUniformGiven.one_time_pad {A : ℕ → Type} {pad : ∀ n, Law (Y n × W n)} (h : LooksUniformGiven pad)
    (ρ : ∀ n, Law (A n)) (m : ∀ n, A n → W n) {f : ∀ n, A n → Y n × W n → X n}
    (hf : ∀ a : ∀ n, A n, PolySize fun n => f n (a n)) :
    Indistinguishable (fun n => (ρ n).bind fun a => (pad n).map fun y => f n a (y.1, y.2 + m n a))
      fun n => (((pad n).map Prod.fst).prod (unif (W n))).bind fun y => (ρ n).map fun a => f n a y := by
  have := hW.linear
  refine (Indistinguishable.bind ρ (g := fun n a => (((pad n).map Prod.fst).prod (unif (W n))).map (f n a))
    fun a _ => ?_).trans (.of_eq fun n => Law.bind_comm ..)
  have shift : PolySize fun n (y : Y n × W n) => (y.1, y.2 + m n (a n)) := polySize_of_affine fun n => by fun_prop
  refine (Indistinguishable.map h ((hf a).comp shift)).trans (.of_eq fun n => Law.ext' fun φ => ?_)
  simp only [Law.ex_map, Law.ex_prod]
  exact Law.ex_congr _ fun y => ex_unif_comp (law_add_right (m n (a n))) fun w => φ (f n (a n) (y.1, w))

end BeyondAlekhnovich
