import ThreeXors.Background.Circuits.LayersWithPublicCoefficients
import ThreeXors.ThinTables.Tables.BlindTables

/-! # The values of a layered circuit

Lemma 12.9(a), (b) and Lemma 12.45(g). The values commute with ring homomorphisms. On tables they are therefore computed
point by point, so they are blind to any window to which the inputs and the public tables are blind. Over F₂ they have
Boolean circuits of size linear in the number of levels (`hasCirc_val`). -/

open scoped Classical

noncomputable section

namespace Pke.BiasedNoise.Layered

open Finset Pke.Keys

variable {Q I W R S : Type} [Fintype W] [CommRing R] [Algebra F2 R] [CommRing S] [Algebra F2 S] (Γ : Layered Q I W)

/-- The value in `R` that a coefficient takes. -/
def coefVal (ρ : Q → R) (e : ℕ) (w : W) (a b : Option W) : R := (Γ.coef e w a b).elim ρ (algebraMap F2 R)

/-- The value that a wire, or the constant 1, takes. -/
def optVal (ρ : Q → R) (c : I → R) (e : ℕ) (a : Option W) : R := a.elim 1 (Γ.val ρ c e)

variable (ρ : Q → R) (c : I → R)

@[simp] theorem val_zero (w : W) : Γ.val ρ c 0 w = c (Γ.inp w) := rfl

@[simp] theorem optVal_none (e : ℕ) : Γ.optVal ρ c e none = 1 := rfl

@[simp] theorem optVal_some (e : ℕ) (w : W) : Γ.optVal ρ c e (some w) = Γ.val ρ c e w := rfl

/-- The recursion that defines the values, in terms of `coefVal` and `optVal`. -/
theorem val_succ (e : ℕ) (w : W) :
    Γ.val ρ c (e + 1) w = ∑ a, ∑ b, Γ.coefVal ρ e w a b * (Γ.optVal ρ c e a * Γ.optVal ρ c e b) := rfl

/-! ## Ring homomorphisms and subrings -/

omit [Fintype W] in
theorem map_coefVal {F : Type} [FunLike F R S] [RingHomClass F R S] (φ : F) (e : ℕ) (w : W) (a b : Option W) :
    φ (Γ.coefVal ρ e w a b) = Γ.coefVal (fun q => φ (ρ q)) e w a b := by
  unfold coefVal
  cases Γ.coef e w a b with
  | inl q => rfl
  | inr t => rcases F2.eq_zero_or_one t with rfl | rfl <;> simp

/-- Taking values commutes with ring homomorphisms. -/
theorem map_val {F : Type} [FunLike F R S] [RingHomClass F R S] (φ : F) (e : ℕ) (w : W) :
    φ (Γ.val ρ c e w) = Γ.val (fun q => φ (ρ q)) (fun i => φ (c i)) e w := by
  induction e generalizing w with
  | zero => rfl
  | succ e ih =>
    have opt (a) : φ (Γ.optVal ρ c e a) = Γ.optVal (fun q => φ (ρ q)) (fun i => φ (c i)) e a := by
      cases a
      exacts [map_one φ, ih _]
    simp only [val_succ, map_sum, map_mul, map_coefVal, opt]

/-- For tables the values are computed pointwise. -/
theorem val_apply {Y : Type} (ρ : Q → Y → R) (c : I → Y → R) (e : ℕ) (w : W) (y : Y) :
    Γ.val ρ c e w y = Γ.val (fun q => ρ q y) (fun i => c i y) e w :=
  Γ.map_val ρ c (Pi.evalRingHom (fun _ => R) y) e w

/-- Scalar public bits and scalar inputs yield scalar values. -/
theorem val_algebraMap (ρ : Q → F2) (c : I → F2) (e : ℕ) (w : W) :
    Γ.val (fun q => algebraMap F2 R (ρ q)) (fun i => algebraMap F2 R (c i)) e w = algebraMap F2 R (Γ.val ρ c e w) :=
  (Γ.map_val ρ c (algebraMap F2 R) e w).symm

/-- If the public tables and the inputs are blind to a window, then so are all values (Lemma 12.45(g)). -/
theorem val_mem_Bl {X : Type} {D : Finset X} {ρ : Q → Table X} {c : I → Table X} (hρ : ∀ q, ρ q ∈ Bl D)
    (hc : ∀ i, c i ∈ Bl D) (e : ℕ) (w : W) : Γ.val ρ c e w ∈ Bl D := fun x x' h => by
  rw [val_apply, val_apply, funext fun q => hρ q x x' h, funext fun i => hc i x x' h]

omit [Fintype W] in
/-- If the public tables are blind to a window, then so are the coefficients. -/
theorem coefVal_mem_Bl {X : Type} {D : Finset X} {ρ : Q → Table X} (hρ : ∀ q, ρ q ∈ Bl D) (e : ℕ) (w : W)
    (a b : Option W) : Γ.coefVal ρ e w a b ∈ Bl D := by
  unfold coefVal
  cases Γ.coef e w a b with
  | inl q => exact hρ q
  | inr t => exact const_mem_Bl t

/-! ## Changing names -/

/-- Renaming: a bijection for the wires, arbitrary maps for the public bits and for the inputs. -/
def rename {Q' I' W' : Type} (Γ : Layered Q I W) (q : Q → Q') (i : I → I') (σ : W' ≃ W) : Layered Q' I' W' where
  inp w := i (Γ.inp (σ w))
  coef e w a b := (Γ.coef e (σ w) (a.map σ) (b.map σ)).map q id

/-- A renamed circuit has the values of the original one, at the renamed public bits and inputs. -/
theorem val_rename {Q' I' W' : Type} [Fintype W'] (q : Q → Q') (i : I → I') (σ : W' ≃ W) (ρ : Q' → R) (c : I' → R)
    (e : ℕ) (w : W') : (Γ.rename q i σ).val ρ c e w = Γ.val (fun x => ρ (q x)) (fun x => c (i x)) e (σ w) := by
  induction e generalizing w with
  | zero => rfl
  | succ e ih =>
    have opt (a) : (Γ.rename q i σ).optVal ρ c e a = Γ.optVal (fun x => ρ (q x)) (fun x => c (i x)) e (a.map σ) := by
      cases a
      exacts [rfl, ih _]
    have coef (a b) : (Γ.rename q i σ).coefVal ρ e w a b =
        Γ.coefVal (fun x => ρ (q x)) e (σ w) (a.map σ) (b.map σ) := by
      simp only [coefVal, rename]
      cases Γ.coef e (σ w) (a.map σ) (b.map σ) <;> rfl
    simp only [val_succ, opt, coef]
    exact Fintype.sum_equiv σ.optionCongr _ _ fun a => Fintype.sum_equiv σ.optionCongr _ _ fun b => rfl

/-! ## Computing the values by Boolean circuits -/

/-- The number of Boolean gates per level. -/
def levelSize (W : Type) [Fintype W] : ℕ := 3 * (Fintype.card W + 1) ^ 3

variable {α : Type} [Bits α] [Finite Q] [Finite I]

omit [Finite I] in
/-- A circuit that computes one level from the public bits and the level before it. -/
private theorem hasCirc_level (e : ℕ) : HasCirc (fun (p : (Q → F2) × (W → F2)) w =>
    ∑ a, ∑ b, Γ.coefVal p.1 e w a b * (a.elim 1 p.2 * b.elim 1 p.2)) (levelSize W) := by
  have coef (w a b) : IsProj fun p : (Q → F2) × (W → F2) => Γ.coefVal p.1 e w a b := by
    unfold coefVal
    cases Γ.coef e w a b with
    | inl q => exact (IsProj.apply q).comp IsProj.id.fst
    | inr t => exact .const _
  have opt (a : Option W) : IsProj fun p : (Q → F2) × (W → F2) => a.elim 1 p.2 := .elim a (.const 1) IsProj.id.snd
  refine (HasCirc.pi_const fun w => HasCirc.sum univ fun a _ => HasCirc.sum univ fun b _ =>
    ((coef w a b).hasCirc (s := 0)).mul (((opt a).hasCirc (s := 0)).mul ((opt b).hasCirc (s := 0)))).mono ?_
  simp only [card_univ, Fintype.card_option, len_F2, levelSize]
  generalize Fintype.card W = n
  exact Nat.le.intro (k := 3 * (n + 1) ^ 2 - n * (n + 1)) (by
    have : n * (n + 1) ≤ 3 * (n + 1) ^ 2 := by nlinarith
    zify [this]
    ring)

/-- A form of Lemma 12.9(b): the values on the level e have a Boolean circuit of size 3e(|W| + 1)³. -/
theorem hasCirc_val (e : ℕ) : HasCirc (fun p : (Q → F2) × (I → F2) => Γ.val p.1 p.2 e) (e * levelSize W) := by
  induction e with
  | zero => exact IsProj.hasCirc (.pi fun w => (IsProj.apply (Γ.inp w)).comp IsProj.id.snd)
  | succ e ih =>
    have := (Γ.hasCirc_level e).comp ((IsProj.id.fst.hasCirc (s := 0)).prodMk ih)
    exact (this.congr fun p => funext fun w => Γ.val_succ ..).mono (by rw [add_one_mul]; omega)

end Pke.BiasedNoise.Layered
