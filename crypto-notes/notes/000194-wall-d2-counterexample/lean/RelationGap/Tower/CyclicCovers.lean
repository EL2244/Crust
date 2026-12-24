import RelationGap.Tower.Levels

/-!
# Lemma 5.2(c): unrolling a level gives a level

Let φ : H → ℤ vanish on the loops round the faces. It defines an infinite cyclic cover, in which every cell has one lift for
each integer, its *storey*. We must write a 2-cochain of the cover as a coboundary on finitely many storeys.

The paper uses a determinant over 𝔽ₚ[s, s⁻¹] that is nonzero at s = 1. Dually, we expand in powers of s − 1, by induction on
the number of storeys. Solve the problem for the differences between neighbouring storeys, and sum the solution. The error
is then the same on every storey, so it comes from the base, where it is a coboundary.
-/

noncomputable section

namespace RelationGap.Tower

/-- What a 1-cochain of the cover sees of a loop in the base: its value on the lift that starts at each storey, and the
number of storeys that the lifts climb. The product describes one loop followed by another. This is the wreath product
ℤ ≀ ℤ. -/
abbrev Climb : Type := Multiplicative ℤ ≀ᵣ Multiplicative ℤ

namespace Climb

def mk (value : ℤ → ℤ) (rise : ℤ) : Climb := ⟨fun i => .ofAdd (value (-i.toAdd)), .ofAdd rise⟩
def value (x : Climb) (i : ℤ) : ℤ := (x.left (.ofAdd (-i))).toAdd
def rise (x : Climb) : ℤ := x.right.toAdd

@[simp] theorem mk_value (f : ℤ → ℤ) (n : ℤ) : (mk f n).value = f := by ext; simp [mk, value]
@[simp] theorem mk_rise (f : ℤ → ℤ) (n : ℤ) : (mk f n).rise = n := rfl
@[simp] theorem mul_rise (x y : Climb) : (x * y).rise = x.rise + y.rise := rfl

@[simp] theorem mul_value (x y : Climb) (i : ℤ) : (x * y).value i = x.value i + y.value (i + x.rise) := by
  simp [value, rise]

@[ext high] theorem ext {x y : Climb} (value : ∀ i, x.value i = y.value i) (rise : x.rise = y.rise) : x = y :=
  RegularWreathProduct.ext (funext fun i => by simpa [Climb.value] using value (-i.toAdd)) rise

/-- Take differences between neighbouring storeys. This is multiplication by s − 1. -/
def difference : Climb →* Climb :=
  .mk' (fun x => mk (fun i => x.value (i + 1) - x.value i) x.rise) fun x y => by
    ext <;> simp [add_right_comm _ 1 x.rise]; ring

theorem difference_value (x : Climb) (i : ℤ) : (difference x).value i = x.value (i + 1) - x.value i := by simp [difference]

theorem difference_surjective : Function.Surjective difference := fun x => by
  refine ⟨mk (fun i => ∑ k ∈ Finset.range i.toNat, x.value k - ∑ k ∈ Finset.range (-i).toNat, x.value (-k - 1)) x.rise,
    ext (fun i => ?_) rfl⟩
  simp only [difference_value, mk_value]
  rcases le_or_gt 0 i with h | h
  · rw [show (i + 1).toNat = i.toNat + 1 by omega, show (-(i + 1)).toNat = (-i).toNat by omega, Finset.sum_range_succ,
      Int.toNat_of_nonneg h]
    ring
  · rw [show (i + 1).toNat = i.toNat by omega, show (-i).toNat = (-(i + 1)).toNat + 1 by omega, Finset.sum_range_succ,
      show -((-(i + 1)).toNat : ℤ) - 1 = i by omega]
    ring

end Climb

variable {S J : Type} {r : J → FreeGroup S} {w : FreeGroup S} {faces : Finset (Face r)} {H : Subgroup (FreeGroup S)}
  {φ : FreeGroup S → ℤ}

/-- The storeys above each vertex can be numbered. `storey g` is the one at which the lift of the path `g` ends. -/
theorem AdditiveOn.exists_storey (hφ : AdditiveOn H φ) :
    ∃ storey : FreeGroup S → ℤ, ∀ g g', g * g'⁻¹ ∈ H → storey g = φ (g * g'⁻¹) + storey g' := by
  refine ⟨fun g => φ (g * ((g⁻¹ : FreeGroup S) : FreeGroup S ⧸ H).out), fun g g' h => ?_⟩
  have same : ((g⁻¹ : FreeGroup S) : FreeGroup S ⧸ H) = (g'⁻¹ : FreeGroup S) := QuotientGroup.eq.2 (by simpa)
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul H g'⁻¹
  simpa only [same, hk, mul_inv_cancel_left, mul_assoc] using hφ _ h _ k.2

/-- A 2-cochain `f` of the cover has the value `f d i` on the cell at storey `i` above the cell of the face `d`. On `n`
consecutive storeys, it agrees with the coboundary of some 1-cochain `c`. -/
theorem IsLevel.exists_cochain (h : IsLevel w faces H) (hφ : AdditiveOn H φ) (lifts : ∀ d ∈ faces, φ d.loop = 0)
    {storey : FreeGroup S → ℤ} (hs : ∀ g g', g * g'⁻¹ ∈ H → storey g = φ (g * g'⁻¹) + storey g') (low : ℤ) (n : ℕ)
    (f : Face r → ℤ → ℤ) (hf : ∀ d e, Glued H d e → f d = f e) :
    ∃ c : H →* Climb, (∀ g, (c g).rise = φ g) ∧
      ∀ d (hd : d ∈ faces), ∀ k < n, (c ⟨d.loop, h.loop_mem d hd⟩).value (low + k - storey d.path) = f d (low + k) := by
  classical
  induction n generalizing f with
  | zero => exact ⟨.mk' (fun g => .mk 0 (φ g)) fun x y => Climb.ext (by simp) (hφ _ x.2 _ y.2), fun _ => rfl, by simp⟩
  | succ n ih =>
    -- Solve for the differences, and sum the solution edge by edge: H is free.
    obtain ⟨c', rise', hc'⟩ := ih (fun d i => f d (i + 1) - f d i) fun d e glued => by rw [hf d e glued]
    obtain ⟨c, hc⟩ := exists_lift_of_free Climb.difference_surjective c'
    have rise (g : H) : (c g).rise = φ g := by rw [← rise', ← hc]; rfl
    -- The error on the lowest storey is a 2-cochain of the base.
    obtain ⟨ψ, additive, hψ⟩ := h.coboundary
      (fun d => if hd : d.loop ∈ H then f d low - (c ⟨d.loop, hd⟩).value (low - storey d.path) else 0)
      fun d hd e he glued => by
        have conj : (⟨_, h.loop_mem d hd⟩ * ⟨_, glued.2⟩ : H) = ⟨_, glued.2⟩ * ⟨_, h.loop_mem e he⟩ :=
          Subtype.ext glued.loop_mul
        have := congrArg (fun g => (c g).value (low - storey d.path)) conj
        have shift : low - storey d.path + φ (d.path * e.path⁻¹) = low - storey e.path := by rw [hs _ _ glued.2]; ring
        simp only [map_mul, Climb.mul_value, rise, lifts d hd, add_zero, shift] at this
        simp only [h.loop_mem d hd, h.loop_mem e he, dite_eq_left, hf d e glued]
        omega
    refine ⟨.mk' (fun g => .mk (fun i => (c g).value i + ψ g) (φ g)) fun x y => ?_, fun _ => rfl, fun d hd k hk => ?_⟩
    · ext <;> simp [rise, additive _ x.2 _ y.2, hφ _ x.2 _ y.2]; ring
    · simp only [MonoidHom.mk'_apply, Climb.mk_value]
      induction k with
      | zero => simp [hψ d hd, h.loop_mem d hd]
      | succ k ih =>
        have step := hc' d hd k (by omega)
        rw [← hc, Climb.difference_value] at step
        rw [Nat.cast_succ, ← add_assoc, add_sub_right_comm]
        linear_combination step + ih (by omega)

/-- **Lemma 5.2(c).** If the projective plane lifts to the cyclic cover defined by φ, then that cover is a level. -/
theorem IsLevel.unroll (h : IsLevel w faces H) (hφ : AdditiveOn H φ) (lifts : ∀ d ∈ faces, φ d.loop = 0)
    (hw : φ w = 0) : IsLevel w faces hφ.ker where
  mem := ⟨h.mem, hw⟩
  loop_mem d hd := ⟨h.loop_mem d hd, lifts d hd⟩
  coboundary f hf := by
    classical
    obtain ⟨storey, hs⟩ := hφ.exists_storey
    -- A cell of the cover is a cell of the base together with a storey.
    let cell := Quotient.mk ⟨_, glued_equivalence (r := r) H⟩
    obtain ⟨f', hf'⟩ := exists_factor (fun d => (cell d, storey d.path)) fun d hd e he same => by
      have glued : Glued H d e := Quotient.exact (congrArg Prod.fst same)
      exact hf d hd e he ⟨glued.1, glued.2, by simpa [hs _ _ glued.2] using congrArg Prod.snd same⟩
    obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ d ∈ faces, (storey d.path).natAbs ≤ m :=
      ⟨_, fun d => Finset.le_sup (f := fun d : Face r => (storey d.path).natAbs)⟩
    obtain ⟨c, rise, hc⟩ := h.exists_cochain hφ lifts hs (-m) (2 * m + 1) (fun d i => f' (cell d, i))
      fun d e glued => by rw [show cell d = cell e from Quotient.sound glued]
    refine ⟨fun g => if hg : g ∈ H then (c ⟨g, hg⟩).value 0 else 0, fun x hx y hy => ?_, fun d hd => ?_⟩
    · have := congrArg (Climb.value · 0) (map_mul c ⟨x, hx.1⟩ ⟨y, hy.1⟩)
      simpa [hx.1, hy.1, H.mul_mem hx.1 hy.1, rise, hx.2] using this
    · have bound := hm d hd
      have := hc d hd (storey d.path + m).toNat (by omega)
      rw [show -(m : ℤ) + (storey d.path + m).toNat = storey d.path by omega] at this
      simpa [h.loop_mem d hd, hf' d hd] using this

end RelationGap.Tower
