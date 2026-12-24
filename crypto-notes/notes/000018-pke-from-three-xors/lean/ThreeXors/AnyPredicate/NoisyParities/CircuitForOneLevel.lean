import ThreeXors.AnyPredicate.NoisyParities.NoisySamplesAndSteps
import ThreeXors.Background.Circuits.AffineMapsOfGroups
import ThreeXors.Background.RandomizedEncodings.PolynomialTimeLocalEncoding

/-! # The circuit for one level of composition

For each output, one level looks up k words, applies the predicate bit by bit, and applies a fixed function to the
result and one more bit. We bound the size of this circuit (`hasCirc_composition_level`), and prepare the hybrid
argument, which replaces one bit of every key word at a time.

This belongs to step 2 of the plan in `NoisySamplesAndSteps`. The main theorem does not need it. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace NoisyParity
open Pke Finset Pke.Keys Pke.WeakPrfs.Lin Classical

/-- The gates for the n outputs of one level number at most 2^(4τ + 4). -/
theorem composition_level_size_le {n u k h h' τ : ℕ} (hn : n ≤ 2 ^ τ) (hu : u ≤ τ) (hk : k ≤ τ) (hh : h ≤ τ)
    (hh' : h' ≤ τ) :
    n * (2 ^ h * 2 * (h + 1 + 2 * h') + (h * (2 ^ k * (k + 2)) + k * (2 ^ u * (u + 2 * h)))) ≤ 2 ^ (4 * τ + 4) := by
  have t := Nat.lt_two_pow_self (n := τ)
  have u1 := Nat.pow_le_pow_right two_pos hu
  have k1 := Nat.pow_le_pow_right two_pos hk
  have h1 := Nat.pow_le_pow_right two_pos hh
  rw [show 2 ^ (4 * τ + 4) = 2 ^ τ * (2 ^ τ * (2 ^ τ * 2 ^ τ) * 16) by ring]
  generalize 2 ^ τ = X at *
  have y1 : 2 ^ h * 2 * (h + 1 + 2 * h') ≤ X * 2 * (X * 3) := Nat.mul_le_mul (Nat.mul_le_mul_right _ h1) (by omega)
  have y2 : h * (2 ^ k * (k + 2)) ≤ X * (X * (X * 2)) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul k1 (by omega))
  have y3 : k * (2 ^ u * (u + 2 * h)) ≤ X * (X * (X * 3)) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul u1 (by omega))
  have y4 : X * X ≤ X * (X * X) := Nat.mul_le_mul_left _ (Nat.le_mul_self X)
  rw [show X * 2 * (X * 3) = X * X * 6 by ring] at y1
  rw [show X * (X * (X * 2)) = X * (X * X) * 2 by ring] at y2
  rw [show X * (X * (X * 3)) = X * (X * X) * 3 by ring] at y3
  exact Nat.mul_le_mul hn (by omega)

/-- The size of one level, given circuits for the key words x, the positions `pl` and the extra bits y. Each function `f
i` is computed by its truth table. -/
theorem hasCirc_composition_level {α I : Type} [Bits α] [Fintype I] {u k h h' τ a b d : ℕ} (P : V k → F2) (sh : V h)
    (f : I → V h → F2 → V h') {x : α → V u → V h} {pl : α → I → Fin k → V u} {y : α → I → F2} (hx : HasCirc x a)
    (hp : HasCirc pl b) (hy : HasCirc y d) (hn : Fintype.card I ≤ 2 ^ τ) (hu : u ≤ τ) (hk : k ≤ τ) (hh : h ≤ τ)
    (hh' : h' ≤ τ) :
    HasCirc (fun z i => f i (mix P sh fun j => x z (pl z i j)) (y z i)) (2 ^ (4 * τ + 4) + (a + (b + d))) := by
  let T := (V u → V h) × (I → Fin k → V u) × (I → F2)
  -- One lookup, the predicate on all h bits, and then one whole output.
  have lk (i : I) (j : Fin k) : HasCirc (fun z : T => z.1 (z.2.1 i j)) (2 ^ u * (u + 2 * h)) := by
    have := HasCirc.lookup (ν := V u) (T := fun z : T => z.1) (a := fun z : T => z.2.1 i j) (s := 0) (t := 0)
      (IsProj.hasCirc (by unfold T; fun_prop)) (IsProj.hasCirc (by unfold T; fun_prop))
    exact this.mono (by simp)
  have mx : HasCirc (mix P sh) (h * (2 ^ k * (k + 2))) := by
    have := HasCirc.pi_const (δ := fun _ : Fin h => F2) (f := mix P sh) (s := 2 ^ k * (k + 2)) fun t =>
      (((HasCirc.table fun w : V k => sh t + P w).mono (by simp)).comp_proj (f := fun (ws : Fin k → V h) j => ws j t)
         (by fun_prop))
    rwa [Fintype.card_fin] at this
  have one (i : I) : HasCirc (fun z : T => f i (mix P sh fun j => z.1 (z.2.1 i j)) (z.2.2 i))
      (2 ^ h * 2 * (h + 1 + 2 * h') + (h * (2 ^ k * (k + 2)) + k * (2 ^ u * (u + 2 * h)))) := by
    have l := HasCirc.pi_const (δ := fun _ : Fin k => V h) (f := fun (z : T) j => z.1 (z.2.1 i j)) (lk i)
    rw [Fintype.card_fin] at l
    have tb : HasCirc (fun q : V h × F2 => f i q.1 q.2) (2 ^ h * 2 * (h + 1 + 2 * h')) :=
      (HasCirc.table _).mono (by simp)
    exact tb.comp ((mx.comp l).prodMk (IsProj.hasCirc (f := fun z : T => z.2.2 i) (s := 0) (by fun_prop)))
  -- Put the outputs side by side.
  have top := HasCirc.pi_const (δ := fun _ : I => V h')
      (f := fun (z : T) i => f i (mix P sh fun j => z.1 (z.2.1 i j)) (z.2.2 i)) one
  exact (top.mono (composition_level_size_le hn hu hk hh hh')).comp (hx.prodMk (hp.prodMk hy))

/-- Two distributions are equal if they are equal for every value of the first three coins. -/
theorem lv_congr {A B C Ω Ω' α : Type} [Finite A] [Nonempty A] [Finite B] [Nonempty B] [Finite C] [Nonempty C]
    [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] {X : A × B × C × Ω → α} {Y : A × B × C × Ω' → α}
    (h : ∀ a b c, (law fun ω => X (a, b, c, ω)) = law fun ω => Y (a, b, c, ω)) : law X = law Y :=
  law_prod_congr fun a => law_prod_congr (X := fun ω => X (a, ω)) (Y := fun ω => Y (a, ω)) fun b =>
    law_prod_congr (X := fun ω => X (a, b, ω)) (Y := fun ω => Y (a, b, ω)) fun c => h a b c

/-- The key words x, with bit t of each replaced by the corresponding bit of the key y. -/
def lv_set {u h : ℕ} (t : Fin h) (x : V u → V h) (y : V u → F2) : V u → V h := fun v => Function.update (x v) t (y v)

/-- Putting a uniform key into bit t of uniform words leaves them uniform. -/
theorem lv_law_set {u h : ℕ} (t : Fin h) : (law fun p : (V u → V h) × (V u → F2) => lv_set t p.1 p.2) = unif _ :=
  IsPart.law_set (get := fun (x : V u → V h) v => x v t) (set := lv_set t)
    ⟨fun _ _ => funext fun _ => Function.update_self .., fun _ => funext fun _ => Function.update_eq_self ..,
      fun _ _ _ => funext fun _ => Function.update_idem ..⟩

end NoisyParity
