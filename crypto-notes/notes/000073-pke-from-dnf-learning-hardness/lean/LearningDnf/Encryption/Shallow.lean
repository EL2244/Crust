import LearningDnf.Encryption.Translation
import LearningDnf.LookupGenerator

/-! # A lookup generator is a shallow weak pseudorandom function

With the pointers written as unit vectors, a lookup is an inner product, so an output is a formula of small depth. The
scheme wants a uniform key k. So the public input holds k plus these unit vectors, which is uniform and tells
nothing. -/

noncomputable section
namespace LearningDnf.Encryption
open Pke Finset
open Pke.Split (HasTower)

section
variable {α J : Type} [Bits α] [Fintype J] {g : J → α → F2} {D S d : ℕ}

theorem layers_sum (h : ∀ j, HasTower (g j) D S) : HasTower (fun x => ∑ j, g j x) (D + 1) (Fintype.card J * S + 1) :=
  ((Split.IsAffine.hasTower (f := fun y : J → F2 => ∑ j, y j) (by fun_prop)).subst (f := fun x j => g j x)
    fun j => h j.1).mono le_rfl (by simp)

theorem layers_prod (h : ∀ j, HasTower (g j) D S) (few : Fintype.card J ≤ 2 ^ d) :
    HasTower (fun x => ∏ j, g j x) (D + 1 + d) (Fintype.card J * S + (Fintype.card J + 1) ^ 2) :=
  have program : HasProg (fun y : J → F2 => ∏ j, y j) (Fintype.card J) :=
    (HasProg.prod_const univ fun j _ => IsAffine.hasProg (f := fun y : J → F2 => y j) (by fun_prop)).mono (by simp)
  ((Split.HasProg.hasTower program few).subst (f := fun x j => g j x) fun j => h j.1).mono le_rfl (by simp)

/-- A sum of 2^b products of K inner products has few layers, and a small branching program. -/
theorem sum_of_products_is_shallow {b K : ℕ} {u v : α → V b → Fin K → V b → F2} (hu : ∀ i k p, IsAffine (u · i k p))
    (hv : ∀ i k p, IsAffine (v · i k p)) (short : K ≤ 2 ^ b) (few : K ≤ 2 ^ d) :
    HasTower (fun x => ∑ i, ∏ k, ∑ p, u x i k p * v x i k p) (d + 4) (16 * (2 ^ b) ^ 3) ∧
      HasProg (fun x => ∑ i, ∏ k, ∑ p, u x i k p * v x i k p) (16 * (2 ^ b) ^ 3) := by
  have pair (i k p) := (hu i k p).hasProg.mul (hv i k p).hasProg
  have card : Fintype.card (V b) = 2 ^ b := by simp
  have pos : 1 ≤ 2 ^ b := b.two_pow_pos
  have cube : 1 ≤ (2 ^ b) ^ 3 := Nat.pow_pos pos
  constructor
  · refine (layers_sum fun i => layers_prod (d := d)
      (fun k => layers_sum fun p => Split.HasProg.hasTower (j := 1) (pair i k p) le_rfl)
      (by simpa using few)).mono (by omega) ?_
    rw [card, Fintype.card_fin]
    calc _ ≤ 2 ^ b * (2 ^ b * (2 ^ b * (1 + 1 + 1) ^ 2 + 2 ^ b) + (2 ^ b + 2 ^ b) ^ 2) + 2 * (2 ^ b) ^ 3 := by gcongr; omega
      _ = _ := by ring
  · refine (HasProg.sum_const univ fun i _ => .prod_const univ fun k _ => .sum_const univ fun p _ => pair i k p).mono ?_
    rw [card_univ, card_univ, card, Fintype.card_fin]
    calc _ ≤ 2 ^ b * (2 ^ b * (2 ^ b * (1 + 1) + 2 ^ b)) + 13 * (2 ^ b) ^ 3 := by gcongr; omega
      _ = _ := by ring
end

theorem hasWeakPrf_of_generator {n b K d L : ℕ} (G : LookupGenerator (V (4 * n + 3)) (V b) (Fin K) (V b) L)
    (short : K ≤ 2 ^ b) (few : K ≤ 2 ^ d) : WeakPrfs.Lin.HasWeakPrf n (3 * b + 4) (d + 4) L := by
  obtain ⟨κ, hκ, ⟨cell⟩⟩ : ∃ κ ≤ (2 ^ b) ^ 3, Nonempty (V b × Fin K × V b ≃ Fin κ) :=
    ⟨2 ^ b * (K * 2 ^ b), by rw [pow_three]; gcongr, ⟨Fintype.equivOfCardEq (by simp)⟩⟩
  have size : 2 ^ (3 * b + 4) = 16 * (2 ^ b) ^ 3 := by ring
  let f (key : V κ) (x : V (κ + κ)) : F2 :=
    ∑ i, ∏ k, ∑ p, (key (cell (i, k, p)) + left x (cell (i, k, p))) * right x (cell (i, k, p))
  let flat (S : V b → Fin K → V b → F2) : V κ := fun c => S (cell.symm c).1 (cell.symm c).2.1 (cell.symm c).2.2
  let units (ω : G.Ω) : V κ := flat fun i k p => if G.pointer ω i k = p then 1 else 0
  have output (ω key a) :
      f key (Fin.append (key + units ω) (flat (G.table ω a))) = ∑ i, ∏ k, G.table ω a i k (G.pointer ω i k) := by
    simp only [f, left_append, right_append, Pi.add_apply, add_add_cancel_left]
    simp [units, flat]
  obtain ⟨layers, program⟩ := sum_of_products_is_shallow (α := V κ × V (κ + κ))
    (u := fun x i k p => x.1 (cell (i, k, p)) + left x.2 (cell (i, k, p))) (v := fun x i k p => right x.2 (cell (i, k, p)))
    (fun _ _ _ => by unfold left; fun_prop) (fun _ _ _ => by unfold right; fun_prop) short few
  refine ⟨κ, κ + κ, f, by omega, by omega, size ▸ layers, size ▸ program, G.Ω, inferInstance, inferInstance,
    fun ω key a => Fin.append (key + units ω) (flat (G.table ω a)), fun ω => ?_, ?_⟩
  · exact IsShift.comp (g := fun (h : V κ) a => Fin.append h (flat (G.table ω a))) (IsProj.isShift (by fun_prop))
      (IsShift.id.add_const _)
  · -- Draw the sum h = key + units in place of the key.
    let redraw : G.Ω × V κ ≃ V κ × G.Ω := ⟨fun p => (p.2 + units p.1, p.1), fun p => (p.2, p.1 + units p.2),
      fun p => Prod.ext rfl (add_add_cancel_right ..), fun p => Prod.ext (add_add_cancel_right ..) rfl⟩
    have random := Indist.shift_advice G.random (Φ := fun (h : V κ) x => (fun a => Fin.append h (flat (x.1 a)), x.2))
      fun h => IsProj.isShift (by simp only [flat]; fun_prop)
    rw [← law_equiv redraw, ← law_equiv ((redraw.prodCongr (.refl _)).trans (Equiv.prodAssoc ..))] at random
    simp only [output, WeakPrfs.Lin.lv, Nat.cast_pow, Nat.cast_ofNat]
    exact random

/-- **The condition (Shallow).** With at most 2^d lookups in a product, the function has depth d + 4 and size 2^(4b). -/
theorem shallow_of_generator {A K b L n w D d : ℕ} (h : HasLookupGenerator A K b L) (addresses : 4 * n + 3 ≤ A) (long : 5 ≤ b)
    (pos : 0 < K) (short : K ≤ 2 ^ b) (few : K ≤ 2 ^ d) (size : 4 * b ≤ w) (depth : d + 4 ≤ D) :
    Generic.ShallowWeakPrf n w D L := by
  obtain ⟨G⟩ := h.mono pos addresses le_rfl le_rfl le_rfl
  obtain ⟨d', rfl⟩ : ∃ d', D = d' + 4 := ⟨D - 4, by omega⟩
  exact shallowWeakPrf_of_hasWeakPrf
    (hasWeakPrf_of_generator G short (few.trans (Nat.pow_le_pow_right two_pos (by omega)))) (by omega)

end LearningDnf.Encryption
