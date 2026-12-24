import LowDegreeSharing.Degree
import LowDegreeSharing.Tightness.IndexPolynomials
import LowDegreeSharing.Tightness.Perfect

/-!
# Two servers of degree 1 or 2 meet the bound of Theorem 5.2

The server with the database sends all the index polynomials, each under its own mask. The server with the index sends
the variables, shifted by the secret, and the sum of the masks at its index.
-/

namespace LowDegreeSharing

open Finset Real

/-- The protocol, when each input of server 0 is a database `D` with side `t` and each input of server 1 is an index. -/
theorem exists_disclosure {d t : ℕ} (hd : d = 1 ∨ d = 2) {X : Fin 2 → Type} {f : (∀ i, X i) → Bool}
    (D : X 0 → (Fin (d + 1) → Fin t) → Bool) (index : X 1 → Fin (d + 1) → Fin t)
    (value : ∀ x, f x = D (x 0) (index (x 1))) :
    ∃ P : Disclosure X, P.Realizes f 0 0 ∧ P.ServersHaveDegree Set.univ d ∧ P.size = 2 * ((d + 1) * t + 1) := by
  have q (x : X 0) := (IndexPolynomials.nonempty hd fun i => if D x i then 1 else 0).some
  let Place := Fin (d + 1) × Fin t
  let send : ∀ i, X i → Bit → (Place ⊕ Place → Bit) → Option Place → Bit
    | 0, x, _, r, some p => (q x).poly p.1 p.2 (r ∘ .inl) + r (.inr p)
    | 0, _, _, _, none => 0
    | 1, y, s, r, some p => shift (index y) s (r ∘ .inl) p
    | 1, y, _, r, none => ∑ h, r (.inr (h, index y h))
  refine ⟨⟨Bit, Place ⊕ Place → Bit, fun _ => Option Place → Bit, send⟩,
    ⟨fun x yes => .of_determined (S := Bit) fun s r s' r' same => ?_, fun x no => .of_permutation (S := Bit) fun s s' => ?_⟩,
    ⟨Pi.addCommGroup, fun i _ => ⟨Pi.addCommGroup, fun x s => .pi fun w => .of_polynomial (F := Bit) ?_⟩⟩, ?_⟩
  · have same (i w) : send i (x i) s r w = send i (x i) s' r' w := congrFun (congrFun same i) w
    have shifted : shift (index (x 1)) s (r ∘ .inl) = shift (index (x 1)) s' (r' ∘ .inl) :=
      funext fun p => same 1 (some p)
    have masks := same 1 none
    have sums := sum_congr (s₁ := univ) rfl fun h _ => same 0 (some (h, index (x 1) h))
    simp only [send, sum_add_distrib] at masks sums
    rw [masks, add_left_inj] at sums
    have identity := (q (x 0)).sum_shift (index (x 1)) s (r ∘ .inl)
    rw [shifted, (q (x 0)).sum_shift, sums] at identity
    simpa [← value, yes] using identity.symm
  · let adjust (b) (p : Place) := (q (x 0)).poly p.1 p.2 b - (q (x 0)).poly p.1 p.2 (shift (index (x 1)) (s - s') b)
    have balanced (b) : ∑ h, adjust b (h, index (x 1) h) = 0 := by
      simp [adjust, (q (x 0)).sum_shift, ← value, no]
    refine ⟨_, shift_masks_injective (index (x 1)) (s - s') adjust, fun r => funext fun i => funext fun w => ?_⟩
    show send i (x i) s' _ w = send i (x i) s r w
    match i, w with
    | 0, some p => simp only [send, adjust, Sum.elim_comp_inl, Sum.elim_inr, Pi.add_apply, Function.comp_apply]; ring
    | 0, none => rfl
    | 1, some p => exact congrFun (shift_shift (index (x 1)) s s' (r ∘ .inl)) p
    | 1, none => simp only [send, Sum.elim_inr, Pi.add_apply, sum_add_distrib, balanced, add_zero, Function.comp_apply]
  · have coordinate (k : Place ⊕ Place) : HasDegreeLE (fun r : _ → Bit => r k) d := (hasDegreeLE_apply k).mono (by omega)
    match i, w with
    | 0, some p => exact .add (((q x).degree p.1 p.2).comp_affine fun _ => hasDegreeLE_apply _) (coordinate _)
    | 0, none => exact .const 0
    | 1, some p => exact (coordinate _).add (.const _)
    | 1, none => exact .sum (I := univ) fun h _ => coordinate (.inr (h, index x h))
  · have each : Nat.card (Option Place → Bit) = 2 ^ ((d + 1) * t + 1) := by simp [Place]
    simp only [Disclosure.size, each, Nat.cast_pow, Nat.cast_ofNat, logb_two_two_pow]
    simp
    ring

theorem disclosure_is_tight : DisclosureIsTight := by
  rintro N d X f hN hd ⟨database, index, value⟩
  set side := (N : ℝ) ^ (1 / (d + 1) : ℝ) with hside
  have one : 1 ≤ side := one_le_rpow (mod_cast hN) (by positivity)
  -- Lay the database out in a square or a cube.
  obtain ⟨place⟩ : Nonempty (Fin N ↪ (Fin (d + 1) → Fin ⌈side⌉₊)) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    simp only [Fintype.card_fun, Fintype.card_fin, ← Nat.cast_le (α := ℝ), Nat.cast_pow]
    refine le_of_eq_of_le ?_ (pow_le_pow_left₀ (by linarith) (Nat.le_ceil side) _)
    rw [hside, one_div, ← Nat.cast_add_one, rpow_inv_natCast_pow N.cast_nonneg d.add_one_ne_zero]
  obtain ⟨P, realizes, degree, size⟩ := exists_disclosure (f := f) hd
    (fun x => Function.extend place (database x) fun _ => false) (fun y => place (index fun | 0 => y)) fun x => by
      rw [value, place.injective.extend_apply]
      exact congrArg _ (congrArg _ (funext fun | 0 => rfl))
  have three : (d + 1 : ℝ) ≤ 3 := mod_cast (by omega : d + 1 ≤ 3)
  refine ⟨P, realizes, degree, ?_⟩
  linarith [mul_le_mul_of_nonneg_right three (Nat.cast_nonneg ⌈side⌉₊), Nat.ceil_lt_add_one (zero_le_one.trans one)]

end LowDegreeSharing
