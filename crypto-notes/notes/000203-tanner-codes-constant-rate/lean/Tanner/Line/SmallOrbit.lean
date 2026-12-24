import Tanner.Line.FixedPoints

/-!
# The orbit of a parabolic fixed point is as small as it can be

Suppose that the elements whose only fixed point is `a` form, with `1`, a subgroup `T` of order `Q > 3`. One should
think of the translations, with `a = ∞`. The orbit of `a` has size `n = 1 + k Q`, and its stabilizer has order `Q d`
with `d < Q`. By the count in `FixedPoints.lean`, `(Q - 2) n + 2` divides `n Q d`, which forces `k ≤ 1`. So `T` is
transitive on the rest of the orbit.
-/

noncomputable section

namespace Tanner.Dickson
open Finset MulAction Classical

/-- The arithmetic of the argument, with `Q = r + 2`. -/
theorem le_one_of_dvd {r k d : ℕ} (hr : 2 ≤ r) (hd₀ : 0 < d) (hd : d ≤ r + 1)
    (h : (1 + k * (r + 2)) * r + 2 ∣ (1 + k * (r + 2)) * ((r + 2) * d)) : k ≤ 1 := by
  -- After cancelling `Q`, the number `1 + k r` divides `2 k d`, and hence `2 d`.
  have h₁ : 1 + k * r ∣ (1 + k * r) * d + 2 * k * d :=
    Nat.dvd_of_mul_dvd_mul_left (k := r + 2) (by omega) (by convert h using 1 <;> ring)
  have h₂ : 1 + k * r ∣ 2 * k * d * r := ((Nat.dvd_add_right (dvd_mul_right _ _)).1 h₁).mul_right r
  obtain ⟨c, hc⟩ : 1 + k * r ∣ 2 * d := (Nat.dvd_add_right h₂).1 ⟨2 * d, by ring⟩
  by_contra hk
  have two : 2 * r ≤ k * r := Nat.mul_le_mul_right r (by omega)
  obtain rfl : c = 1 := by
    rcases c with _ | _ | c
    · omega
    · rfl
    · have := Nat.mul_le_mul_left (1 + k * r) (show 2 ≤ c + 1 + 1 by omega)
      omega
  obtain rfl | three : k = 2 ∨ 3 ≤ k := by omega
  · omega
  · have := Nat.mul_le_mul_right r three
    omega

variable {G X : Type} [Group G] [MulAction G X] [Fintype G] {T : Subgroup G} {a b x : X}

/-- `T` acts freely on the orbit of `a` with `a` removed. -/
theorem exists_ncard_orbit_eq [Finite X] (hT : ∀ g, g ∈ T ↔ g = 1 ∨ FixesOnly g a) :
    ∃ k, (orbit G a).ncard = 1 + k * Nat.card T := by
  have fixed (t : T) (ht : t ∈ univ.erase 1) : (fixedBy (orbit G a) t).ncard = 1 := by
    have only := ((hT t).1 t.2).resolve_left fun h => ne_of_mem_erase ht (Subtype.ext h)
    exact Set.ncard_eq_one.2 ⟨⟨a, mem_orbit_self a⟩,
      Set.ext fun x => Subtype.ext_iff.trans ((only x).trans (Subtype.ext_iff (a2 := ⟨a, _⟩)).symm)⟩
  have one : (fixedBy (orbit G a) (1 : T)).ncard = (orbit G a).ncard := by simp [fixedBy]
  have burnside := sum_ncard_fixedBy T (orbit G a)
  have order := card_erase_add_one (mem_univ (1 : T))
  rw [← add_sum_erase _ _ (mem_univ 1), sum_congr rfl fixed, one, sum_const, smul_eq_mul, mul_one] at burnside
  rw [card_univ] at order
  have pos : 0 < (orbit G a).ncard := (Set.ncard_pos (Set.toFinite _)).2 ⟨a, mem_orbit_self a⟩
  refine ⟨Nat.card (orbitRel.Quotient T (orbit G a)) - 1, ?_⟩
  rw [Nat.sub_mul, Nat.card_eq_fintype_card (α := T)]
  omega

variable [Nontrivial X]

theorem card_eq_card_parabolics_add_one (hT : ∀ g, g ∈ T ↔ g = 1 ∨ FixesOnly g a) :
    Nat.card T = #(parabolics G a) + 1 := by
  rw [← card_insert_of_notMem (a := 1) fun h => (mem_parabolics.1 h).ne_one rfl, Nat.card_eq_fintype_card]
  exact Fintype.card_of_subtype _ fun g => by simp [hT]

/-- The stabilizer of `a` permutes the parabolic elements by conjugation, and only members of `T` commute with one. -/
theorem FixesOneOrTwo.card_stabilizer_le (H : FixesOneOrTwo G X) {t : G} (ht : FixesOnly t a) :
    Nat.card (stabilizer G a) ≤ (#(parabolics G a) + 1) * #(parabolics G a) := by
  have centralizer (g : G) (fixes : g • a = a) (commutes : g * t = t * g) : g = 1 ∨ FixesOnly g a := by
    refine or_iff_not_imp_left.2 fun ne x => ⟨fun hx => ?_, fun h => h ▸ fixes⟩
    by_contra hxa
    -- Otherwise `g` would fix `t x`, `x` and `a`.
    refine ne (H.eq_one (x := t • x) (mt (ht x).1 hxa) (fun h => ?_) hxa ?_ hx fixes)
    · exact hxa (MulAction.injective t (h.trans ht.smul_eq.symm))
    · rw [← mul_smul, commutes, mul_smul, hx]
  rw [← card_filter_smul_eq G (mem_orbit_self a)]
  refine card_le_mul_card_image_of_maps_to (f := fun g => g * t * g⁻¹)
    (fun g hg => mem_parabolics.2 ((mem_filter.1 hg).2 ▸ ht.conj g)) _ fun t' _ => ?_
  rcases eq_empty_or_nonempty {g ∈ ({g | g • a = a} : Finset G) | g * t * g⁻¹ = t'} with empty | ⟨k, hk⟩
  · simp [empty]
  obtain ⟨hka, rfl⟩ : k • a = a ∧ k * t * k⁻¹ = t' := by simpa using hk
  refine (card_le_card_of_injOn (k⁻¹ * ·) (fun g hg => ?_) fun _ _ _ _ => mul_left_cancel).trans (card_insert_le 1 _)
  obtain ⟨hga, same⟩ : g • a = a ∧ g * t * g⁻¹ = k * t * k⁻¹ := by simpa using hg
  simpa using centralizer (k⁻¹ * g) (by rw [mul_smul, hga, inv_smul_eq_iff, hka])
    (by simpa [mul_assoc] using congrArg (k⁻¹ * · * g) same)

variable [Fintype X]

/-- The orbit of `a` has at most `|T| + 1` points. -/
theorem FixesOneOrTwo.ncard_orbit_le (H : FixesOneOrTwo G X) (hT : ∀ g, g ∈ T ↔ g = 1 ∨ FixesOnly g a)
    (large : 3 < Nat.card T) : (orbit G a).ncard ≤ Nat.card T + 1 := by
  have order := card_eq_card_parabolics_add_one hT
  obtain ⟨r, hr⟩ : ∃ r, #(parabolics G a) = r + 1 := ⟨#(parabolics G a) - 1, by omega⟩
  obtain ⟨t, ht⟩ := card_pos.1 (show 0 < #(parabolics G a) by omega)
  obtain ⟨k, hk⟩ := exists_ncard_orbit_eq hT
  obtain ⟨d, hd⟩ : Nat.card T ∣ Nat.card (stabilizer G a) := Subgroup.card_dvd_of_le fun g hg =>
    ((hT g).1 hg).elim (fun h => h ▸ one_smul G a) FixesOnly.smul_eq
  have divides := H.dvd_card hr
  have small := H.card_stabilizer_le (mem_parabolics.1 ht)
  have pos : 0 < d := Nat.pos_of_mul_pos_left (hd ▸ Nat.card_pos)
  rw [← Nat.card_eq_fintype_card, ← ncard_orbit_mul_card_stabilizer G a, hk, hd, order, hr] at divides
  rw [hd, order, hr] at small
  have := Nat.mul_le_mul_right (Nat.card T)
    (le_one_of_dvd (by omega) pos (Nat.le_of_mul_le_mul_left small (by omega)) divides)
  omega

/-- If `b ≠ a` is the fixed point of another parabolic element, then the orbit of `a` consists of `a` and `T b`. -/
theorem FixesOneOrTwo.orbit_eq_insert (H : FixesOneOrTwo G X) (hT : ∀ g, g ∈ T ↔ g = 1 ∨ FixesOnly g a)
    (large : 3 < Nat.card T) {g : G} (hb : FixesOnly g b) (ne : b ≠ a) :
    orbit G a = insert a (Set.range fun t : T => (t : G) • b) := by
  have order := card_eq_card_parabolics_add_one hT
  obtain ⟨t, ht⟩ := card_pos.1 (show 0 < #(parabolics G a) by omega)
  have mem : b ∈ orbit G a := orbit_eq_iff.1 (H.orbit_eq (mem_parabolics.1 ht) hb)
  have free : Function.Injective fun t : T => (t : G) • b := fun t t' same =>
    Subtype.ext <| inv_mul_eq_one.1 <| ((hT _).1 (t⁻¹ * t').2).resolve_right fun only =>
      ne ((only b).1 ((mul_smul _ _ b).trans (inv_smul_eq_iff.2 same.symm)))
  have misses : a ∉ Set.range fun t : T => (t : G) • b := fun ⟨t, h⟩ =>
    ne (MulAction.injective (t : G) (h.trans (((hT t).1 t.2).elim (by simp [·]) (·.smul_eq.symm))))
  refine (Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)).symm
  · exact Set.insert_subset (mem_orbit_self a) (Set.range_subset_iff.2 fun t => mem_orbit_of_mem_orbit _ mem)
  · rw [Set.ncard_insert_of_notMem misses, ← Nat.card_coe_set_eq (Set.range _), Nat.card_range_of_injective free]
    exact H.ncard_orbit_le hT large

end Tanner.Dickson
