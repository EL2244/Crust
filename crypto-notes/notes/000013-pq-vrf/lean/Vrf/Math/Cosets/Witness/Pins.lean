import Vrf.Math.Cosets.Witness
/-! # Instances at the edge of each premise, and values of the definitions -/
noncomputable section
namespace Vrf.Math.Cosets.Witness
open Common Digest Vrf.Math.Ring
open scoped ENNReal

theorem dvd_of_even {d q j : ℕ} [Pow2 d] [Pow2 q] (hd : 1 < d) (hj : j ≤ d) {a : Poly d ℤ} (h : ∀ u, ((2 : ℕ) : ℤ) ∣ a u) :
    (1 + X) ^ j ∣ cast (ZMod q) a := by
  obtain ⟨y, rfl⟩ := natCast_dvd.2 h
  obtain ⟨v, hv⟩ := Cosets.two (q := q) hd
  rw [map_mul, map_natCast, Nat.cast_ofNat, hv]
  exact ((pow_dvd_pow _ hj).mul_left _).mul_right _
/-- One vector meets both premises: (1 + X)^252 is nonzero modulo 2 and no multiple of (1 + X)^253 modulo 2^15. It is a
multiple of (1 + X)^252, so it is no unit and sits at the edge for windows of 4. -/
theorem both : let x : Fin 1 → Poly 256 ℤ := fun _ => (1 + X) ^ 252
    Nonzero (2 ^ 1) x ∧ Shallow 32768 (256 - 4 + 1) x ∧ ¬ Shallow 32768 (256 - 4) x := by
  have two : ¬ (2 : Poly 256 (ZMod 32768)) = 0 := by decide +kernel
  have sh : ¬ (1 + X) ^ 253 ∣ cast (ZMod 32768) ((1 + X) ^ 252 : Poly 256 ℤ) := fun ⟨c, hc⟩ => by
    rw [map_pow, map_add, map_one, map_X, ← gen_eq (by norm_num)] at hc
    have u := ((Commute.all _ c).isNilpotent_mul_right (gen_nilpotent (d := 256) (q := 32768))).isUnit_one_sub
    have z : gen 256 32768 ^ 252 = 0 := u.mul_left_eq_zero.1 (by linear_combination hc)
    obtain ⟨v, hv⟩ := two_eq_gen (d := 256) (q := 32768)
    exact two (by rw [hv, pow_add _ 252 4, z, zero_mul, mul_zero])
  refine ⟨by_contra fun h => sh ?_, ⟨0, sh⟩, fun ⟨_, h⟩ => h (by simp)⟩
  exact dvd_of_even (by norm_num) (by norm_num) fun u => by_contra fun k => h ⟨0, u, k⟩
/-- The power 2^s cannot be lowered: 2 + 2X is nonzero modulo 4 and zero modulo 2, and modulo 8 in degree 2 its ideal
holds 4 and not 2. -/
theorem contains_sharp : let x : Unit → Poly 2 ℤ := fun _ => 2 + 2 * X
    Nonzero (2 ^ 2) x ∧ ¬ Nonzero (2 ^ 1) x ∧ (4 : Poly 2 (ZMod 8)) ≠ 0 ∧ ¬ ∃ g, g * cast (ZMod 8) (x ()) = 2 :=
  ⟨⟨(), 0, by decide⟩, fun ⟨(), u, h⟩ => h (by fin_cases u <;> decide), by decide, by decide +kernel⟩
/-- A·x, A modulo m, the view and a place, at numbers. -/
theorem values : let A : Mat Unit (Fin 2) 2 8 := fun _ => ![.of ![1, 6], .of ![7, 3]]
    let x : Fin 2 → Poly 2 ℤ := ![.of ![1, 1], .of ![0, 2]]
    app A x () = .of ![5, 5] ∧ low 4 A () = ![![1, 2], ![3, 3]] ∧
    view 4 (.of ![0, 1]) x (fun _ => .of ![1, 2]) A = (low 4 A, fun _ => .of ![3, 6]) ∧
    place (a := 3) (m := 4) (d := 8) (by norm_num) 2 = 5 := by
  unfold view; decide +kernel
theorem share_eq {q m : ℕ} [NeZero q] {S : Set (ZMod q)} [DecidablePred (· ∈ S)] {k : ℕ}
    (h : ∀ r : ZMod q, Fintype.card {y : ZMod q // r + m * y ∈ S} ≤ k) (r : ZMod q) (e : Fintype.card {y : ZMod q // r + m * y ∈ S} = k) :
    share m S = k / q := by
  have c (r : ZMod q) : (unif (ZMod q)).toOuterMeasure {y | r + m * y ∈ S} = (Fintype.card {y : ZMod q // r + m * y ∈ S} : ℕ) / q := by
    rw [PMF.toOuterMeasure_uniformOfFintype_apply, ZMod.card]; rfl
  refine le_antisymm (iSup_le fun r => ?_) (le_iSup_of_le r (by rw [c, e]))
  rw [c]; exact ENNReal.div_le_div_right (Nat.cast_le.2 (h r)) _
/-- The 5 residues from -2 on, modulo 16, hold 2 of the 4 residues of one coset of 4·(Z/16). This is the bound ⌈5/4⌉/4. -/
theorem share_value : (∀ y : ZMod 16, y ∈ interval 16 (-2) 5 ↔ y ∈ ({14, 15, 0, 1, 2} : Finset (ZMod 16))) ∧
    share 4 (interval 16 (-2) 5) = 2 / 4 ∧ 5 ⌈/⌉ 4 = 2 := by
  have h (y : ZMod 16) : y ∈ interval 16 (-2) 5 ↔ y ∈ ({14, 15, 0, 1, 2} : Finset (ZMod 16)) := by
    refine ⟨fun ⟨n, a, b, e⟩ => ?_, fun k => ⟨y.valMinAbs, ?_⟩⟩
    · subst e; push_cast at b; interval_cases n <;> decide
    · revert y; decide
  refine ⟨h, ?_, by decide⟩
  rw [show interval 16 (-2) 5 = ({14, 15, 0, 1, 2} : Finset (ZMod 16)) from Set.ext h, share_eq (k := 8) (by decide) 2 (by decide),
    ENNReal.div_eq_div_iff] <;> norm_num
theorem map_ne {α β : Type} [Fintype α] [Nonempty α] {f g : α → β} (a : α) (h : ∀ b, f b ≠ g a) : (unif α).map f ≠ (unif α).map g :=
  fun e => by
    have : g a ∈ ((unif α).map g).support := (PMF.mem_support_map_iff ..).2 ⟨a, PMF.mem_support_uniformOfFintype a, rfl⟩
    obtain ⟨b, -, hb⟩ := (PMF.mem_support_map_iff ..).1 (e ▸ this)
    exact h b hb
/-- The view matters. Take degree 2, q = 8, r = s = 1 and x = (1 + X). With c = 1 the premises hold, and the shift by 2^s
in place of 2^(s + r) changes the joint law. With c = 0 and z = x, so does the shift by 2^(s + r). -/
theorem view_matters : let x : Unit → Poly 2 ℤ := fun _ => 1 + X
    let U := unif ((Unit → Poly 2 (ZMod 8)) × Mat Unit Unit 2 8)
    (∃ u, ¬ 2 ^ 1 ∣ (1 : Poly 2 ℤ) u) ∧ Nonzero (2 ^ 1) x ∧
    (U.map fun K => (view 2 1 0 K.1 K.2, fun i => app K.2 x i + 2)) ≠ (U.map fun K => (view 2 1 0 K.1 K.2, app K.2 x)) ∧
    (U.map fun K => (view 2 0 x K.1 K.2, fun i => app K.2 x i + 4)) ≠ U.map fun K => (view 2 0 x K.1 K.2, app K.2 x) := by
  refine ⟨by decide, ⟨(), 0, by decide⟩, map_ne 0 fun K e => ?_, map_ne 0 fun K e => ?_⟩
  · have a := congrArg (·.1.1) e; have b := congrArg (·.2) e
    dsimp only [view] at a b
    generalize K.2 = A at a b; revert A; decide +kernel
  · have a := congrArg (·.1.2) e; have b := congrArg (·.2) e
    simp only [view, map_zero, zero_mul, zero_add] at a b
    generalize K.2 = A at a b; revert A; decide +kernel
/-- At d = 256 and q = 2^15, with x = (2), all coefficients of a·x lie among 4,096 residues with chance at most 8^-256. -/
theorem box_at : (unif (Fin 1 → Poly 256 (ZMod 32768))).toOuterMeasure
    {a | ∀ u, (∑ l, a l * cast (ZMod 32768) (const 2 : Poly 256 ℤ)) u ∈ interval 32768 (-2048) 4096} ≤ 8⁻¹ ^ 256 := by
  have := boxRow (q := 32768) 2 _ nonzero 0 fun _ => interval 32768 (-2048) 4096
  simp only [zero_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
  refine this.trans (pow_le_pow_left' ((share_interval_le (m := 4) (n := 8192) (k := 1024) _ (by norm_num)).trans_eq ?_) _)
  rw [← one_div, ENNReal.div_eq_div_iff] <;> norm_num
/-- Intervals of 4,096 residues that start where the view says meet the premise on shares with ρ = 1/8, at r = 1, s = 2. -/
theorem givenBox_met (v : (Fin 1 → Fin 1 → Fin 256 → ℕ) × (Fin 1 → Poly 256 (ZMod 32768))) (i : Fin 1) (u : Fin 256) :
    share (2 ^ (2 + 1)) (interval 32768 ((v.2 i u).val + v.1 i 0 u) 4096) ≤ 8⁻¹ := by
  refine (share_interval_le (m := 8) (n := 4096) (k := 512) _ (by norm_num)).trans_eq ?_
  rw [← one_div, ENNReal.div_eq_div_iff] <;> norm_num
/-- Characters on rows and on chosen places that are not trivial on the multiples of 4. -/
theorem characters : (∃ (χ : AddChar (Fin 1 → Poly 256 (ZMod 32768)) ℂ) (y : Fin 1 → Poly 256 (ZMod 32768)),
      χ (fun i => 2 ^ 2 * y i) ≠ 1) ∧
    ∃ (χ : AddChar (Fin 2 → ZMod 32768) ℂ) (w : Fin 2 → ZMod 32768), χ (fun j => 2 ^ 2 * w j) ≠ 1 := by
  obtain ⟨χ, w, h⟩ := character
  refine ⟨⟨χ.compAddMonoidHom (AddMonoidHom.mk' (fun y => y 0 0) fun _ _ => rfl), fun _ => .of fun _ => w, ?_⟩,
    χ.compAddMonoidHom (AddMonoidHom.mk' (fun y => y 0) fun _ _ => rfl), fun _ => w, h⟩
  exact (congrArg χ (two_pow_mul_apply ..)).trans_ne h
end Vrf.Math.Cosets.Witness
