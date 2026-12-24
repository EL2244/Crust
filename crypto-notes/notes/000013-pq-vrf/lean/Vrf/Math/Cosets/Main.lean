import Vrf.Math.Cosets.Chain
import Vrf.Math.Cosets.Share
/-! # Proofs of the statements on uniform rows modulo a power of two

`two`, `ideals` and `contains` are in Chain, `share_interval` is in Share. -/
noncomputable section
namespace Vrf.Math.Cosets
open Common Digest Vrf.Math.Ring Finset
open scoped ENNReal
variable {d q : ℕ} {ι κ : Type}

theorem unif_map_shift {G β : Type} [Fintype G] [AddGroup G] (y : G) (F : G → β) :
    (unif G).map (fun a => F (a + y)) = (unif G).map F := by
  conv_rhs => rw [← unif_map_equiv (Equiv.addRight y), PMF.map_comp]
  rfl
/-- A sum of values of a character is 0 if a shift of the variable multiplies each by the same number other than 1. -/
theorem sum_char_eq_zero {G H : Type} [Fintype G] [AddGroup G] [AddMonoid H] (χ : AddChar H ℂ) (f : G → H) (y : G) (w : H)
    (h : ∀ a, f (a + y) = f a + w) (hw : χ w ≠ 1) : ∑ a, χ (f a) = 0 := by
  have := Equiv.sum_comp (Equiv.addRight y) fun a => χ (f a)
  simp only [Equiv.coe_addRight, h, AddChar.map_add_eq_mul, ← sum_mul] at this
  exact eq_zero_of_mul_eq_self_left hw (by rw [mul_comm, this])

variable [Pow2 d] [hq : Pow2 q] [Fintype ι]
omit hq in
theorem app_add (A B : Mat κ ι d q) (x : ι → Poly d ℤ) (i : κ) : app (A + B) x i = app A x i + app B x i := by
  simp [app, add_mul, sum_add_distrib]
omit hq in
theorem app_rank_one (y : κ → Poly d (ZMod q)) (g : ι → Poly d (ZMod q)) (x : ι → Poly d ℤ) (i : κ) :
    app (fun i l => y i * g l) x i = (∑ l, g l * cast (ZMod q) (x l)) * y i := by
  simp only [app, sum_mul]; exact sum_congr rfl fun _ _ => by ring
omit [Fintype ι] in
theorem low_add (r : ℕ) (A B : Mat κ ι d q) : low (2 ^ r) (A + fun i l => 2 ^ r * B i l) = low (2 ^ r) A := by
  funext i l u
  rcases two_pow_dvd_or (q := q) r with h | h
  · simp only [low, Pi.add_apply, Digest.Poly.add_apply, two_pow_mul_apply]
    rw [ZMod.val_add, Nat.mod_mod_of_dvd _ h, ZMod.val_mul, Nat.add_mod, Nat.mod_mod_of_dvd _ h,
      show (2 : ZMod q) ^ r = (2 ^ r : ℕ) by simp, ZMod.val_natCast, Nat.mul_mod, Nat.mod_mod_of_dvd _ h]
    simp
  · simp [low, two_pow_eq_zero (h.trans (pow_dvd_pow _ (Nat.sub_le ..)))]

variable [Fintype κ] [DecidableEq ι] [DecidableEq κ]
theorem invariant : Invariant d q ι κ := fun s x hx y => by
  obtain ⟨g, hg⟩ := contains (q := q) s x hx
  rw [← unif_map_shift (fun i l => y i * g l) (app · x)]
  congr 1; funext A i; rw [app_add, app_rank_one, hg]
theorem given : Given d q ι κ := fun r s c z x hc hx y => by
  obtain ⟨g, hg⟩ := contains (q := q) s x hx
  obtain ⟨b, hb⟩ := dvd_two_pow (q := q) hc
  rw [← unif_map_shift ((fun i => -(b * app (fun i l => y i * g l) z i), fun i l => 2 ^ r * (y i * g l)) : (κ → Poly d (ZMod q)) × Mat κ ι d q)
    fun K => (view (2 ^ r) c z K.1 K.2, app K.2 x)]
  have e (v : ι → Poly d ℤ) (i : κ) : app (fun i l => 2 ^ r * (y i * g l)) v i = 2 ^ r * app (fun i l => y i * g l) v i := by
    simp only [app, mul_sum, mul_assoc]
  congr 1; funext K
  simp only [view, Prod.fst_add, Prod.snd_add, low_add, Prod.mk.injEq, true_and]
  refine ⟨funext fun i => ?_, funext fun i => ?_⟩
  · rw [app_add, e, hb, Pi.add_apply]; ring
  · rw [app_add, e, app_rank_one, hg]; ring

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
/-- From invariance under 2^s·R to a box over all coefficients. -/
theorem box_of_rows {Ω V : Type} {s : ℕ} (p : PMF Ω) (v : Ω → V) (f : Ω → κ → Poly d (ZMod q))
    (inv : ∀ y : κ → Poly d (ZMod q), p.map (fun ω => (v ω, fun i => f ω i + 2 ^ s * y i)) = p.map fun ω => (v ω, f ω))
    (S : V → κ → Fin d → Set (ZMod q)) (ρ : κ → Fin d → ℝ≥0∞) (h : ∀ a i u, share (2 ^ s) (S a i u) ≤ ρ i u) :
    p.toOuterMeasure {ω | ∀ i u, f ω i u ∈ S (v ω) i u} ≤ ∏ i, ∏ u, ρ i u := by
  have := box_of_invariant (m := 2 ^ s) p v (fun ω (j : κ × Fin d) => f ω j.1 j.2) (fun w => by
    have := congrArg (PMF.map fun a : V × (κ → Poly d (ZMod q)) => (a.1, fun j : κ × Fin d => a.2 j.1 j.2)) (inv fun i => .of fun u => w (i, u))
    simpa [PMF.map_comp, Function.comp_def, two_pow_mul_apply] using this) (fun a j => S a j.1 j.2) (fun j => ρ j.1 j.2)
    fun a j => h a j.1 j.2
  simpa [Fintype.prod_prod_type] using this
theorem box : Box d q ι κ := fun s x hx o S =>
  box_of_rows (unif (Mat κ ι d q)) (fun _ => ()) (app · x) (fun y => by
    simpa [PMF.map_comp, Function.comp_def] using congrArg (PMF.map fun a => ((), a)) (invariant s x hx y))
    (fun _ i u => {y | o i u + y ∈ S i u}) _ fun _ _ _ => share_shift ..
theorem givenBox : GivenBox d q ι κ := fun r s c z x hc hx S ρ h =>
  box_of_rows _ (fun K : (κ → Poly d (ZMod q)) × Mat κ ι d q => view (2 ^ r) c z K.1 K.2) (fun K => app K.2 x) (given r s c z x hc hx) S ρ h
theorem boxRow : BoxRow d q ι := fun s x hx o S => by
  have := box (κ := Unit) s x hx (fun _ => o) fun _ => S
  rw [← unif_map_equiv (Equiv.funUnique Unit (ι → Poly d (ZMod q))), PMF.toOuterMeasure_map_apply]
  exact le_of_eq_of_le (congrArg _ (Set.ext fun A => ⟨fun h _ => h, fun h => h ()⟩)) (this.trans_eq (Fintype.prod_unique _))

theorem character : Character d q ι κ := fun s x hx χ ⟨y, hy⟩ => by
  obtain ⟨g, hg⟩ := contains (q := q) s x hx
  exact sum_char_eq_zero χ (app · x) (fun i l => y i * g l) _ (fun A => funext fun i => by rw [app_add, app_rank_one, hg]; rfl) hy
theorem places : Places d q ι κ := fun s x hx τ π hπ χ ⟨w, hw⟩ => by
  obtain ⟨g, hg⟩ := contains (q := q) s x hx
  refine sum_char_eq_zero χ (fun (A : Mat κ ι d q) j => app A x (π j).1 (π j).2)
    (fun i l => .of (fun u => Function.extend π w 0 (i, u)) * g l) _ (fun A => funext fun j => ?_) hw
  rw [app_add, app_rank_one, hg, Digest.Poly.add_apply, two_pow_mul_apply, Poly.of_apply, hπ.extend_apply]; rfl

omit hq [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
/-- The multiples of (1 + X)^(d - m) take every value on `m` consecutive coefficients. -/
theorem window_onto {S : Type} [CommRing S] {a m : ℕ} (h : a + m ≤ d) (w : Fin m → S) :
    ∃ b : Poly d S, ∀ u, ((1 + X) ^ (d - m) * b : Poly d S) (place h u) = w u := by
  nontriviality S
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, fun u => u.elim0⟩
  have co : IsCoprime ((1 + Polynomial.X : Polynomial S) ^ (d - m)) (Polynomial.X ^ m) :=
    IsCoprime.pow ⟨1, -1, by ring⟩
  obtain ⟨f, g, e⟩ := co
  set t := poly (.of w : Poly m S)
  have mon : (Polynomial.X ^ m : Polynomial S).Monic := Polynomial.monic_X_pow m
  set p := (f * t) %ₘ Polynomial.X ^ m
  have hp : p.degree < m := by simpa using Polynomial.degree_modByMonic_lt (f * t) mon
  have dv : Polynomial.X ^ m ∣ (1 + Polynomial.X) ^ (d - m) * p - t := by
    refine ⟨-((1 + Polynomial.X) ^ (d - m) * ((f * t) /ₘ Polynomial.X ^ m)) - g * t, ?_⟩
    have := Polynomial.modByMonic_add_div (f * t) (Polynomial.X ^ m)
    linear_combination (1 + Polynomial.X) ^ (d - m) * this + t * e
  have deg : ((1 + Polynomial.X) ^ (d - m) * p).degree < (d : WithBot ℕ) := by
    have a : ((1 + Polynomial.X : Polynomial S) ^ (d - m)).degree ≤ (d - m : ℕ) := by
      refine (Polynomial.degree_pow_le ..).trans ?_
      rw [add_comm, ← Polynomial.C_1, Polynomial.degree_X_add_C]; simp
    refine (Polynomial.degree_mul_le ..).trans_lt ((add_le_add_left a _).trans_lt ((WithBot.add_lt_add_left (by simp) hp).trans_eq ?_))
    rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]
  refine ⟨ofPoly p * X ^ a, fun u => ?_⟩
  have hu := u.2
  have sub : place h u - ⟨a, by omega⟩ = (⟨u, by omega⟩ : Fin d) := Fin.ext (by rw [Poly.sub_val]; simp [place, Fin.le_def])
  rw [← mul_assoc, show ((1 + X) ^ (d - m) * ofPoly p : Poly d S) = ofPoly ((1 + Polynomial.X) ^ (d - m) * p) by simp,
    mul_X_pow_apply _ ⟨a, by omega⟩, sub, ofPoly_apply deg, Poly.sign, if_pos (by simp [place, Fin.le_def]), one_mul]
  have := Polynomial.X_pow_dvd_iff.1 dv u u.2
  rw [Polynomial.coeff_sub, sub_eq_zero] at this
  rw [this, coeff_poly, dif_pos u.2]; rfl
theorem scalar : Scalar d q ι := fun s x ⟨l, u', hx⟩ u χ ⟨w, hw⟩ => by
  obtain ⟨b, hb⟩ := window_onto (a := u) (m := 1) u.2 fun _ => w
  obtain ⟨g, hg⟩ := exists_sum ((dvd_fine (q := q) ⟨u', by exact_mod_cast hx⟩).mul_right b)
  refine sum_char_eq_zero χ (fun a : ι → Poly d (ZMod q) => (∑ l, a l * cast (ZMod q) (x l)) u) g _ (fun a => ?_) hw
  simp only [Pi.add_apply, add_mul, sum_add_distrib, hg, Digest.Poly.add_apply, mul_assoc, two_pow_mul_apply]
  rw [← hb 0]; rfl
theorem window : Window d q ι := fun hd a m h x ⟨l, hl⟩ => by
  set F := fun (b : ι → Poly d (ZMod q)) u => (∑ l, b l * cast (ZMod q) (x l)) (place h u)
  have inv (w : Fin m → ZMod q) : (unif (ι → Poly d (ZMod q))).map F = (unif (ι → Poly d (ZMod q))).map fun b => F b + w := by
    obtain ⟨b, hb⟩ := window_onto h w
    rw [← gen_eq hd] at hl hb
    obtain ⟨g, hg⟩ := exists_sum ((dvd_pow_of_not_dvd gen_nilpotent unit_or_gen hl).mul_right b)
    rw [← unif_map_shift g F]
    congr 1; funext c u
    simp only [F, Pi.add_apply, add_mul, sum_add_distrib, hg, Digest.Poly.add_apply, hb]
  refine ext_mean fun G => ?_
  rw [← mean_const (unif (Fin m → ZMod q)) (mean _ G), mean_congr _ fun w _ => congrArg (mean · G) (inv w)]
  simp only [mean_map]
  rw [mean_comm, mean_congr _ fun b _ => ?_, mean_const]
  rw [← mean_map (unif _) (F b + ·) G, unif_map_add]
end Vrf.Math.Cosets
