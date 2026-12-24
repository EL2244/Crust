import Vrf.Lattice.Proof.Binding.Main
import Vrf.Lattice.Proof.Unique.Range
import Vrf.Lattice.Proof.Streams.Main
/-! # Lemma 2 for the matrix that the hash draws -/
noncomputable section
namespace Vrf.Lattice
open Classical Common

/-- The bound of Lemma 2 and the chance 2^-3000 that the stream runs out add to at most 2^-e. -/
def Params.Binds (P : Params) (e : ℕ) : Prop := Streams.Room P.stream 0 P.q (256 * P.n6 * P.bind * 1) 3000 ∧
  (P.T ^ 2 * 256 ^ (4 * P.body) * (2 * (30 * (2 * P.Δ + 35 * P.p)) ^ 256) ^ P.bind * 2 ^ 3000 + P.q ^ (256 * P.bind)) * 2 ^ e ≤
    P.q ^ (256 * P.bind) * 2 ^ 3000
instance (P : Params) (e : ℕ) : Decidable (P.Binds e) := inferInstanceAs (Decidable (_ ∧ _))

/-- The hash draws a uniform matrix unless the stream runs out. -/
theorem draw_le {P : Params} [NeZero P.q] (room : Streams.Room P.stream 0 P.q (256 * P.n6 * P.bind * 1) 3000)
    (E : Set (Fin P.bind → Vec P.n6)) : Core.mass (unif P.Stream) {s | Mat.draw 1 P.bind P.n6 P.q s 0 ∈ E} ≤
      Core.mass (Binding.matrix 256 P.bind P.n6 P.q) E + 2⁻¹ ^ 3000 := by
  let E' : Set (Mat 1 P.bind P.n6) := {A | A 0 ∈ E}
  have near := (Streams.Main.plant P.stream P.q 1 P.bind P.n6).2.2.2
  have out := ENNReal.toReal_mono (by simp) (Streams.Main.rare.1 _ _ _ _ _ room)
  have ev := (le_abs_self _).trans ((abs_event_sub_le_excess _ _ E').trans ((statDist_eq_excess ..).ge.trans (near.trans out)))
  have same : ((unif (Fin 1 → Fin P.bind → Fin P.n6 → Digest.Poly 256 (ZMod P.q))).map Streams.liftMat).toOuterMeasure E' =
      (Binding.matrix 256 P.bind P.n6 P.q).toOuterMeasure E := by
    rw [Binding.matrix_eq, ← unif_map_equiv (Equiv.funUnique (Fin 1) (Fin P.bind → Fin P.n6 → Digest.Poly 256 (ZMod P.q))),
      PMF.map_comp, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
    rfl
  rw [same, PMF.toOuterMeasure_map_apply, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at ev
  exact sub_le_iff_le_add'.1 ev
theorem share_le {N Q n e : ℕ} (h : (N * 2 ^ n + Q) * 2 ^ e ≤ Q * 2 ^ n) (hQ : 0 < Q) : (N : ℝ) / Q + 2⁻¹ ^ n ≤ 1 / 2 ^ e := by
  have : ((N * 2 ^ n + Q) * 2 ^ e : ℝ) ≤ Q * 2 ^ n := by exact_mod_cast h
  have : (0 : ℝ) < Q := Nat.cast_pos.2 hQ
  rw [inv_pow]; field_simp; linarith
theorem exceptions_of {P : Params} {e : ℕ} (hP : P.Sized) (h : P.Binds e) : Exceptions P e := by
  intro K
  have q0 : 0 < P.q := by rw [hP.prime.1]; omega
  have : NeZero P.q := ⟨q0.ne'⟩
  have by_len := Binding.byLength 8 P.n6 P.bind P.T P.q P.Δ 8 P.p _ (decoder P K) 17.5 Torus.factor_256.1
    (by have := Torus.factor_256.2; norm_num at this ⊢; exact this) (by norm_num) (decoder_range hP K)
  refine (draw_le h.1 {A | Binding.Loose (decoder P K) P.q P.Δ A}).trans ((add_le_add_left (by_len.trans_eq ?_) _).trans
    (share_le h.2 (by positivity)))
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_add]
  rw [show (4 * 8 - 2 : ℝ) * (2 * P.Δ + 2 * 17.5 * P.p) = 30 * (2 * P.Δ + 35 * P.p) by norm_num, show 2 ^ 8 = 256 from rfl, div_pow,
    ← mul_div_assoc, div_pow, ← pow_mul (P.q : ℝ), ← pow_mul (256 : ℝ), mul_comm P.body, mul_div_assoc]

theorem sized_cat1 : cat1.Sized := by constructor <;> decide +kernel
theorem sized_cat3 : cat3.Sized := by constructor <;> decide +kernel
theorem sized_cat5 : cat5.Sized := by constructor <;> decide +kernel
theorem sized_tight : tight.Sized := by constructor <;> decide +kernel
theorem exceptions_cat1 : Exceptions cat1 2751 := exceptions_of sized_cat1 (by decide +kernel)
theorem exceptions_tight : Exceptions tight 2751 := exceptions_of sized_tight (by decide +kernel)
theorem exceptions_cat3 : Exceptions cat3 2449 := exceptions_of sized_cat3 (by decide +kernel)
theorem exceptions_cat5 : Exceptions cat5 1934 := exceptions_of sized_cat5 (by decide +kernel)
end Vrf.Lattice
