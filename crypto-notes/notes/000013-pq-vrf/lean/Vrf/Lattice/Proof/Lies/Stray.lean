import Vrf.Lattice.Proof.Unique.Lucky
import Vrf.Lattice.Proof.Unique.Exceptions
import Vrf.Lattice.Proof.Bytes.Message
/-! # Under a well-made key, each difference that fits has the ratio k -/
noncomputable section
namespace Vrf.Lattice.UniqueProof
open Classical Common Digest Vrf.Math
variable {P : Params}

/-- The ternary vector with the given digits. -/
def trit {n : ℕ} (w : Fin n → Fin 256 → Fin 3) : Vec n := fun l => .of fun u => (w l u).val - 1
theorem trit_le {n : ℕ} (w : Fin n → Fin 256 → Fin 3) (l u) : |trit w l u| ≤ 1 := by
  have := (w l u).isLt; rw [trit, Poly.of_apply, abs_le]; omega
theorem trit_onto {n : ℕ} {k : Vec n} (h : Ternary k) : ∃ w, trit w = k :=
  ⟨fun l u => ⟨(k l u + 1).toNat, by have := abs_le.1 (h l u); omega⟩, funext fun l => Digest.Poly.ext fun u => by
    have := abs_le.1 (h l u); simp only [trit, Digest.Poly.of_apply]; omega⟩
/-- For some ternary k, a difference off the line of k is nearly in the kernel. -/
def Stray (K : Head P) (A : Fin P.bind → Vec P.n6) : Prop := ∃ k x, Ternary k ∧ Binding.Difference (decoder P K) x ∧
  x.2 - x.1 • k ≠ 0 ∧ ∀ i u, ∃ e : ℤ, |e| ≤ P.Δ + 15 ∧ (∑ l, A i l * (x.2 - x.1 • k) l : R) u ≡ e [ZMOD P.q]
/-- The count of such vectors times the chance of Lemma 1, with 2^-3000 for a stream that runs out, is at most 2^-T. -/
def Ties (P : Params) : Prop := Streams.Room P.stream 0 P.q (256 * P.n6 * P.bind * 1) 3000 ∧
  ((3 ^ 256) ^ P.n6 * (256 ^ P.body * (256 ^ P.body * P.T)) * (2 * (2 * (P.Δ + 15) + 35 * (P.p + 15)) ^ 256) ^ P.bind * 2 ^ 3000 +
    (P.q ^ 256) ^ P.bind) * 2 ^ P.T ≤ (P.q ^ 256) ^ P.bind * 2 ^ 3000
instance : Decidable (Ties P) := inferInstanceAs (Decidable (_ ∧ _))

theorem stray_le (hP : P.Sized) (h : Ties P) (K : Head P) :
    Core.mass (unif P.Stream) {s | Stray K (Mat.draw 1 P.bind P.n6 P.q s 0)} ≤ 1 / 2 ^ P.T := by
  have q0 := hP.q_pos
  have : NeZero P.q := ⟨q0.ne'⟩
  refine (draw_le h.1 {A | Stray K A}).trans ((add_le_add_left ?_ _).trans (share_le h.2 (by positivity)))
  let D := decoder P K
  let x (w : (Fin P.n6 → Fin 256 → Fin 3) × Body P × Body P × Fin P.T) : Vec P.n6 :=
    (D w.2.1 w.2.2.2 - D w.2.2.1 w.2.2.2).2 - (D w.2.1 w.2.2.2 - D w.2.2.1 w.2.2.2).1 • trit w.1
  let E (w) : Set (Fin P.bind → Fin P.n6 → Digest.Poly 256 (ZMod P.q)) := {A | Odd (D w.2.1 w.2.2.2 - D w.2.2.1 w.2.2.2).1 ∧
    x w ≠ 0 ∧ ∀ r, Torus.Small (P.Δ + 15) (Torus.dot (A r) (x w))}
  set bound : ℝ := (2 * ((2 * (P.Δ + 15) + 35 * (P.p + 15)) / P.q) ^ 256) ^ P.bind with hbound
  have each (w) : Torus.chance (E w) ≤ bound := by
    by_cases h : Odd (D w.2.1 w.2.2.2 - D w.2.2.1 w.2.2.2).1 ∧ x w ≠ 0
    · refine (Torus.chance_mono fun A hA => hA.2.2).trans (Torus.lemma1 _ _ _ _ _ (by positivity) _ h.2 fun l v => ?_)
      have a := decoder_range hP K w.2.1 w.2.2.2; have b := decoder_range hP K w.2.2.1 w.2.2.2
      have c := Binding.odd_le a.1 b.1 h.1
      have k : |(D w.2.1 w.2.2.2 - D w.2.2.1 w.2.2.2).1 * trit w.1 l v| ≤ 15 * 1 := by
        rw [abs_mul]; exact mul_le_mul c (trit_le ..) (abs_nonneg _) (by norm_num)
      have : |x w l v| ≤ P.p + 15 := by
        have := a.2 l v; have := b.2 l v
        show |(D w.2.1 w.2.2.2).2 l v - (D w.2.2.1 w.2.2.2).2 l v - _ * _| ≤ _
        rw [abs_le] at k ⊢; constructor <;> linarith [k.1, k.2]
      exact_mod_cast this
    · rw [show E w = ∅ from Set.eq_empty_of_forall_notMem fun A hA => h ⟨hA.1, hA.2.1⟩]
      simpa [Torus.chance] using (by positivity : 0 ≤ bound)
  rw [Binding.matrix_eq, Core.mass, PMF.toOuterMeasure_map_apply]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  refine (MeasureTheory.measure_mono (t := ⋃ w, E w) ?_).trans ((MeasureTheory.measure_iUnion_fintype_le _ _).trans ?_)
  · rintro A ⟨k, _, hk, ⟨o, y, y', j, rfl⟩, ne, small⟩
    obtain ⟨w, rfl⟩ := trit_onto hk
    refine Set.mem_iUnion.2 ⟨(w, y, y', j), o, ne, fun r => ?_⟩
    choose e he ee using small r
    refine Torus.small_of_lift e (fun u => ?_) fun u => by exact_mod_cast he u
    have : Torus.dot (A r) (x (w, y, y', j)) = Ring.cast (ZMod P.q) (∑ l, Binding.lift A r l * x (w, y, y', j) l) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun l _ => by
        rw [map_mul]; exact congrArg (· * _) (Digest.Poly.ext fun k => by simp [Binding.lift])
    rw [this, Ring.cast_apply, ZMod.intCast_eq_intCast_iff]
    exact (ee u).symm
  · refine (Finset.sum_le_card_nsmul _ _ _ fun w _ => Torus.outer_le (each w)).trans_eq ?_
    rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hbound, Nat.cast_mul, Nat.cast_add,
      Nat.cast_pow, Nat.cast_ofNat]
    rw [div_pow, ← mul_div_assoc, div_pow, mul_div_assoc]

/-- The lies about a well-made key: claims with digits other than those of Evaluate. -/
def unkeyed (hP : P.Sized) (h : Ties P) : Target P where
  Bad K A := Stray K (A 0)
  Lie _ K7 b claim := ∃ S : Secrets P, S.Small ∧ K7 = Binding.make K7.A S ∧ digits P (centres P claim) ≠ digits P (dot P b S.k)
  share := stray_le hP h
  pins K K7 b claim y y' j tight clear := by
    rintro x x' odd fits h ⟨S, small, made, ne⟩
    have a := (decoder_range hP K y j).1; have a' := (decoder_range hP K y' j).1
    have line : (x - x').2 - (x - x').1 • S.k = 0 := by_contra fun off => tight ⟨S.k, x - x', small.2.2.2.2.2.2.1,
      ⟨odd, y, y', j, rfl⟩, off, fun i u => by
        obtain ⟨e, he, ee⟩ := fits i u
        refine ⟨e - (x - x').1 * S.e7 0 i u, ?_, ?_⟩
        · have : |(x - x').1 * S.e7 0 i u| ≤ 15 * 1 := by
            rw [abs_mul]
            exact mul_le_mul (Binding.odd_le a a' odd) (small.2.2.2.2.2.2.2.2.2.2.2.2.2 0 i u) (abs_nonneg _) (by norm_num)
          linarith [abs_sub e ((x - x').1 * S.e7 0 i u)]
        · have t : K7.t 0 i u ≡ S.e7 0 i u - K7.A.app S.k 0 i u [ZMOD P.q] := by
            rw [made]; exact (Int.mod_modEq _ _).trans (modEq_of_eq (congrArg (· - K7.A.app S.k 0 i u) (zero_add (S.e7 0 i u))))
          have s : (∑ l, K7.A 0 i l * ((x - x').2 - (x - x').1 • S.k) l : R) =
              ∑ l, K7.A 0 i l * (x - x').2 l - (x - x').1 * K7.A.app S.k 0 i := by
            simp only [Pi.sub_apply, Pi.smul_apply, Mat.app]
            simp only [zsmul_eq_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm (K7.A 0 i _)]
          have m (a : R) : ((x - x').1 * a : R) u = (x - x').1 * a u := Ring.intCast_mul_apply ..
          have ee : (x - x').1 * K7.t 0 i u + (∑ l, K7.A 0 i l * (x - x').2 l : R) u ≡ e [ZMOD P.q] := m _ ▸ ee
          refine .trans (modEq_of_eq ?_) (((t.mul_left (x - x').1).symm.add_right _).trans ee |>.sub_right _)
          rw [s, Digest.Poly.sub_apply, m]; ring⟩
    refine ne ((digits_of (K := (J : ℤ) • S.k) clear a a' odd ?_ h).trans (top_congr fun i => ?_))
    · rw [smul_comm]; exact congrArg _ (sub_eq_zero.1 line)
    · refine (Int.mod_modEq _ _).trans (.trans (modEq_of_eq ?_) ((Int.mod_modEq _ _).mul_left _).symm)
      exact map_zsmul (scalar b i) _ _
theorem ties : ∀ P ∈ [cat1, cat3, cat5, tight], Ties P := by decide +kernel
end Vrf.Lattice.UniqueProof
