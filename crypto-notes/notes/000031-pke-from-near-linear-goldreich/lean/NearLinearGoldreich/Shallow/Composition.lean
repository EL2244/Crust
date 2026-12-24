import NearLinearGoldreich.Shallow.Generator

/-! # Composing the generator (Section 10.2)

The values of a weak pseudorandom function serve as the key of the generator. An output of the generator reads h K of
these values, so it is the value of a new function at the list of their h K evaluation points. This multiplies the
size of the branching program by a polynomial in h and K. The paper composes all the generators first and unfolds the
result into a formula afterwards; we carry the function along. -/
noncomputable section
namespace NearLinearGoldreich
open Finset Pke Pke.WeakPrfs Pke.WeakPrfs.Lin

/-- Some function f of a key and a point has a branching program of size 2^s, and its values at 2^m random points H look
uniform at the level L. Keys and points have at most 2^s bits. -/
def WeakFunction (m s L : ℕ) : Prop :=
  ∃ (κ π : ℕ) (f : V κ → V π → F2) (Ω : Type) (_ : Finite Ω) (_ : Nonempty Ω) (H : Ω → V m → V π),
    κ ≤ 2 ^ s ∧ π ≤ 2 ^ s ∧ HasProg (fun x : V κ × V π => f x.1 x.2) (2 ^ s) ∧
    ((unif Ω).bind fun ω => law fun k : V κ => (H ω, fun α => f k (H ω α))) ≈[2 ^ L, lv L]
      (unif Ω).bind fun ω => law fun y : V m → F2 => (H ω, y)

namespace WeakFunction

/-- At the start, the points are unit vectors and the function is the inner product. -/
theorem start (m L : ℕ) : WeakFunction m (m + 2) L := by
  obtain ⟨e⟩ : Nonempty (V m ↪ Fin (2 ^ m)) := Function.Embedding.nonempty_of_card_le (by simp)
  have pos := Nat.two_pow_pos m
  have four : 2 ^ (m + 2) = 2 ^ m * 4 := pow_add 2 m 2
  refine ⟨2 ^ m, 2 ^ m, fun k x => ∑ i, k i * x i, Unit, inferInstance, inferInstance, fun _ α i => if i = e α then 1 else 0,
    by omega, by omega, ?_, Indist.bind _ fun _ => (Indist.of_eq ?_).mono le_rfl (by unfold lv; positivity)⟩
  · refine (HasProg.sum_const univ fun i _ => (IsAffine.hasProg (f := fun x : V (2 ^ m) × V (2 ^ m) => x.1 i) (by fun_prop)).mul
      (IsAffine.hasProg (f := fun x : V (2 ^ m) × V (2 ^ m) => x.2 i) (by fun_prop))).mono ?_
    rw [card_univ, Fintype.card_fin]
    omega
  · refine Eq.trans (law_congr fun k => ?_) (law_comp (law_restrict e.injective) _)
    simp

/-- One more application of the generator. Its key has to fit into the 2^n old values. -/
theorem compose {b : ℝ} {q h m n v K d τ s L : ℕ} (w : Walk b q h) (old : WeakFunction n s (L + 13 * τ))
    (hard : ParitiesHard m v K b (2 ^ q) (lv q)) (pos : 0 < K) (hK : K ≤ 2 ^ d) (hh : h ≤ 2 ^ d) (hd : 0 < d) (fits : v + 2 * d ≤ n)
    (hm : m ≤ τ) (hv : v ≤ τ) (hs : s + 7 * d ≤ τ) (level : L + 26 * τ ≤ q) : WeakFunction m (s + 7 * d) L := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  obtain ⟨κ, π, f, Ω, _, _, H, hκ, hπ, program, secure⟩ := old
  obtain ⟨place⟩ : Nonempty (Fin h × Fin K × V v ↪ V n) := Function.Embedding.nonempty_of_card_le (by
    simpa using ((Nat.mul_le_mul hh (Nat.mul_le_mul_right (2 ^ v) hK)).trans_eq (by ring)).trans (pow fits))
  obtain ⟨e⟩ : Nonempty (Fin h × Fin K × Fin π ≃ Fin (h * (K * π))) := ⟨Fintype.equivFinOfCardEq (by simp)⟩
  let key (y : V n → F2) : Fin h → Secrets v K := fun t a x => y (place (t, a, x))
  let points (p : Wiring m v K) (G : V n → V π) : V m → V (h * (K * π)) := fun α j =>
    G (place ((e.symm j).1, (e.symm j).2.1, p (e.symm j).2.1 α)) (e.symm j).2.2
  have sizes : h * (K * π) ≤ 2 ^ (s + 7 * d) ∧ h ^ 3 * (h * (K * 2 ^ s + 1) + 1) ≤ 2 ^ (s + 7 * d) := by
    have two : 2 ≤ 2 ^ d := pow hd
    rw [show 2 ^ (s + 7 * d) = (2 ^ d) ^ 7 * 2 ^ s by ring]
    generalize 2 ^ d = Z at two hh hK
    constructor <;> monomial_bound two
  refine ⟨κ, h * (K * π), fun k x => w.Dec fun t => ∑ a, f k fun j => x (e (t, a, j)), Ω × Wiring m v K, inferInstance, inferInstance,
    fun ω => points ω.2 (H ω.1), hκ.trans (pow (by omega)), sizes.1, ?_, ?_⟩
  · refine (w.program.subst (HasProgs.pi fun t => hasProgs_F2.2 (HasProg.sum_const univ fun a _ => program.comp_affine
      (f := fun x : V κ × V (h * (K * π)) => (x.1, fun j => x.2 (e (t, a, j)))) (by fun_prop)))).mono ?_
    simpa using sizes.2
  have hK' := hK.trans (pow (show d ≤ τ by omega))
  have hh' := hh.trans (pow (show d ≤ τ by omega))
  have room : 2 ^ L + 2 ^ (τ * 12) ≤ 2 ^ (L + 13 * τ) := two_sizes_le (by omega) (by omega)
  -- For a fixed wiring, replace the old values by uniform bits.
  have first (p : Wiring m v K) := secure.map (s' := 2 ^ L)
    ((IsProj.hasCirc (s := 0) (f := fun x : (V n → V π) × (V n → F2) => points p x.1) (by unfold points; fun_prop)).prodMk
      ((generator_size w (by omega) hm hv hK' hh').comp_proj (f := fun x : (V n → V π) × (V n → F2) => (p, key x.2))
        (by unfold key; fun_prop))) (by omega)
  -- For fixed old points, replace the outputs of the generator.
  have uniform : law key = unif _ := law_key place
  have lookups (G) : HasCirc (fun x : Wiring m v K × (V m → F2) => (points x.1 G, x.2)) (2 ^ (τ * 12)) := by
    have small : Recovery.Small τ 6 fun x : Wiring m v K × (V m → F2) => points x.1 G :=
      .pi (a := 5) (by simpa using pow hm) fun α => .pi (a := 4) (by simpa using sizes.1.trans (pow hs)) fun j =>
        (Recovery.Small.proj (f := fun x : Wiring m v K × (V m → F2) => x.1 (e.symm j).2.1 α) (by fun_prop)).table
          (fun x => G (place ((e.symm j).1, (e.symm j).2.1, x)) (e.symm j).2.2) (by simpa using hv) (by rw [len_F2]; omega)
    rw [pow_mul]
    exact (small.pair (.proj (by fun_prop))).mono (by decide) (pow (show 4 ≤ τ by omega))
  have second (ω : Ω) := ((generator_pseudorandom w (L := L + 13 * τ) (by omega) hm hv pos hK' hh' hard (by omega)).comp_key
    (law_pair_unif (X := fun p : Wiring m v K => p) (Y := fun _ => key) law_id fun _ => uniform)).coins_circ (lookups (H ω)) room
  simp only [law_prod] at second
  have both := (Indist.bind_unif (f := fun ω p => law fun k : V κ => (points p (H ω), generator w p (key fun α => f k (H ω α))))
    (g := fun ω p => law fun y => (points p (H ω), generator w p (key y))) first).trans (Indist.bind _ second)
  have value (k p G α) : (w.Dec fun t => ∑ a, f k fun j => points p G α (e (t, a, j))) = generator w p (key fun α => f k (G α)) α := by
    simp only [points, Equiv.symm_apply_apply]
    rfl
  simp only [value]
  rw [unif_prod]
  exact both.mono le_rfl (by
    simpa only [Nat.cast_one, one_mul] using two_losses_le (a := 1) (b := 1) (τ := 0) (L := L) le_rfl le_rfl
      (show _ < L + 13 * τ by omega) (show _ < L + 13 * τ by omega))

/-- A branching program of size 2^z has multiplicative depth z and width 2^(3z). -/
theorem hasWeakPrf {n s z L : ℕ} (h : WeakFunction (4 * n + 3) s L) (le : s ≤ z) (two : 2 ≤ z) : HasWeakPrf n (3 * z) z L := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  obtain ⟨κ, π, f, Ω, _, _, H, hκ, hπ, program, secure⟩ := h
  have wide := pow (show s ≤ 3 * z by omega)
  refine ⟨κ, π, f, hκ.trans wide, hπ.trans wide, (Pke.Split.HasProg.hasTower program (pow le)).mono le_rfl ?_, program.mono wide,
    Ω, inferInstance, inferInstance, fun ω _ => H ω, fun ω => by fun_prop, ?_⟩
  · have four : 4 ≤ 2 ^ z := pow two
    have := pow le
    rw [mul_comm 3, pow_mul]
    generalize 2 ^ s = S at this
    generalize 2 ^ z = Z at four this
    monomial_bound four
  · rw [law_right_comm, law_fst (Ξ := V κ) fun x : Ω × (V (4 * n + 3) → F2) => (H x.1, x.2), law_prod, law_prod]
    exact secure

end WeakFunction
end NearLinearGoldreich
