import Froberg.CharacteristicTwo.AddingVariable
import Froberg.CharacteristicTwo.FreeModuleQ
/-!
# Adding a matrix (Proposition 7.2, Steps 2 and 3)

In characteristic two, A₁, …, Aₘ are a square-zero tuple exactly when (∑ᵢ ξᵢ Aᵢ)² = 0. Substitute (t - pⱼ) xⱼ for xⱼ,
and let the result ∑ᵢ ξᵢ Aᵢ(t) act on the free module Q of Lemma 7.3. There it is a matrix ∑ₗ uₗ A⁺ₗ in m + 1 variables,
still of square zero.

The paper bounds the new cokernel by counting linear functionals. We transpose that argument and use the values at
points s of the field: each gives a map from the old cokernel to the new one, any dm + e of these maps span degree e,
and the map for s = pⱼ factors through the old cokernel modulo xⱼ.
-/
noncomputable section
namespace Froberg
open Module Submodule Matrix ModSquares
open Polynomial hiding coeff
open PowerSeries (coeff)

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι] {n m d N : ℕ} {p : Fin n → F} {q : Fin m → F[X]}

/-- The substitution xⱼ ↦ (t - pⱼ) xⱼ, at the point t = s. -/
def scale (p : Fin n → F) (s : F) : ModSquares F n →ₐ[F] ModSquares F n :=
  subst F (fun j => (s - p j) • var F j) fun j => by rw [smul_mul_smul_comm, var_mul_self, smul_zero]

/-- It multiplies x_T by π_T. -/
theorem scale_mono (s : F) (T : Finset (Fin n)) : scale p s (mono F T) = (∏ j ∈ T, (s - p j)) • mono F T := by
  rw [scale, subst_mono, Finset.prod_smul, mono]

/-- The vector v ⊗ (1, s, …, s^(N-1)). Its second factor is evaluation at `s`, as a functional on Q₀. -/
def spread (N : ℕ) (s : F) : (ι → ModSquares F n) →ₗ[F] ι × Fin N → ModSquares F n :=
  .pi fun c => s ^ c.2.1 • .proj c.1

theorem spread_apply (s : F) (v : ι → ModSquares F n) (c : ι × Fin N) : spread N s v c = s ^ c.2.1 • v c.1 := rfl

theorem curve_single (k : ι) (f : ModSquares F n) (s : F) :
    curve (fun a : Fin N => (Pi.single (k, a) f : ι × Fin N → ModSquares F n)) s = spread N s (Pi.single k f) := by
  ext ⟨l, b⟩
  by_cases h : l = k <;> simp [curve, spread_apply, Pi.single_apply, h]

/-! ## Step 2: the new matrices -/

/-- The matrices `B l` are the paper's A⁺ₗ: on Q, the transpose of ∑ᵢ ξᵢ Aᵢ(t) is ∑ₗ uₗ Bₗ. -/
structure IsExpansion (p : Fin n → F) (q : Fin m → F[X]) (A : Fin m → Matrix ι ι (ModSquares F n))
    (B : Fin (m + 1) → Matrix (ι × Fin (d * m)) (ι × Fin (d * m)) (ModSquares F n)) : Prop where
  degree : ∀ l, HasDegree (forms F n) (B l) d
  intertwines : ∀ s i v, xiCoeff q B s i *ᵥ spread (d * m) s v = spread (d * m) s ((scale p s).mapMatrix (A i) *ᵥ v)

/-- Lemma 7.3 expands ∑ᵢ ξᵢ tᵃ fᵢ(t) for any forms fᵢ, one monomial x_T at a time. -/
theorem IsCoprimeFamily.exists_expansion_forms (hq : IsCoprimeFamily q fun _ => d) (p : Fin n → F) (a : Fin (d * m))
    (f : Fin m → ModSquares F n) (hf : ∀ i, f i ∈ forms F n d) :
    ∃ w : Fin (m + 1) → Fin (d * m) → ModSquares F n, (∀ l b, w l b ∈ forms F n d) ∧
      ∀ (s : F) i, xiCoeff q (fun l => curve (w l) s) s i = s ^ a.1 • scale p s (f i) := by
  have le : forms F n d ≤ span F (Set.range fun T : {T : Finset (Fin n) // T.card = d} => mono F T.1) :=
    forms_le fun T hT => subset_span ⟨⟨T, hT⟩, rfl⟩
  choose c hc using fun i => (mem_span_range_iff_exists_fun F).1 (le (hf i))
  choose w degree expands using fun T : {T : Finset (Fin n) // T.card = d} =>
    hq.exists_expansion (fun i => c i T • (Lagrange.nodal T.1 p * X ^ a.1)) fun i => smul_mem _ _ <|
      mul_mem_degreeLT (k := d * m) (X_pow_mem_degreeLT a.2) (by rw [Lagrange.natDegree_nodal, T.2])
  refine ⟨fun l b => ∑ T, (w T l).coeff b • mono F T.1,
    fun l b => sum_mem fun T _ => smul_mem _ _ (by simpa only [T.2] using mono_mem (F := F) T.1), fun s i => ?_⟩
  have value (l) :
      curve (fun b : Fin (d * m) => ∑ T, (w T l).coeff b • mono F T.1) s = ∑ T, (w T l).eval s • mono F T.1 := by
    simp only [curve, Finset.smul_sum, smul_smul, fun T => eval_eq_sum_of_mem_degreeLT (degree T l) s, Finset.sum_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm (s ^ _)]
  rw [xiCoeff, value, value, ← hc i, map_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T _ => ?_
  have := congrArg (eval s) (expands T i)
  simp only [smul_eq_C_mul, eval_add, eval_mul, eval_C, eval_pow, eval_X, Lagrange.eval_nodal] at this
  rw [map_smul, scale_mono, smul_smul, smul_smul, smul_smul, ← add_smul, this]
  congr 1
  ring

theorem IsCoprimeFamily.exists_isExpansion (hq : IsCoprimeFamily q fun _ => d) (p : Fin n → F)
    {A : Fin m → Matrix ι ι (ModSquares F n)} (hA : ∀ i, HasDegree (forms F n) (A i) d) :
    ∃ B, IsExpansion (d := d) p q A B := by
  choose w degree expands using fun a k k' => hq.exists_expansion_forms p a (fun i => A i k k') fun i => hA i k k'
  let B (l) : Matrix (ι × Fin (d * m)) (ι × Fin (d * m)) (ModSquares F n) := of fun r c => w r.2 r.1 c.1 l c.2
  refine ⟨B, fun l r c => degree _ _ _ l _, fun s i v => funext fun r => ?_⟩
  have row (l) : (B l *ᵥ spread (d * m) s v) r = ∑ k, curve (w r.2 r.1 k l) s * v k := by
    simp [B, mulVec, dotProduct, Fintype.sum_prod_type, spread_apply, curve, Finset.sum_mul]
  rw [xiCoeff, add_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, row, row, spread_apply, mulVec, dotProduct,
    Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← smul_mul_assoc, ← smul_mul_assoc, ← add_mul]
  exact congrArg (· * v k) (expands r.2 r.1 k s i)

namespace IsExpansion
variable {A : Fin m → Matrix ι ι (ModSquares F n)}
  {B : Fin (m + 1) → Matrix (ι × Fin (d * m)) (ι × Fin (d * m)) (ModSquares F n)} (hB : IsExpansion p q A B)
include hB

/-- If (∑ᵢ ξᵢ Aᵢ)² = 0, then (∑ₗ uₗ A⁺ₗ)² = 0. -/
theorem isAlternating [Infinite F] (hq : IsCoprimeFamily q fun _ => d) (hA : IsAlternating fun i j => A i * A j) :
    IsAlternating fun k l => B k * B l := by
  have once (s i v) : xiCoeff q (fun l => act F (B l)) s i (spread (d * m) s v) =
      spread (d * m) s ((scale p s).mapMatrix (A i) *ᵥ v) := by
    rw [← hB.intertwines, xiCoeff, xiCoeff, add_mulVec, smul_mulVec]
    rfl
  have column (c : ι × Fin (d * m)) : IsAlternating fun k l => (B k * B l).col c := by
    simpa only [act_apply, mulVec_mulVec, ← mulVec_single_one] using
      hq.isAlternating_of_curve (fun l => act F (B l)) (fun a => Pi.single (c.1, a) 1) (fun s => by
        simp only [curve_single, once, mulVec_mulVec, ← map_mul]
        exact ⟨fun i => by rw [hA.diag, map_zero, zero_mulVec, map_zero],
          fun i j => by rw [← map_add, ← add_mulVec, ← map_add, hA.skew, map_zero, zero_mulVec, map_zero]⟩) c.2
  exact ⟨fun l => Matrix.ext fun r c => congrFun ((column c).diag l) r,
    fun k l => Matrix.ext fun r c => congrFun ((column c).skew k l) r⟩

/-! ## Step 3: their cokernel -/

/-- Count with the values at the `n` points pⱼ and at `k` further points, dm + e in all. -/
theorem dimModulo_le {k e : ℕ} {extra : Fin k → F} (distinct : Function.Injective (Sum.elim p extra))
    (count : n + k = d * m + e) :
    dimModulo (free (forms F n) (ι × Fin (d * m)) e) (span F {w | ∃ l v, B l *ᵥ v = w}) ≤
      ∑ j, dimModulo (free (forms F n) ι e) (span F {w | ∃ o v, withVar A j o *ᵥ v = w}) +
        k * dimModulo (free (forms F n) ι e) (span F {w | ∃ i v, A i *ᵥ v = w}) := by
  let θ (s : F) : (ι → ModSquares F n) →ₗ[F] ι × Fin (d * m) → ModSquares F n :=
    spread (d * m) s ∘ₗ (scale p s).toLinearMap.compLeft ι
  have hθ (s v) : θ s v = spread (d * m) s fun a => scale p s (v a) := rfl
  have θ_single (s : F) (r : ι) (f : ModSquares F n) :
      θ s (Pi.single r f) = spread (d * m) s (Pi.single r (scale p s f)) :=
    (hθ _ _).trans (congrArg _ (funext fun l => by by_cases h : l = r <;> simp [h]))
  have factors (s i v) : θ s (A i *ᵥ v) ∈ span F {w | ∃ l v, B l *ᵥ v = w} := by
    rw [hθ, show (fun a => scale p s ((A i *ᵥ v) a)) = (scale p s).mapMatrix (A i) *ᵥ fun a => scale p s (v a) by
      ext; simp [mulVec, dotProduct], ← hB.intertwines, xiCoeff, add_mulVec, smul_mulVec]
    exact add_mem (subset_span ⟨_, _, rfl⟩) (smul_mem _ _ (subset_span ⟨_, _, rfl⟩))
  have vanishes (j : Fin n) (v : ι → ModSquares F n) : θ (p j) (var F j • v) = 0 := by
    ext
    simp [hθ, spread_apply, scale]
  refine (dimModulo_le_sum .univ (fun c => θ (Sum.elim p extra c)) (fun _ => free (forms F n) ι e)
    (Sum.elim (fun j => span F {w | ∃ o v, withVar A j o *ᵥ v = w}) fun _ => span F {w | ∃ i v, A i *ᵥ v = w})
    ?factors ?spans).trans_eq (by simp [Fintype.sum_sum_type])
  case factors =>
    rintro (j | c) - v - hv <;> refine mem_comap.1 (span_le.2 ?_ hv)
    · rintro _ ⟨_ | i, v, rfl⟩
      exacts [by simp [withVar_none_mulVec, vanishes], factors _ i v]
    · rintro _ ⟨i, v, rfl⟩
      exact factors _ i v
  case spans =>
    -- For a monomial x_U of degree e, there are dm points at which π_U is not zero.
    refine fun E _ reached => vectors_le fun ⟨r, a⟩ =>
      forms_le (E := E.comap (.single F (fun _ => ModSquares F n) (r, a))) fun U hU => ?_
    refine mem_of_curve_mem (E := E) (v := fun a => Pi.single (r, a) (mono F U)) distinct
      (S := (U.map .inl)ᶜ) (by simp [Finset.card_compl, hU, count]) (fun c hc => ?_) a
    have nonzero : ∏ j ∈ U, (Sum.elim p extra c - p j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j hj h =>
      Finset.mem_compl.1 hc (Finset.mem_map.2 ⟨j, hj, distinct (sub_eq_zero.1 h).symm⟩)
    rw [curve_single, ← E.smul_mem_iff nonzero, ← map_smul, ← Pi.single_smul, ← scale_mono, ← θ_single]
    exact reached c (Finset.mem_univ c) _ (single_mem_vectors r (hU ▸ mono_mem U))

end IsExpansion

/-- **Adding a matrix.** In degree e, dm times the new cokernel is at most the sum of the old cokernel modulo each of
the n variables and of dm + e - n copies of the old cokernel itself. -/
theorem SquareZeroTuple.exists_add_matrix [CharP F 2] [Infinite F] (A : SquareZeroTuple F n m d) (hd : 1 ≤ d) :
    ∃ B : SquareZeroTuple F n (m + 1) d, ∀ e k : ℕ, n + k = d * m + e →
      d * m * coeff e B.series ≤ ∑ j, coeff e (A.seriesModulo j) + k * coeff e A.series := by
  obtain rfl | hm := m.eq_zero_or_pos
  · refine ⟨.ofForms hd 0 fun _ => zero_mem _, fun e k _ => ?_⟩
    rw [Nat.cast_zero, mul_zero, zero_mul]
    exact add_nonneg (Finset.sum_nonneg fun j _ => nonneg_iff.1 (normalizedSeries_nonneg _) e)
      (mul_nonneg k.cast_nonneg (nonneg_iff.1 A.series_nonneg e))
  have : Nonempty (Fin (d * m)) := ⟨⟨0, Nat.mul_pos hd hm⟩⟩
  let point := Infinite.natEmbedding F
  obtain ⟨q, hq⟩ := exists_coprimeFamily F fun _ : Fin m => d
  obtain ⟨B, hB⟩ := hq.exists_isExpansion (fun j : Fin n => point j) (A := A.matrix) A.degree
  -- In characteristic two, to commute is to anticommute.
  have square := hB.isAlternating hq ⟨A.mul_self, fun i j => by rw [(A.commute i j).eq, add_self_eq_zero_of_charTwo F]⟩
  obtain ⟨C, hC⟩ := SquareZeroTuple.exists_of_matrices hB.degree
    (fun k l => add_right_cancel ((square.skew k l).trans (add_self_eq_zero_of_charTwo F _).symm)) square.diag
  refine ⟨C, fun e k count => (mul_le_mul_of_nonneg_left (hC e) (by positivity)).trans ?_⟩
  have bound := hB.dimModulo_le (extra := fun c : Fin k => point (n + c))
    (.sumElim (fun a b h => Fin.ext (point.injective h)) (fun a b h => Fin.ext (by have := point.injective h; omega))
      fun a b h => by have := point.injective h; omega) count
  have rank : (d * m : ℝ) ≠ 0 := by exact_mod_cast (Nat.mul_pos hd hm).ne'
  simp only [seriesModulo, CommutingTuple.series, normalizedSeries, PowerSeries.coeff_mk, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul]
  rw [← div_div, mul_div_cancel₀ _ rank, ← Finset.sum_div, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast bound) (Nat.cast_nonneg _)

end Froberg
