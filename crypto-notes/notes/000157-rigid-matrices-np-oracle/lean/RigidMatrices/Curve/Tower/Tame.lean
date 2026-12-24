import RigidMatrices.Curve.Tower.Split
import RigidMatrices.Curve.Sections

/-!
# The tower is tamely ramified

Write `δ(x) = x ^ |K| - x`. The equation of the tower implies `dx / δ(x) = dy / δ(y)`. So when `v` moves by an
infinitesimal multiple of `δ(v)`, each coordinate `x` moves by a multiple of `δ(x)`, with no denominators. The sections
of a function can be read from its Taylor expansion, so they have the denominator `δ(v)`, at whatever level of the
tower. This takes the place of the bound on the genus, and of the paper's lemma on the Cartier operator.
-/

noncomputable section

-- Mathlib's own setting. Instances on a subalgebra of the Laurent series need it.
set_option maxSynthPendingDepth 3

namespace RigidMatrices.Curve

open Finset Laurent Polynomial
open scoped LaurentSeries

variable {K S : Type} [Field K] [Fintype K] [CommRing S] [Algebra K S] {ℓ n j q i : ℕ} {B : Subring S}

/-- Hensel's lemma: a nilpotent `h` is a polynomial in `h + h ^ ℓ * (a + b * h)`. -/
private theorem mem_of_nilpotent (hK : SquareOrder K ℓ) (e : ℕ) {h a b : S} (ha : a ∈ B) (hb : b ∈ B)
    (nilpotent : h ^ ℓ ^ e = 0) (mem : h + h ^ ℓ * (a + b * h) ∈ B) : h ∈ B := by
  induction e generalizing h a b with
  | zero => simp [show h = 0 by simpa using nilpotent]
  | succ e ih =>
    rw [pow_succ', pow_mul] at nilpotent
    have power : h ^ ℓ ∈ B := ih (pow_mem ha ℓ) (pow_mem hb ℓ) nilpotent <| by
      simpa only [hK.add_pow, mul_pow] using pow_mem mem ℓ
    have unit : (1 + b * h ^ ℓ) ^ (ℓ ^ e - 1) * (1 + b * h ^ ℓ) = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.pow_pos (Nat.zero_lt_of_lt hK.two_le)), hK.add_pow_pow,
        mul_pow, nilpotent]
      simp
    convert mul_mem (pow_mem (add_mem (one_mem B) (mul_mem hb power)) (ℓ ^ e - 1)) (sub_mem mem (mul_mem power ha))
      using 1
    generalize (1 + b * h ^ ℓ) ^ (ℓ ^ e - 1) = inverse at unit
    linear_combination -h * unit

/-- If `x` moves by `δ(x) g` and `y` by `δ(y) h`, then `h` is a polynomial in `x`, `y` and `g`. -/
private theorem step_mem (hK : SquareOrder K ℓ) (hq : FrobeniusPower K q) {x y g h : S} (hx : x ∈ B) (hy : y ∈ B)
    (hg : g ∈ B) (unit : IsUnit (branch K y)) (nilpotent : h ^ q = 0) (step : FermatStep ℓ x y)
    (moved : FermatStep ℓ (x + branch K x * g) (y + branch K y * h)) : h ∈ B := by
  obtain ⟨e, rfl⟩ := hq
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt hK.two_le)
  have factor {z : S} (mem : z ∈ B) :
      ∃ η ∈ B, branch K z = z * η ∧ z ^ (k + 1 + 1) * η = (z ^ (k + 1 + 1)) ^ (k + 1) - z ^ (k + 1 + 1) :=
    ⟨z ^ (k * (k + 2)) - 1, sub_mem (pow_mem mem _) (one_mem _), by rw [branch, hK.card_eq]; ring, by ring⟩
  have expand (z η h : S) : (z + z * η * h) ^ (k + 1 + 1) =
      z ^ (k + 1 + 1) + z ^ (k + 1 + 1) * η * (h + h ^ (k + 1) * (η ^ k + η ^ (k + 1) * h)) := by
    rw [pow_succ, hK.add_pow]
    ring
  obtain ⟨η, hη, branchY, differentialY⟩ := factor hy
  obtain ⟨ξ, hξ, branchX, differentialX⟩ := factor (add_mem hx (one_mem B))
  have shift : x + branch K x * g + 1 = x + 1 + branch K (x + 1) * g := by
    rw [branch, branch, FrobeniusPower.add_pow (K := K) ⟨1, (pow_one _).symm⟩, one_pow]
    ring
  have same : (x + 1) ^ (k + 1 + 1) * ξ = y ^ (k + 1 + 1) * η := by
    rw [differentialX, differentialY, ← step, hK.add_pow, one_pow, add_sub_add_right_eq_sub]
  rw [FermatStep, shift, branchX, branchY, expand, expand, same, ← step, add_right_comm, add_right_inj] at moved
  rw [branchY, IsUnit.mul_iff] at unit
  refine mem_of_nilpotent hK (e + e) (pow_mem hη k) (pow_mem hη (k + 1)) (by rwa [pow_add, ← mul_pow, ← hK.card_eq]) ?_
  rw [((unit.1.pow _).mul unit.2).mul_left_cancel moved]
  exact add_mem hg (mul_mem (pow_mem hg _) (add_mem (pow_mem hξ _) (mul_mem (pow_mem hξ _) hg)))

section
variable (T : Tower K ℓ n) (hq : FrobeniusPower K q) {embed φ : (Fin n → K)⸨X⸩ →+* S}
  (infinitesimal : ∀ f, φ f ^ q = embed f ^ q) (contains : ∀ f ∈ T.ring j, embed f ∈ B)
  (start : ∃ g ∈ B, φ v = embed v + branch K (embed v) * g)
include hq infinitesimal contains start

/-- An infinitesimal motion `φ` that moves `v` by a multiple of `δ(v)` moves each coordinate `x` by one of `δ(x)`. -/
private theorem Tower.moves (i : ℕ) (le : i ≤ j) :
    ∃ g ∈ B, φ (T.x i) = embed (T.x i) + branch K (embed (T.x i)) * g := by
  induction i with
  | zero => rwa [T.x_zero]
  | succ i ih =>
    obtain ⟨g, hg, eq⟩ := ih (by omega)
    have unit : IsUnit (branch K (embed (T.x (i + 1)))) := by simpa [branch] using (T.isUnit_branch (i + 1)).map embed
    obtain ⟨inverse, one⟩ := unit.exists_right_inv
    have eq' : φ (T.x (i + 1)) = embed (T.x (i + 1)) +
        branch K (embed (T.x (i + 1))) * (inverse * (φ (T.x (i + 1)) - embed (T.x (i + 1)))) := by
      rw [← mul_assoc, one]
      ring
    refine ⟨_, step_mem T.square hq (contains _ (T.x_mem (by omega))) (contains _ (T.x_mem le)) hg unit ?_
      ((T.step i).map embed) (eq ▸ eq' ▸ (T.step i).map φ), eq'⟩
    rw [← hq.hom_apply, map_mul, map_sub, hq.hom_apply (φ _), infinitesimal]
    simp

/-- So it introduces no denominators. -/
private theorem Tower.moved_mem {f} (mem : f ∈ T.ring j) : φ f ∈ B := by
  induction mem using Algebra.adjoin_induction with
  | mem _ mem =>
    obtain ⟨i, le, rfl⟩ := mem
    obtain ⟨g, hg, eq⟩ := T.moves hq infinitesimal contains start i le
    have := contains _ (T.x_mem le)
    exact eq ▸ add_mem this (mul_mem (sub_mem (pow_mem this _) this) hg)
  | algebraMap a =>
    rw [← hq.pow_eq a, map_pow, map_pow, infinitesimal]
    exact pow_mem (contains _ (Subalgebra.algebraMap_mem _ a)) q
  | add _ _ _ _ hf hg => exact map_add φ _ _ ▸ add_mem hf hg
  | mul _ _ _ _ hf hg => exact map_mul φ _ _ ▸ mul_mem hf hg

end

/-- **Taylor expansion.** If `v` moves by `δ(v) ε`, then a polynomial in the coordinates becomes one in `ε` too. -/
private theorem Tower.exists_taylor (T : Tower K ℓ n) (hq : FrobeniusPower K q) {embed φ : (Fin n → K)⸨X⸩ →+* S}
    (infinitesimal : ∀ f, φ f ^ q = embed f ^ q) {A : Type} [CommRing A] {ι : A →+* S} {ε : S}
    (contains : ∀ f ∈ T.ring j, ∃ a, ι a = embed f) (start : φ v = embed v + branch K (embed v) * ε) {f}
    (mem : f ∈ T.ring j) : ∃ G, eval₂ ι ε G = φ f :=
  T.moved_mem (B := (eval₂RingHom ι ε).range) hq infinitesimal
    (fun f mem => (contains f mem).elim fun a eq => ⟨C a, (eval₂_C ..).trans eq⟩) ⟨ε, ⟨X, eval₂_X ..⟩, start⟩ mem

/-- If `t = x + δ ε` and `ε ^ q = 0`, then `δ ^ q` times a polynomial in `ε` is a polynomial in `t`. -/
private theorem clear_denominator {A : Type} [CommRing A] (ι : A →+* S) (x δ : A) {t ε : S} (nilpotent : ε ^ q = 0)
    (step : ι δ * ε = t - ι x) (G : A[X]) : ∃ H : A[X], H.eval₂ ι t = ι δ ^ q * G.eval₂ ι ε := by
  induction G using Polynomial.induction_on' with
  | add G G' ih ih' =>
    obtain ⟨⟨H, eq⟩, H', eq'⟩ := And.intro ih ih'
    exact ⟨H + H', by rw [eval₂_add, eval₂_add, eq, eq', mul_add]⟩
  | monomial k a =>
    rcases le_total q k with large | small
    · exact ⟨0, by simp [pow_eq_zero_of_le large nilpotent]⟩
    · refine ⟨C a * C δ ^ (q - k) * (X - C x) ^ k, ?_⟩
      simp only [eval₂_mul, eval₂_pow, eval₂_sub, eval₂_C, eval₂_X, eval₂_monomial]
      rw [← step, ← pow_sub_mul_pow (ι δ) small]
      ring

/-- Reduction modulo `X ^ q - a` keeps the coefficients in a subring. -/
private theorem exists_eq_coeff {A : Type} [CommRing A] (ι : A →+* S) (a : A) {H : A[X]} {c : ℕ → S} (hi : i < q)
    (congruent : X ^ q - C (ι a) ∣ H.map ι - ∑ k ∈ range q, monomial k (c k)) : ∃ b, ι b = c i := by
  rcases subsingleton_or_nontrivial S with _ | _
  · exact ⟨0, Subsingleton.elim _ _⟩
  have monic := monic_X_pow_sub_C a (Nat.ne_zero_of_lt hi)
  have mapped : (X ^ q - C a).map ι = X ^ q - C (ι a) := by simp
  have reduced : (H %ₘ (X ^ q - C a)).map ι = ∑ k ∈ range q, monomial k (c k) := by
    rw [map_modByMonic _ monic, modByMonic_eq_of_dvd_sub (monic.map ι) (mapped ▸ congruent),
      modByMonic_eq_self_iff (monic.map ι), mapped, degree_X_pow_sub_C (Nat.zero_lt_of_lt hi), degree_lt_iff_coeff_zero]
    intro k large
    simp [coeff_monomial, large.not_gt]
  exact ⟨_, (coeff_map ι i).symm.trans (by rw [reduced]; simp [coeff_monomial, hi])⟩

/-- **The sections of a polynomial in the coordinates have the denominator `δ(v)`.** -/
theorem Tower.tame (T : Tower K ℓ n) (hq : FrobeniusPower K q) (hi : i < q) {f} (mem : f ∈ T.ring j) :
    (branch K v * sectionOf q i f) ^ q ∈ T.ring j := by
  -- Adjoin a second `q`-th root `t = v + δ(v) ε` of `v ^ q`, and substitute it for `v`.
  obtain ⟨S, _, embed, t, kernel⟩ : ∃ (S : Type) (_ : CommRing S) (embed : (Fin n → K)⸨X⸩ →+* S) (t : S),
      ∀ P, eval₂ embed t P = 0 ↔ X ^ q - C (v ^ q) ∣ P :=
    ⟨AdjoinRoot (X ^ q - C (v ^ q : (Fin n → K)⸨X⸩)), inferInstance, AdjoinRoot.of _, AdjoinRoot.root _,
      fun P => (AdjoinRoot.aeval_eq P).congr_left.trans AdjoinRoot.mk_eq_zero⟩
  let _ := (embed.comp (algebraMap K _)).toAlgebra
  have root : t ^ q = embed v ^ q := by
    have := (kernel _).2 dvd_rfl
    rwa [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero, map_pow] at this
  obtain ⟨φ, moved, infinitesimal⟩ := exists_substitution hq embed root
  obtain ⟨inverse, one⟩ := (T.x_zero ▸ T.isUnit_branch 0).exists_right_inv
  obtain ⟨ε, nilpotent, step⟩ : ∃ ε, ε ^ q = 0 ∧ embed (branch K v) * ε = t - embed v :=
    ⟨embed inverse * (t - embed v), by rw [← hq.hom_apply, map_mul, map_sub, hq.hom_apply t, root]; simp,
      by rw [← mul_assoc, ← map_mul, one, map_one, one_mul]⟩
  -- The result is a polynomial in `ε` over the coordinate ring, so `δ(v) ^ q` times it is one in `t`.
  let ι : T.ring j →+* (Fin n → K)⸨X⸩ := (T.ring j).val
  obtain ⟨G, taylor⟩ := T.exists_taylor hq infinitesimal (A := T.ring j) (ι := embed.comp ι) (ε := ε)
    (fun f (mem : f ∈ T.ring j) => ⟨⟨f, mem⟩, rfl⟩) (by rw [moved, ← sub_eq_iff_eq_add', ← step]; simp [branch]) mem
  obtain ⟨H, eq⟩ : ∃ H, eval₂ (embed.comp ι) t H = embed (branch K v) ^ q * eval₂ (embed.comp ι) ε G :=
    clear_denominator (A := T.ring j) (embed.comp ι) ⟨v, T.v_mem⟩ (branch K ⟨v, T.v_mem⟩) nilpotent step G
  -- Its coefficients are the `q`-th powers of `δ(v)` times the sections.
  have congruent := (kernel (H.map ι - ∑ k ∈ range q, monomial k ((branch K v * sectionOf q k f) ^ q))).1 <| by
    rw [eval₂_sub, eval₂_map, eq, taylor, sub_eq_zero, eval₂_finsetSum]
    conv_lhs => rw [← merge_sectionOf hq f, merge, map_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [eval₂_monomial, map_mul, map_pow, moved, infinitesimal]
    ring
  obtain ⟨a, power⟩ : ∃ a, v ^ q = ι a := ⟨⟨_, pow_mem T.v_mem q⟩, rfl⟩
  rw [power] at congruent
  obtain ⟨b, eq⟩ := exists_eq_coeff (A := T.ring j) ι a hi congruent
  exact eq ▸ b.2

end RigidMatrices.Curve
