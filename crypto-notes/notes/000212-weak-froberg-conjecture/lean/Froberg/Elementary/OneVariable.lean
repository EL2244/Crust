import Froberg.Background.Dimension
import Shared.Algebra.Polynomial.Lagrange
/-!
# Polynomials in one variable (Lemma 5.3)

The paper's Pₑ, the polynomials of degree at most e, is `degreeLT F (e + 1)`.
-/
namespace Froberg
open Polynomial

variable {F : Type*} [Field F] {p q g : F[X]} {k l : ℕ}

theorem mem_degreeLT_iff : g ∈ degreeLT F k ↔ g = 0 ∨ g.natDegree < k :=
  ⟨fun h => or_iff_not_imp_left.2 (natDegree_lt_of_mem_degreeLT h),
    fun h => h.elim (· ▸ zero_mem _) mem_degreeLT_of_natDegree_lt⟩

theorem mul_mem_degreeLT (hg : g ∈ degreeLT F k) (h : k + q.natDegree ≤ l) : q * g ∈ degreeLT F l := by
  obtain rfl | hg := mem_degreeLT_iff.1 hg
  · simp
  · exact mem_degreeLT_of_natDegree_lt (natDegree_mul_le.trans_lt (by omega))

theorem mem_degreeLT_of_mul (hq : q ≠ 0) (h : q * g ∈ degreeLT F l) (hl : l ≤ k + q.natDegree) :
    g ∈ degreeLT F k := by
  refine mem_degreeLT_iff.2 (or_iff_not_imp_left.2 fun hg => ?_)
  have := natDegree_lt_of_mem_degreeLT h (mul_ne_zero hq hg)
  rw [natDegree_mul hq hg] at this
  omega

theorem X_pow_mem_degreeLT {a : ℕ} (h : a < k) : (X ^ a : F[X]) ∈ degreeLT F k :=
  mem_degreeLT_of_natDegree_lt (by simpa using h)

/-- The polynomials of degree below `k` are spanned by the powers of t. -/
theorem degreeLT_le {E : Submodule F F[X]} (h : ∀ a < k, X ^ a ∈ E) : degreeLT F k ≤ E := by
  classical
  simpa [degreeLT_eq_span_X_pow, Submodule.span_le, Set.subset_def] using h

/-- **Lemma 5.3(b)**, division with remainder. -/
theorem exists_remainder (hq : q.Monic) (hg : g ∈ degreeLT F l) (hl : l = k + q.natDegree) :
    ∃ r ∈ degreeLT F q.natDegree, ∃ a ∈ degreeLT F k, g = r + q * a := by
  have hr : g %ₘ q ∈ degreeLT F q.natDegree :=
    mem_degreeLT.2 (degree_eq_natDegree hq.ne_zero ▸ degree_modByMonic_lt g hq)
  have h : q * (g /ₘ q) = g - g %ₘ q := by rw [modByMonic_eq_sub_mul_div]; ring
  exact ⟨_, hr, g /ₘ q, mem_degreeLT_of_mul hq.ne_zero (h ▸ sub_mem hg (degreeLT_mono (by omega) hr)) hl.le,
    by rw [h]; ring⟩

/-- **Lemma 5.3(c).** From degree deg p + deg q - 1 on, the multiples of two coprime polynomials miss nothing. -/
theorem exists_combination (hp : p.Monic) (hpq : IsCoprime p q) (hg : g ∈ degreeLT F l)
    (hl : l = k + p.natDegree + q.natDegree) :
    ∃ a ∈ degreeLT F (k + q.natDegree), ∃ b ∈ degreeLT F (k + p.natDegree), g = p * a + q * b := by
  obtain ⟨u, v, huv⟩ := hpq
  have hb : v * g %ₘ p ∈ degreeLT F (k + p.natDegree) := degreeLT_mono (Nat.le_add_left _ _)
    (mem_degreeLT.2 (degree_eq_natDegree hp.ne_zero ▸ degree_modByMonic_lt _ hp))
  have h : p * (u * g + q * (v * g /ₘ p)) = g - q * (v * g %ₘ p) := by
    rw [modByMonic_eq_sub_mul_div]
    linear_combination g * huv
  exact ⟨_, mem_degreeLT_of_mul hp.ne_zero (h ▸ sub_mem hg (mul_mem_degreeLT hb hl.ge)) (by omega), _, hb,
    eq_add_of_sub_eq h.symm⟩

variable (F) in
/-- An infinite field has distinct points p₁, p₂, …. -/
theorem exists_distinct_points [Infinite F] (α : Type*) [Countable α] : ∃ p : α → F, Function.Injective p :=
  (Countable.exists_injective_nat α).elim fun _ h => ⟨_, (Infinite.natEmbedding F).injective.comp h⟩

/-- The polynomials `q i` are monic and pairwise coprime, of degrees `d i`. -/
structure IsCoprimeFamily {α : Type*} (q : α → F[X]) (d : α → ℕ) : Prop where
  monic : ∀ i, (q i).Monic
  natDegree : ∀ i, (q i).natDegree = d i
  coprime : ∀ {i l}, i ≠ l → IsCoprime (q i) (q l)

variable (F) in
/-- Over an infinite field there are such polynomials, for example the (t - pᵢ)^dᵢ. -/
theorem exists_coprimeFamily [Infinite F] {α : Type*} [Fintype α] (d : α → ℕ) :
    ∃ q : α → F[X], IsCoprimeFamily q d := by
  obtain ⟨p, hp⟩ := exists_distinct_points F α
  exact ⟨fun i => (X - C (p i)) ^ d i, fun i => (monic_X_sub_C _).pow _, fun i => by simp [natDegree_pow],
    fun h => (pairwise_coprime_X_sub_C hp h).pow⟩

end Froberg
