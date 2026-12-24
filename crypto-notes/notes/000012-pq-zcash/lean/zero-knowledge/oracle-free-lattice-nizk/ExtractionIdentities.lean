import Mathlib
/-! The two identities of Lemma 7, and why p must exceed the denominators. -/
open Finset
namespace ProbeExtraction

/-- Product rows, in any commutative ring with ip = 1/p. -/
theorem star {R ι : Type*} [CommRing R] [Fintype ι] (p ip δ a a' a'' t t' t'' s1 s2 φ φ' φ'' ep : R) (g Bg h f1 f2 e1 e2 : ι → R)
    (hp : p * ip = 1) (ha : a * a' = ∑ i, g i * Bg i)
    (hw : δ * t - a * s1 = φ) (hw' : δ * t' - a' * s1 = φ') (hw'' : δ * t'' - a'' * s1 = φ'')
    (h1 : ∀ i, δ * f1 i - (h i * s2 + Bg i * ip * s1) = e1 i) (h2 : ∀ i, δ * f2 i - h i * s1 = e2 i)
    (hs : δ * ((t * t' - t'') * ip) - (((a * t' + a' * t - a'') * ip - ∑ i, g i * f1 i) * s1 + (∑ i, g i * f2 i) * s2) = ep) :
    δ * p * ep = φ * φ' - δ * φ'' + p * ∑ i, g i * (e1 i * s1 - e2 i * s2) := by
  have k : ∑ i, g i * (e1 i * s1 - e2 i * s2) =
      δ * (∑ i, g i * f1 i) * s1 - δ * (∑ i, g i * f2 i) * s2 - a * a' * ip * s1 ^ 2 := by
    rw [ha]; simp only [mul_sum, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [← h1 i, ← h2 i]; ring
  rw [k, ← hs, ← hw, ← hw', ← hw'']
  linear_combination (δ ^ 2 * (t * t' - t'') - δ * (a * t' + a' * t - a'') * s1 + a * a' * s1 ^ 2) * hp

/-- Linear rows, for any linear map LN. -/
theorem link {S V W : Type*} [CommRing S] [AddCommGroup V] [AddCommGroup W] [Module S V] [Module S W]
    (LN : V →ₗ[S] W) (p ip δ : S) (hp : p * ip = 1) (t as φ : V) (τ ep : W) (hw : δ • t - as = φ)
    (hk : δ • ip • (LN t - τ) - ip • LN as = ep) : p • ep = LN φ - δ • τ := by
  rw [← hk, ← hw, map_sub, map_smul, smul_sub, smul_comm p δ, smul_smul p ip, smul_smul p ip, hp]
  simp only [one_smul, smul_sub]; abel


/-- With δ = p the identity for a triple that forces bits holds for φ = p m, whatever m is. -/
theorem delta_p (p m : ℤ) : p * p * (m ^ 2 - m) = (p * m) ^ 2 - p * (p * m) + p * 0 := by ring
end ProbeExtraction
#print axioms ProbeExtraction.star
#print axioms ProbeExtraction.link
