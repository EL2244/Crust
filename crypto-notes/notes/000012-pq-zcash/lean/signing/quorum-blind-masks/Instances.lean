import IdealMasks
import LowerBound
import Mathlib.FieldTheory.Finite.GaloisField
/- The construction meets the hypotheses of Theorem 2 with equality, and unmasked shares fail Hide and Only. -/
open Finset Module
namespace Masks

variable {K : Type} [Field K] {N c e : ℕ} {x : Fin N → K} (inj : Function.Injective x) (ne : ∀ i, x i ≠ 0)

theorem blind_tight (k : ℕ) (Ctx : Type) (hN : N = c + 2 + e) :
    let S := blind x inj ne e k Ctx
    (∀ G, #(S.holders G) ≤ k + 2) ∧ S.Open (c + 2) ∧ S.Hide (c + 2) c ∧ S.Only (c + 2) c ∧
      finrank K (Form K e k) * (e + 1) = (k + 2 - 1) * finrank K (Form K (e + 1) (k + 1)) := by
  obtain ⟨a, b, d⟩ := ideal_masks inj ne k Ctx (t := c + 1) hN
  exact ⟨fun G => G.2.le, a, fun adv τ s s' h => b adv τ s s' (by omega),
    fun adv τ f f' h => d adv τ f f' (by omega), (rate e k).2⟩

/-- A finite field with more than N elements has points for N members. -/
theorem exists_points [Finite K] (h : N < Nat.card K) :
    ∃ x : Fin N → K, Function.Injective x ∧ ∀ i, x i ≠ 0 := by
  classical
  have := Fintype.ofFinite K
  obtain ⟨f⟩ : Nonempty (Fin N ↪ {y : K // y ≠ 0}) := Function.Embedding.nonempty_of_card_le (by
    rw [Nat.card_eq_fintype_card] at h
    simp [Fintype.card_subtype_compl]; omega)
  exact ⟨fun i => f i, fun i j e => f.injective (Subtype.ext e), fun i => (f i).2⟩

/-- 14 of 20 over bytes, with a mask for every three members: six secrets in an answer of 21 bytes. -/
theorem fourteen_of_twenty (Ctx : Type) : ∃ x inj ne,
    let S := blind (K := GaloisField 2 8) (N := 20) x inj ne 6 1 Ctx
    S.Open 14 ∧ S.Hide 14 13 ∧ S.Only 14 13 ∧
      finrank (GaloisField 2 8) (Form (GaloisField 2 8) 6 1) = 6 ∧
      finrank (GaloisField 2 8) (Form (GaloisField 2 8) 7 2) = 21 := by
  obtain ⟨x, inj, ne⟩ := exists_points (K := GaloisField 2 8) (N := 20) (by rw [GaloisField.card 2 8 (by omega)]; omega)
  obtain ⟨a, b, c⟩ := ideal_masks inj ne 1 Ctx (e := 6) (t := 13) rfl
  exact ⟨x, inj, ne, a, b, c, finrank_form 6 1, finrank_form 7 2⟩

/-- The same scheme with two contexts meets the hypotheses of both cases of Theorem 2, and 6 · 7 = 2 · 21. -/
theorem tight_fourteen : ∃ S : Scheme (GaloisField 2 8) (Form (GaloisField 2 8) 6 1) (Form (GaloisField 2 8) 7 2)
      Bool (Sets 20 3) 20,
    (∀ G, #(S.holders G) ≤ 3) ∧ (S.onShare true = S.onShare false ∧ S.onMasks true = S.onMasks false) ∧
      S.Open 14 ∧ S.Hide 14 12 ∧ S.Only 14 12 ∧
      finrank (GaloisField 2 8) (Form (GaloisField 2 8) 6 1) = 6 ∧
      finrank (GaloisField 2 8) (Form (GaloisField 2 8) 7 2) = 21 := by
  obtain ⟨x, inj, ne⟩ := exists_points (K := GaloisField 2 8) (N := 20) (by rw [GaloisField.card 2 8 (by omega)]; omega)
  obtain ⟨a, b, c, d, -⟩ := blind_tight inj ne 1 Bool (c := 12) (e := 6) rfl
  exact ⟨_, a, ⟨rfl, rfl⟩, b, c, d, finrank_form 6 1, finrank_form 7 2⟩

/-- Members answer with their bare shares. -/
def bare (Ctx : Type) : Scheme K K K Ctx Empty N where
  x := x
  x_inj := inj
  x_ne := ne
  holders := Empty.elim
  onShare _ _ := LinearMap.id
  onMasks _ _ := 0
  own _ _ _ _ := rfl

theorem bare_open (Ctx : Type) (t : ℕ) : (bare inj ne Ctx).Open t := by
  classical
  intro m Q hQ
  refine ⟨fun i => (Lagrange.basis Q x i).eval 0 • LinearMap.id, fun f w => ?_⟩
  have := congrArg (Polynomial.eval 0) (Lagrange.eq_interpolate (s := Q) inj.injOn
    (f := Polynomial.ofFn t f) (hQ ▸ Polynomial.ofFn_degree_lt f))
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at this
  rw [eval_ofFn, this]
  exact sum_congr rfl fun i _ => by simp [Scheme.answer, bare, eval_ofFn, mul_comm]

theorem bare_fails [Finite K] (hN : N = c + 2 + e) :
    ¬ (bare inj ne Bool).Hide (c + 2) c ∧ ¬ (bare inj ne Bool).Only (c + 2) c :=
  ⟨fun h => by
    simpa using (bare inj ne Bool).lower_bound_hide (g := 0) hN (fun v => v.elim) true false (by simp)
      ⟨rfl, rfl⟩ (bare_open inj ne _ _) h,
  fun h => by
    simpa using (bare inj ne Bool).lower_bound_only (g := 0) hN (fun v => v.elim) (bare_open inj ne _ _) h⟩

end Masks
#print axioms Masks.blind_tight
#print axioms Masks.fourteen_of_twenty
#print axioms Masks.bare_open
#print axioms Masks.bare_fails
#print axioms Masks.tight_fourteen
