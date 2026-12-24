import IidPins
import SharpSplitRowChecker
import PublicCoinTrees

/-! Row certificates for iid pins; refusal of coins. -/
open Finset Module
namespace SampledLists
open UniformProbability (Pr)

/-- Theorem 1 with errors ε1 ≤ 2^-l0 and ε2 ≤ 2^-l1, for n points, dimension k, agreement a, a field of 2^L elements, η test rows,
exponents below w, a final claim of gap D' and norm bound s0. There are p independent samples, from any set A of at least N0 elements of degree D
(for the flat proof, K less GF(2^64), so that N0 = 2^128 - 2^64). -/
def CertI (n k a L D η w l0 l1 D' s0 p N0 : ℕ) : Prop :=
  ∀ (F ι R K : Type) [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] [Fintype R]
    [Field K] [Algebra F K] [Fintype K] (e : R → ℕ) (be : R → K) (A : Finset K),
    Fintype.card F = 2 ^ L → finrank F K = D → Fintype.card ι = n →
    (∀ i, e i < w) → (∀ t, LinearIndependent F fun l : {l // e l = t} => be l.1) →
    (∀ ξ ∈ A, D ≤ (minpoly F ξ).natDegree) → N0 ≤ A.card → ∀ (x : ι → F) (v : ι → R → F),
    PinOK (Fin η → F) (fun (ω : Fin p → A × K) j => (ω j).1.1)
      (fun ω j i => (ω j).2 ^ e i * be i) x v (k - 1) a D' s0 (1 / 2 ^ l0) (1 / 2 ^ l1)

lemma Ei_le (r : Row) {N N0 M : ℕ} (h0 : 0 < r.p) (h1 : N0 ≤ N) (h2 : N ≤ M)
    (h3 : r.p ^ r.p * 2 ^ r.lp ≤ N0 ^ r.p) {c : ℚ} (hc : 0 ≤ c)
    (ho : (r.D * (r.p - 1) / 2 + c * M) * 2 ^ 20 ≤ r.off) (δ : ℕ) : Ei N r.D 0 r.p δ c ≤ r.en δ / r.ed := by
  have n0 : 0 < N0 := Nat.pos_of_ne_zero fun z => by
    rw [z, zero_pow h0.ne'] at h3; exact absurd h3 (not_le.2 (by positivity))
  have n1 : (0 : ℚ) < N := by exact_mod_cast n0.trans_le h1
  have g : ∀ p : ℕ, ∑ i ∈ range p, (i : ℚ) = p * (p - 1) / 2 := fun p => by
    induction p with
    | zero => simp
    | succ p ih => rw [sum_range_succ, ih]; push_cast; ring
  have := amgm (J := Fin r.p) (fun i => ((δ + r.D * (0 + i) : ℕ) : ℚ) / N + c) (fun _ => by positivity)
    (c := (δ * 2 ^ 20 + r.off) / (2 ^ 20 * N)) (by simpa) (by
      rw [← Finset.sum_range fun i => ((δ + r.D * (0 + i) : ℕ) : ℚ) / N + c]
      push_cast
      simp only [zero_add, sum_add_distrib, ← sum_div, ← mul_sum, g, sum_const, card_range, nsmul_eq_mul,
        Fintype.card_fin]
      have a : c * N ≤ c * M := by gcongr
      have p : (0 : ℚ) < r.p := by positivity
      rw [div_add' _ _ _ n1.ne', ← mul_div_assoc _ _ (2 ^ 20 * N : ℚ), div_le_div_iff₀ n1 (by positivity)]
      have b : (δ + (r.D * (r.p - 1) / 2 + c * N)) * 2 ^ 20 ≤ δ * 2 ^ 20 + r.off := by linarith
      have := mul_le_mul_of_nonneg_left b (mul_pos p n1).le
      linarith)
  rw [Ei, Finset.prod_range]
  refine this.trans ?_
  rw [Fintype.card_fin, div_pow, Row.en, Row.ed]
  push_cast
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  rw [mul_pow, mul_pow, mul_right_comm, mul_comm]
  gcongr
  exact_mod_cast h3.trans (Nat.pow_le_pow_left h1 _)

theorem certI_of (r : Row) {θ n k a L D η w l0 l1 D' s0 p N0 : ℕ} (H : r.OKSharp θ r.en)
    (h : (r.n = n ∧ r.κ = k - 1 ∧ r.a = a ∧ r.L = L ∧ r.D = D ∧ r.η = η ∧ r.l0 = l0 ∧ r.l1 = l1 ∧
      r.D' = D' ∧ r.s0 = s0 ∧ r.p = p) ∧ 0 < p ∧ 0 < w ∧ D' ≤ D ∧ 2 * D * D ≤ θ + 2 * D ∧ D * p < N0 ∧
      p ^ p * 2 ^ r.lp ≤ N0 ^ p ∧
      (D * (p - 1) / 2 + (((w - 1 : ℕ) : ℚ) / 2 ^ (L * D) + 2 ^ r.lτ / 2 ^ (L * η * D)) * 2 ^ (L * D)) * 2 ^ 20
        ≤ r.off ∧ (D * (p - 1) / 2 + w : ℚ) * 2 ^ 20 ≤ r.off) :
    CertI n k a L D η w l0 l1 D' s0 p N0 := by
  obtain ⟨⟨rfl, hk, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, h0, hw, d1, d2, d3, d4, c1, c2⟩ := h
  intro F ι R K _ _ _ _ _ _ _ _ e be A hF hK hι he hb hA hN x v
  have cK : (Fintype.card K : ℚ) = 2 ^ (r.L * r.D) := by
    rw [Module.card_eq_pow_finrank (K := F), hK, hF, pow_mul]; simp
  have := sharp_bound_iid hK hA he hb (by rw [hF, hι]; exact H.par) d1 d2 hw (d3.trans_le hN) (r.mq θ r.en) x v
  rw [hF, hι] at this
  rw [← hk]
  refine this.mono (H.pin _ (fun δ om o1 o2 => ⟨Ei_nonneg _ _ _ _ _ (by positivity),
    Ei_le r h0 hN (card_le_univ A) d4 (by positivity) (le_trans ?_ c1) δ⟩)
    (fun m => Ei A.card r.D 0 r.p m (w / Fintype.card K)) fun m => ⟨Ei_nonneg _ _ _ _ _ (by positivity),
    Ei_le r h0 hN (card_le_univ A) d4 (by positivity) ?_ m⟩) H.proj
  · rw [cK]; gcongr
  · rwa [div_mul_cancel₀ _ (by rw [cK]; positivity)]

/-- coins drawn from a larger set, V refusing the rest: the label stands -/
theorem Pt.Holds.refuse {α M C C' : Type} {P : α → Prop} {ε : ℚ} [fc : Fintype C] [fc' : Fintype C']
    {k : M → C → Pt α} {k' : M → C' → Pt α} (h : Pt.Holds P (.round ε M C fc k)) {f : C → C'}
    (hf : Function.Injective f) (h1 : ∀ m c, k' m (f c) = k m c)
    (h2 : ∀ m c', (∀ c, f c ≠ c') → Pt.Holds P (k' m c')) : Pt.Holds P (.round ε M C' fc' k') := by
  classical
  cases h with | round bad b1 b2 => ?_
  refine .round (fun m c' => ∃ c, f c = c' ∧ bad m c) (fun m => le_trans ?_ (b1 m)) fun m c' n => ?_
  · rcases isEmpty_or_nonempty C with e | e
    · rw [UniformProbability.Pr_false fun _ ⟨c, _⟩ => e.elim c]; exact UniformProbability.Pr_nonneg _
    unfold Pr
    refine div_le_div₀ (by positivity) ?_ (by exact_mod_cast Fintype.card_pos)
      (by exact_mod_cast Fintype.card_le_of_injective f hf)
    exact_mod_cast le_trans (card_le_card fun c' h => by simpa [and_comm] using h) (card_image_le (f := f))
  · by_cases e : ∃ c, f c = c'
    · obtain ⟨c, rfl⟩ := e
      rw [h1]; exact b2 m c fun b => n ⟨c, rfl, b⟩
    · exact h2 m c' fun c z => e ⟨c, z⟩
end SampledLists
#print axioms SampledLists.certI_of
#print axioms SampledLists.Pt.Holds.refuse
