import SharpSplitRowChecker

/-! The statements certified by a parameter row of the sharper bound, given the bound on Pr Sp(T,ρ). -/
open Finset Module
namespace SampledLists
open PinProtocolCounts
open UniformProbability (Pr)

/-- As `CertI` (same first twelve arguments), with the p samples drawn from disjoint classes. The sizes of the classes have product ≥ 2^lp and sum ≤ tot;
c1 classes have size ≥ 2^g1, and all have size ≥ 2^g2. -/
def CertP (n k a L D η w l0 l1 D' s0 p lp tot c1 g1 g2 : ℕ) : Prop :=
  ∀ (F ι R K : Type) [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] [Fintype R]
    [Field K] [Algebra F K] [Fintype K] (e : R → ℕ) (be : R → K) (A : Fin p → Finset K)
    (big : Finset (Fin p)),
    Fintype.card F = 2 ^ L → finrank F K = D → Fintype.card ι = n →
    (∀ i, e i < w) → (∀ t, LinearIndependent F fun l : {l // e l = t} => be l.1) →
    (Pairwise fun j j' => Disjoint (A j) (A j')) → (∀ ξ : Fin p → K, (∀ j, ξ j ∈ A j) → Sep F ξ D) →
    ∑ j, (A j).card ≤ tot → 2 ^ lp ≤ ∏ j, (A j).card → big.card = c1 →
    (∀ j ∈ big, 2 ^ g1 ≤ (A j).card) → (∀ j, 2 ^ g2 ≤ (A j).card) → ∀ (x : ι → F) (v : ι → R → F),
    PinOK (Fin η → F) (fun (ω : ∀ j, A j × K) j => (ω j).1.1)
      (fun ω j i => (ω j).2 ^ e i * be i) x v (k - 1) a D' s0 (1 / 2 ^ l0) (1 / 2 ^ l1)

lemma one_cls (m w : ℕ) {N g k : ℕ} (a : g ≤ k) (b : 2 ^ g ≤ N) :
    (m : ℚ) / N + w / 2 ^ k ≤ (m * 2 ^ (k - g) + w) / 2 ^ k := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le a
  rw [add_div, Nat.add_sub_cancel_left, pow_add, mul_div_mul_right _ _ (by positivity)]
  gcongr
  exact_mod_cast b
lemma fin_div (A B E C : ℕ) (h : 0 < C) : (A : ℚ) * B * E ≤ (A * B * E / C + 1 : ℕ) * C := by
  exact_mod_cast (mul_comm C _ ▸ Nat.lt_mul_div_succ _ h).le

end SampledLists
