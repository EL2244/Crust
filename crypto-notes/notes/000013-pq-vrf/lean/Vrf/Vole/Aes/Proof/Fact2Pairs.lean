import Vrf.Vole.Aes.Proof.Spread
/-! # Twins under one random function

A pair (argument, value) fixes both children of a node, and R relates pairs that give the same commitments. -/
noncomputable section
namespace Vrf.Vole.Aes
open Classical Finset Function
open scoped BigOperators
variable {Ω A : Type} [Fintype Ω] [Fintype A] {g : Ω → A → A} {p : ℝ} {R : A × A → A × A → Prop}

/-- Related pairs with distinct arguments. -/
def related (R : A × A → A × A → Prop) : Finset ((A × A) × A × A) := {z | z.1.1 ≠ z.2.1 ∧ R z.1 z.2}
theorem mem_related {z : (A × A) × A × A} : z ∈ related R ↔ z.1.1 ≠ z.2.1 ∧ R z.1 z.2 := by simp [related]
theorem expect_card_le {ι : Type} (s : Finset ι) (B : ι → Ω → Prop) [∀ ω, DecidablePred fun i => B i ω] {r : ℝ}
    (h : ∀ i ∈ s, pr (B i) ≤ r) : 𝔼 ω, (#{i ∈ s | B i ω} : ℝ) ≤ #s * r := by
  refine le_of_eq_of_le ?_ (((expect_card s B).trans_le (sum_le_card_nsmul _ _ _ h)).trans_eq (nsmul_eq_mul ..))
  congr!
theorem pairs_mean (h : Spread g p 4) :
    𝔼 ω, (#{z : A × A | z.1 ≠ z.2 ∧ R (z.1, g ω z.1) (z.2, g ω z.2)} : ℝ) ≤ #(related R) * p ^ 2 := by
  calc _ ≤ 𝔼 ω, (#{z ∈ related R | g ω z.1.1 = z.1.2 ∧ g ω z.2.1 = z.2.2} : ℝ) := by
        refine expect_le_expect fun ω _ => Nat.cast_le.2 (card_le_card_of_injOn
          (fun z => ((z.1, g ω z.1), (z.2, g ω z.2))) (fun z hz => by simpa [mem_related] using hz) fun z _ z' _ e => ?_)
        simp only [Prod.mk.injEq] at e; exact Prod.ext e.1.1 e.2.1
    _ ≤ _ := expect_card_le (related R) (fun (z : (A × A) × A × A) ω => g ω z.1.1 = z.1.2 ∧ g ω z.2.1 = z.2.2) fun z hz =>
        h.two (by omega) z.1.2 z.2.2 (mem_related.1 hz).1
/-- Two pairs of twins with four distinct arguments. -/
def apartPairs (T : A → A → Prop) : Finset ((A × A) × A × A) :=
  {z | z.1.1 ≠ z.1.2 ∧ z.1.1 ≠ z.2.1 ∧ z.1.1 ≠ z.2.2 ∧ z.1.2 ≠ z.2.1 ∧ z.1.2 ≠ z.2.2 ∧ z.2.1 ≠ z.2.2 ∧ T z.1.1 z.1.2 ∧ T z.2.1 z.2.2}
theorem pairs_square (h : Spread g p 4) :
    𝔼 ω, (#(apartPairs fun u v => R (u, g ω u) (v, g ω v)) : ℝ) ≤ (#(related R) * p ^ 2) ^ 2 := by
  let s := {z ∈ related R ×ˢ related R | z.1.1.1 ≠ z.2.1.1 ∧ z.1.1.1 ≠ z.2.2.1 ∧ z.1.2.1 ≠ z.2.1.1 ∧ z.1.2.1 ≠ z.2.2.1}
  calc _ ≤ 𝔼 ω, (#{z ∈ s | g ω z.1.1.1 = z.1.1.2 ∧ g ω z.1.2.1 = z.1.2.2 ∧ g ω z.2.1.1 = z.2.1.2 ∧ g ω z.2.2.1 = z.2.2.2} : ℝ) := by
        refine expect_le_expect fun ω _ => Nat.cast_le.2 (card_le_card_of_injOn
          (fun z => (((z.1.1, g ω z.1.1), (z.1.2, g ω z.1.2)), ((z.2.1, g ω z.2.1), (z.2.2, g ω z.2.2))))
          (fun z hz => ?_) fun z _ z' _ e => ?_)
        · simp [apartPairs] at hz; simp [s, mem_related, hz]
        · simp only [Prod.mk.injEq] at e; exact Prod.ext (Prod.ext e.1.1.1 e.1.2.1) (Prod.ext e.2.1.1 e.2.2.1)
    _ ≤ #s * p ^ 4 := by
        refine expect_card_le s (fun z ω => g ω z.1.1.1 = z.1.1.2 ∧ g ω z.1.2.1 = z.1.2.2 ∧ g ω z.2.1.1 = z.2.1.2 ∧
          g ω z.2.2.1 = z.2.2.2) fun z hz => ?_
        simp only [s, mem_filter, mem_product, mem_related] at hz
        exact h.four (by omega) _ _ _ _ hz.1.1.1 hz.2.1 hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2 hz.1.2.1
    _ ≤ (#(related R ×ˢ related R) : ℕ) * p ^ 4 := by gcongr; exact filter_subset ..
    _ = _ := by rw [card_product]; push_cast; ring
variable {n : ℕ} (hn : ∀ z, #{z' | R z z'} ≤ n) (hp : 0 ≤ p) (h : Spread g p 4)
include hn hp h
theorem pairs_three : pr (fun ω => ∃ u, 3 ≤ #{v | R (u, g ω u) (v, g ω v)}) ≤ #(related R) * p ^ 2 * (n * p) := by
  rw [mul_assoc]
  refine pr_union_le (related R) (fun z ω => ∃ y, R z.1 y ∧ z.1.1 ≠ y.1 ∧ z.2.1 ≠ y.1 ∧
    g ω z.1.1 = z.1.2 ∧ g ω z.2.1 = z.2.2 ∧ g ω y.1 = y.2) (fun ω e => ?_) fun z hz => ?_
  · obtain ⟨u, e⟩ := e
    have := pred_card_le_card_erase (a := u) (s := ({v | R (u, g ω u) (v, g ω v)} : Finset A))
    obtain ⟨a, b, ha, hb, ab⟩ := one_lt_card_iff.1 (show 1 < #(({v | R (u, g ω u) (v, g ω v)} : Finset A).erase u) by omega)
    simp only [mem_erase, mem_filter, mem_univ, true_and] at ha hb
    exact ⟨((u, g ω u), (a, g ω a)), mem_related.2 ⟨ha.1.symm, ha.2⟩, (b, g ω b), hb.2, hb.1.symm, ab, rfl, rfl, rfl⟩
  · refine (pr_union_le (r := p ^ 3) {y | R z.1 y ∧ z.1.1 ≠ y.1 ∧ z.2.1 ≠ y.1}
      (fun y ω => g ω z.1.1 = z.1.2 ∧ g ω z.2.1 = z.2.2 ∧ g ω y.1 = y.2) (fun ω e => ?_) fun y hy => ?_).trans ?_
    · obtain ⟨y, a, b, c, d⟩ := e; exact ⟨y, by simp [*], d⟩
    · simp only [mem_filter, mem_univ, true_and] at hy
      exact h.three (by omega) _ _ _ (mem_related.1 hz).1 hy.2.1 hy.2.2
    · rw [show p ^ 2 * (n * p) = n * p ^ 3 by ring]; gcongr
      exact le_trans (card_le_card fun y => by simp +contextual) (hn z.1)
omit hp in
theorem pairs_four : pr (fun ω => ∃ u, 4 ≤ #{v | R (u, g ω u) (v, g ω v)}) ≤ #(related R) * p ^ 2 * (n * p) ^ 2 := by
  rw [mul_assoc]
  refine pr_union_le (related R) (fun z ω => ∃ y : (A × A) × A × A, (R z.1 y.1 ∧ R z.1 y.2) ∧
    (z.1.1 ≠ y.1.1 ∧ z.1.1 ≠ y.2.1 ∧ z.2.1 ≠ y.1.1 ∧ z.2.1 ≠ y.2.1 ∧ y.1.1 ≠ y.2.1) ∧
    g ω z.1.1 = z.1.2 ∧ g ω z.2.1 = z.2.2 ∧ g ω y.1.1 = y.1.2 ∧ g ω y.2.1 = y.2.2) (fun ω e => ?_) fun z hz => ?_
  · obtain ⟨u, e⟩ := e
    have := pred_card_le_card_erase (a := u) (s := ({v | R (u, g ω u) (v, g ω v)} : Finset A))
    obtain ⟨a, b, c, ha, hb, hc, ab, ac, bc⟩ :=
      two_lt_card_iff.1 (show 2 < #(({v | R (u, g ω u) (v, g ω v)} : Finset A).erase u) by omega)
    simp only [mem_erase, mem_filter, mem_univ, true_and] at ha hb hc
    exact ⟨((u, g ω u), (a, g ω a)), mem_related.2 ⟨ha.1.symm, ha.2⟩, ((b, g ω b), (c, g ω c)), ⟨hb.2, hc.2⟩,
      ⟨hb.1.symm, hc.1.symm, ab, ac, bc⟩, rfl, rfl, rfl, rfl⟩
  · refine (pr_union_le (r := p ^ 4) {y ∈ ({y | R z.1 y} : Finset _) ×ˢ ({y | R z.1 y} : Finset _) |
      z.1.1 ≠ y.1.1 ∧ z.1.1 ≠ y.2.1 ∧ z.2.1 ≠ y.1.1 ∧ z.2.1 ≠ y.2.1 ∧ y.1.1 ≠ y.2.1}
      (fun y ω => g ω z.1.1 = z.1.2 ∧ g ω z.2.1 = z.2.2 ∧ g ω y.1.1 = y.1.2 ∧ g ω y.2.1 = y.2.2) (fun ω e => ?_) fun y hy => ?_).trans ?_
    · obtain ⟨y, a, b, d⟩ := e; exact ⟨y, by simp [*], d⟩
    · obtain ⟨a, b, c, d, e⟩ := (mem_filter.1 hy).2
      exact h.four (by omega) _ _ _ _ (mem_related.1 hz).1 a b c d e
    · rw [show p ^ 2 * (n * p) ^ 2 = (n * n : ℕ) * p ^ 4 by push_cast; ring]; gcongr
      exact le_trans (card_filter_le ..) (by rw [card_product]; exact Nat.mul_le_mul (hn _) (hn _))
end Vrf.Vole.Aes
