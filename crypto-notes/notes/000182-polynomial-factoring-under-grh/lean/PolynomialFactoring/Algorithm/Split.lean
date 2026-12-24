import PolynomialFactoring.Algorithm.Close
import PolynomialFactoring.Algorithm.Width

/-!
# Splitting a set of roots

If the field is small, try all its elements. Otherwise run the procedure on the family with one fiber.
-/

noncomputable section

namespace PolynomialFactoring

open Complexity Finset Polynomial Classical

variable {α : Type} {e : α → Tree} {K : α → Type} [∀ a, Field (K a)] [∀ a, Coded (K a)] {S : ∀ a, Finset (K a)}
  {n w N : α → ℕ} {η : ℝ}

theorem splitsWhen_small_field (hK : Effective e K) (prime : ∀ a, (Nat.card (K a)).Prime) (hN : PTime e N)
    (hS : PTime e fun a => vanishing (S a)) : SplitsWhen e S fun a => ¬CountsTo (K a) (N a) ∧ 2 ≤ #(S a) := by
  refine (SplitsWhen.search (P := fun a i => Separates (X - C (i : K a)) (S a))
    (.of_candidate (by effective)) hK hS hN).mono ?_
  rintro a ⟨small, two⟩
  have := hK.finite a
  obtain ⟨x, hx, y, hy, ne⟩ := one_lt_card.1 two
  obtain ⟨i, le, eq⟩ := exists_cast_eq_of_not_countsTo (prime a) small x
  exact ⟨i, le, eq ▸ ⟨⟨x, hx, by simp⟩, y, hy, by simpa [sub_eq_zero] using ne.symm⟩⟩

/-- **A product of at most `n` distinct linear factors over a prime field is split in time polynomial in `n ^ w` and
`log p`,** if the width `w` suffices for up to `n` points. -/
theorem exists_split (hη : 0 < η) (hK : Effective e K) (hyp : HasNonresidues e K) (prime : ∀ a, (Nat.card (K a)).Prime)
    (hn : PTime e n) (hw : PTime e w) (budget : PBound e fun a => n a ^ w a)
    (enough : ∀ a, ∀ m ≤ n a, WidthSuffices η (w a) m) (hS : PTime e fun a => vanishing (S a)) :
    ∃ g : ∀ a, (K a)[X], PTime e g ∧ ∀ a, 2 ≤ #(S a) → #(S a) ≤ n a → Separates (g a) (S a) := by
  -- A number `N = n ^ O(w / η)` bounds every set that the recursion meets.
  obtain ⟨q, hq⟩ := exists_nat_ge (1 / η)
  replace hq : 1 ≤ η * (q + 1) := by rw [div_le_iff₀ hη] at hq; linarith
  obtain ⟨N, hN, size⟩ : ∃ N : α → ℕ, PTime e N ∧ ∀ a, n a * (n a ^ (q + 1)) ^ (2 * (w a + 1) + 1) ≤ N a :=
    ((hn.pbound.mul (((budget.pow 2).mul (hn.pbound.pow 3)).pow (q + 1))).of_le fun a => le_of_eq (by
      simp only [← pow_mul, ← pow_add]; congr 2; ring)).exists_ptime
  -- If `p ≤ N ^ 3`, try all elements of the field.
  have large := PDec.countsTo hK (hN.powConst 3)
  obtain ⟨tried, tried_time, tries⟩ := splitsWhen_small_field hK prime (hN.powConst 3) hS
  -- Otherwise there is room for all keys. Start the procedure on the family whose only fiber is `S`.
  have card : PTime e fun a => #(S a) := (PTime.natDegree hS).congr fun _ => (natDegree_vanishing _).symm
  let c (a : α) := CountsTo (K a) (N a ^ 3) ∧ 2 ≤ #(S a) ∧ #(S a) ≤ n a
  let b (a : {a // c a}) : Bounds (K a) := ⟨w a + 1, n a, N a, Nat.succ_pos _, a.2.1⟩
  let s (a : {a // c a}) : State q (b a) :=
    .start ⟨S a, 0⟩ (n a) (card_pos.1 (Nat.zero_lt_of_lt a.2.2.1))
      (fun _ _ => by simpa [Family.fiber] using a.2.2) le_rfl
      (by simp) ((Nat.mul_le_mul_right _ a.2.2.2).trans (size a))
  have hK' := hK.pull (e' := sub e c) _ ptree_sub
  obtain ⟨g, time, splits⟩ := State.exists_split (b := b) (s := s) hK' (hyp.pull _ ptree_sub)
    hw.succ.restrict hN.restrict hq (fun a m le => (enough a m le).mono (Nat.le_succ _))
    (State.ptime_start hK' hn.restrict hS.restrict (PTime.zeroPolynomial hK'))
  obtain ⟨found, found_time, finds⟩ := SplitsWhen.of_test (S := S) (c := c) (P := fun _ => True) hK
    (large.and ((PDec.leNat (.const 2) card).and (.leNat card hn))) ⟨g, time, fun a _ => splits a⟩
  refine ⟨_, PTime.ite large found_time tried_time, fun a two le => ?_⟩
  split_ifs with counts
  exacts [finds a ⟨⟨counts, two, le⟩, trivial⟩, tries a ⟨counts, two⟩]

end PolynomialFactoring
