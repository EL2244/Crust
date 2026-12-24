import AffineExtractors.Definitions
import AffineExtractors.Fields.Descent

/-!
# Arithmetic with polynomials over `𝔽₂`

A polynomial is written as the list of its coefficients. The schoolbook algorithms compute sums, products, remainders,
greatest common divisors and modular powers in polynomial time.
-/

noncomputable section

namespace AffineExtractors.Fields

open Complexity Polynomial

/-! ## Remainders and coefficients -/

section
variable {p f : 𝔽₂[X]} {k : ℕ}

theorem monic_of_ne_zero (h : p ≠ 0) : p.Monic := (by decide : ∀ c : 𝔽₂, c ≠ 0 → c = 1) _ (leadingCoeff_ne_zero.2 h)

theorem dvd_mod_sub (p f : 𝔽₂[X]) : f ∣ p % f - p := by simp [EuclideanDomain.mod_eq_sub_mul_div]

theorem natDegree_mod_le (ne : f ≠ 0) : (p % f).natDegree ≤ f.natDegree :=
  natDegree_le_natDegree (degree_mod_lt p ne).le

/-- The number of coefficients up to the last nonzero one is `p.degree.succ`. It falls in each step of a division or of
Euclid's algorithm. -/
theorem succ_degree_le_iff : p.degree.succ ≤ k ↔ ∀ i, k ≤ i → p.coeff i = 0 := by
  obtain rfl | ne := eq_or_ne p 0
  · simp
  · rw [withBotSucc_degree_eq_natDegree_add_one ne, Nat.add_one_le_iff, natDegree_lt_iff_degree_lt ne,
      degree_lt_iff_coeff_zero]

theorem succ_degree_le (h : p.natDegree ≤ k) : p.degree.succ ≤ k + 1 :=
  succ_degree_le_iff.2 (natDegree_le_iff_coeff_eq_zero.1 h)

theorem coeff_eq_getD (p : 𝔽₂[X]) (i : ℕ) : p.coeff i = p.coeffList.reverse.getD i 0 := by
  by_cases h : i < p.degree.succ
  · simp [coeffList, h]
  · simp [coeffList, h, succ_degree_le_iff.1 le_rfl i (not_lt.1 h)]

end

/-! ## Reading and writing a polynomial -/

scoped instance : Coded 𝔽₂[X] :=
  .comap coeffList fun p q h => Polynomial.ext fun i => by simp only [coeff_eq_getD, h]

variable {α : Type*} {e : α → Tree} {p q f : α → 𝔽₂[X]} {n : α → ℕ}

theorem ptime_succ_degree (hp : PTime e p) : PTime e fun a => (p a).degree.succ :=
  (PTime.length (l := fun a => (p a).coeffList) hp).congr fun _ => (length_coeffList_eq_withBotSucc_degree _).symm

@[scoped ptime] theorem ptime_natDegree (hp : PTime e p) : PTime e fun a => (p a).natDegree :=
  (ptime_succ_degree hp).pred.congr fun a => by
    by_cases zero : p a = 0 <;> simp [zero, withBotSucc_degree_eq_natDegree_add_one]

@[scoped ptime] theorem ptime_coeff (hp : PTime e p) (hn : PTime e n) : PTime e fun a => (p a).coeff (n a) := by
  have : PTime e fun a => (p a).coeffList := hp
  simp only [coeff_eq_getD]
  polytime

theorem ptime_of_coeff (hn : PTime e n) (le : ∀ a, (p a).natDegree ≤ n a)
    (h : PTime (ext e fun _ => ℕ) fun x => (p x.1).coeff x.2) : PTime e p := by
  obtain ⟨c, hc⟩ : ∃ c : α → ℕ → 𝔽₂, ∀ a, (p a).coeff = c a := ⟨_, fun _ => rfl⟩
  simp only [hc] at h
  have length : PTime e fun a => (p a).degree.succ := by
    refine .of_pdec_le (.congr (p := fun x => ∀ i ≤ n x.1, x.2 ≤ i → c x.1 i = 0) (by polytime) fun x => ?_)
      (hn.succ.pbound.of_le fun a => succ_degree_le (le a))
    have := natDegree_le_iff_coeff_eq_zero.1 (le x.1)
    rw [succ_degree_le_iff, ← hc]
    exact ⟨fun h i _ => h i, fun h i lt => (le_or_gt i (n x.1)).elim (h i · lt) (this i)⟩
  show PTime e fun a => (p a).coeffList
  simp only [coeffList, hc]
  polytime

theorem smallIf_natDegree_le (hn : PTime e n) : SmallIf e fun a (p : 𝔽₂[X]) => p.natDegree ≤ n a :=
  (SmallIf.length_le hn.succ.pbound (.const 𝔽₂)).imp fun _ h =>
    ⟨h.1, fun a p le => h.2 a p.coeffList (p.length_coeffList_eq_withBotSucc_degree.trans_le (succ_degree_le le))⟩

/-! ## The operations -/

theorem ptime_X_pow (hn : PTime e n) : PTime e fun a => (X ^ n a : 𝔽₂[X]) :=
  ptime_of_coeff hn (fun _ => natDegree_X_pow_le _) (by simp only [coeff_X_pow]; polytime)

@[scoped ptime] theorem ptime_sub (hp : PTime e p) (hq : PTime e q) : PTime e fun a => p a - q a :=
  ptime_of_coeff (.maxNat (ptime_natDegree hp) (ptime_natDegree hq)) (fun _ => natDegree_sub_le _ _)
    (by simp only [coeff_sub]; polytime)

theorem ptime_mul (hp : PTime e p) (hq : PTime e q) : PTime e fun a => p a * q a :=
  ptime_of_coeff (.addNat (ptime_natDegree hp) (ptime_natDegree hq)) (fun _ => natDegree_mul_le)
    (by simp only [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]; polytime)

theorem ptime_ofFn {c : ∀ a, Fin (n a) → 𝔽₂} (hn : PTime e n) (hc : PTime e c) : PTime e fun a => ofFn (n a) (c a) := by
  have entry (a i) : (ofFn (n a) (c a)).coeff i = orZero (c a) i := by
    unfold orZero
    split_ifs with h
    exacts [ofFn_coeff_eq_val_of_lt _ h, ofFn_coeff_eq_zero_of_ge _ (not_lt.1 h)]
  exact ptime_of_coeff hn (fun _ => natDegree_le_of_degree_le (ofFn_degree_lt _).le) (by simp only [entry]; polytime)

/-- Substituting `X ^ n` for `X`. -/
theorem ptime_expand (pos : ∀ a, 0 < n a) (hn : PTime e n) (hp : PTime e p) : PTime e fun a => expand 𝔽₂ (n a) (p a) :=
  ptime_of_coeff ((ptime_natDegree hp).mulNat hn) (fun _ => (natDegree_expand _ _).le)
    (by simp only [coeff_expand (pos _)]; polytime)

/-- Long division cancels the leading term for as long as it can. -/
@[scoped ptime] theorem ptime_mod (hp : PTime e p) (hf : PTime e f) : PTime e fun a => p a % f a := by
  obtain ⟨r, hr, spec⟩ := finds_by_descent (e := e)
    (Inv := fun a r => r.natDegree ≤ (p a).natDegree ∧ p a % f a = r % f a)
    (Done := fun a r => f a = 0 ∨ r = 0 ∨ r.natDegree < (f a).natDegree) (rank := fun _ r => r.degree.succ)
    (start := p) (next := fun x => x.2.val - f x.1 * X ^ (x.2.val.natDegree - (f x.1).natDegree))
    (fun _ => ⟨le_rfl, rfl⟩)
    (fun a r inv h => by
      simp only [not_or, not_lt] at h
      have monic := (monic_of_ne_zero h.1).mul (monic_X_pow (r.natDegree - (f a).natDegree))
      have lt := degree_sub_lt_left (by
          rw [degree_eq_natDegree h.2.1, degree_eq_natDegree monic.ne_zero, natDegree_mul_X_pow _ h.1,
            Nat.add_sub_cancel' h.2.2]) h.2.1 ((monic_of_ne_zero h.2.1).trans monic.symm)
      exact ⟨⟨(natDegree_le_natDegree lt.le).trans inv.1, inv.2.trans (mod_eq_of_dvd_sub (by simp))⟩,
        WithBot.succ_lt_succ lt⟩)
    ((smallIf_natDegree_le (ptime_natDegree hp)).mono fun _ _ => And.left)
    (hrank := ptime_succ_degree hp) (hnext := by polytime [ptime_mul, ptime_X_pow])
  refine hr.congr fun a => (spec a).1.2.trans ?_
  obtain h | h | h := (spec a).2
  · rw [h, EuclideanDomain.mod_zero]
  · rw [h, EuclideanDomain.zero_mod]
  · exact (mod_eq_self_iff (ne_zero_of_natDegree_gt h)).2 (degree_lt_degree h)

/-- Euclid's algorithm. -/
@[scoped ptime] theorem ptime_gcd (hp : PTime e p) (hq : PTime e q) :
    PTime e fun a => EuclideanDomain.gcd (p a) (q a) := by
  have small := smallIf_natDegree_le (.maxNat (ptime_natDegree hp) (ptime_natDegree hq))
  obtain ⟨s, hs, spec⟩ := finds_by_descent (e := e)
    (Inv := fun a (s : 𝔽₂[X] × 𝔽₂[X]) => EuclideanDomain.gcd (p a) (q a) = EuclideanDomain.gcd s.1 s.2 ∧
      s.1.natDegree ≤ max (p a).natDegree (q a).natDegree ∧ s.2.natDegree ≤ max (p a).natDegree (q a).natDegree)
    (Done := fun _ s => s.1 = 0) (rank := fun _ s => s.1.degree.succ) (start := fun a => (p a, q a))
    (next := fun x => (x.2.val.2 % x.2.val.1, x.2.val.1)) (fun _ => ⟨rfl, le_max_left _ _, le_max_right _ _⟩)
    (fun a s inv ne => ⟨⟨inv.1.trans (EuclideanDomain.gcd_val _ _), (natDegree_mod_le ne).trans inv.2.1, inv.2.1⟩,
      WithBot.succ_lt_succ (degree_mod_lt _ ne)⟩)
    ((small.prod small).mono fun _ _ => And.right) (hrank := ptime_succ_degree hp)
  exact hs.snd.congr fun a => by rw [(spec a).1.1, (spec a).2, EuclideanDomain.gcd_zero_left]

theorem ptime_pow_mod (ne : ∀ a, f a ≠ 0) (hp : PTime e p) (hn : PTime e n) (hf : PTime e f) :
    PTime e fun a => p a ^ n a % f a :=
  .recursion (σ := fun a i => p a ^ i % f a) (fun a _ r => r * (p a % f a) % f a) (fun _ _ => by rw [pow_succ, mul_mod])
    (smallIf_natDegree_le (ptime_natDegree hf)) (fun a _ _ => natDegree_mod_le (ne a)) hn
    (by simp only [pow_zero]; polytime) (by polytime [ptime_mul])

/-- Repeated squaring. -/
theorem ptime_pow_two_pow_mod (ne : ∀ a, f a ≠ 0) (hp : PTime e p) (hn : PTime e n) (hf : PTime e f) :
    PTime e fun a => p a ^ 2 ^ n a % f a :=
  .recursion (σ := fun a i => p a ^ 2 ^ i % f a) (fun a _ r => r * r % f a)
    (fun _ _ => by rw [pow_succ, pow_mul, sq, mul_mod]) (smallIf_natDegree_le (ptime_natDegree hf))
    (fun a _ _ => natDegree_mod_le (ne a)) hn (by simp only [pow_zero, pow_one]; polytime) (by polytime [ptime_mul])

end AffineExtractors.Fields
