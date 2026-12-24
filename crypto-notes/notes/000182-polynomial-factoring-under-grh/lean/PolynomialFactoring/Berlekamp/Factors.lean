import PolynomialFactoring.Arithmetic.Quotient

/-!
# From one proper factor to all the irreducible ones

Suppose that for each reducible divisor `g` of `f` we can list some polynomials, one of which shares a proper factor
with `g`. Passing to proper factors again and again reaches an irreducible one, and dividing it out again and again
factors `f`.
-/

noncomputable section

namespace PolynomialFactoring

open Complexity Polynomial

section Field

open Classical

variable {K : Type} [Field K] {f g t : K[X]}

/-- The greatest common divisor of `g` and `t` is neither `1` nor `g`. -/
def SharesProperFactor (g t : K[X]) : Prop := ¬IsCoprime g t ∧ ¬g ∣ t

theorem SharesProperFactor.natDegree_gcd (h : SharesProperFactor g t) (ne : g ≠ 0) :
    0 < (EuclideanDomain.gcd g t).natDegree ∧ (EuclideanDomain.gcd g t).natDegree < g.natDegree := by
  have dvd := EuclideanDomain.gcd_dvd_left g t
  refine ⟨natDegree_pos_iff_degree_pos.2 (degree_pos_of_ne_zero_of_nonunit (ne_zero_of_dvd_ne_zero ne dvd)
    (mt EuclideanDomain.gcd_isUnit_iff.1 h.1)), not_le.1 fun le => h.2 ?_⟩
  exact (associated_of_dvd_of_natDegree_le dvd ne le).symm.dvd.trans (EuclideanDomain.gcd_dvd_right g t)

variable (candidates : K[X] → List K[X])

/-- Each reducible divisor of `f` shares a proper factor with one of its candidates. -/
def ExposesFactors (f : K[X]) : Prop :=
  ∀ g, g ∣ f → 0 < g.natDegree → ¬Irreducible g → ∃ t ∈ candidates g, SharesProperFactor g t

/-- A proper factor of `g` if a candidate gives one, and otherwise `g`. -/
def smallerFactor (g : K[X]) : K[X] :=
  (((candidates g).map fun t => EuclideanDomain.gcd g t).find? fun d =>
    decide (0 < d.natDegree ∧ d.natDegree < g.natDegree)).getD g

/-- The factor at which the passage to proper factors stops. -/
def lastFactor (g : K[X]) : K[X] := (smallerFactor candidates)^[g.natDegree] g

/-- What is left of `g` after `k` factors have been divided out. -/
def cofactor (g : K[X]) (k : ℕ) : K[X] := (fun g => g / lastFactor candidates g)^[k] g

/-- The factors that the first `k` rounds find. -/
def factorList (g : K[X]) (k : ℕ) : List K[X] :=
  (((List.range k).map fun i => cofactor candidates g i).filter fun c => decide (0 < c.natDegree)).map fun c =>
    lastFactor candidates c

theorem smallerFactor_cases (g : K[X]) :
    smallerFactor candidates g = g ∧ (g ≠ 0 → ∀ t ∈ candidates g, ¬SharesProperFactor g t) ∨
      smallerFactor candidates g ∣ g ∧ 0 < (smallerFactor candidates g).natDegree ∧
        (smallerFactor candidates g).natDegree < g.natDegree := by
  unfold smallerFactor
  cases found : List.find? _ _ with
  | none =>
    exact .inl ⟨rfl, fun ne t ht shares =>
      List.find?_eq_none.1 found _ (List.mem_map_of_mem ht) (decide_eq_true (shares.natDegree_gcd ne))⟩
  | some d =>
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some found)
    exact .inr ⟨EuclideanDomain.gcd_dvd_left g t, by simpa using List.find?_some found⟩

theorem lastFactor_dvd (g : K[X]) : lastFactor candidates g ∣ g ∧
    (lastFactor candidates g = g ∨ (lastFactor candidates g).natDegree < g.natDegree) := by
  suffices ∀ k, (smallerFactor candidates)^[k] g ∣ g ∧
    ((smallerFactor candidates)^[k] g = g ∨ ((smallerFactor candidates)^[k] g).natDegree < g.natDegree) from this _
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨eq, -⟩ | ⟨dvd, -, lt⟩ := smallerFactor_cases candidates ((smallerFactor candidates)^[k] g)
    · rwa [eq]
    · exact ⟨dvd.trans ih.1, .inr (lt.trans_le (ih.2.elim (fun eq => by rw [eq]) le_of_lt))⟩

variable {candidates}

/-- The degree drops at each passage to a proper factor, so the passages stop, and they can only stop at an irreducible
polynomial. -/
theorem irreducible_lastFactor (h : ExposesFactors candidates f) (dvd : g ∣ f) (pos : 0 < g.natDegree) :
    Irreducible (lastFactor candidates g) := by
  suffices ∀ k, g.natDegree ≤ k → Irreducible ((smallerFactor candidates)^[k] g) from this _ le_rfl
  intro k le
  induction k generalizing g with
  | zero => omega
  | succ k ih =>
    obtain ⟨eq, none⟩ | ⟨dvd', pos', lt⟩ := smallerFactor_cases candidates g
    · rw [Function.iterate_fixed eq]
      by_contra reducible
      obtain ⟨t, ht, shares⟩ := h g dvd pos reducible
      exact none (ne_zero_of_natDegree_gt pos) t ht shares
    · exact ih (dvd'.trans dvd) pos' (by omega)

/-- As many rounds as the degree factor a polynomial completely. -/
theorem factorList_spec (h : ExposesFactors candidates f) {k : ℕ} (dvd : g ∣ f) (pos : g = 1 ∨ 0 < g.natDegree)
    (le : g.natDegree ≤ k) :
    (∀ d ∈ factorList candidates g k, Irreducible d) ∧ (factorList candidates g k).prod = g := by
  induction k generalizing g with
  | zero => simp [factorList, pos.resolve_right (by omega)]
  | succ k ih =>
    have step : factorList candidates g (k + 1) = (if 0 < g.natDegree then [lastFactor candidates g] else []) ++
        factorList candidates (g / lastFactor candidates g) k := by
      by_cases pos : 0 < g.natDegree <;> simp [factorList, List.range_succ_eq_map, cofactor, Function.comp_def, pos]
    rw [step]
    obtain rfl | pos := pos
    · simpa [lastFactor] using ih dvd (.inl rfl) (by simp)
    have irreducible := irreducible_lastFactor h dvd pos
    obtain ⟨⟨c, hc⟩, proper⟩ := lastFactor_dvd candidates g
    generalize lastFactor candidates g = d at *
    subst hc
    have degree := natDegree_mul irreducible.ne_zero (right_ne_zero_of_mul (ne_zero_of_natDegree_gt pos))
    have := irreducible.natDegree_pos
    obtain ⟨all, prod⟩ := ih (g := c) (dvd_of_mul_left_dvd dvd)
      (proper.imp (fun eq => mul_left_cancel₀ irreducible.ne_zero (by rw [mul_one, ← eq])) (by omega)) (by omega)
    rw [ite_eq_left pos, mul_div_cancel_left₀ _ irreducible.ne_zero]
    exact ⟨List.forall_mem_cons.2 ⟨irreducible, all⟩, by simp [prod]⟩

end Field

variable {α : Type} {e : α → Tree} {K : α → Type} [∀ a, Coded (K a)] [∀ a, Field (K a)] {f : ∀ a, (K a)[X]}

/-- Repeating a step that does not raise the degree. -/
theorem PTime.iterate_of_natDegree_le {step : ∀ a, (K a)[X] → (K a)[X]} {k : α → ℕ}
    (le : ∀ a g, (step a g).natDegree ≤ g.natDegree) (hK : Effective e K)
    (hstep : PTime (ext e fun a => (K a)[X]) fun p => step p.1 p.2) (hk : PTime e k) (hf : PTime e f) :
    PTime e fun a => (step a)^[k a] (f a) := by
  refine .iterate_of_invariant (SmallIf.natDegree_le hK (PTime.natDegree hf).pbound) (fun a i hi => ?_) hstep hk hf
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact Function.iterate_succ_apply' .. ▸ (le a _).trans (ih (by omega))

/-- Candidates that expose the factors give a complete factorization in polynomial time. -/
theorem exists_factorization_of_candidates (hK : Effective e K) (hf : PTime e f)
    (candidates : ∀ a, (K a)[X] → List (K a)[X]) (time : PTime (ext e fun a => (K a)[X]) fun p => candidates p.1 p.2) :
    ∃ factors : ∀ a, List (K a)[X], PTime e factors ∧ ∀ a, ExposesFactors (candidates a) (f a) → 0 < (f a).natDegree →
      (∀ g ∈ factors a, Irreducible g) ∧ (factors a).prod = f a := by
  have last : PTime (ext e fun a => (K a)[X]) fun p => lastFactor (candidates p.1) p.2 := by
    refine PTime.iterate_of_natDegree_le (step := fun p : Σ a, (K a)[X] => smallerFactor (candidates p.1))
      (fun p g => ?_) (by effective) (by effective) (by effective) .var
    obtain ⟨eq, -⟩ | ⟨-, -, lt⟩ := smallerFactor_cases (candidates p.1) g
    exacts [by rw [eq], lt.le]
  have rest : PTime (ext e fun _ => ℕ) fun p => cofactor (candidates p.1) (f p.1) p.2 := by
    refine PTime.iterate_of_natDegree_le (step := fun (p : Σ _ : α, ℕ) g => g / lastFactor (candidates p.1) g)
      (fun p g => ?_) (by effective) (by effective) .var hf.weaken
    by_cases zero : g = 0
    · simp [zero]
    · exact natDegree_le_of_dvd (EuclideanDomain.div_dvd_of_dvd (lastFactor_dvd _ g).1) zero
  exact ⟨fun a => factorList (candidates a) (f a) (f a).natDegree, by effective,
    fun a h pos => factorList_spec h dvd_rfl (.inr pos) le_rfl⟩

end PolynomialFactoring
