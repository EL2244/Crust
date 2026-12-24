import BranchingTimeSpace.Shoup.Loops

/-!
# Finding a polynomial that satisfies linear conditions

Every search in the construction asks for a polynomial of bounded degree that satisfies some linear equations and is not
"trivial", where the trivial polynomials are closed under sums. Gaussian elimination gives polynomials that span the
solutions, and if any solution is nontrivial then so is one of these.
-/

noncomputable section

namespace BranchingTimeSpace.Shoup

open Complexity Polynomial Finset

/-- A search for the property `P` has the outcome `r`: a polynomial with that property, or zero if there is none. -/
def Found (P : Poly → Prop) (r : Poly) : Prop := P r ∨ r = 0 ∧ ∀ h, ¬P h

theorem Found.of_exists {P : Poly → Prop} {r h : Poly} (found : Found P r) (hh : P h) : P r :=
  found.resolve_right fun none => none.2 h hh

/-! ## Linear relations among vectors -/

section Relations
variable {κ : Type} {n : ℕ} {v : ℕ → κ → Bit}

/-- The coefficients of `h` are a linear relation among the vectors `v 0, …, v n`. -/
def IsRelation (n : ℕ) (v : ℕ → κ → Bit) (h : Poly) : Prop := h.natDegree ≤ n ∧ ∀ t, ∑ k : Fin (n + 1), v k t * h.coeff k = 0

theorem isRelation_ofFn {c : Fin (n + 1) → Bit} (zero : ∀ t, ∑ k : Fin (n + 1), v k t * c k = 0) : IsRelation n v (ofFn _ c) :=
  ⟨Nat.le_of_lt_succ (ofFn_natDegree_lt n.succ_pos c), by simpa only [ofFn_coeff_eq_val_of_lt c (Fin.is_lt _)] using zero⟩

variable [Fintype κ] [DecidableEq κ]

/-- More vectors than coordinates always satisfy a relation. -/
theorem exists_isRelation (v : ℕ → κ → Bit) (le : Fintype.card κ ≤ n) : ∃ h, IsRelation n v h ∧ h ≠ 0 := by
  obtain ⟨c, c', ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun (c : Fin (n + 1) → Bit) t => ∑ k : Fin (n + 1), v k t * c k)
    (by simpa using Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_of_le le))
  refine ⟨ofFn _ (c - c'), isRelation_ofFn fun t => ?_, (map_ne_zero_iff _ (injective_ofFn _)).2 (sub_ne_zero.2 ne)⟩
  simpa [mul_sub, sub_eq_zero] using congrFun eq t

variable [Coded κ]

/-- The `j`-th of `n + 1` relations that span all of them. -/
def basicRelation (n : ℕ) (v : ℕ → κ → Bit) (j : Fin (n + 1)) : Poly :=
  ofFn (n + 1) fun i => kernelProjection (Matrix.of fun t (k : Fin (n + 1)) => v k t) i j

theorem isRelation_basicRelation (j : Fin (n + 1)) : IsRelation n v (basicRelation n v j) :=
  isRelation_ofFn fun t => congrFun (congrFun (mul_kernelProjection (Matrix.of fun t (k : Fin (n + 1)) => v k t)) t) j

theorem IsRelation.eq_sum {h : Poly} (relation : IsRelation n v h) : h = ∑ j : Fin (n + 1), h.coeff j • basicRelation n v j := by
  have fixed := kernelProjection_mulVec (Matrix.of fun t (k : Fin (n + 1)) => v k t) (x := toFn _ h) (_root_.funext relation.2)
  conv_lhs => rw [← ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_add_one_of_le relation.1), ← fixed]
  simp only [Matrix.mulVec_eq_sum, op_smul_eq_smul, map_sum, map_smul]
  rfl

open Classical in
/-- The first of the basic relations that is not trivial. -/
def findRelation (n : ℕ) (v : ℕ → κ → Bit) (Trivial : Poly → Prop) : Poly :=
  (((List.finRange (n + 1)).map fun j => basicRelation n v j).find? fun h => decide ¬Trivial h).getD 0

theorem found_findRelation (n : ℕ) (v : ℕ → κ → Bit) {Trivial : Poly → Prop} (zero : Trivial 0)
    (add : ∀ g h, Trivial g → Trivial h → Trivial (g + h)) :
    Found (fun h => IsRelation n v h ∧ ¬Trivial h) (findRelation n v Trivial) := by
  unfold findRelation
  generalize search : List.find? _ _ = outcome
  cases outcome with
  | some r =>
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some search)
    exact .inl ⟨isRelation_basicRelation j, by simpa using List.find?_some search⟩
  | none =>
    have all : ∀ j, Trivial (basicRelation n v j) := by simpa using search
    refine .inr ⟨rfl, fun h ⟨relation, nontrivial⟩ => nontrivial ?_⟩
    rw [relation.eq_sum]
    refine sum_induction _ Trivial add zero fun j _ => ?_
    obtain c | c := F2.eq_zero_or_one (h.coeff j) <;> simp [c, zero, all]

end Relations

/-! ## Linear equations modulo a polynomial -/

/-- Searches for a nontrivial `h` of degree at most `n` with `φ h ≡ 0` modulo `f`, where `φ` is additive modulo `f`. -/
def solveMod (f : Poly) (n : ℕ) (φ : Poly → Poly) (Trivial : Poly → Prop) : Poly :=
  findRelation n (fun k (t : Fin (f.natDegree + 1)) => (φ (X ^ k) %ₘ f).coeff t) Trivial

/-- Over `𝔽₂` an additive function is linear, and so is determined by its values on the powers of `X`. -/
theorem additive_eq_sum (ψ : Poly →+ Bit) {h : Poly} {n : ℕ} (le : h.natDegree ≤ n) :
    ψ h = ∑ k : Fin (n + 1), ψ (X ^ k.val) * h.coeff k := by
  rw [Fin.sum_univ_eq_sum_range fun k => ψ (X ^ k) * h.coeff k]
  refine (congrArg ψ (as_sum_range' h _ (Nat.lt_succ_of_le le))).trans ((map_sum ..).trans (sum_congr rfl fun k _ => ?_))
  obtain c | c := F2.eq_zero_or_one (h.coeff k) <;> simp [c, X_pow_eq_monomial]

theorem found_solveMod {f : Poly} (hf : f ≠ 0) (n : ℕ) {φ : Poly → Poly} {Trivial : Poly → Prop}
    (additive : ∀ g h, AdjoinRoot.mk f (φ (g + h)) = AdjoinRoot.mk f (φ g + φ h)) (zero : Trivial 0)
    (add : ∀ g h, Trivial g → Trivial h → Trivial (g + h)) :
    Found (fun h => (h.natDegree ≤ n ∧ f ∣ φ h) ∧ ¬Trivial h) (solveMod f n φ Trivial) := by
  let ψ (t : ℕ) : Poly →+ Bit := .mk' (fun h => (φ h %ₘ f).coeff t) fun g h => by
    rw [modByMonic_eq_of_dvd_sub (monic_of_ne_zero hf) (AdjoinRoot.mk_eq_mk.1 (additive g h)), add_modByMonic, coeff_add]
  have relation (h : Poly) :
      IsRelation n (fun k (t : Fin (f.natDegree + 1)) => (φ (X ^ k) %ₘ f).coeff t) h ↔ h.natDegree ≤ n ∧ f ∣ φ h := by
    refine and_congr_right fun le => ?_
    have sum (t : ℕ) : ∑ k : Fin (n + 1), (φ (X ^ k.val) %ₘ f).coeff t * h.coeff k = (φ h %ₘ f).coeff t :=
      (additive_eq_sum (ψ t) le).symm
    simp only [sum, ← mod_eq_zero_iff]
    exact ⟨fun all => leadingCoeff_eq_zero.1 (all ⟨_, Nat.lt_succ_of_le (natDegree_modByMonic_le (φ h) (monic_of_ne_zero hf))⟩),
      fun eq t => by rw [eq, coeff_zero]⟩
  simp only [← relation]
  exact found_findRelation _ _ zero add

/-! ## Running times -/

variable {α : Type} {e : α → Complexity.Tree} {n : α → ℕ} {Trivial : α → Poly → Prop}

@[ptime] theorem ptime_findRelation {κ : α → Type} [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)] [∀ a, Coded (κ a)]
    {v : ∀ a, ℕ → κ a → Bit} (hκ : Listed e κ) (hn : PTime e n)
    (hv : PTime (Complexity.ext (Complexity.ext e fun _ => ℕ) fun p => κ p.1) fun p => v p.1.1 p.1.2 p.2)
    (hT : PDec (Complexity.ext e fun _ => Poly) fun p => Trivial p.1 p.2) :
    PTime e fun a => findRelation (n a) (v a) (Trivial a) := by
  obtain ⟨K, hK, eq⟩ : ∃ K : ∀ a, Fin (n a + 1) → Fin (n a + 1) → Bit, PTime e K ∧
      ∀ a i j, kernelProjection (Matrix.of fun t (k : Fin (n a + 1)) => v a k t) i j = K a i j :=
    ⟨_, PTime.rows (M := fun a => kernelProjection (Matrix.of fun t (k : Fin (n a + 1)) => v a k t)) (by polytime), fun _ _ _ => rfl⟩
  simp only [findRelation, basicRelation, eq]
  polytime

@[ptime] theorem ptime_solveMod {f : α → Poly} {φ : α → Poly → Poly} (hf : PTime e f) (hn : PTime e n)
    (hφ : PTime (Complexity.ext e fun _ => Poly) fun p => φ p.1 p.2)
    (hT : PDec (Complexity.ext e fun _ => Poly) fun p => Trivial p.1 p.2) :
    PTime e fun a => solveMod (f a) (n a) (φ a) (Trivial a) := by
  polytime

end BranchingTimeSpace.Shoup
