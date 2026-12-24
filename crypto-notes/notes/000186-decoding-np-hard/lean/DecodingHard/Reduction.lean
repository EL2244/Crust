import DecodingHard.Statements
import DecodingHard.Weights
import Shared.Algebra.Codes.SmallBiasLinear

/-!
# Computing the code (Theorem 2.1)

The sets may be exponentially large, but we never list a large one. In degree `r`, every set is a disguise of a set of
assignments with at most `r` ones, and there are only `O(nʳ)` such assignments. The algorithm stores that set, where the paper
stores the sums of the monomials; it then has only to evaluate polynomials, and never to multiply them out.
-/

noncomputable section

namespace DecodingHard

open Complexity Finset Matrix LinearCode

variable {n r : ℕ}

/-! ## Storing a set -/

/-- A choice of at most `r` variables. It names a monomial, and also an assignment. -/
abbrev Few (n r : ℕ) : Type := {s : Finset (Fin n) // #s ≤ r}

/-- The assignment that sets the variables in `s` to 1. -/
def corner (s : Finset (Fin n)) : Word n := fun i => if i ∈ s then 1 else 0

/-- The product of the variables in `s`. -/
def monomial (s : Finset (Fin n)) (z : Word n) : F2 := ∏ i ∈ s, z i

theorem monomial_corner (s t : Finset (Fin n)) : monomial s (corner t) = if s ⊆ t then 1 else 0 :=
  (F2.prod_eq_ite _ _ (by simp [corner, subset_iff])).symm

theorem invisible_iff_monomials {T : Assignments n} : T ∈ invisible n r ↔ ∀ s : Few n r, T ⬝ᵥ monomial s.1 = 0 := by
  rw [invisible, lowDegree, lowDegreeIn_eq_span_prod rangesOverCube_zmod_two.quadratic, Submodule.mem_perp_span]
  exact ⟨fun h s => (dotProduct_comm ..).trans (h _ ⟨s.1, s.2, rfl⟩),
    fun h _ ⟨s, hs, eq⟩ => eq ▸ (dotProduct_comm ..).trans (h ⟨s, hs⟩)⟩

/-- The set that a table of `O(nʳ)` bits describes. -/
def stored : (Few n r → F2) →ₗ[F2] Assignments n := Fintype.linearCombination F2 fun s => only (corner s.1)

theorem stored_dotProduct (t : Few n r → F2) (f : Word n → F2) : stored t ⬝ᵥ f = (fun s => f (corner s.1)) ⬝ᵥ t := by
  rw [stored, Fintype.linearCombination_apply, sum_dotProduct]
  simp only [smul_dotProduct, only_dotProduct]
  exact dotProduct_comm t _

/-- Every set has a stored disguise, because the matrix of the values of the monomials at the corners is triangular. -/
theorem exists_stored (T : Assignments n) (r : ℕ) : ∃ t : Few n r → F2, stored t - T ∈ invisible n r := by
  let Z : Matrix (Few n r) (Few n r) F2 := .of fun s u => monomial s.1 (corner u.1)
  have triangular (c) (h : c ᵥ* Z = 0) : c = 0 := funext fun u => by
    induction size : #u.1 using Nat.strong_induction_on generalizing u with | _ m ih
    have value : ∑ s, c s * monomial s.1 (corner u.1) = 0 := congrFun h u
    rwa [sum_eq_single u (fun s _ ne => ?_) (by simp), monomial_corner, ite_eq_left subset_rfl, mul_one] at value
    rw [monomial_corner]
    split_ifs with sub
    · exact (mul_one _).trans (ih _ (size ▸ card_lt_card (lt_of_le_of_ne sub (Subtype.val_injective.ne ne))) s rfl)
    · exact mul_zero _
  obtain ⟨t, ht⟩ := (Z.exists_mulVec_eq_iff fun s => T ⬝ᵥ monomial s.1).2 fun c h => by rw [triangular c h, zero_dotProduct]
  exact ⟨t, invisible_iff_monomials.2 fun s => by rw [sub_dotProduct, stored_dotProduct, sub_eq_zero]; exact congrFun ht s⟩

/-! ## The linear system -/

/-- There is a row for each equation and each monomial of degree at most `r - 2`, and one row for the parity of the size. -/
def conditions (Q : QuadraticSystem) (r : ℕ) : Matrix (Option (Fin Q.equations.length × Few Q.n (r - 2))) (Few Q.n r) F2 :=
  .of fun row s => row.elim 1 fun p => quadratic (Q.equations.get p.1) (corner s.1) * monomial p.2.1 (corner s.1)

variable {Q : QuadraticSystem}

theorem conditions_iff (hr : 2 ≤ r) {t : Few Q.n r → F2} {parity : F2} :
    conditions Q r *ᵥ t = Pi.single none parity ↔ stored t ∈ plausible Q r ∧ stored t ⬝ᵥ 1 = parity := by
  have rows : stored t ∈ plausible Q r ↔ ∀ M ∈ Q.equations, stored t * quadratic M ∈ invisible Q.n (r - 2) := by
    simp only [mem_invisible, mul_dotProduct]
    exact ⟨fun h => h hr, fun h _ => h⟩
  rw [funext_iff, Option.forall, and_comm, rows, List.forall_mem_iff_get, Prod.forall]
  simp only [invisible_iff_monomials, mul_dotProduct, stored_dotProduct, Pi.single_eq_same,
    Pi.single_eq_of_ne (Option.some_ne_none _)]
  rfl

/-- Every plausible set is, up to a disguise, a solution of the linear system. -/
theorem exists_conditions (hr : 2 ≤ r) {T : Assignments Q.n} (hT : T ∈ plausible Q r) :
    ∃ t, conditions Q r *ᵥ t = Pi.single none (T ⬝ᵥ 1) ∧ stored t - T ∈ invisible Q.n r :=
  (exists_stored T r).imp fun t same => ⟨(conditions_iff hr).2
    ⟨by simpa using Submodule.add_mem _ (invisible_le_plausible same) hT,
      sub_eq_zero.1 ((sub_dotProduct ..).symm.trans (mem_invisible.1 same 1 (.const 1)))⟩, same⟩

/-- Gaussian elimination gives even plausible sets whose words span the code. -/
theorem span_words (hr : 2 ≤ r) {Ω : Type} (S : Ω → Test Q.n) :
    ofGenerator (.of fun s => word S r (stored ((kernelProjection (conditions Q r))ᵀ s))) = (evenSets Q r).map (word S r) := by
  refine le_antisymm (ofGenerator_le.2 fun s => ⟨_, mem_evenSets.2 ((conditions_iff hr).1 ?_), rfl⟩) ?_
  · rw [Pi.single_zero]
    exact funext fun row => congrFun₂ (mul_kernelProjection (conditions Q r)) row s
  · rintro _ ⟨T, hT, rfl⟩
    obtain ⟨hT, even⟩ := mem_evenSets.1 hT
    obtain ⟨t, solves, same⟩ := exists_conditions hr hT
    rw [even, Pi.single_zero] at solves
    exact (map_ofGenerator (word S r ∘ₗ stored) (kernelProjection (conditions Q r))ᵀ).le
      ⟨t, mem_ofGenerator.2 ⟨t, (vecMul_transpose ..).trans (kernelProjection_mulVec _ solves)⟩, word_eq_of_disguise S same⟩

/-! ## The algorithm -/

section
variable {α : Type} {e : α → Complexity.Tree} {n : α → ℕ}

@[ptime] theorem ptime_test {a : ∀ x, Test (n x)} {z : ∀ x, Word (n x)} (ha : PTime e a) (hz : PTime e z) :
    PTime e fun x => test (a x) (z x) := by polytime

@[ptime] theorem ptime_quadratic {M : ∀ x, Matrix (Fin (n x + 1)) (Fin (n x + 1)) F2} {z : ∀ x, Word (n x)}
    (hM : PTime e M) (hz : PTime e z) : PTime e fun x => quadratic (M x) (z x) := by
  have := PTime.of_listed_fin hz.listed
  polytime

@[ptime] theorem ptime_word_stored {Ω : α → Type} [∀ x, Coded (Ω x)] [∀ x, Finite (Ω x)] {S : ∀ x, Ω x → Test (n x)}
    {t : ∀ x, Few (n x) r → F2} (hn : PTime e n) (hS : PTime e S) (ht : PTime e t) :
    PTime e fun x => word (S x) r (stored (t x)) := by
  have := ht.listed
  have := hS.listed.piConst (Fin r)
  have fast : PTime e fun x (ω : Fin r → Ω x) => (fun s : Few (n x) r => ∏ i, test (S x (ω i)) (corner s.1)) ⬝ᵥ t x := by
    polytime
  exact fast.congr fun x => funext fun ω => by rw [word_apply, stored_dotProduct]

end

/-- The code `{00}` and the word `01`. This is the output if no plausible set is odd, for then there is no solution. -/
def farInstance : Instance := ⟨2, 0, 0, linearIndependent_empty_type, ![0, 1]⟩

theorem reflects_farInstance (none : Q.solutions = ∅) {light : ℝ} {heavy : Set ℝ} (half : 1 / 2 ∈ heavy) :
    Reflects Q farInstance.code farInstance.y light heavy := by
  have zero {c} (hc : c ∈ farInstance.code) : c = 0 :=
    let ⟨x, eq⟩ := mem_ofGenerator.1 hc; eq.symm.trans (vecMul_zero x)
  have weight : rwt farInstance.y = 1 / 2 := by
    rw [rwt, show hammingNorm farInstance.y = 1 by decide, Fintype.card_fin]
    norm_num [farInstance]
  exact ⟨by simp [none], fun _ c hc ne => (ne (zero hc)).elim, fun _ c hc c' hc' => (zero hc.1).trans (zero hc'.1).symm,
    fun _ c hc => by rwa [zero hc, add_zero, weight]⟩

/-- Theorem 2.1, for given tests of bias `β`. -/
theorem exists_reduction (hr : 2 ≤ r) {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) {Ω : QuadraticSystem → Type} [∀ Q, Coded (Ω Q)]
    [∀ Q, Fintype (Ω Q)] [∀ Q, Nonempty (Ω Q)] {S : ∀ Q, Ω Q → Test Q.n} (hS : PTime enc S)
    (small : ∀ Q, (law (S Q)).SmallBias β) :
    ∃ f : QuadraticSystem → Instance, PolyTime f ∧ ∀ Q, ((f Q).N = Fintype.card (Ω Q) ^ r ∨ (f Q).N = 2) ∧
      Reflects Q (f Q).code (f Q).y (((1 + β) / 2) ^ r) (Set.Icc (γ r * (1 - β) ^ r) ((1 + β) / 2)) := by
  classical
  have hn : PTime enc fun Q : QuadraticSystem => Q.n := by polytime
  have corners := (Listed.fin hn).card_le_const r
  have monomials := (Listed.fin hn).card_le_const (r - 2)
  -- Solve the linear system, for all the even sets and for one odd set, and write down their words.
  have system : PTime enc fun Q => conditions Q r := by polytime
  have even : PTime enc fun Q => (kernelProjection (conditions Q r))ᵀ := by polytime
  have odd : PTime enc fun Q => genInverse (conditions Q r) *ᵥ Pi.single none 1 := by polytime
  obtain ⟨I, hI, spec⟩ := exists_instance
    (A := fun Q => .of fun s => word (S Q) r (stored ((kernelProjection (conditions Q r))ᵀ s)))
    (.matrixOf (.lam corners (ptime_word_stored hn.weaken hS.weaken even.rows.unlam))) (ptime_word_stored hn hS odd)
  refine ⟨fun Q => if ∃ t, conditions Q r *ᵥ t = Pi.single none 1 then I Q else farInstance, by polytime, fun Q => ?_⟩
  obtain ⟨length, -, reflects⟩ := spec Q
  beta_reduce
  by_cases solvable : ∃ t, conditions Q r *ᵥ t = Pi.single none 1
  · obtain ⟨hT, isOdd⟩ := (conditions_iff hr).1 (mulVec_genInverse _ solvable)
    rw [ite_eq_left solvable]
    refine ⟨.inl (by simp [length]), reflects ?_⟩
    rw [span_words hr]
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    exact reflects_word (small Q) h0 h1 hT isOdd
  · have none : Q.solutions = ∅ := Set.eq_empty_of_forall_notMem fun z hz =>
      solvable ((exists_conditions hr (only_mem_plausible hz)).imp fun t h => h.1.trans (by rw [only_dotProduct]; rfl))
    rw [ite_eq_right solvable]
    refine ⟨.inr rfl, reflects_farInstance none ⟨?_, by linarith⟩⟩
    calc γ r * (1 - β) ^ r ≤ γ r := mul_le_of_le_one_right (γ_nonneg r) (pow_le_one₀ (by linarith) (by linarith))
      _ ≤ γ 1 := γ_antitone (by omega)
      _ = 1 / 2 := by norm_num [γ]

/-- By continuity, a small enough bias moves the weights by less than `ε`. -/
theorem exists_bias (r : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ β : ℝ, 0 < β ∧ β < 1 ∧
    ((1 + β) / 2) ^ r < 1 / 2 ^ r + ε ∧ γ r - ε < γ r * (1 - β) ^ r ∧ (1 + β) / 2 < 1 / 2 + ε := by
  refine Filter.Eventually.exists_gt (a := (0 : ℝ)) (.and ?_ (.and ?_ (.and ?_ ?_))) <;>
    exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp [hε])

/-- **Theorem 2.1.** The tests are the small-bias set of linear size of Alon, Bruck, Naor, Naor and Roth. -/
theorem one_light_word : OneLightWord := by
  intro r hr ε hε
  obtain ⟨β, h0, h1, light, heavy, half⟩ := exists_bias r hε
  obtain ⟨c, d, tests⟩ := SmallBias.exists_ptime_linear h0
  obtain ⟨S, hS, small⟩ := tests (show PTime enc fun Q : QuadraticSystem => Q.n + 1 by polytime)
  obtain ⟨f, hf, spec⟩ := exists_reduction hr h0.le h1.le hS small
  refine ⟨f, ((2 * c + 1) * 2 ^ d) ^ r + 2, hf,
    fun Q => and_assoc.1 ⟨?_, (spec Q).2.mono light.le (Set.Icc_subset_Icc heavy.le half.le)⟩⟩
  rcases (spec Q).1 with length | length <;> rw [length]
  · refine ⟨Nat.pow_pos Fintype.card_pos, ?_⟩
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ZMod.card]
    calc _ ≤ ((2 * c + 1) * (Q.n + 1) * 2 ^ d) ^ r := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by clear * -; grind)) r
      _ = ((2 * c + 1) * 2 ^ d) ^ r * (Q.n + 1) ^ r := by rw [← mul_pow, mul_right_comm]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right ..)
  · exact ⟨Nat.two_pos, (Nat.le_add_left ..).trans (Nat.le_mul_of_pos_right _ (by positivity))⟩

theorem heavy_words_stay_heavy : HeavyWordsStayHeavy := lt_γ

/-- The form in which Theorem 2.1 is used: the light word is as light as we like, and heavy words have between a quarter and
three quarters ones. -/
theorem exists_gap {θ : ℝ} (hθ : 0 < θ) : ∃ f : QuadraticSystem → Instance, PolyTime f ∧
    ∀ Q, 0 < (f Q).N ∧ Reflects Q (f Q).code (f Q).y θ (Set.Icc (1 / 4) (3 / 4)) := by
  obtain ⟨r, large⟩ := exists_pow_lt_of_lt_one (half_pos hθ) (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨ε, hε, belowθ, tiny⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ θ / 2 ∧ ε ≤ 3 / 100 :=
    ⟨_, lt_min (half_pos hθ) (by norm_num), min_le_left _ (3 / 100), min_le_right ..⟩
  obtain ⟨f, c, hf, spec⟩ := one_light_word (r + 2) (by omega) ε hε
  have heavy : 28 / 100 < γ (r + 2) := lt_trans (by norm_num) (lt_γ _)
  refine ⟨f, hf, fun Q => ⟨(spec Q).1, (spec Q).2.2.mono ?_ (Set.Icc_subset_Icc (by linarith) (by linarith))⟩⟩
  rw [← _root_.one_div_pow, pow_add]
  linarith

end DecodingHard
