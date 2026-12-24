import LovaszSchrijver.StrongerRules.Derives
import Shared.Algebra.MvPolynomial.Multilinear

/-!
# The stronger rules can use the fact that a polynomial is an integer

Let `S` be a polynomial with integer values. Rounding goes from `S ≥ ½` to `S ≥ 1` at once. The other two rules allow an
argument by cases on the values of a few variables. If `S` is a sum of small local terms, they can therefore prove
`(S - a)(S - a - 1) ≥ 0` for integers `a`, by adding one term at a time.
-/

noncomputable section

namespace LSLowerBound.StrongerRules
open ProofSystems BranchAndCut Line Finset
variable {W A : Type} {rule : List (Line W) → Line W → Prop} {Φ : CNF W} {w n e D : ℕ}

/-- An integer of absolute value at most `w` that depends on at most `w` variables. -/
structure LocalTerm (w : ℕ) (ζ : (W → Bool) → ℤ) : Prop where
  bounded : ∀ x, |ζ x| ≤ w
  depends : ∃ U : Finset W, #U ≤ w ∧ DependsOn ζ U

theorem LocalTerm.degree {ζ : (W → Bool) → ℤ} (h : LocalTerm w ζ) : HasCubeDegreeLE ζ w :=
  let ⟨U, small, depends⟩ := h.depends
  (hasCubeDegreeLE_of_dependsOn U depends).mono small

/-- The function that is `g b` where the variable `v` has the value `b`. -/
theorem select_eq (g : Bool → (W → Bool) → ℝ) (v : W) (x : W → Bool) :
    g (x v) x = literal (v, false) x * g false x + literal (v, true) x * g true x := by
  cases h : x v <;> simp [literal, h]

theorem degree_select {g : Bool → (W → Bool) → ℝ} (degree : ∀ b, HasCubeDegreeLE (g b) e) (v : W) :
    HasCubeDegreeLE (fun x => g (x v) x) (1 + e) :=
  (((literal_affine _).mul (degree _)).add ((literal_affine _).mul (degree _))).congr fun x => (select_eq g v x).symm

/-- From `g false ≥ 0` and `g true ≥ 0`, three lines derive the one of them that the variable `v` selects. -/
def ArguesByCases (R : List (Line W) → Line W → Prop) (D : ℕ) : Prop :=
  ∀ (g : Bool → (W → Bool) → ℝ) (v : W) (e : ℕ), 1 + e ≤ D → (∀ b, HasCubeDegreeLE (g b) e) →
    Derives R ({g false} ∪ {g true}) {fun x => g (x v) x} 3

/-- The product `(S - a)(S - a - 1)` of two consecutive integers, where `S` is the sum of the terms in `s`. -/
def consecutive (ζ : A → (W → Bool) → ℤ) (s : Finset A) (a : ℤ) (x : W → Bool) : ℝ :=
  ((∑ i ∈ s, ζ i x - a) * (∑ i ∈ s, ζ i x - a - 1) : ℤ)

theorem degree_consecutive {ζ : A → (W → Bool) → ℤ} (terms : ∀ i, LocalTerm w (ζ i)) (s : Finset A) (a : ℤ) :
    HasCubeDegreeLE (consecutive ζ s a) (w + w) :=
  have sum := (HasDegreeLEIn.sum (I := s) fun i _ => (terms i).degree).sub (.const a)
  HasCubeDegreeLE.map (Int.castRingHom ℝ) (sum.mul (sum.sub (.const 1)))

variable [DecidableEq W]

/-- Rule (a): round `S ≥ ½`. -/
theorem Derives.round {S : (W → Bool) → ℤ} (degree : HasCubeDegreeLE S D)
    (d : Derives (Step RoundAny Φ D) ∅ {fun x => 2 * (S x : ℝ) - 1} n) :
    Derives (Step RoundAny Φ D) ∅ {fun x => (S x : ℝ) - 1} (n + 3) := by
  have half : Derives (Step RoundAny Φ D) ∅ {fun x => (S x : ℝ) - 1 / 2} (n + 1 + 1) :=
    d.combine (.const le_rfl) (1 / 2) 0 fun x => by ring
  refine half.trans (.step [_] (List.forall_mem_singleton.2 (Set.mem_singleton _))
    (.inr ?_) ((degree.map (Int.castRingHom ℝ)).sub (.const 1)))
  obtain ⟨p, -, eq⟩ := degree
  have up : ⌈(1 / 2 : ℝ)⌉ = 1 := Int.ceil_eq_iff.2 (by norm_num)
  refine .intro p (1 / 2) (everywhere_serves _ _) (fun x _ => ?_) fun x _ => ?_
  · simp only [← eq, everywhere]
  · rw [up]
    simp [← eq, everywhere]

/-- Rule (b): multiply each line by a literal, and add. -/
theorem arguesByCases_multiply : ArguesByCases (Step MultiplyAny Φ D) D := by
  intro g v e hD degree
  have times (b : Bool) : Derives (Step MultiplyAny Φ D) ({g false} ∪ {g true}) {fun x => literal (v, b) x * g b x} 1 :=
    .step [g b] (by cases b <;> simp) (.inr (.intro (v, b) (everywhere_serves _ _) fun _ _ => rfl))
      (((literal_affine _).mul (degree b)).mono hD)
  exact (times false).combine (times true) 1 1 fun x => by rw [select_eq g v x]; ring

/-- Rule (c): copy each line into a branch, and conclude. -/
theorem arguesByCases_branch : ArguesByCases (Step BranchAny Φ D) D := by
  intro g v e hD degree old valid given
  let goal := everywhere fun x => g (x v) x
  let case (b : Bool) : Line W := ⟨Function.update goal.context v (some b), goal.f⟩
  have low := (degree_select degree v).mono hD
  have copy (b : Bool) : Step BranchAny Φ D [everywhere (g b)] (case b) := by
    refine ⟨.inl (.sum [(1, everywhere (g b))] (by simp [everywhere_serves]) fun x hx => ?_), low, ?_⟩
    · simp [case, goal, everywhere, hx v b (by simp [case])]
    · simp [case, goal, everywhere, Function.update_apply]
  have join : Step BranchAny Φ D [case false, case true] goal :=
    ⟨.inr (.intro v rfl ⟨rfl, fun _ _ => rfl⟩ ⟨rfl, fun _ _ => rfl⟩), low, by simp [goal, everywhere]⟩
  exact ⟨_, ((valid.cons (copy false) (by simp [given])).cons (copy true) (by simp [given])).cons join (by simp),
    fun l hl => by simp [hl], by simp [goal], le_rfl⟩

/-- An argument by cases on the variables in `U`. In each case, `f` agrees on the set `P` with one of the given lines. -/
theorem ArguesByCases.decision_tree (cases : ArguesByCases (Step rule Φ D) D) {given : Set ((W → Bool) → ℝ)}
    (degree : ∀ g ∈ given, HasCubeDegreeLE g e) (f : (W → Bool) → ℝ) (U : Finset W) (hD : e + #U ≤ D) (P : Set (W → Bool))
    (known : ∀ x ∈ P, ∃ g ∈ given, ∀ y ∈ P, (∀ v ∈ U, y v = x v) → f y = g y) :
    ∃ g, HasCubeDegreeLE g (e + #U) ∧ (∀ x ∈ P, f x = g x) ∧ Derives (Step rule Φ D) given {g} (5 ^ #U) := by
  induction U using Finset.induction_on generalizing P with
  | empty =>
    rcases P.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨_, .const 0, nofun, .const le_rfl⟩
    obtain ⟨g, hg, agrees⟩ := known x hx
    exact ⟨g, degree g hg, fun y hy => agrees y hy (by simp), Derives.refl.weaken (by simpa) (Nat.zero_le _)⟩
  | insert v U hv ih =>
    rw [card_insert_of_notMem hv] at hD ⊢
    choose g low agrees derived using fun b : Bool => ih (by omega) {x ∈ P | x v = b} fun x hx =>
      (known x hx.1).imp fun g => And.imp_right fun agrees y hy same =>
        agrees y hy.1 ((forall_mem_insert _ _ _).2 ⟨hy.2.trans hx.2.symm, same⟩)
    have : 1 ≤ 5 ^ #U := Nat.one_le_pow _ _ (by norm_num)
    exact ⟨fun x => g (x v) x, (degree_select low v).mono (by omega), fun x hx => agrees (x v) x ⟨hx, rfl⟩,
      (((derived false).union (derived true)).trans (cases g v _ (by omega) low)).weaken subset_rfl (by omega)⟩

/-- The lines `(S - a)(S - a - 1) ≥ 0` for all `a` near `a₀`. Given the variables of the last term of `S`, each of them is
one of the corresponding lines for the sum of the other terms. -/
theorem ArguesByCases.derives_consecutive (cases : ArguesByCases (Step rule Φ D) D) {ζ : A → (W → Bool) → ℤ}
    (terms : ∀ i, LocalTerm w (ζ i)) (hD : 3 * w ≤ D) (a₀ : ℤ) (s : Finset A) {r R : ℕ} (hR : r + #s * w ≤ R) :
    Derives (Step rule Φ D) ∅ (consecutive ζ s '' Icc (a₀ - r) (a₀ + r)) ((#s + 1) * ((2 * R + 1) * 5 ^ w)) := by
  classical
  have all {given : Set ((W → Bool) → ℝ)} {s : Finset A} {r : ℕ} (hr : r ≤ R)
      (each : ∀ a ∈ Icc (a₀ - r) (a₀ + r), Derives (Step rule Φ D) given {consecutive ζ s a} (5 ^ w)) :
      Derives (Step rule Φ D) given (consecutive ζ s '' Icc (a₀ - r) (a₀ + r)) ((2 * R + 1) * 5 ^ w) :=
    (Derives.image _ each).weaken subset_rfl (Nat.mul_le_mul_right _ (by rw [Int.card_Icc]; omega))
  induction s using Finset.induction_on generalizing r with
  | empty =>
    refine (all (by omega) fun a _ => ?_).weaken subset_rfl (by simp)
    have nonneg : 0 ≤ (0 - a) * (0 - a - 1) := by rcases le_or_gt 0 a with h | h <;> nlinarith
    exact (Derives.const (Int.cast_nonneg_iff.2 nonneg)).congr (fun _ => rfl) (Nat.one_le_pow _ _ (by norm_num))
  | insert i s hi ih =>
    rw [card_insert_of_notMem hi] at hR ⊢
    refine ((ih (r := r + w) (by linarith)).trans (all (by omega) fun a ha => ?_)).weaken subset_rfl (le_of_eq (by ring))
    obtain ⟨U, small, depends⟩ := (terms i).depends
    obtain ⟨g, -, agrees, derived⟩ := cases.decision_tree
      (given := consecutive ζ s '' Icc (a₀ - (r + w : ℕ)) (a₀ + (r + w : ℕ)))
      (Set.forall_mem_image.2 fun a _ => degree_consecutive terms s a) (consecutive ζ (insert i s) a) U (by omega) .univ
      fun x _ => ⟨_, ⟨a - ζ i x, by
        have := abs_le.1 ((terms i).bounded x)
        simp only [mem_coe, mem_Icc] at ha ⊢
        omega, rfl⟩, fun y _ same => congrArg Int.cast (by rw [sum_insert hi, depends same]; ring)⟩
    exact derived.congr (fun x => agrees x trivial) (Nat.pow_le_pow_right (by norm_num) small)

end LSLowerBound.StrongerRules
