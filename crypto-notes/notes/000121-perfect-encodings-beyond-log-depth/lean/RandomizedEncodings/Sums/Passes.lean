import RandomizedEncodings.Sums.Words
import RandomizedEncodings.Calls.Chains

/-! # From long sums to short sums, a few digits at a time

Suppose that one link leads from the middle coefficient of a polynomial of small degree to short sums of its values. By
Lemma 10.2, a chain of such links does the same for a polynomial of large degree, with one link for each digit of the
exponents. By Lemma 10.1, the chain may start from any linear functional. -/

noncomputable section

namespace RandomizedEncodings.Sums

open Complexity Finset MvPolynomial

/-- A chain of `τ` links leads from any bit `χ` of the middle coefficient for `b` to the same bit of the members
of `Λ`. -/
def LeadsTo {K : Type} [Field K] {m : ℕ} (ϰ ρ w τ b : ℕ) (Λ : Finset (MvPolynomial (Fin m) K → K)) : Prop :=
  ∀ (Y : Type) (χ : K →+ F2) (H : Y → MvPolynomial (Fin m) K), (∀ y, (H y).IsHomogeneous (m * (b - 1))) →
    Chain ϰ ρ w τ {fun y => χ (middle b (H y))} ((fun φ y => χ (φ (H y))) '' (Λ : Set (MvPolynomial (Fin m) K → K)))

/-- There is such a chain to a set of `2 ^ w` functionals, each on `L` points. -/
def Reduces (K : Type) [Field K] (m ϰ ρ w τ b L : ℕ) : Prop :=
  ∃ Λ : Finset (MvPolynomial (Fin m) K → K), #Λ ≤ 2 ^ w ∧ (∀ φ ∈ Λ, IsPointSum L φ) ∧ LeadsTo ϰ ρ w τ b Λ

/-- The bits of the values of `g` at the given points. -/
def valueBits {Y K : Type} [Field K] {m : ℕ} (g : Y → MvPolynomial (Fin m) K) (points : Finset (Fin m → K)) :
    Set (Y → F2) := {f | ∃ x ∈ points, ∃ χ : K →+ F2, f = fun y => χ (eval x (g y))}

/-- There are `2 ^ w` sets of `L` points such that, for polynomials `g` of degree below `b` in each variable, a chain of
`τ` links leads from any bit of any linear functional of `g` to sums that each use the values on only one set. -/
def Shortens (K : Type) [Field K] (m ϰ ρ w τ b L : ℕ) : Prop :=
  ∃ 𝒳 : Finset (Finset (Fin m → K)), #𝒳 ≤ 2 ^ w ∧ (∀ points ∈ 𝒳, #points ≤ L) ∧
    ∀ (Y : Type) (χ : K →+ F2) (φ : MvPolynomial (Fin m) K →ₗ[K] K) (g : Y → MvPolynomial (Fin m) K),
      (∀ y i, degreeOf i (g y) < b) → ∃ M : Finset (Y → F2), #M ≤ 2 ^ w ∧ Chain ϰ ρ w τ {fun y => χ (φ (g y))} ↑M ∧
        ∀ ψ ∈ M, ∃ points ∈ 𝒳, ψ ∈ Submodule.span F2 (valueBits g points)

variable {K : Type} [Field K] {m ϰ ρ w τ b b' k L L' : ℕ}

theorem Reduces.mono (h : Reduces K m ϰ ρ w τ b L) (hL : L ≤ L') : Reduces K m ϰ ρ w τ b L' :=
  let ⟨Λ, hcard, short, chain⟩ := h
  ⟨Λ, hcard, fun φ hφ => isPointSum_of_le (short φ hφ) hL, chain⟩

theorem Shortens.mono (h : Shortens K m ϰ ρ w τ b L) (hb : b' ≤ b) (hL : L ≤ L') : Shortens K m ϰ ρ w τ b' L' :=
  let ⟨𝒳, hcard, short, chain⟩ := h
  ⟨𝒳, hcard, fun _ h => (short _ h).trans hL, fun Y χ φ g hg => chain Y χ φ g fun y i => (hg y i).trans_le hb⟩

/-- Each stage of a splitting is one link, applied to all words of one length at once. -/
theorem Splitting.reduces {Λ : Finset (MvPolynomial (Fin m) K → K)} {b₀ R : ℕ}
    (S : Splitting (fun φ : Λ => φ.1) b₀ b R L) (hR : 1 ≤ R) (hcard : #Λ ≤ 2 ^ w) (link : LeadsTo ϰ ρ w 1 b₀ Λ) :
    Reduces K m ϰ ρ (w * R) R b L := by
  classical
  obtain ⟨Λ', few, short, complete⟩ : ∃ Λ' : Finset (MvPolynomial (Fin m) K → K), #Λ' ≤ 2 ^ (w * R) ∧
      (∀ φ ∈ Λ', IsPointSum L φ) ∧ ∀ σ : List Λ, σ.length = R → S.final σ ∈ Λ' := by
    refine ⟨univ.image fun σ : Fin R → Λ => S.final (List.ofFn σ),
      card_image_le.trans (by simpa [pow_mul] using Nat.pow_le_pow_left hcard R), by simp [S.short], ?_⟩
    rintro σ rfl
    exact mem_image.2 ⟨σ.get, mem_univ _, by rw [List.ofFn_get]⟩
  refine ⟨Λ', few, short, fun Y χ H hH => ?_⟩
  have stage (σ : List Λ) := link Y χ (fun y => S.G σ (H y)) fun y => S.homogeneous σ _ (hH y)
  have remaining (n : ℕ) : ∀ σ : List Λ, σ.length + (n + 1) = R →
      Chain ϰ ρ (w * (n + 1)) (n + 1) {fun y => χ (middle b₀ (S.G σ (H y)))}
        ((fun φ y => χ (φ (H y))) '' (Λ' : Set (MvPolynomial (Fin m) K → K))) := by
    induction n with
    | zero =>
      refine fun σ hσ => (stage σ).mono (by omega) ?_
      rintro _ ⟨φ, hφ, rfl⟩
      exact ⟨_, complete (σ ++ [⟨φ, hφ⟩]) (by simpa using hσ), funext fun y => congrArg χ (S.last σ _ hσ _ (hH y))⟩
    | succ n ih =>
      intro σ hσ
      rw [add_comm (n + 1), mul_add w 1, mul_one]
      refine ((stage σ).mono (Nat.le_add_right _ _) subset_rfl).append (Chain.each hcard fun φ hφ => ?_)
      refine (ih (σ ++ [⟨φ, hφ⟩]) (by simp; omega)).of_subset (Set.singleton_subset_iff.2 ?_)
      exact funext fun y => congrArg χ (S.next σ ⟨φ, hφ⟩ (by omega) _ (hH y)).symm
  obtain ⟨n, rfl⟩ : ∃ n, R = n + 1 := ⟨R - 1, by omega⟩
  simpa only [S.first] using remaining n [] (zero_add _)

variable [Fintype K]

/-- One link for exponents of `k` bits gives `2 ^ r` links for exponents of `k 2 ^ r` bits. -/
theorem Reduces.passes [CharP K 2] {θ : ℕ} (h : Reduces K m ϰ ρ w 1 (2 ^ k) (2 ^ (θ * (m + k)))) (hm : 1 ≤ m) (r : ℕ)
    (hK : 2 ^ ((m + k) * 2 ^ r) ≤ Fintype.card K) :
    Reduces K m ϰ ρ (w * 2 ^ r) (2 ^ r) (2 ^ (k * 2 ^ r)) (2 ^ ((θ + r) * ((m + k) * 2 ^ r))) := by
  obtain ⟨Λ, hcard, short, link⟩ := h
  have absorb {R : ℕ} (hR : 0 < R) : m * 2 ^ (k * R) ≤ 2 ^ ((m + k) * R) := by
    rw [add_mul, pow_add]
    exact Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_right m hR).trans Nat.lt_two_pow_self.le)
  obtain ⟨S⟩ := nonempty_splitting (fun φ : Λ => short φ φ.2) hm r ((absorb (Nat.two_pow_pos r)).trans hK)
  refine (S.reduces Nat.one_le_two_pow hcard link).mono ?_
  calc _ ≤ (2 ^ (θ * (m + k))) ^ 2 ^ r * (2 ^ ((m + k) * 2)) ^ (r * 2 ^ r / 2) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (mul_comm k 2 ▸ absorb two_pos) _)
    _ ≤ _ := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right two_pos (by linarith [Nat.mul_le_mul_left (m + k) (Nat.mul_div_le (r * 2 ^ r) 2)])

/-- What holds for the middle coefficient holds for every linear functional. The points do not depend on the
functional. -/
theorem Reduces.shortens (h : Reduces K m ϰ ρ w τ b L) (hm : 1 ≤ m) (hb : 1 ≤ b) {T : ℕ} (hT : m * (2 * b) ≤ T)
    (hK : T ≤ Fintype.card K) : Shortens K m ϰ ρ w τ b (L * T) := by
  classical
  obtain ⟨Λ, hcard, short, chain⟩ := h
  obtain ⟨Z, hZ, as_middle⟩ := functional_as_middle hm hb (hT.trans hK)
  choose P s c x hs hsum using fun φ : Λ => short φ φ.2
  have few {α : Type} [DecidableEq α] (f : Λ → α) : #(univ.image f) ≤ 2 ^ w :=
    card_image_le.trans (by simpa using hcard)
  refine ⟨univ.image fun φ : Λ => image₂ (fun i z => z • x φ i) (s φ) Z, few _, fun _ h => ?_, fun Y χ long g hg => ?_⟩
  · obtain ⟨φ, -, rfl⟩ := mem_image.1 h
    exact (card_image₂_le _ _ _).trans (Nat.mul_le_mul (hs φ) (hZ.trans hT))
  obtain ⟨H, a, hH⟩ := as_middle long
  choose homogeneous long_eq values using fun y => hH (g y) (hg y)
  have links := chain Y χ (fun y => H (g y)) homogeneous
  simp only [long_eq] at links
  refine ⟨univ.image fun (φ : Λ) y => χ (φ.1 (H (g y))), few _,
    links.mono le_rfl fun _ ⟨φ, hφ, e⟩ => mem_image.2 ⟨⟨φ, hφ⟩, mem_univ _, e⟩, fun _ h => ?_⟩
  obtain ⟨φ, -, rfl⟩ := mem_image.1 h
  have terms : (fun y => χ (φ.1 (H (g y)))) =
      ∑ i ∈ s φ, ∑ z ∈ Z, fun y => χ.comp (AddMonoidHom.mulLeft (c φ i * a (x φ i) z)) (eval (z • x φ i) (g y)) := by
    funext y
    simp [hsum, values, Finset.sum_apply, mul_sum, mul_assoc]
  refine ⟨_, mem_image_of_mem _ (mem_univ φ), ?_⟩
  rw [terms]
  exact Submodule.sum_mem _ fun i hi => Submodule.sum_mem _ fun z hz =>
    Submodule.subset_span ⟨_, mem_image₂_of_mem hi hz, _, rfl⟩

end RandomizedEncodings.Sums
