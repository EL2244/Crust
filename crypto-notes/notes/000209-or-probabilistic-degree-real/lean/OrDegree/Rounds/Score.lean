import OrDegree.Facts

/-!
# Section 5.1: most rounds are good

Each variable has a lifetime, the number of rounds that it survives before it is set to `0`. A monomial scores its size
plus its durability. The best score never rises, and it falls by at least `κ` in every round that is not good. Nothing
here is random.

The definitions describe a single round, given the remaining polynomial and the remaining lifetimes. The paper's `rⱼ(S)` is
`durability κ (after j life) S`.
-/

noncomputable section

namespace OrDegree

open Finset

variable {ι : Type} {κ D : ℕ} {life life' : ι → ℕ} {S W : Finset ι}

/-- The lifetimes that remain after `j` rounds. Lifetimes of `j` or less all become `0`, and so are forgotten. -/
def after (j : ℕ) (life : ι → ℕ) : ι → ℕ := fun i => life i - j

theorem after_after (b j : ℕ) (life : ι → ℕ) : after b (after j life) = after (j + b) life :=
  funext fun _ => Nat.sub_sub _ _ _

theorem after_le (j : ℕ) (life : ι → ℕ) : after j life ≤ life := fun _ => Nat.sub_le _ _

/-! ## Durability -/

/-- **Equation (5.1).** Think of a staircase with room for `κ` variables on each step, on which a variable may stand no
higher than its lifetime. The term for `c` bounds the number of variables of `S` that fit, by counting those above and below
height `c`. -/
def durability (κ : ℕ) (life : ι → ℕ) (S : Finset ι) : ℕ := ⨅ c, #{i ∈ S | c < life i} + κ * c

theorem durability_le (κ : ℕ) (life : ι → ℕ) (S : Finset ι) (c : ℕ) :
    durability κ life S ≤ #{i ∈ S | c < life i} + κ * c := Nat.sInf_le ⟨c, rfl⟩

theorem le_durability (h : ∀ c, D ≤ #{i ∈ S | c < life i} + κ * c) : D ≤ durability κ life S := le_ciInf h

theorem durability_le_card (κ : ℕ) (life : ι → ℕ) (S : Finset ι) : durability κ life S ≤ #S :=
  (durability_le κ life S 0).trans (card_filter_le _ _)

theorem durability_mono (κ : ℕ) (hlife : life' ≤ life) (hW : W ⊆ S) : durability κ life' W ≤ durability κ life S :=
  le_durability fun c => (durability_le κ life' W c).trans <| Nat.add_le_add_right (card_le_card fun i hi =>
    mem_filter.2 ⟨hW (mem_filter.1 hi).1, (mem_filter.1 hi).2.trans_le (hlife i)⟩) _

/-- In `b` rounds, durability falls by at most `κ b`. -/
theorem durability_sub_le (κ : ℕ) (life : ι → ℕ) (S : Finset ι) (b : ℕ) :
    durability κ life S - κ * b ≤ durability κ (after b life) {i ∈ S | b < life i} := by
  refine le_durability fun c => ?_
  have same : {i ∈ {i ∈ S | b < life i} | c < after b life i} = {i ∈ S | c + b < life i} := by
    rw [filter_filter]
    exact filter_congr fun i _ => by rw [after]; omega
  rw [same, Nat.sub_le_iff_le_add, add_assoc, ← mul_add]
  exact durability_le κ life S (c + b)

/-- One round earlier every variable could stand one step higher, which left room for `κ` more. -/
theorem min_le_durability (κ : ℕ) (alive : ∀ i ∈ S, 0 < life i) :
    min #S (durability κ (after 1 life) S + κ) ≤ durability κ life S := by
  refine le_durability fun c => ?_
  cases c with
  | zero => simp [filter_true_of_mem alive]
  | succ c =>
    have same : {i ∈ S | c + 1 < life i} = {i ∈ S | c < after 1 life i} :=
      filter_congr fun i _ => by rw [after]; omega
    rw [same, Nat.mul_succ, ← add_assoc]
    exact (min_le_right _ _).trans (Nat.add_le_add_right (durability_le _ _ _ _) κ)

/-! ## The score -/

/-- The score rewards a monomial both for being large and for being long-lived. -/
def score (κ : ℕ) (life : ι → ℕ) (S : Finset ι) : ℕ := #S + durability κ life S

variable [Fintype ι]

/-- The best score `Φ` of a monomial. -/
def bestScore (κ : ℕ) (Q : Multilinear ι) (life : ι → ℕ) : ℕ := Q.monomials.sup (score κ life)

/-- **Definition 5.2.** Some monomial with the best score is durable, except for fewer than `κ` of its variables. -/
def IsGood (κ : ℕ) (Q : Multilinear ι) (life : ι → ℕ) : Prop :=
  ∃ S ∈ Q.monomials, score κ life S = bestScore κ Q life ∧ #S < durability κ life S + κ

variable [DecidableEq ι] {P : Multilinear ι}

/-- The polynomial `Pⱼ` of round `j`, in which only the variables `Tⱼ` of lifetime at least `j` are left. -/
def Multilinear.atRound (P : Multilinear ι) (life : ι → ℕ) (j : ℕ) : Multilinear ι := P.restrict {i | j ≤ life i}

theorem mem_monomials_atRound {j : ℕ} :
    S ∈ (P.atRound life j).monomials ↔ (∀ i ∈ S, j ≤ life i) ∧ S ∈ P.monomials := by
  simp [Multilinear.atRound, Multilinear.mem_monomials_restrict, subset_iff]

open Classical in
/-- The best score never rises, and it falls by at least `κ` on entering a round that is not good. -/
theorem bestScore_succ (h0 : ∅ ∈ P.monomials) (κ : ℕ) (life : ι → ℕ) (j : ℕ) :
    bestScore κ (P.atRound life (j + 1)) (after (j + 1) life) +
        (if ¬IsGood κ (P.atRound life (j + 1)) (after (j + 1) life) then κ else 0) ≤
      bestScore κ (P.atRound life j) (after j life) := by
  obtain ⟨S, hS, best⟩ := exists_mem_eq_sup (P.atRound life (j + 1)).monomials
    ⟨∅, mem_monomials_atRound.2 ⟨by simp, h0⟩⟩ (score κ (after (j + 1) life))
  obtain ⟨alive, monomial⟩ := mem_monomials_atRound.1 hS
  have earlier : score κ (after j life) S ≤ bestScore κ (P.atRound life j) (after j life) :=
    le_sup (mem_monomials_atRound.2 ⟨fun i hi => Nat.le_of_succ_le (alive i hi), monomial⟩)
  have room := min_le_durability κ (life := after j life) fun i hi => Nat.sub_pos_of_lt (alive i hi)
  rw [after_after] at room
  have := durability_le_card κ (after (j + 1) life) S
  rw [bestScore, best, score]
  rw [score] at earlier
  split_ifs with good
  · omega
  · have : ¬#S < durability κ (after (j + 1) life) S + κ := fun h => good ⟨S, hS, best.symm, h⟩
    omega

open Classical in
/-- **Lemma 5.3.** For a polynomial of degree `d`, at most `2 d / κ` of the rounds `1, …, m` are not good. -/
theorem card_not_good_le {d : ℕ} (h0 : ∅ ∈ P.monomials) (degree : ∀ S ∈ P.monomials, #S ≤ d) (κ : ℕ) (life : ι → ℕ)
    (m : ℕ) : #{j ∈ range m | ¬IsGood κ (P.atRound life (j + 1)) (after (j + 1) life)} * κ ≤ 2 * d := by
  refine (Nat.le_add_right _ (bestScore κ (P.atRound life m) (after m life))).trans ?_
  rw [← smul_eq_mul, ← sum_const, sum_filter]
  induction m with
  | zero =>
    rw [sum_range_zero, zero_add]
    refine Finset.sup_le fun S hS => ?_
    have := degree S (mem_monomials_atRound.1 hS).2
    have := durability_le_card κ (after 0 life) S
    rw [score]
    omega
  | succ m ih =>
    have := bestScore_succ h0 κ life m
    rw [sum_range_succ]
    omega

end OrDegree
