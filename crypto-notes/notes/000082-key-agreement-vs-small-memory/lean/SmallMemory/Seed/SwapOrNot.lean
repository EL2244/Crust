import SmallMemory.Seed.OneRound

/-!
# Swap-or-not mixes half of the cards

After `r` rounds on `M` points, the cards that lie at any given half of the positions are within `M √(2 M (3/4) ^ r)` of a uniform
choice (Hoang, Morris and Rogaway; Theorem 3 of Morris and Rogaway). We follow these cards backwards and take them one at a time:
given the earlier ones, the next is nearly uniform among the rest.
-/

noncomputable section
namespace SmallMemory.SwapOrNot
open Finset Equiv
variable {M : ℕ} [NeZero M] {ι α : Type}

/-- The permutation that results from `r` rounds with uniform coins. -/
def rounds (M : ℕ) [NeZero M] : ℕ → Law (Perm (ZMod M))
  | 0 => .pure 1
  | r + 1 => (rounds M r).bind fun σ => law fun c : Coins M => round c * σ

/-- The error for one card. -/
def error (M r : ℕ) : ℝ := √(2 * M * (3 / 4) ^ r)

section
variable [Fintype ι] {φ : (ι → ZMod M) → ZMod M → ℝ} (bounded : ∀ x a, |φ x a| ≤ 1) (half : 2 * Fintype.card ι ≤ M) (r : ℕ)
include bounded half

theorem flat_rounds : Flat (M * (3 / 4) ^ r) fun x a => (rounds M r).ex fun σ => φ (σ.symm ∘ x) (σ.symm a) := by
  induction r with
  | zero => rw [pow_zero, mul_one]; exact flat_of_abs_le_one bounded
  | succ r ih =>
    have := ih.one_more_round (by positivity) half
    simp only [Law.ex_comm (unif (Coins M))] at this
    rwa [pow_succ, ← mul_assoc]

/-- Given the cards at the positions `x`, the cards at any two other positions have nearly the same distribution. -/
theorem abs_ex_sub_ex_le {x : ι → ZMod M} {a b : ZMod M} (ha : ∀ i, x i ≠ a) (hb : ∀ i, x i ≠ b) :
    |((rounds M r).ex fun σ => φ (σ.symm ∘ x) (σ.symm a)) - (rounds M r).ex fun σ => φ (σ.symm ∘ x) (σ.symm b)| ≤ error M r := by
  let δ (a : ZMod M) : ZMod M → ℝ := Pi.single a 1
  have short : ∑ c, (δ a c - δ b c) ^ 2 ≤ 2 :=
    calc ∑ c, (δ a c - δ b c) ^ 2 ≤ ∑ c, (δ a c + δ b c) :=
          sum_le_sum fun c _ => by simp only [δ, Pi.single_apply]; split_ifs <;> norm_num
      _ = 2 := by simp [δ, sum_add_distrib, one_add_one_eq_two]
  have := (flat_rounds bounded half r x (fun c => δ a c - δ b c) (by simp [δ]) fun i => by simp [δ, ha i, hb i]).trans
    (mul_le_mul_of_nonneg_left short (by positivity))
  simp only [δ, Pi.single_apply, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib, Fintype.sum_ite_eq'] at this
  exact Real.abs_le_sqrt (this.trans_eq (by ring))

end

/-- A uniform card other than those in `y`. -/
def another (y : ι → ZMod M) : Law (ZMod M) := (unif (ZMod M)).cond fun b => ∀ i, y i ≠ b

theorem another_comp (σ : Perm (ZMod M)) (y : ι → ZMod M) : another (σ ∘ y) = (another y).map σ := by
  conv_lhs => rw [another, ← law_bijective σ.bijective, law, Law.cond_map]
  simp [another]

/-- A test of the cards at `q` positions hardly depends on which positions these are. -/
theorem exists_mean (r : ℕ) {q : ℕ} (half : 2 * q ≤ M + 2) {φ : (Fin q → ZMod M) → ℝ} (bounded : ∀ y, |φ y| ≤ 1) :
    ∃ m : ℝ, ∀ x, Function.Injective x → |((rounds M r).ex fun σ => φ (σ.symm ∘ x)) - m| ≤ q * error M r := by
  induction q with
  | zero => exact ⟨φ Fin.elim0, fun x _ => by simp [Subsingleton.elim (_ ∘ x) Fin.elim0]⟩
  | succ q ih =>
    obtain ⟨m, hm⟩ := ih (by omega) (φ := fun y => (another y).ex fun b => φ (Fin.cons b y))
      fun y => Law.abs_ex_le_const _ fun b => bounded _
    refine ⟨m, Fin.consCases fun a x hx => ?_⟩
    obtain ⟨fresh, hx⟩ := Fin.cons_injective_iff.1 hx
    have ha : ∀ i, x i ≠ a := fun i h => fresh ⟨i, h⟩
    let f (b : ZMod M) := (rounds M r).ex fun σ => φ (Fin.cons (σ.symm b) (σ.symm ∘ x))
    have last : |f a - (another x).ex f| ≤ error M r := by
      rw [← (another x).ex_const (f a), ← Law.ex_sub]
      refine (Law.abs_ex_le _ _).trans (Law.ex_le_const_support _ fun b hb => ?_)
      exact abs_ex_sub_ex_le (φ := fun y b => φ (Fin.cons b y)) (fun _ _ => bounded _) (by rw [Fintype.card_fin]; omega) r ha
        ((Law.mem_support_cond (pr_unif_pos ⟨a, ha⟩)).1 hb).2
    have earlier : |(another x).ex f - m| ≤ q * error M r := by
      simpa only [another_comp, Law.ex_map, Law.ex_comm (rounds M r)] using hm x hx
    simp only [Fin.comp_cons, Nat.cast_succ]
    exact (abs_sub_le (f a) ((another x).ex f) m).trans (by linarith)

/-- **Swap-or-not mixes half of the cards.** An experiment that depends only on the cards at the positions `S` hardly tells the
shuffle from a uniform permutation. -/
theorem close_rounds (r : ℕ) {S : Finset (ZMod M)} (half : 2 * #S ≤ M + 2) {f : Perm (ZMod M) → Law α}
    (reads : ∀ σ τ : Perm (ZMod M), (∀ a ∈ S, σ.symm a = τ.symm a) → f σ = f τ) :
    Close (2 * #S * error M r) ((rounds M r).bind f) ((unif _).bind f) := fun E => by
  let x (i : Fin #S) : ZMod M := S.equivFin.symm i
  have hx : Function.Injective x := Subtype.val_injective.comp S.equivFin.symm.injective
  let seen (σ : Perm (ZMod M)) := σ.symm ∘ x
  let φ (y : Fin #S → ZMod M) := (f (Function.invFun seen y)).pr E
  have factors (σ : Perm (ZMod M)) : φ (σ.symm ∘ x) = (f σ).pr E := congrArg (Law.pr · E) <| reads _ _ fun a ha => by
    simpa [seen, x] using congrFun (Function.invFun_eq (f := seen) ⟨σ, rfl⟩) (S.equivFin ⟨a, ha⟩)
  obtain ⟨m, hm⟩ := exists_mean r half (φ := φ) fun y => (abs_of_nonneg (Law.pr_nonneg _ _)).trans_le (Law.pr_le_one _ _)
  -- Any permutation `g` may follow the shuffle, and a uniform one makes it uniform.
  have near (g : Perm (ZMod M)) : |((rounds M r).ex fun σ => (f (g * σ)).pr E) - m| ≤ #S * error M r := by
    simp only [← factors]
    exact hm (g.symm ∘ x) (g.symm.injective.comp hx)
  have real := near 1
  have ideal := (unif (Perm (ZMod M))).abs_ex_sub_const_le near
  rw [Law.ex_comm] at ideal
  simp only [one_mul, fun σ => ex_unif_comp (law_mul_right σ) fun g => (f g).pr E, Law.ex_const] at real ideal
  rw [abs_sub_comm] at ideal
  exact (abs_sub_le _ m _).trans (by simp only [Law.pr_bind]; linarith)

end SmallMemory.SwapOrNot
