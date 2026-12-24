import ShannonKEM.Specification.Equations
import ShannonKEM.Statements.Sanity
import Shared.Probability.Basic
/-!
# Tests of the decoding problem

For fixed errors, every bit of an instance is a linear function of the matrix, and so is 1 for at
most half of the matrices. This is why a program without steps fails, and why two vectors rarely
have the same syndrome.
-/
noncomputable section
namespace ShannonKEM.KEM.Sanity

theorem mem_errors {p : SD} {e : Bits (Fin p.n)} :
    e ∈ p.errors ↔ (Finset.univ.filter (e · = 1)).card = p.t := by
  rw [SD.errors, Finset.mem_filter_univ, hammingNorm_eq_card_ones]

/-- A vector of weight `t` is a set of `t` positions. -/
theorem card_errors (p : SD) : p.errors.card = p.n.choose p.t := by
  have bit : ∀ a : Bit, (if a = 1 then 1 else 0) = a := by decide
  have ones (s : Finset (Fin p.n)) :
      Finset.univ.filter (fun j => (if j ∈ s then 1 else 0 : Bit) = 1) = s := by
    ext j
    by_cases h : j ∈ s <;> simp [h]
  refine Eq.trans ?_ ((Finset.card_powersetCard p.t (Finset.univ : Finset (Fin p.n))).trans
    (by simp))
  refine Finset.card_bij' (fun e _ => Finset.univ.filter (e · = 1)) (fun s _ j =>
    if j ∈ s then 1 else 0) (fun e h => ?_) (fun s h => ?_) (fun e _ => ?_) fun s _ => ones s
  · exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, mem_errors.1 h⟩
  · exact mem_errors.2 ((congrArg _ (ones s)).trans (Finset.mem_powersetCard.1 h).2)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, bit]

theorem same_problem_as_the_library : SameProblemAsTheLibrary := fun p outputs le => by
  obtain ⟨e, he⟩ := Finset.card_pos.1 (card_errors p ▸ Nat.choose_pos le)
  have : Nonempty {e : Bits (Fin p.n) // hammingNorm e = p.t} := ⟨e, (Finset.mem_filter.1 he).2⟩
  have mean (f : Bits (Fin p.n) → ℝ) :
      (Cryptography.fixedWeight p.n p.t).ex f = (∑ e ∈ p.errors, f e) / p.errors.card := by
    rw [Cryptography.fixedWeight, unif_cond_eq_law, ex_law, ex_unif, Fintype.card_subtype,
      Finset.sum_subtype (F := inferInstance) p.errors fun _ => Finset.mem_filter_univ _]
    rfl
  simp only [Cryptography.syndromeDecoding, Law.ex_bind, Law.ex_map, mean, Law.ex_div_const,
    Law.ex_sum, SD.success]

theorem guessing_does_not_decode : GuessingDoesNotDecode := fun p guess => by
  simp only [SD.success, Law.ex_const, Finset.sum_ite_eq', card_errors]
  exact div_le_div_of_nonneg_right (by split <;> norm_num) (Nat.cast_nonneg _)

section
variable {G : Type} [AddGroup G] [Finite G] {φ ψ : G → Bit}

/-- A nonzero linear function. -/
structure Balanced (φ : G → Bit) : Prop where
  add : ∀ a b, φ (a + b) = φ a + φ b
  one : ∃ a, φ a = 1

theorem Balanced.pr_eq (h : Balanced φ) (b : Bit) : (unif G).pr (φ · = b) = 1 / 2 := by
  let f := AddMonoidHom.mk' φ h.add
  exact (pr_eq_of_unif
    (law_of_surjective f (Fin.forall_fin_two.2 ⟨⟨0, f.map_zero⟩, h.one⟩)) b).trans (by simp)

theorem Balanced.pr_lt (h : Balanced φ) (h' : Balanced ψ) :
    (unif G).pr (fun a => φ a = 1 ∧ ¬ ψ a = 1) < 1 / 2 := by
  obtain ⟨a, ha⟩ := h.one
  obtain ⟨b, hb⟩ := h'.one
  have both : ∃ c, φ c = 1 ∧ ψ c = 1 := by
    rcases (by decide : ∀ u v : Bit, u = 1 ∨ v = 1 ∨ 1 + v = 1 ∧ u + 1 = 1) (ψ a)
      (φ b) with q | q | q
    · exact ⟨a, ha, q⟩
    · exact ⟨b, q, hb⟩
    · exact ⟨a + b, by rwa [h.add, h'.add, ha, hb]⟩
  linarith [pr_unif_pos both, h.pr_eq 1, (unif G).pr_and_add_pr_and_not (φ · = 1) (ψ · = 1)]

end

theorem balanced_dot {n : ℕ} {e : Bits (Fin n)} {j : Fin n} (one : e j = 1) :
    Balanced (· ⬝ᵥ e) where
  add a b := add_dotProduct a b e
  one := ⟨Pi.single j 1, by simp [one]⟩

variable {p : SD}

abbrev instanceOf (H : Table (Fin p.r) (Fin p.n)) (e : Bits (Fin p.n)) : Bits p.Instance :=
  (fun (i, j) => H i j) ⧺ fun i => H i ⬝ᵥ e

theorem balanced_instance {e : Bits (Fin p.n)} {j : Fin p.n} (one : e j = 1) :
    ∀ i, Balanced fun H => instanceOf H e i
  | .inl _ => ⟨fun _ _ => rfl, fun _ _ => 1, rfl⟩
  | .inr i => ⟨fun H H' => (balanced_dot one).add (H i) (H' i),
    (balanced_dot one).one.elim fun a h => ⟨fun _ => a, h⟩⟩

theorem exists_errors (pos : 0 < p.t) (lt : p.t < p.n) (j : Fin p.n) :
    ∃ e ∈ p.errors, e j = 1 ∧ ∃ j', ¬ e j' = 1 := by
  obtain ⟨s, contains, -, count⟩ := Finset.exists_subsuperset_card_eq (n := p.t)
    (Finset.subset_univ {j}) (by simpa using Nat.succ_le_of_lt pos) (by simpa using lt.le)
  obtain ⟨j', -, outside⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card (s := s) (t := Finset.univ) (by simpa [count])
  have one (i) : (if i ∈ s then 1 else 0 : Bit) = 1 ↔ i ∈ s := by by_cases h : i ∈ s <;> simp [h]
  refine ⟨fun i => if i ∈ s then 1 else 0, mem_errors.2 (Eq.trans ?_ count),
    (one j).2 (contains (Finset.mem_singleton_self j)), j', mt (one j').1 outside⟩
  exact congrArg _
    (Finset.ext fun i => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, one])

theorem isHard_zero (pos : 0 < p.t) (lt : p.t < p.n) : p.IsHard 0 := by
  rintro ⟨Wire, steps, output⟩ free
  obtain rfl : steps = [] := by
    have free : (steps.map Step.cost).sum ≤ 0 := by exact_mod_cast free
    rcases steps with _ | ⟨_ | _ | _ | k, _⟩
    · rfl
    all_goals first | exact k.elim | simp [Step.cost] at free
  let right (e) := (unif (Table (Fin p.r) (Fin p.n))).pr fun H =>
    (instanceOf H e ⧺ (0 : Bits Wire)) ∘ output = e
  have never {e j w} (one : e j = 1) (h : output j = .inr w) : right e = 0 :=
    Law.pr_eq_zero _ fun H same => by simpa [h, one] using congrFun same j
  have reads {e : Bits (Fin p.n)} {H j i} (h : output j = .inl i)
      (same : (instanceOf H e ⧺ (0 : Bits Wire)) ∘ output = e) : instanceOf H e i = e j :=
    (congrArg (instanceOf H e ⧺ (0 : Bits Wire)) h).symm.trans (congrFun same j)
  have half (e) (he : e ∈ p.errors) : right e ≤ 1 / 2 := by
    obtain ⟨j, hj⟩ := Finset.card_pos.1 (pos.trans_eq (mem_errors.1 he).symm)
    have one := (Finset.mem_filter.1 hj).2
    rcases h : output j with i | w
    · exact (Law.pr_mono _ fun H same => (reads h same).trans one).trans_eq
        ((balanced_instance one i).pr_eq 1)
    · exact (never one h).trans_le (by norm_num)
  have less : ∃ e ∈ p.errors, right e < 1 / 2 := by
    by_cases constant : ∃ j w, output j = .inr w
    · obtain ⟨j, w, h⟩ := constant
      obtain ⟨e, he, one, -⟩ := exists_errors pos lt j
      exact ⟨e, he, (never one h).trans_lt (by norm_num)⟩
    have input (j) : ∃ i, output j = .inl i := by
      rcases h : output j with i | w
      exacts [⟨i, rfl⟩, absurd ⟨j, w, h⟩ constant]
    choose i hi using input
    obtain ⟨e, he, one, j', zero⟩ := exists_errors pos lt ⟨p.t, lt⟩
    exact ⟨e, he, (Law.pr_mono _ fun H same => ⟨(reads (hi _) same).trans one, reads (hi j') same ▸
      zero⟩).trans_lt ((balanced_instance one (i ⟨p.t, lt⟩)).pr_lt (balanced_instance one (i j')))⟩
  rw [SD.success, div_lt_iff₀ (Nat.cast_pos.2 (card_errors p ▸ Nat.choose_pos lt.le)), mul_comm,
    ← nsmul_eq_mul, ← Finset.sum_const]
  exact lt_of_eq_of_lt (Finset.sum_congr rfl fun e _ => (Law.pr_eq _ _).symm)
    (Finset.sum_lt_sum half less)

/-- Trying all vectors of weight `t` succeeds, since another one rarely has the same syndrome. -/
theorem search_decodes (le : p.t ≤ p.n) (long : 2 * p.n.choose p.t ≤ 2 ^ p.r) :
    ∃ f : Bits p.Instance → Bits (Fin p.n), 1 / 2 ≤ p.success fun x e => if f x =
    e then 1 else 0 := by
  let Fits (x : Bits p.Instance) (e) := e ∈ p.errors ∧ ∀ i, (fun j => x (.inl (i, j))) ⬝ᵥ e =
    x (.inr i)
  have collision {e e' : Bits (Fin p.n)} (different : e' ≠ e) :
      (unif (Table (Fin p.r) (Fin p.n))).pr (fun H => ∀ i, H i ⬝ᵥ e' = H i ⬝ᵥ e) =
      1 / 2 ^ p.r := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 different
    have half :=
      (balanced_dot (e := e' + e) ((by decide : ∀ a b : Bit, a ≠ b → a + b = 1) _ _ hj)).pr_eq 0
    simp only [dotProduct_add, CharTwo.add_eq_zero] at half
    rw [pr_unif_forall fun a : Bits (Fin p.n) => a ⬝ᵥ e' = a ⬝ᵥ e]
    simp only [half, Fintype.card_fin, one_div_pow]
  refine ⟨fun x => Classical.epsilon (Fits x), ?_⟩
  rw [SD.success, le_div_iff₀ (Nat.cast_pos.2 (card_errors p ▸ Nat.choose_pos le)), mul_comm,
    ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun e he => ?_
  have wrong : (unif (Table (Fin p.r) (Fin p.n))).pr
      (fun H => ¬ Classical.epsilon (Fits (instanceOf H e)) = e) ≤ 1 / 2 := by
    refine le_trans (Law.pr_mono _ fun H other => ?_) ((Law.pr_exists_mem_le_card_mul _
      (p.errors.erase e) fun e' h => (collision (Finset.ne_of_mem_erase h)).le).trans ?_)
    · have found := Classical.epsilon_spec (p := Fits (instanceOf H e)) ⟨e, he, fun _ => rfl⟩
      exact ⟨_, Finset.mem_erase.2 ⟨other, found.1⟩, found.2⟩
    · have few := (Finset.card_erase_le (s := p.errors) (a := e)).trans_eq (card_errors p)
      rw [mul_one_div, div_le_div_iff₀ (pow_pos two_pos _) two_pos]
      exact_mod_cast (by omega : (p.errors.erase e).card * 2 ≤ 1 * 2 ^ p.r)
  rw [Law.pr_not, sub_le_comm, Law.pr_eq] at wrong
  exact le_trans (by norm_num) wrong

theorem coins_do_not_help : CoinsDoNotHelp := by
  intro P X S h d Ω coins accepts
  have linear (real) : X.game (fun O y => coins.ex (accepts · O y)) real =
      coins.ex fun ω => X.game (accepts ω) real := by
    unfold Params.Implementation.game
    simp only [coins.ex_comm (unif P.Hash), coins.ex_comm (unif MasterSeed)]
    refine Law.ex_congr _ fun H => Law.ex_congr _ fun s₀ => ?_
    cases Params.keyGen H s₀ with
    | none => exact (coins.ex_const 0).symm
    | some sk => exact (Law.ex_congr _ fun x => Law.ex_comm _ coins _).trans (Law.ex_comm _ coins _)
  obtain ⟨best, le⟩ := coins.exists_ex_le fun ω => X.advantage (accepts ω)
  exact ⟨best, le_trans
    (by rw [Params.Implementation.advantage, linear, linear, ← Law.ex_sub]; exact coins.abs_ex_le _)
    le⟩

end ShannonKEM.KEM.Sanity
