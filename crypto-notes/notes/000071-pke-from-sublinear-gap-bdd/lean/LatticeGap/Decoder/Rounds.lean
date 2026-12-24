import LatticeGap.Sampling.Basic
import Shared.Cryptography.Approximate.Loops
/-!
# Algorithms that work in rounds

The decoder is most easily described as a sequence of rounds, each of which asks a batch of independent questions drawn
from ideal laws. This file turns such a description into a `Reduction`, which asks one question at a time and has only
fair coins. It also shows that a reduction with a polynomial-time oracle is an ordinary polynomial-time algorithm.
-/
noncomputable section
namespace LatticeGap
open Complexity Cryptography

/-- An error of `2 ^ (-(N + κ))` can be made `N` times. -/
theorem mul_inv_two_pow_add_le (N κ : ℕ) : N * (1 / 2 ^ (N + κ) : ℝ) ≤ 1 / 2 ^ κ := by
  rw [pow_add, ← one_div_mul_one_div, ← mul_assoc, mul_one_div (N : ℝ)]
  exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2 (mod_cast Nat.lt_two_pow_self.le))

section
variable {Y : Type} {next next' : List Y → Law Y} {ε : ℝ}

/-- The results of the first `r` rounds, when `next` is the law of one result given the earlier ones. -/
def inRounds (next : List Y → Law Y) : ℕ → Law (List Y)
  | 0 => .pure []
  | r + 1 => (inRounds next r).bind fun past => (next past).map fun y => past ++ [y]

theorem length_of_mem_inRounds : ∀ {r : ℕ} {l : List Y}, l ∈ (inRounds next r).support → l.length = r
  | 0, _, h => by simp_all [inRounds]
  | r + 1, _, h => by
    obtain ⟨past, hpast, h⟩ := Law.mem_support_bind.1 h
    obtain ⟨y, -, rfl⟩ := Law.mem_support_map.1 h
    simp [length_of_mem_inRounds hpast]

theorem close_inRounds (h : ∀ l, Close ε (next l) (next' l)) :
    ∀ r : ℕ, Close (r * ε) (inRounds next r) (inRounds next' r)
  | 0 => .of_eq rfl (by simp)
  | r + 1 => ((close_inRounds h r).bind_bind fun l => (h l).map _).mono (by push_cast; linarith)

/-- If each round is likely to be right when the earlier ones were, then all are likely to be right. -/
theorem pr_inRounds_ne_le (right : ℕ → Y) (h : ∀ r, (next ((List.range r).map right)).pr (· ≠ right r) ≤ ε) :
    ∀ r : ℕ, (inRounds next r).pr (· ≠ (List.range r).map right) ≤ r * ε
  | 0 => by simp [inRounds, Law.pr_eq]
  | r + 1 => by
    rw [inRounds, Law.pr_bind, Nat.cast_succ, add_one_mul, add_comm _ ε]
    refine (Law.ex_le_add_pr _ (bad := (· ≠ (List.range r).map right)) ((Law.pr_nonneg _ _).trans (h 0))
      (fun _ => Law.pr_le_one _ _) fun past good => ?_).trans (add_le_add le_rfl (pr_inRounds_ne_le right h r))
    obtain rfl := not_not.1 good
    simpa [List.range_succ] using h r

theorem Reduction.answers_eq {α : Type} {Q β : α → Type} (R : Reduction α Q β) (x : α) (D : Q x → Law F2) :
    ∀ i, R.answers x D i = inRounds (fun l => (R.query x l).bind D) i
  | 0 => rfl
  | i + 1 => by rw [Reduction.answers, inRounds, R.answers_eq x D i]

/-! ## From batches to single questions -/

variable {B : ℕ} (rule : (Fin B → F2) → Y) (ask : List Y → ℕ → Law F2)

/-- The results of the complete batches in a list of answers. -/
def results (l : List F2) : List Y := (List.range (l.length / B)).map fun r => rule fun i => l.getD (r * B + i) 0

private theorem earlier_batches {l : List F2} {r : ℕ} (hl : l.length = r * B) (more : List F2) :
    ((List.range r).map fun s => rule fun i => (l ++ more).getD (s * B + i) 0) =
      (List.range r).map fun s => rule fun i => l.getD (s * B + i) 0 :=
  List.map_congr_left fun s hs => congrArg rule <| funext fun i => by
    have : (s + 1) * B ≤ r * B := Nat.mul_le_mul_right B (List.mem_range.1 hs)
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by linarith [i.2]), List.getD_eq_getElem?_getD]

private theorem results_append_of_lt {l more : List F2} {r : ℕ} (hl : l.length = r * B) (h : more.length < B) :
    results rule (l ++ more) = results rule l := by
  have pos : 0 < B := by omega
  rw [results, results, List.length_append, hl, Nat.mul_div_cancel _ pos, add_comm, Nat.add_mul_div_right _ _ pos,
    Nat.div_eq_of_lt h, zero_add, earlier_batches rule hl]

private theorem results_append_batch (pos : 0 < B) {l : List F2} {r : ℕ} (hl : l.length = r * B) (batch : Fin B → F2) :
    results rule (l ++ List.ofFn batch) = results rule l ++ [rule batch] := by
  rw [results, results, List.length_append, List.length_ofFn, hl, Nat.add_div_right _ pos, Nat.mul_div_cancel _ pos,
    List.range_succ, List.map_append, earlier_batches rule hl]
  simp [← hl, List.getElem?_append_right]

/-- Asking `r * B` questions one at a time is asking `r` batches of `B` independent questions. -/
theorem inRounds_mul (pos : 0 < B) (r : ℕ) :
    (inRounds (fun l => ask (results rule l) (l.length % B)) (r * B)).map (results rule) =
      inRounds (fun past => (Law.pi fun i : Fin B => ask past i).map rule) r := by
  induction r with
  | zero => simp [inRounds, results]
  | succ r ih =>
    set single := fun l : List F2 => ask (results rule l) (l.length % B) with hsingle
    have part : ∀ j ≤ B, inRounds single (r * B + j) = (inRounds single (r * B)).bind fun l =>
        (Law.pi fun i : Fin j => ask (results rule l) i).map fun batch => l ++ List.ofFn batch := by
      intro j hj
      induction j with
      | zero => exact Law.ext' fun φ => by simp
      | succ j ih =>
        rw [← add_assoc, inRounds, ih (by omega), Law.bind_bind]
        refine Law.bind_congr_support _ fun l hl => ?_
        have hl := length_of_mem_inRounds hl
        rw [Law.pi_finSnoc, Law.map_bind, Law.bind_map]
        refine Law.bind_congr _ fun batch => ?_
        have position : (l ++ List.ofFn batch).length % B = j := by simp [hl, Nat.mod_eq_of_lt hj]
        simp only [hsingle, position, results_append_of_lt rule hl (more := List.ofFn batch) (by simpa using hj),
          Law.map_map, List.ofFn_succ_last, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_last, List.append_assoc]
    rw [add_one_mul, part B le_rfl, inRounds, ← ih, Law.bind_map, Law.map_bind]
    refine Law.bind_congr_support _ fun l hl => ?_
    simp only [Law.map_map, results_append_batch rule pos (length_of_mem_inRounds hl)]

end

variable {α : Type} [Coded α] {I Y Q β : α → Type} [∀ x, Coded (I x)] [∀ x, Coded (Y x)] [∀ x, Coded (Q x)]
  [∀ x, Coded (β x)]

/-- A polynomial-time algorithm in rounds can be run as a `Reduction`, with an error of at most `2 ^ (-κ)`. In each
round it asks one question for each `i : I x`, and `rule` makes a result of the answers. -/
theorem exists_reduction [∀ x, Fintype (I x)] [∀ x, Nonempty (I x)] {ask : ∀ x, List (Y x) → I x → Law (Q x)}
    {rule : ∀ x, (I x → F2) → Y x} {finish : ∀ x, List (Y x) → β x} {rounds κ : α → ℕ} (hI : Listed enc I)
    (hask : PApprox (ext enc fun x => List (Y x) × I x) fun p => ask p.1 p.2.1 p.2.2)
    (hrule : PTime (ext enc fun x => I x → F2) fun p => rule p.1 p.2)
    (hfinish : PTime (ext enc fun x => List (Y x)) fun p => finish p.1 p.2) (hrounds : PTime enc rounds)
    (hκ : PTime enc κ) :
    ∃ R : Reduction α Q β, R.IsPolyTime ∧ ∀ x D, Close (1 / 2 ^ κ x) (R.run x D)
      ((inRounds (fun past => (Law.pi fun i => (ask x past i).bind D).map (rule x)) (rounds x)).map (finish x)) := by
  obtain ⟨φ, hφ, hφ'⟩ := hI.exists_equivFin
  obtain ⟨ρ, hρ, close⟩ := hask.exists_sample (k := fun p => rounds p.1 * Fintype.card (I p.1) + κ p.1) (by polytime)
  let past (x : α) (l : List F2) := results (fun batch => rule x fun i => batch (φ x i)) l
  let index (x : α) (j : ℕ) : I x := (φ x).symm ⟨j % Fintype.card (I x), Nat.mod_lt _ Fintype.card_pos⟩
  have hpast : PTime (ext enc fun _ : α => List F2) fun p => past p.1 p.2 := by polytime
  have hindex : PTime (ext enc fun _ : α => List F2) fun p => index p.1 p.2.length :=
    PTime.app (fun (p : Σ _ : α, List F2) j => (φ p.1).symm j) _ hφ'.weaken (by polytime)
  refine ⟨⟨fun x => rounds x * Fintype.card (I x), fun x l => ρ ⟨x, past x l, index x l.length⟩,
    fun x l => finish x (past x l)⟩, ⟨PTime.polyTime (by polytime), ppt_iff.2 ?_, efficient_iff.2 ?_⟩, fun x D => ?_⟩
  · exact hρ.pull (fun p : Σ _ : α, List F2 => ⟨p.1, past p.1 p.2, index p.1 p.2.length⟩)
      (ptree_ext.node (hpast.pair hindex))
  · exact hfinish.pull (fun p : Σ _ : α, List F2 => ⟨p.1, past p.1 p.2⟩) (ptree_ext.node hpast)
  have batches := inRounds_mul (fun batch => rule x fun i => batch (φ x i)) (fun l j => (ask x l (index x j)).bind D)
    Fintype.card_pos (rounds x)
  have reindex (l : List (Y x)) : ((Law.pi fun j : Fin (Fintype.card (I x)) => (ask x l (index x j)).bind D).map
      fun batch => rule x fun i => batch (φ x i)) = (Law.pi fun i => (ask x l i).bind D).map (rule x) := by
    rw [← Law.map_map _ (fun (batch : Fin _ → F2) i => batch (φ x i)) (rule x), Law.pi_map_comp _ (φ x).injective]
    simp [index, Nat.mod_eq_of_lt]
  simp only [reindex] at batches
  rw [← batches, Law.map_map, Reduction.run, Reduction.answers_eq]
  simp only [show ∀ j, index x (j % Fintype.card (I x)) = index x j by simp [index]]
  exact ((close_inRounds (ε := 1 / 2 ^ (rounds x * Fintype.card (I x) + κ x))
    (fun l => (close ⟨x, past x l, index x l.length⟩).bind_left D) _).map _).mono (mul_inv_two_pow_add_le _ _)

/-- The reduction that first transforms its input. -/
def Reduction.comp {α γ : Type} {Q β : α → Type} (R : Reduction α Q β) (φ : γ → α) :
    Reduction γ (fun c => Q (φ c)) fun c => β (φ c) :=
  ⟨fun c => R.rounds (φ c), fun c => R.query (φ c), fun c => R.output (φ c)⟩

theorem Reduction.run_comp {α γ : Type} {Q β : α → Type} (R : Reduction α Q β) (φ : γ → α) (c : γ)
    (D : Q (φ c) → Law F2) : (R.comp φ).run c D = R.run (φ c) D := by
  rw [run, run, answers_eq, answers_eq]
  rfl

theorem Reduction.IsPolyTime.comp {γ : Type} [Coded γ] {R : Reduction α Q β} (hR : R.IsPolyTime) {φ : γ → α}
    (hφ : PTime enc φ) : (R.comp φ).IsPolyTime :=
  ⟨(hR.rounds.call hφ).polyTime, ppt_iff.2 (hR.query.call hφ.weaken .var),
    efficient_iff.2 (hR.output.call hφ.weaken .var)⟩

/-- A polynomial-time reduction with a polynomial-time oracle is a polynomial-time algorithm. -/
theorem Reduction.IsPolyTime.samplable {R : Reduction α Q β} (hR : R.IsPolyTime) {D : ∀ x, Q x → Law F2} (hD : PPT D) :
    Samplable fun x => R.run x (D x) := by
  have hrounds := hR.rounds.ptime
  -- The answers are kept in a table of fixed length.
  let step (x : α) (i : Fin (R.rounds x)) (table : Fin (R.rounds x) → F2) : Law (Fin (R.rounds x) → F2) :=
    ((R.query x ((List.ofFn table).take i)).bind (D x)).map fun bit j => if j = i then bit else table j
  have same (x : α) : ∀ i ≤ R.rounds x,
      R.answers x (D x) i = (randomSteps (step x) (fun _ => 0) i).map fun table => (List.ofFn table).take i := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Reduction.answers, ih (by omega), randomSteps_succ _ _ ⟨i, hi⟩, Law.map_bind, Law.bind_map]
      refine Law.bind_congr _ fun table => Law.map_congr_support _ fun bit _ => List.ext_getElem? fun j => ?_
      simp only [List.getElem?_append, List.getElem?_take, List.getElem?_ofFn, List.length_take, List.length_ofFn]
      grind
  refine samplable_iff.2 (PSample.congr (ν := fun x => (randomSteps (step x) (fun _ => 0) (R.rounds x)).map
    fun table => R.output x ((List.ofFn table).take (R.rounds x))) ?_ fun x => ?_)
  · simp only [step]
    ptime [hR.query.call, hD.call, hR.output.call]
  · rw [Reduction.run, same x _ le_rfl, Law.map_map]

end LatticeGap
