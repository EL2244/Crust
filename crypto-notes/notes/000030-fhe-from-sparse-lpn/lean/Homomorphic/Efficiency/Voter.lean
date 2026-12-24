import Homomorphic.Background.Powers
import Homomorphic.Voting.Scheme
import Shared.Complexity.PolyTime.Circuit.Sized

/-!
# The circuit `W` has `O(R)` gates

The circuit is a binary counter. Its digit `l` changes at most once in `2 ^ l` inputs, so each digit is kept by a row of adders
that is half as long as the row before, and whose inputs are the carries of that row. The input is padded with ones,
to make the threshold a power of two.
-/

noncomputable section
namespace Homomorphic
open Complexity Cryptography Finset

/-- The number of ones among the first `i` inputs of row `l`, when the inputs of row 0 are `y`. -/
def count (y : ℕ → F2) (l i : ℕ) : ℕ := (∑ j ∈ range (2 ^ l * i), (y j).val) / 2 ^ l

theorem count_zero_succ (y : ℕ → F2) (i : ℕ) : count y 0 (i + 1) = count y 0 i + (y i).val := by simp [count, sum_range_succ]

theorem count_succ (y : ℕ → F2) (l i : ℕ) : count y (l + 1) i = count y l (2 * i) / 2 := by
  rw [count, count, pow_succ, mul_assoc, Nat.div_div_eq_div_mul]

theorem count_step (y : ℕ → F2) (l i : ℕ) : count y l (i + 1) = count y l i ∨ count y l (i + 1) = count y l i + 1 := by
  induction l generalizing i with
  | zero => have := (y i).val_lt; rw [count_zero_succ]; omega
  | succ l ih =>
    have := ih (2 * i)
    have := ih (2 * i + 1)
    rw [count_succ, count_succ, show 2 * (i + 1) = 2 * i + 1 + 1 by ring]
    omega

/-- There is a carry when the parity of the count goes from 1 to 0. -/
theorem carry {a b : ℕ} (step : b = a ∨ b = a + 1) : ((b / 2 : ℕ) : F2) = (a / 2 : ℕ) + a * (1 + b) := by
  rw [← ZMod.natCast_mod a 2, ← ZMod.natCast_mod b 2]
  obtain ⟨ha, hb, half⟩ | ⟨ha, hb, half⟩ | ⟨ha, half⟩ : a % 2 = 1 ∧ b % 2 = 0 ∧ b / 2 = a / 2 + 1 ∨
    a % 2 = 1 ∧ b % 2 = 1 ∧ b / 2 = a / 2 ∨ a % 2 = 0 ∧ b / 2 = a / 2 := by omega
  · rw [ha, hb, half]; simp
  · rw [ha, hb, half]; simp [CharTwo.add_self_eq_zero]
  · rw [ha, half]; simp

/-- The adders of the rows `0, …, p`, for `N` inputs. -/
abbrev Adder (p N : ℕ) : Type := Σ l : Fin (p + 1), Fin (N / 2 ^ l.val)

variable {ι : Type} {p N : ℕ}

/-- The wire that holds the parity of `count y l i`. -/
def parityWire (p N l i : ℕ) : ι ⊕ F2 ⊕ Adder p N :=
  if h : l < p + 1 ∧ i ≠ 0 ∧ i - 1 < N / 2 ^ l then .inr (.inr ⟨⟨l, h.1⟩, ⟨i - 1, h.2.2⟩⟩) else .inr (.inl 0)

/-- Each adder updates the parity of its row, by an input or by the carries of two adders of the row before. -/
def adders (p N : ℕ) (input : ℕ → ι ⊕ F2) : GateGraph ι Unit (Adder p N) (Fin 4) where
  op _ z := z 0 + z 1 * (1 + z 2) + z 2 * (1 + z 3)
  arg g j :=
    if j.val = 0 then parityWire p N g.1 g.2
    else if g.1.val ≠ 0 then parityWire p N (g.1 - 1) (2 * g.2 + (j - 1))
    else if j.val = 1 then (input g.2).elim (fun i => .inl i) fun b => .inr (.inl b) else .inr (.inl 0)
  out _ := parityWire p N p 2

theorem adders_computes (input : ℕ → ι ⊕ F2) (enough : 2 ≤ N / 2 ^ p) :
    (adders p N input).Computes (fun g => g.1 * N + g.2) fun x _ => count (fun j => (input j).elim x id) p 2 := by
  constructor
  · rintro ⟨⟨l, _⟩, i⟩ j ⟨l', i'⟩ reads
    have place {l i} (h : (parityWire p N l i : ι ⊕ _) = .inr (.inr ⟨l', i'⟩)) : l = l' ∧ i = i' + 1 := by
      unfold parityWire at h
      split_ifs at h <;> cases h
      exact ⟨rfl, by simp only; omega⟩
    have := i'.2.trans_le (Nat.div_le_self _ _)
    simp only [adders] at reads ⊢
    split_ifs at reads
    · obtain ⟨rfl, _⟩ := place reads; omega
    · obtain rfl : l = l' + 1 := by have := (place reads).1; omega
      rw [add_one_mul]; omega
    · cases h : input i <;> simp [h] at reads
    · cases reads
  intro x
  set y : ℕ → F2 := fun j => (input j).elim x id with hy
  let val (g : Adder p N) : F2 := count y g.1 (g.2 + 1)
  have wire {l i} (hl : l < p + 1) (hi : i ≤ N / 2 ^ l) : (parityWire p N l i).elim x (Sum.elim id val) = count y l i := by
    rcases i with _ | i
    exacts [by simp [parityWire, count], by rw [parityWire, dite_eq_left ⟨hl, i.succ_ne_zero, hi⟩]; rfl]
  refine ⟨val, fun ⟨⟨l, hl⟩, i, hi⟩ => ?_, fun _ => (wire p.lt_succ_self enough).symm⟩
  rcases l with _ | l
  · have : ((input i).elim (fun i => .inl i) fun b => .inr (.inl b) : ι ⊕ F2 ⊕ Adder p N).elim x (Sum.elim id val) = y i := by
      simp only [hy]; cases input i <;> rfl
    simp [adders, wire hl hi.le, this, val, count_zero_succ]
  · have inside : 2 * i + 2 ≤ N / 2 ^ l := by simp only [pow_succ, ← Nat.div_div_eq_div_mul] at hi; omega
    have row {j} (le : j ≤ 2) := wire (l := l) (i := 2 * i + j) (by omega) (by omega)
    have own := wire hl hi.le
    show (count y (l + 1) (i + 1) : F2) = _
    rw [count_succ, show 2 * (i + 1) = 2 * i + 1 + 1 by ring, carry (count_step y l _), carry (count_step y l _), ← count_succ, ← own]
    exact congrArg₂ (· + ·) (congrArg _ (congrArg₂ (fun a b => a * (1 + b)) (row zero_le_two).symm (row one_le_two).symm))
      (congrArg₂ (fun a b => a * (1 + b)) (row one_le_two).symm (row le_rfl).symm)

theorem card_adder_le (p N : ℕ) : Fintype.card (Adder p N) ≤ 2 * N := by
  simpa [Fin.sum_univ_eq_sum_range fun l => N / 2 ^ l, mul_comm] using Nat.geom_sum_le le_rfl N (p + 1)

/-- The `R` inputs, followed by so many ones that a majority brings the count to `P`. -/
def padded (R P j : ℕ) : (Σ _ : Fin R, Unit) ⊕ F2 :=
  if h : j < R then .inl ⟨⟨j, h⟩, ()⟩ else .inr (if j < R + (P - (R / 2 + 1)) then 1 else 0)

theorem count_padded {R : ℕ} (x : Str R) (small : R < 2 ^ p) :
    (count (fun j => (padded R (2 ^ p) j).elim (fun i => x i.1) id) p 2 : F2) = majority x := by
  have total : #{i | x i = 1} ≤ R := (card_le_univ _).trans_eq (Fintype.card_fin R)
  have sum : ∑ j ∈ range (2 ^ p * 2), ((padded R (2 ^ p) j).elim (fun i => x i.1) id).val =
      #{i | x i = 1} + (2 ^ p - (R / 2 + 1)) := by
    obtain ⟨rest, split⟩ : ∃ rest, 2 ^ p * 2 = R + (2 ^ p - (R / 2 + 1)) + rest := Nat.exists_eq_add_of_le (by omega)
    rw [split, sum_range_add, sum_range_add, sum_range, card_filter,
      sum_eq_zero (s := range rest) fun j _ => by simp [padded, add_assoc], add_zero]
    refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => ?_) ((sum_congr rfl (g := fun _ => 1) fun j mem => ?_).trans (by simp))
    · simp only [padded, dite_eq_left i.2, Sum.elim_inl]
      exact (by decide : ∀ b : F2, b.val = if b = 1 then 1 else 0) _
    · rw [padded, dite_eq_right (by omega), ite_eq_left (by simpa using mem)]; rfl
  simp only [count, sum, majority, Fintype.card_fin]
  split_ifs with more
  · rw [Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega), Nat.cast_one]
  · rw [Nat.div_eq_of_lt (by omega), Nat.cast_zero]

variable {α : Type} {e : α → Tree} {R : α → ℕ}

/-- An algorithm writes down a circuit of linear size for the majority. -/
theorem uCirc_majority (hR : PTime e R) : ∃ c, UCirc e (fun a (x : Str (R a)) => majority x) fun a => c * (R a + 1) := by
  obtain ⟨p, hp, hP, bounds⟩ : ∃ p : α → ℕ, PTime e p ∧ (PTime e fun a => 2 ^ p a) ∧ ∀ a, R a < 2 ^ p a ∧ 2 ^ p a ≤ 2 * (R a + 1) :=
    ⟨fun a => Nat.clog 2 (R a + 1), by ptime, by ptime,
      fun a => ⟨Nat.le_pow_clog one_lt_two _, (Nat.pow_clog_lt_mul one_lt_two (Nat.succ_pos _)).le⟩⟩
  have graph : UGateGraph e fun a => adders (p a) (2 * 2 ^ p a) (padded (R a) (2 ^ p a)) := by
    constructor <;> (try dsimp only [adders, parityWire, padded]) <;> ptime [PTime.div_pow]
  -- Each adder is replaced by a fixed circuit of `s` gates.
  obtain ⟨s, C, table⟩ := Gates.exists_table (Fin 4)
  refine ⟨8 * (s + 1), .of_graph (X := fun a => Str (R a)) (Y := fun _ => F2) (graph.expand (fun l => (C l).graph) none)
    (rk := fun a g => (g.1.1 * (2 * 2 ^ p a) + g.1.2) * (s + 1) + g.2.elim s Fin.val) (by ptime)
    (fun a => (adders_computes _ (by simp)).expand (fun l => table l ▸ (C l).computes_graph)
      (fun | none => s.lt_succ_self | some j => j.2.trans s.lt_succ_self) fun _ => rfl)
    (fun a => ?_) fun a x => funext fun _ => count_padded x (bounds a).1⟩
  rw [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, mul_right_comm]
  exact Nat.mul_le_mul_right _ ((card_adder_le _ _).trans (by have := (bounds a).2; omega))

/-- **The circuit `W`** has `O(R)` gates, and it can be written down in polynomial time. -/
theorem exists_voter (hR : PTime e R) : ∃ (c : ℕ) (w : α → ℕ) (W : ∀ a, Gates (Ballot (R a)) Unit (w a)),
    UGates e W ∧ ∀ a, w a ≤ c * (R a + 1) ∧ IsVoter (W a) := by
  obtain ⟨c, vote⟩ := uCirc_majority hR
  obtain ⟨s, -, lookup⟩ := PTime.uCirc (e := fun _ : Unit => .nil) (f := fun _ (y : (F2 × F2 → F2) × F2 × F2) => y.1 y.2)
    (by ptime) (by ptime) (by ptime)
  have first := vote.comp_proj (f := fun a (x : Ballot (R a) → F2) r => x (.inl (.inl r))) (by ptime)
  have second := vote.comp_proj (f := fun a (x : Ballot (R a) → F2) r => x (.inl (.inr r))) (by ptime)
  have table := UProj.uCirc (e := e) (s := fun _ => 0) (f := fun a (x : Ballot (R a) → F2) b => x (.inr b)) (by ptime)
  obtain ⟨w, W, time, spec⟩ := (lookup.pull (e' := e) (fun _ => ()) (.const _)).comp (table.prodMk (first.prodMk second))
  refine ⟨s () + 2 * c, w, fun a => (W a).rename Sigma.fst id, time.rename (φ := fun _ => Sigma.fst) PTree.self.snd.fst,
    fun a => ⟨(spec a).1.trans (by nlinarith [Nat.zero_le (s () * R a)]), fun x y g => ?_⟩⟩
  exact (congrFun (Gates.run_rename _ _ _ _) ()).trans (congrFun ((spec a).2 (ballot x y g)) ())

end Homomorphic
