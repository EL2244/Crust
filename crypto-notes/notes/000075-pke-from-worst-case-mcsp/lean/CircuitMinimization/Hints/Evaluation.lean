import CircuitMinimization.Hints.Evaluation.Instructions
import CircuitMinimization.Hints.Evaluation.Registers
import Foundations.Math.Growth

/-! # Circuits can be evaluated in square-root space

The paper cites this from Williams, Cook and Mertz, and Shalunov. Here it is proved, in the form that is needed. Cut a circuit with b² gates
into b blocks of b gates. The 2b bits that a block reads are functions of the bits that earlier blocks read, so a recursion of depth b
computes them. By the method of Cook and Mertz the whole recursion fits into two registers of 2b field elements. Its configurations are the
nodes of a branching program, whose size is 2^O(b log b). -/

noncomputable section
namespace CircuitMinimization
open Pke Filter Classical

namespace Evaluation
variable {α Cell : Type} [Bits α] {b k : ℕ} (decode : V k → Instruction Cell) (code : ℕ → α → V k) (memory : α → Cell → F2)

variable (b) in
/-- The cells that block number r reads, as they are after t blocks. The input contains the initial memory, and a code of k bits for each
instruction. -/
def operands (r t : ℕ) (x : α) (i : Fin b × Bool) : F2 :=
  run (fun m => decode (code m x)) (memory x) (t * b) ((decode (code (r * b + i.1) x)).2.1 i.2)

variable {code memory}

/-- Any test on a short string has a small branching program if the bits of the string do. -/
theorem hasProg_test {ν : Type} [Bits ν] [Faithful ν] [Fintype ν] {a : α → ν} {T : ℕ} (small : HasProgs a T) (test : ν → F2) :
    HasProg (fun x => test (a x)) (Fintype.card ν * (1 + len ν * (T + 1)) + 1) :=
  HasProg.cases (f := fun v _ => test v) small fun _ => (IsAffine.const _).hasProg

/-- The recursion on the number of blocks. Each step of the machine reads two blocks of instructions, or 2b cells of the initial memory. -/
theorem adds_operands [Finite Cell] (K : BinField k) (pos : 0 < b) (large : b * 2 + 2 ≤ 2 ^ k) (hcode : ∀ m, IsAffine (code m))
    (hmemory : IsAffine memory) (t : ℕ) : ∀ r, Adds K (((2 ^ k) ^ b) ^ 7) (operands b decode code memory r t) (((2 ^ k) ^ 3) ^ t) := by
  have field : 2 ^ k ≤ (2 ^ k) ^ b := Nat.le_self_pow pos.ne' _
  have four : 4 ≤ 2 ^ k := by omega
  have k_le : k ≤ (2 ^ k) ^ b := Nat.lt_two_pow_self.le.trans field
  have b_le : b ≤ (2 ^ k) ^ b := by omega
  have one : 1 ≤ ((2 ^ k) ^ b) ^ 7 := Nat.one_le_pow _ _ (by omega)
  induction t with
  | zero =>
    intro r
    have cells : HasProgs (fun x (i : Fin b × Bool) => memory x ((decode (code (r * b + i.1) x)).2.1 i.2)) _ := .pi fun i =>
      hasProgs_F2.2 (HasProg.cases (f := fun c x => memory x ((decode c).2.1 i.2)) (hcode (r * b + i.1)).hasProgs fun c =>
        ((IsAffine.apply _).comp hmemory).hasProg)
    have few : 2 ^ (b * 2) ≤ (2 ^ k) ^ b := by rw [pow_mul']; exact Nat.pow_le_pow_left four b
    refine Runs.idle.next (step := fun x (q : (Fin b × Bool → K) × (Fin b × Bool → K)) =>
      (q.1 + lift K (operands b decode code memory r 0 x), q.2)) fun q q' => ?_
    refine ((hasProg_test cells fun u => if (q.1 + lift K u, q.2) = q' then 1 else 0).mono ?_).congr fun x => ?_
    · simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ZMod.card, len_fun, len_F2]
      generalize (2 ^ k) ^ b = Y at field k_le b_le few ⊢
      monomial_bound (four.trans field)
    · unfold operands
      rw [Nat.zero_mul]
      congr
  | succ t ih =>
    intro r
    choose change effect using block_effect (Cell := Cell) (b := b)
    have blocks : IsAffine fun x => (fun j : Fin b => code (t * b + j) x, fun j : Fin b => code (r * b + j) x) :=
      .prodMk (.pi fun _ => hcode _) (.pi fun _ => hcode _)
    -- What block t adds to the cells that block r reads, as a function of what block t reads.
    let F (c : (Fin b → V k) × (Fin b → V k)) (u : Fin b × Bool → F2) (i : Fin b × Bool) : F2 :=
      change (fun j => decode (c.1 j)) u ((decode (c.2 i.1)).2.1 i.2)
    have added := (ih t).apply one (by simpa using large) fun test => (hasProg_test blocks.hasProgs fun c => test (F c)).mono (by
      simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ZMod.card, len_prod, len_fun, len_F2]
      generalize (2 ^ k) ^ b = Y at field k_le b_le ⊢
      monomial_bound (four.trans field))
    refine Runs.of_le one ((ih r).add one added) ?_ fun x q => congrArg (fun u => (q.1 + lift K u, q.2)) (funext fun i => ?_)
    · have steps : 0 < ((2 ^ k) ^ 3) ^ t := by positivity
      rw [pow_succ' (_ ^ 3)]
      generalize ((2 ^ k) ^ 3) ^ t = ℓ at steps ⊢
      generalize 2 ^ k = M at four ⊢
      monomial_bound four
    · rw [operands, Nat.succ_mul, effect (fun j => decode (code (t * b + j) x)) _ _ _ fun _ => rfl]
      rfl

/-- A universal branching program for circuits with b² gates, if k bits encode an instruction. -/
theorem universal_program {n b k v : ℕ} (pos : 0 < b) (large : b * 2 + 2 ≤ 2 ^ k) (codes : 16 * (n + 2 + b * b) ^ 3 ≤ 2 ^ k)
    (long : (b * b + 1) * k ≤ v) :
    ∃ Val : V v × V n → F2, HasProg Val (2 ^ (k * b * 20)) ∧ ∀ f, HasCirc f (b * b) → ∃ e, ∀ x, Val (e, x) = f x := by
  have four : 4 ≤ 2 ^ k := by omega
  obtain ⟨K⟩ := exists_binField (h := k) (Nat.pos_of_ne_zero fun zero => by simp [zero] at four)
  obtain ⟨encode, injective⟩ := exists_code (Instruction (Wire n (b * b))) (k := k) (le_trans (le_of_eq (by
    simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_sum, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      Fintype.card_bool]
    generalize n + 2 + b * b = w
    ring)) codes)
  have : Nonempty (Wire n (b * b)) := ⟨.inl (.inr 0)⟩
  obtain ⟨decode, inverse⟩ := injective.hasLeftInverse
  obtain ⟨place⟩ : Nonempty (Fin (b * b + 1) × Fin k ↪ Fin v) := Function.Embedding.nonempty_of_card_le (by simpa using long)
  let code (m : ℕ) (p : V v × V n) : V k := fun j => p.1 (place (⟨min m (b * b), by omega⟩, j))
  have machine := adds_operands decode (code := code) (memory := fun p => initial p.2) K pos large
    (fun m => .pi fun j => (IsAffine.apply _).comp IsAffine.id.fst)
    (.pi fun | .inl (.inl i) => (IsAffine.apply i).comp IsAffine.id.snd | .inl (.inr a) => .const a | .inr _ => .const (0 : F2)) b b
  refine ⟨fun p => operands b decode code (fun p => initial p.2) b b p (⟨0, pos⟩, true),
    ((Runs.hasProg machine 0 fun q => if q.1 (⟨0, pos⟩, true) = 0 then 0 else 1).mono ?_).congr fun p => ?_, fun f small => ?_⟩
  · simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, K.card, pow_mul]
    rw [pow_right_comm _ 3]
    replace four := four.trans (Nat.le_self_pow pos.ne' _)
    generalize (2 ^ k) ^ b = Y at four ⊢
    monomial_bound four
  · generalize operands b decode code (fun p => initial p.2) b b p = u
    rcases F2.eq_zero_or_one (u (⟨0, pos⟩, true)) with e | e <;> simp [lift, e]
  · obtain ⟨program, computes⟩ := program_of_circuit small
    refine ⟨Function.extend place (fun i => encode (program i.1) i.2) 0, fun x => ?_⟩
    have reads (m) (le : m ≤ b * b) : decode (code m (Function.extend place (fun i => encode (program i.1) i.2) 0, x)) = program m := by
      simp only [code, place.injective.extend_apply, min_eq_left le]
      exact inverse _
    simp only [operands]
    rw [reads _ (by omega), run_congr (p' := program) _ fun m lt => reads m lt.le]
    exact computes x

end Evaluation

/-- **Lemma 11.4.** One function Val of a short string e and a point, with a branching program of size 2^(s^0.55), specializes to every
circuit of size s. -/
theorem evaluation_in_small_space (c : ℕ) : ∀ᶠ s : ℕ in atTop, ∀ n ≤ s ^ c, ∃ Val : V (s ^ 2) × V n → F2,
    HasProg Val (2 ^ ⌊(s : ℝ) ^ (11 / 20 : ℝ)⌋₊) ∧ HasCirc Val (2 ^ ⌊(s : ℝ) ^ (11 / 20 : ℝ)⌋₊) ∧
      ∀ f : V n → F2, HasCirc f s → ∃ e, ∀ x, Val (e, x) = f x := by
  obtain ⟨b, b_up, b_low⟩ : ∃ b : ℕ → ℕ, UpExp b (51 / 100) ∧ LowExp b (51 / 100) :=
    ⟨_, upExp_floor_rpow (by norm_num), lowExp_floor_rpow (by norm_num)⟩
  obtain ⟨k, k_up, k_low⟩ : ∃ k : ℕ → ℕ, UpExp k (1 / 100) ∧ LowExp k (1 / 100) :=
    ⟨_, upExp_floor_rpow (by norm_num), lowExp_floor_rpow (by norm_num)⟩
  have space := lowExp_floor_rpow (β := 11 / 20) (by norm_num)
  have gates : ∀ᶠ s : ℕ in atTop, s < b s * b s := by growth
  have field : ∀ᶠ s : ℕ in atTop, b s * 2 + 2 ≤ 2 ^ k s := by growth
  have codes : ∀ᶠ s : ℕ in atTop, 16 * (s ^ c + 2 + b s * b s) ^ 3 ≤ 2 ^ k s := by growth
  have long : ∀ᶠ s : ℕ in atTop, (b s * b s + 1) * k s ≤ s ^ 2 := by growth
  have input : ∀ᶠ s : ℕ in atTop, s ^ 2 + s ^ c + 3 ≤ 2 ^ k s := by growth
  have total : ∀ᶠ s : ℕ in atTop, (k s * b s * 20 + 1) * 2 + k s ≤ ⌊(s : ℝ) ^ (11 / 20 : ℝ)⌋₊ := by growth
  filter_upwards [gates, field, codes, long, input, total] with s gates field codes long input total n short
  obtain ⟨Val, program, universal⟩ := Evaluation.universal_program (n := n) (Nat.pos_of_ne_zero fun zero => by simp [zero] at gates)
    field (le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)) codes) long
  refine ⟨Val, program.mono (Nat.pow_le_pow_right two_pos (by omega)), program.hasCirc.mono ?_, fun f small =>
    universal f (small.mono gates.le)⟩
  refine (mul_le_pow_add (pow_le_pow_mul ?_ 2) (le_trans ?_ input)).trans (Nat.pow_le_pow_right two_pos total)
  · exact Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _)
  · simpa using short

end CircuitMinimization
