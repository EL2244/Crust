import ConstantNoise.Background.Strings
import ConstantNoise.Decoding.Shuffle
import ConstantNoise.Definitions.Problems

/-!
# Checks on the two problems

We cannot prove the assumptions, but we can check that a program pays for the information that it uses. One that cannot afford
enough samples does not solve LPN, and one that cannot afford to look at half of the rows does not solve SD. For the paper's
parameters this gives lower bounds of about 2^24 and 2^18.
-/

noncomputable section
namespace ConstantNoise.Examples
open Complexity Finset
variable {n k w M T c d : ℕ} {stack : List ℕ} {m : Memory}

/-! ## LPN -/

/-- A sample is at most twice as likely as a uniform string. -/
theorem ex_lpnSample_le (s : Str k) {φ : Str k × F2 → ℝ} (nonneg : ∀ x, 0 ≤ φ x) :
    (lpnSample s).ex φ ≤ 2 * (unif _).ex φ := by
  simp only [lpnSample, Law.ex_map, Law.ex_bind, ex_unif_pair, ← Law.ex_const_mul]
  refine Law.ex_mono _ fun a => ?_
  rw [← ex_unif_comp (law_add_left (a ⬝ᵥ s)), ex_bernoulliBit (by norm_num) (by norm_num), ex_unif_F2]
  linarith [nonneg (a, a ⬝ᵥ s + 0), nonneg (a, a ⬝ᵥ s + 1)]

/-- So each sample that a program pays for at most doubles the chance of any output. -/
theorem samples_double {program : List (Instruction Unit)} {A : Strategy Unit} (h : Runs (sampleOracle k) program M stack m T A)
    (s : Str k) (E : Tape → Prop) (earlier : List Unit) :
    (A.run (fun _ _ => (lpnSample s).map tape) earlier).pr E ≤
      2 ^ (T / (k + 1)) * (A.run (fun _ _ => (unif (Str k × F2)).map tape) earlier).pr E := by
  induction h generalizing earlier with
  | halt => exact le_mul_of_one_le_left (Law.pr_nonneg _ _) (one_le_pow₀ one_le_two)
  | @step _ _ _ T i next _ _ _ ih =>
    have more (μ : Law Tape) : 2 ^ (T / (k + 1)) * μ.pr E ≤ 2 ^ ((i.cost (sampleOracle k) + T) / (k + 1)) * μ.pr E :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.div_le_div_right (by omega))) (Law.pr_nonneg _ _)
    cases i with
    | draw l =>
      refine le_trans ?_ (more _)
      simp only [Instruction.behaviour, Strategy.run, Law.pr_bind, ← Law.ex_const_mul]
      exact Law.ex_mono _ fun x => ih (tape x) earlier
    | query =>
      simp only [Instruction.behaviour, Strategy.run, Law.pr_bind, Instruction.cost, sampleOracle]
      refine (Law.ex_mono _ fun x => ih x _).trans ?_
      rw [Law.ex_const_mul, Nat.add_div_left _ (Nat.add_one_pos k), pow_succ, mul_assoc, Law.ex_map, Law.ex_map]
      exact mul_le_mul_of_nonneg_left (ex_lpnSample_le s fun _ => Law.pr_nonneg _ _) (by positivity)
    | _ => exact (ih 0 earlier).trans (more _)

/-- LPN is hard for a program that cannot afford `k` samples. -/
theorem lpn_is_hard_at_small_cost {cost : ℕ} (small : cost < (k + 1) * k) : ¬ LPNSolvable k cost M := by
  rintro ⟨A, ⟨program, T, le, runs⟩, success⟩
  have few : T / (k + 1) + 1 ≤ k := Nat.div_lt_of_lt_mul (by have := Nat.cast_le.1 le; omega)
  have guess (μ : Law Tape) : ((unif (Str k)).ex fun s => μ.pr (·.take k = s)) = 1 / 2 ^ k := by
    refine (Law.ex_comm ..).trans ((Law.ex_congr _ fun y => ?_).trans (μ.ex_const _))
    exact (Law.pr_congr _ fun _ => eq_comm).trans ((pr_unif_eq (y.take k)).trans (by simp))
  refine success.not_ge ((Law.ex_mono _ fun s => samples_double (runs 0) s _ []).trans ?_)
  rw [Law.ex_const_mul, guess, mul_one_div, div_le_div_iff₀ (by positivity) two_pos, one_mul, ← pow_succ]
  exact pow_le_pow_right₀ one_le_two few

/-! ## A program pays for what it reads -/

/-- `P` holds for every memory that agrees with `m` at certain `c` positions. -/
def Settled (m : Memory) (c : ℕ) (P : Memory → Prop) : Prop :=
  ∃ seen : Finset Position, seen.card ≤ c ∧ ∀ m' : Memory, (∀ p ∈ seen, m' p = m p) → P m'

section
variable {P P' : Memory → Prop}

theorem Settled.of_forall (h : ∀ m', P m') : Settled m c P := ⟨∅, Nat.zero_le _, fun m' _ => h m'⟩

theorem Settled.mono (h : Settled m c P) (le : c ≤ d) (imp : ∀ m', P m' → P' m') : Settled m d P' :=
  h.imp fun _ ⟨few, holds⟩ => ⟨few.trans le, fun m' same => imp m' (holds m' same)⟩

theorem Settled.and (h : Settled m c P) (h' : Settled m d P') : Settled m (c + d) fun m' => P m' ∧ P' m' := by
  classical
  obtain ⟨seen, few, holds⟩ := h
  obtain ⟨seen', few', holds'⟩ := h'
  exact ⟨seen ∪ seen', (card_union_le _ _).trans (by omega), fun m' same =>
    ⟨holds m' fun p hp => same p (by simp [hp]), holds' m' fun p hp => same p (by simp [hp])⟩⟩

end

theorem settled_read (p : Position) (l : ℕ) : Settled m l fun m' => ∀ i < l, m'.read p i = m.read p i := by
  classical
  exact ⟨(range l).image fun i => ⟨p.space, p.address, p.offset + i⟩, card_image_le.trans (card_range l).le,
    fun m' same i hi => congrArg (Option.getD · 0) (same _ (mem_image.2 ⟨i, mem_range.2 hi, rfl⟩))⟩

theorem settled_position (a : Operand) : Settled m a.cost fun m' => a.position m' = a.position m := by
  induction a with
  | fixed => exact .of_forall fun _ => rfl
  | computed space offset pointer l ih =>
    refine ((settled_read (pointer.position m) l).and ih).mono le_rfl fun m' ⟨bits, place⟩ => ?_
    have : (m'.read (pointer.position m)).take l = (m.read (pointer.position m)).take l := funext fun i => bits i i.2
    simp only [Operand.position, place, this]

/-- An instruction looks at no more than two positions for each unit of its cost. -/
theorem settled_instruction (i : Instruction Empty) (line : ℕ) : Settled m (2 * i.cost (Q := Empty) Empty.elim) fun m' =>
    i.nextLines m' line = i.nextLines m line ∧
      ∀ x p, m' p = m p → i.effect (Q := Empty) Empty.elim m' x p = i.effect (Q := Empty) Empty.elim m x p := by
  cases i with
  | compute f l target a b =>
    refine (((settled_position target).and ((settled_position a).and (settled_position b))).and
      ((settled_read (a.position m) l).and (settled_read (b.position m) l))).mono (by simp only [Instruction.cost]; omega)
      fun m' ⟨⟨sameTarget, sameA, sameB⟩, bitsA, bitsB⟩ => ⟨rfl, fun x p same => ?_⟩
    simp only [Instruction.effect, sameTarget, sameA, sameB, Memory.write, same]
    split
    · rw [bitsA _ (by omega), bitsB _ (by omega)]
    · rfl
  | draw l target =>
    exact (settled_position target).mono (by simp only [Instruction.cost]; omega) fun m' place =>
      ⟨rfl, fun x p same => by simp only [Instruction.effect, place, Memory.write, same]⟩
  | jumpIf bit =>
    exact ((settled_position bit).and (settled_read (bit.position m) 1)).mono (by simp only [Instruction.cost]; omega)
      fun m' ⟨place, bits⟩ => ⟨by simp only [Instruction.nextLines, place, bits 0 Nat.one_pos], fun _ _ => id⟩
  | query name => exact name.elim
  | release => exact .of_forall fun m' => ⟨rfl, fun x p same => by simp only [Instruction.effect, same]⟩
  | _ => exact .of_forall fun m' => ⟨rfl, fun _ _ => id⟩

/-- The output of a solver without an oracle. -/
abbrev result (A : Strategy Empty) : Law Tape := A.run (fun _ => Empty.elim) []

theorem result_behaviour (i : Instruction Empty) :
    ∃ μ : Law Tape, ∀ m next, result (i.behaviour Empty.elim m next) = μ.bind fun x => result (next x) := by
  cases i with
  | draw l => exact ⟨(unif (Str l)).map tape, fun _ _ => rfl⟩
  | query name => exact name.elim
  | _ => exact ⟨.pure 0, fun _ _ => rfl⟩

/-- Cut the input into parts, and let `A' j` be the behaviour after some change to the part `j`. Then the program notices
no more than `2 T` of these changes. -/
theorem few_parts_matter {ι : Type} [Fintype ι] {program : List (Instruction Empty)} {A : Strategy Empty} (part : Position → ι)
    (E : ι → Tape → Prop) (h : Runs Empty.elim program M stack m T A) (S : Finset ι) (A' : ι → Strategy Empty)
    (changed : ∀ j ∈ S, ∃ (m' : Memory) (T' : ℕ), (∀ p, ¬ (p.space = 0 ∧ part p = j) → m' p = m p) ∧
      Runs Empty.elim program M stack m' T' (A' j)) :
    ∑ j ∈ S, (result (A' j)).pr (E j) ≤ ∑ j, (result A).pr (E j) + 2 * T := by
  classical
  induction h generalizing S A' with
  | @halt m T =>
    have same (j) (mem : j ∈ S) : A' j = .output (m.read outputArray) := by
      obtain ⟨m', T', agree, runs⟩ := changed j mem
      generalize A' j = B at runs
      cases runs
      exact congrArg _ (funext fun _ => congrArg (Option.getD · 0) (agree _ (by simp [outputArray])))
    rw [sum_congr rfl fun j mem => by rw [same j mem]]
    exact le_add_of_le_of_nonneg (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ => Law.pr_nonneg _ _) (by positivity)
  | @step line stack m T i next _ text _ ih =>
    obtain ⟨seen, few, settled⟩ := settled_instruction (m := m) i line
    obtain ⟨μ, unfolds⟩ := result_behaviour i
    -- A change that this instruction does not see is still a change to one part afterwards.
    have unseen (j) (mem : j ∈ S \ seen.image part) : ∃ next' : Tape → Strategy Empty,
        result (A' j) = μ.bind (fun x => result (next' x)) ∧ ∀ x, ∃ (m' : Memory) (T' : ℕ),
          (∀ p, ¬ (p.space = 0 ∧ part p = j) → m' p = i.effect (Q := Empty) Empty.elim m x p) ∧
            Runs Empty.elim program M (i.nextLines m line ++ stack) m' T' (next' x) := by
      obtain ⟨m', T', agree, runs⟩ := changed j (mem_sdiff.1 mem).1
      obtain ⟨lines, effect⟩ := settled m' fun p hp => agree p fun e => (mem_sdiff.1 mem).2 (mem_image.2 ⟨p, hp, e.2⟩)
      generalize A' j = B at runs
      cases runs with
      | step _ text' rest =>
        obtain rfl := Option.some.inj (text.symm.trans text')
        exact ⟨_, unfolds _ _, fun x => ⟨_, _, fun p hp => effect x p (agree p hp), lines ▸ rest x⟩⟩
    have : Nonempty (Strategy Empty) := ⟨.output 0⟩
    choose! next' unfolds' later using unseen
    have most : ∑ j ∈ S \ seen.image part, (result (A' j)).pr (E j) ≤
        ∑ j, (result (i.behaviour Empty.elim m next)).pr (E j) + 2 * T := by
      rw [sum_congr rfl fun j mem => by rw [unfolds' j mem], unfolds]
      simp only [Law.pr_bind, ← Law.ex_sum]
      rw [← μ.ex_const (2 * T), ← Law.ex_add]
      exact Law.ex_mono _ fun x => ih x _ (next' · x) fun j mem => later j mem x
    have rest : ∑ j ∈ S ∩ seen.image part, (result (A' j)).pr (E j) ≤ (2 * i.cost (Q := Empty) Empty.elim : ℕ) := by
      refine (sum_le_sum fun _ _ => Law.pr_le_one _ _).trans ?_
      rw [sum_const, nsmul_eq_mul, mul_one, Nat.cast_le]
      exact (card_le_card inter_subset_right).trans (card_image_le.trans few)
    rw [← sum_inter_add_sum_sdiff S (seen.image part)]
    push_cast at rest ⊢
    linarith

/-! ## SD -/

/-- Bit `p` of an instance belongs to the row `p / k`. -/
theorem tape_update_row [NeZero n] (H : Fin n → Str k) (s v : Str k) {i : Fin n} {p : ℕ} (other : Fin.ofNat n (p / k) ≠ i) :
    tape (Function.update H i v, s) p = tape (H, s) p := by
  simp only [tape_prod, bitLength_array, bitLength_F2, mul_one]
  split
  · let q : Fin (n * k) := ⟨p, ‹_›⟩
    have place : p = q.divNat * bitLength (Str k) + q.modNat := by
      rw [bitLength_array, bitLength_F2, mul_one]; exact (Nat.div_add_mod' p k).symm
    have short : (q.modNat : ℕ) < bitLength (Str k) := by rw [bitLength_array, bitLength_F2, mul_one]; exact q.modNat.2
    have row : Fin.ofNat n (p / k) = q.divNat := Fin.ext (Nat.mod_eq_of_lt q.divNat.2)
    rw [place, tape_array _ _ short, tape_array _ _ short, Function.update_of_ne (row ▸ other)]
  · rfl

/-- An instance is a uniform matrix and a uniform syndrome, except in any one of the hidden rows. -/
theorem ex_instance {x : Finset (Fin n)} {i : Fin n} (mem : i ∈ x) (φ : (Fin n → Str k) × Str k → ℝ) :
    ((unif (Fin n → Str k)).ex fun H => φ (H, syndrome x H)) = (unif (Fin n → Str k)).ex fun H => (unif (Str k)).ex fun s =>
      φ (Function.update H i (-syndrome (x.erase i) H + s), s) := by
  rw [← ex_unif_comp (law_update (K := fun _ => Str k) i), ex_unif_pair]
  refine Law.ex_congr _ fun H => ?_
  rw [← ex_unif_comp (law_add_left (-syndrome (x.erase i) H))]
  refine Law.ex_congr _ fun s => congrArg φ (Prod.ext rfl ?_)
  dsimp only
  rw [syndrome, ← add_sum_erase _ _ mem, sum_congr rfl fun j hj => Function.update_of_ne (ne_of_mem_erase hj) _ _]
  simp only [Function.update_self, syndrome]
  abel

/-- SD is hard for a program that cannot afford to look at half of the rows. -/
theorem sd_is_hard_at_small_cost {cost : ℕ} (pos : 0 < w) (small : 2 * (w + 2 * cost) ≤ n) : ¬ SDSolvable n k w cost M := by
  classical
  rintro ⟨A, ⟨program, T, le, runs⟩, success⟩
  have : NeZero n := ⟨by omega⟩
  let marked (y : Tape) : Finset (Fin n) := univ.filter fun i => y i = 1
  let finds (i : Fin n) (input) : ℝ := (result (A input)).pr fun y => (marked y).card = w ∧ i ∈ marked y
  -- Even if a row is changed so as to stand out as much as possible, the solver seldom marks it.
  choose best isBest using fun H s i => Finite.exists_max fun v : Str k => finds i (Function.update H i v, s)
  have seldom (H s) : ∑ i, finds i (Function.update H i (best H s i), s) ≤ w + 2 * T := by
    refine (few_parts_matter (fun p => Fin.ofNat n (p.offset / k)) _ (runs (H, s)) univ _ fun i _ =>
      ⟨_, _, fun p other => ?_, runs _⟩).trans (add_le_add ?_ le_rfl)
    · refine ite_congr rfl (fun here => congrArg some ?_) fun _ => rfl
      exact tape_update_row H s _ fun e => other ⟨here.1, e⟩
    · rw [← Law.ex_card_filter]
      refine Law.ex_le_const _ fun y => Nat.cast_le.2 ?_
      by_cases size : (marked y).card = w <;> simp [size]
  -- The solver has to mark the first of the hidden rows, which is a uniform row.
  obtain ⟨x, -, rfl⟩ := (le_card_iff_exists_subset_card (s := (univ : Finset (Fin n))) (n := w)).1 (by simp; omega)
  obtain ⟨first, mem⟩ := card_pos.1 pos
  let chance (i : Fin n) : ℝ := (unif _).ex fun H => (unif _).ex fun s => finds i (Function.update H i (best H s i), s)
  refine success.not_ge (le_trans (b := (unif (Equiv.Perm (Fin n))).ex fun π => chance (π first)) ?_ ?_)
  · rw [Law.ex_comm, Decoding.uniformSet_eq_image, ex_law]
    refine Law.ex_mono _ fun π => le_trans (b := (unif _).ex fun H => finds (π first) (H, syndrome (x.image π) H)) ?_ ?_
    · refine Law.ex_mono _ fun H => Law.pr_mono _ fun y right => ?_
      rw [show marked y = x.image π from Finset.ext fun i => by simp only [marked, mem_filter, mem_univ, true_and, right]]
      exact ⟨card_image_of_injective _ π.injective, mem_image_of_mem _ mem⟩
    · rw [ex_instance (mem_image_of_mem π mem) (finds (π first))]
      exact Law.ex_mono _ fun H => Law.ex_mono _ fun s => isBest H s _ _
  · have total : ∑ i, chance i ≤ x.card + 2 * T := by
      simp only [chance, ← Law.ex_sum]
      exact Law.ex_le_const _ fun H => Law.ex_le_const _ (seldom H)
    have enough : (2 * (x.card + 2 * T) : ℝ) ≤ n := by have := Nat.cast_le.1 le; exact_mod_cast (by omega)
    rw [ex_unif_comp (law_perm_apply first), ex_unif, Fintype.card_fin, div_le_iff₀ (Nat.cast_pos.2 (NeZero.pos n))]
    linarith

end ConstantNoise.Examples
