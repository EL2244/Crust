import SizeDepth.Completeness
import SizeDepth.Depth
import SizeDepth.LowerBound
import SizeDepth.RAM.Speedup
import SizeDepth.RAM.Textbook
import Shared.Complexity.Boolean.Counting
import Shared.Complexity.Boolean.Formula
import Shared.Complexity.WordRAM.PolyTime

/-!
# Tests of the definitions

The hypotheses of the theorems can be met, and depth, the machines and QBF mean what they should. Four more tests are elsewhere.
* QBF is not too hard, since it is complete for PSPACE (`qbf_pspace_complete`).
* The lower bounds do not come from checking the form of the input, since they hold for every language that is right on closed
  formulas (`AgreesWithQBF.not_mem_DTIME`, `AgreesWithQBF.not_decides`).
* Alternating machines are not too strong, since what they accept in time `T` reduces to QBF in time `T · polylog T`
  (`reduces_to_qbf`).
* The paper's RAMs are not too weak, since they simulate the word RAM of the textbooks step for step (`exists_ram_simulating`).
-/

namespace SizeDepth

open Complexity Shared

/-- Theorems 1.2 and 10.3 (a) apply to the time bounds `n ^ k + 2`. -/
theorem constructible_polynomial (k : ℕ) {T : ℕ → ℕ} (long : ∀ n, n ≤ T n) : ConstructibleIn (fun n => n ^ k + 2) T :=
  constructibleIn_of_btime (by polytime) long

/-- Words of logarithmic length, with one input bit in a cell, meet the hypotheses of Theorem 10.3 (b). -/
theorem ordinary_words {b : ℕ} (pos : 0 < b) :
    let w (n : ℕ) := b * n.log2 + b
    RAM.InputFits w (fun _ => 1) ∧ ExponentAtMost w 0 ∧ ∀ g ∈ [w, fun _ => 1], ConstructibleIn g fun n => n := by
  refine ⟨fun n => ?_, exponentAtMost_logarithm b, ?_⟩
  · have wide : n.log2 + 1 ≤ b * n.log2 + b := Nat.le_mul_of_pos_left (n.log2 + 1) pos
    have := Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right Nat.two_pos wide)
    dsimp only
    omega
  · simp only [List.forall_mem_cons]
    exact ⟨constructible_logarithm b, InTime.const _, nofun⟩

/-! ## Circuits and formulas -/

/-- A chain of `n` gates computes the AND of `n` bits. -/
theorem inSize_and (n : ℕ) : InSize .binary (fun x : Fin n → Bool => (List.finRange n).all x) n := by
  have (l : List (Fin n)) : InSizeDepth .binary (fun x : Fin n → Bool => l.all x) l.length l.length := by
    induction l with
    | nil => exact .const true
    | cons i l ih => exact ((InSizeDepth.op (· && ·) (.input (s := 0) i) ih).mono (by simp) le_rfl).congr (by simp)
  simpa using (this (List.finRange n)).size

/-- Depth is not free. Some function of `n` bits needs formulas of depth `n - log n - 1`. -/
theorem exists_deep_function {n : ℕ} (large : 8 ≤ n) : ∃ f : (Fin n → Bool) → Bool,
    ∀ F : DeMorganFormula (Fin n), F.eval = f → 2 ^ n / (2 * n) < 2 ^ F.depth := by
  obtain ⟨f, hard⟩ := exists_hard_function (ι := Fin n) (by simpa)
  refine ⟨f, fun F eval => lt_of_not_ge fun le => hard ?_⟩
  exact (InFormula.inSizeDepth ⟨F, F.size_le_two_pow_depth, le_rfl, eval⟩).size.mono (by simpa)

/-- Theorem 1.1 for the depth of circuits, the longest path of gates. -/
theorem circuit_depth : ∃ C : ℝ, ∀ (n t : ℕ) (f : (Fin n → Bool) → Bool), 2 ≤ t → InSize .binary f t →
    ∃ d : ℕ, InDepth f d ∧ d ≤ C * (t : ℝ) ^ (3 / 4 : ℝ) * Real.logb 2 t ^ 2 := by
  obtain ⟨C, shallow⟩ := size_to_depth
  refine ⟨C + 1, fun n t f two h => ?_⟩
  obtain ⟨F, eval, depth⟩ := shallow n t f two h
  refine ⟨F.depth + 1, ⟨_, InFormula.inSizeDepth ⟨F, le_rfl, le_rfl, eval⟩⟩, ?_⟩
  have two : (2 : ℝ) ≤ t := mod_cast two
  have log : 1 ≤ Real.logb 2 t := (Real.le_logb_iff_rpow_le one_lt_two (by linarith)).2 (by simpa using two)
  have := one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by linarith : (1 : ℝ) ≤ t) (by norm_num : (0 : ℝ) ≤ 3 / 4))
    (one_le_pow₀ log (n := 2))
  push_cast
  linarith

/-! ## Machines -/

/-- `HaltsWithin` counts steps: whatever `t` choices are made, a halting state is reached along the way. -/
theorem AlternatingMachine.haltsWithin_iff (Z : AlternatingMachine) (x : List Bool) (c : Z.Config) (t : ℕ) :
    Z.HaltsWithin x c t ↔ ∀ choices : List Bool, choices.length = t → ∃ path, path <+: choices ∧
      (Z.kind (path.foldl (Z.step x) c).state = .accepting ∨ Z.kind (path.foldl (Z.step x) c).state = .rejecting) := by
  constructor
  · intro h
    induction h with
    | halted h => exact fun _ _ => ⟨[], List.nil_prefix, h⟩
    | step _ ih =>
      rintro (_ | ⟨b, rest⟩) length
      · cases length
      obtain ⟨path, pre, halts⟩ := ih b rest (by simpa using length)
      exact ⟨b :: path, by simpa, halts⟩
  · induction t generalizing c with
    | zero =>
      intro h
      obtain ⟨path, pre, halts⟩ := h [] rfl
      obtain rfl := List.prefix_nil.1 pre
      exact .halted halts
    | succ t ih =>
      intro h
      by_cases now : Z.kind c.state = .accepting ∨ Z.kind c.state = .rejecting
      · exact .halted now
      refine .step fun b => ih _ fun rest length => ?_
      obtain ⟨_ | ⟨b', path⟩, pre, halts⟩ := h (b :: rest) (by simpa)
      · exact absurd halts now
      obtain ⟨rfl, pre'⟩ := List.cons_prefix_cons.1 pre
      exact ⟨path, pre', halts⟩

/-- What the library's calculus computes in polynomial space, a machine computes in polynomial space. -/
theorem InPolySpace.of_spaceFun {α : Type} [Coded α] {β : α → Type} [∀ a, Coded (β a)] {f : ∀ a, β a} (h : SpaceFun enc f) :
    InPolySpace f := by
  have strings : SpaceFun (fun a : α => enc (encode a)) fun a => encode (f a) :=
    (h.pull id (PTime.of_encode (f := fun a : α => a) PTree.self)).map (fun _ b => encode b) PTime.var.encode
  obtain ⟨t, b, hb, ev⟩ := strings
  obtain ⟨M, c, -, space⟩ := t.exists_machine
  obtain ⟨k, le⟩ := (PBound.const c).mul (hb.pull (e' := (enc : α → Tree)) id PTime.self.encode)
  exact ⟨M, k, fun a => (space _ _ _ (ev a)).imp_right (·.mono (by simpa only [codeLength_eq, id] using le a))⟩

open Classical in
/-- The processor that reads cell 1 and tells whether all its bits but the last form a string in `L`. -/
noncomputable def oneStep (L : Lang) : RAM where
  start w _ _ := wordOf w 0
  readAddress _ := wordOf _ 1
  next {w} _ d := wordOf w (decide (((List.range (w - 1)).map fun i => d.val.val.testBit (w - 1 - i)) ∈ L)).toNat
  writeAddress _ := wordOf _ 0
  writeData _ := wordOf _ 0

/-- With words of `n + 1` bits, a uniform RAM decides any language of PSPACE in constant time. For QBF this is the last remark of
the paper: Theorem 10.3 (b) fails without the bound on the word length. -/
theorem long_words {L : Lang} (h : L ∈ PSPACE) :
    let w (n : ℕ) := n + 1
    (oneStep L).IsUniform ∧ RAM.InputFits w w ∧ (ConstructibleIn w fun n => n) ∧ (oneStep L).Decides w w L fun _ => 0 := by
  classical
  refine ⟨.of_spaceFun ?_, fun n => ⟨Nat.succ_pos n, le_rfl, ?_⟩, constructibleIn_of_btime (by polytime) fun _ => le_rfl,
    1, fun x t late => ?_⟩
  · let A := Σ w : ℕ, Word w × Word w × Binary ℕ × Binary ℕ
    have hw : PTime (enc : A → Tree) fun a => a.1 := by ptime
    have hd : BTime (enc : A → Tree) fun a => a.2.2.1.val.val := show PTime (enc : A → Tree) fun a => a.2.2.1 by ptime
    have bits : PTime (enc : A → Tree) fun a => (List.range (a.1 - 1)).map fun i => a.2.2.1.val.val.testBit (a.1 - 1 - i) := by
      polytime
    have word (n : ℕ) : PTime (ext (enc : A → Tree) fun _ => Bool) fun p => wordOf p.1.1 n := ptime_wordOf hw.weaken (.const n)
    exact SpaceFun.map (spaceDec_mem h bits).decide
      (fun a b => (wordOf a.1 0, wordOf a.1 1, wordOf a.1 b.toNat, wordOf a.1 0, wordOf a.1 0))
      ((word 0).pair ((word 1).pair ((ptime_wordOf hw.weaken (by polytime)).pair ((word 0).pair (word 0)))))
  · exact (Nat.le_succ n).trans (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt (Nat.one_lt_two_pow n.succ_ne_zero)))
  · have two : 1 < 2 ^ (x.length + 1) := Nat.one_lt_two_pow x.length.succ_ne_zero
    have apart : wordOf (x.length + 1) 1 ≠ wordOf (x.length + 1) 0 := fun eq => by
      simpa [val_wordOf, Nat.mod_eq_of_lt two] using congrArg (·.val.val) eq
    have kept (t) : ((oneStep L).run (x.length + 1) (x.length + 1) x t).2 (wordOf _ 1) =
        RAM.initialMemory (x.length + 1) (x.length + 1) x (wordOf _ 1) := by
      induction t with
      | zero => rfl
      | succ t ih => exact (Function.update_of_ne apart ..).trans ih
    have read : ((List.range x.length).map fun i =>
        (RAM.initialMemory (x.length + 1) (x.length + 1) x (wordOf _ 1)).val.val.testBit (x.length - i)) = x := by
      refine List.ext_getElem (by simp) fun i _ lt => ?_
      have digits := (RAM.leading_bits (fun i => x.getD i false) (le_refl (x.length + 1))).2 (x.length - i) (by omega)
      simp only [List.getElem_map, List.getElem_range, RAM.initialMemory, val_wordOf_of_lt two, Fin.val_ofNat,
        Nat.testBit_mod_two_pow, Nat.zero_mul, Nat.zero_add, digits]
      simp [show x.length - (x.length - i) = i by omega, show x.length - i < x.length + 1 by omega, lt, lt.le, Nat.lt_succ_iff]
    obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    have state : ((oneStep L).run (x.length + 1) (x.length + 1) x (t + 1)).1 = wordOf _ (decide (x ∈ L)).toNat := by
      rw [← kept t] at read
      exact congrArg (fun y => wordOf _ (decide (y ∈ L)).toNat) read
    rw [state, val_wordOf_of_lt ((Bool.toNat_le _).trans_lt two)]
    by_cases mem : x ∈ L <;> simp [mem]

/-- The theorem of Chandra, Kozen and Stockmeyer: alternating polynomial time is polynomial space. So alternating machines are
neither too strong nor too weak. -/
theorem alternating_polynomial_time (L : Lang) : (∃ k : ℕ, L ∈ ATIME fun n => n ^ k) ↔ L ∈ PSPACE := by
  constructor
  · rintro ⟨k, hL⟩
    have larger : BigO (fun n : ℕ => n ^ k) (power (k + 1 : ℕ)) := ⟨1, fun n => by
      rw [power_natCast, Nat.one_mul]
      rcases n.eq_zero_or_pos with rfl | pos
      · cases k <;> simp
      · exact (Nat.pow_le_pow_right pos k.le_succ).trans (Nat.le_succ _)⟩
    obtain ⟨f, reduces, M, c, out⟩ := AgreesWithQBF.reduces (b := (k + 2 : ℕ)) (fun _ _ => .rfl)
      (ATIME_subset_of_bigO larger hL) (by simp) (by simp)
    simp only [power_natCast] at out
    have quick : PTime enc f := TuringMachine.ptime_of_outputs .self
      (((PBound.const c).mul (PTime.self.length.pbound.pow (k + 2))).add (.const c)) out
    exact KarpReduces.mem_PSPACE ⟨f, quick.polyTime, fun x => (reduces x).symm⟩ qbf_pspace_complete.1
  · intro h
    obtain ⟨uniform, fits, ⟨M, c, easy⟩, d, decides⟩ := long_words h
    obtain ⟨a, speedup⟩ := ram_speedup _ uniform
    have length : ConstructibleIn (fun n => n + 1) fun n => n + ⌈((2 : ℕ) : ℝ) ^ (3 / 4 : ℝ)⌉₊ :=
      constructibleIn_of_btime (by polytime) fun _ => Nat.le_add_right ..
    refine ⟨a + 1, ATIME_subset_of_bigO ?_ (speedup _ _ (fun _ => 2) L fits (fun _ => le_rfl) ?_
      ⟨d, fun x t late => decides x t (le_trans (Nat.add_le_add_right (Nat.zero_le _) d) late)⟩)⟩
    · have power : BigO (fun n : ℕ => (n + 2) ^ (a + 1)) fun n => n ^ (a + 1) := ⟨_, fun n => add_two_pow_le n _⟩
      refine ((BigO.of_le fun n => Nat.le_self_pow a.succ_ne_zero n).add power).mono_left fun n =>
        Nat.add_le_add_left (Nat.ceil_le.2 ?_) n
      have root : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ n + 2 :=
        ((Real.rpow_le_self_of_one_le one_le_two (by norm_num)).trans (le_add_of_nonneg_left n.cast_nonneg))
      push_cast
      rw [Real.logb_self_eq_one one_lt_two, add_assoc, one_add_one_eq_two, pow_succ']
      gcongr
    · simp only [List.forall_mem_cons]
      exact ⟨length, length, InTime.const _, nofun⟩

open WordRAM in
/-- The word RAM runs a Turing machine until it halts, at a polylogarithmic cost for each step. -/
theorem fast_of_outputs {α : Type} [Stored α] {T : α → ℕ} {M : TuringMachine} {x y : α → List Bool} (hx : Fast T x)
    (reads : ∀ a, (x a).length ≤ T a) (h : ∀ a, M.Outputs (x a) (y a) (T a)) : Fast T y := by
  have core {α : Type} [Stored α] {T : α → ℕ} {x : α → List Bool}
      (hx : Fast (fun _ => 0) fun a => ((x a).length, fun i : ℕ => (x a)[i]?)) (reads : ∀ a, (x a).length ≤ T a)
      (halts : ∀ a, (M.run (x a) (T a)).state = none) : Fast T fun a => M.run (x a) (T a) := by
    have tapes : Fast T fun _ (_ : Fin M.tapes) (_ : ℤ) => (none : Option Bool) := .blank fun _ => isBlank_none.const.const
    have heads : Fast T fun _ (_ : Fin M.tapes) => (0 : ℤ) := .lamConst fun _ => .const 0
    have start : Fast T fun a => M.run (x a) 0 :=
      ((Fast.const M.start).some.pair ((Fast.const 1).pair (tapes.pair (heads.pair (Fast.nil (β := fun _ => Bool)))))).same
    have small : Small T fun a (s : ℕ × M.Config) => s.1 ≤ T a ∧ s.2 = M.run (x a) s.1 := by
      refine (Fast.const (T := T) M.states).small 2 ?_
      rintro a B two time (fits : M.states ≤ B) ⟨i, _⟩ ⟨hi : i ≤ _, rfl : _ = M.run _ i⟩
      obtain ⟨position, heads⟩ := turing_heads_le M (x a) i
      have := reads a
      have : 2 * B ≤ B ^ 2 := by nlinarith
      have bit (b : Bool) : Fits (B ^ 2) b := b.toNat_le.trans (by omega)
      exact ⟨show i ≤ _ by omega, fits_option.2 fun q _ => show q.val ≤ _ by omega, position.trans (by omega),
        fun _ _ => fits_option.2 fun b _ => bit b,
        fun k => show Scalar.toNat ((M.run (x a) i).head k) ≤ _ by have := heads k; rw [toNat_int]; omega, fun b _ => bit b⟩
    have state : Fast (fun _ => 0) fun p : {p : Σ _ : α, ℕ × M.Config // p.2.1 ≤ T p.1 ∧ p.2.2 = M.run (x p.1) p.2.1} =>
        p.1.2.2.state := by
      have parts : Fast (fun _ => 0) fun p : {p : Σ _ : α, ℕ × M.Config // p.2.1 ≤ T p.1 ∧ p.2.2 = M.run (x p.1) p.2.1} =>
        let c := p.1.2.2; (c.state, c.inputHead, c.tape, c.head, c.output.reverse) := Fast.same (f := fun p => p.1.2.2) (by fast)
      exact parts.fst
    obtain ⟨f, hf, last⟩ := Fast.while (T := T) (fun a (s : ℕ × M.Config) => s.1 ≤ T a ∧ s.2 = M.run (x a) s.1)
      (fun _ s => ¬s.2.state = none) (fun a s _ _ => (s.1 + 1, M.step (x a) s.2)) (fun _ _ => 0) (fun a s => T a - s.1)
      ((Fast.const 0).pair start) small (FastDec.eqOption state none).not (.pair (by fast) (.turingStep (by fast) (by fast)))
      (fun _ => ⟨Nat.zero_le _, rfl⟩) .self fun a s inv live => by
        have : s.1 ≠ T a := fun eq => live (by rw [inv.2, eq, halts])
        have := inv.1
        exact ⟨⟨by dsimp only; omega, congrArg (M.step (x a)) inv.2⟩, by dsimp only; omega⟩
    exact hf.snd.congr fun a =>
      (TuringMachine.run_of_halted ((last a).1.2 ▸ not_not.1 (last a).2) (last a).1.1).trans (last a).1.2.symm
  have run : Fast T fun a => M.run (x a) (T a) := (hx.index reads).given
    (core (Fast.known fun a => ((x a).length, fun i : ℕ => (x a)[i]?)) (fun _ => reads _) fun _ => (h _).1)
  have parts : Fast T fun a => let c := M.run (x a) (T a); (c.state, c.inputHead, c.tape, c.head, c.output.reverse) := run.same
  have out : Fast T fun a => (y a).reverse := parts.snd.snd.snd.snd.congr fun a => congrArg _ (h a).2.symm
  exact (out.reverse fun a => by simpa using (h a).length_le).congr (by simp)

open Classical WordRAM in
/-- The word RAM of `OrdinaryWordRAMLowerBound` keeps up with Turing machines: time `n ^ a` on tapes is time `n ^ b` on the RAM,
for every `b > a`. -/
theorem ordinary_word_ram_decides {L : Lang} {a b : ℝ} (h : L ∈ DTIME (power a)) (ha : 1 ≤ a) (lt : a < b) :
    ∃ (p : WordRAM.Program) (d c : ℕ), ∀ x : List Bool,
      p.Outputs (d * x.length.log2 + d) (x.map Bool.toNat) [] [if x ∈ L then 1 else 0] (c * power b x.length + c) := by
  obtain ⟨N, c, outputs⟩ := h
  let T (n : ℕ) := (c + 1) * power a n + (c + 1)
  let bits (l : List ℕ) := l.map fun n => decide (n = 1)
  have reads (n : ℕ) : n ≤ T n := (le_power ha n).trans ((Nat.le_mul_of_pos_left _ c.succ_pos).trans (Nat.le_add_right ..))
  have input : Fast (fun l : List ℕ => T l.length) bits := .map .self (by fast) fun _ => reads _
  have run (l : List ℕ) : N.Outputs (bits l) [decide (bits l ∈ L)] (T l.length) :=
    (outputs _).mono (by simp only [bits, T, List.length_map]; nlinarith)
  have whole : Fast (fun l : List ℕ => T l.length) fun l => [decide (bits l ∈ L)].map fun b => b.toNat :=
    .map (fast_of_outputs input (fun l => (List.length_map _).trans_le (reads _)) run) (by fast) fun l => (run l).length_le
  have poly (n : ℕ) : T n ≤ (n + 2) ^ (⌈a⌉₊ + (c + 2)) := by
    have : power a n ≤ (n + 2) ^ ⌈a⌉₊ := ((power_le_power (by linarith) (Nat.le_ceil a) n).trans_eq (power_natCast ..)).trans
      (Nat.pow_le_pow_left (Nat.le_add_right ..) _)
    have : 2 * (c + 1) ≤ (n + 2) ^ (c + 2) :=
      le_trans (by have := c.succ.lt_two_pow_self; rw [pow_succ]; omega) (Nat.pow_le_pow_left (Nat.le_add_left 2 n) _)
    have : 1 ≤ (n + 2) ^ ⌈a⌉₊ := Nat.one_le_pow _ _ (by omega)
    rw [pow_add]
    simp only [T]
    nlinarith
  obtain ⟨M, k, hM⟩ := Fast.exists_machine (input := fun l => l) whole (fun _ => reads _)
    (fun l => by simpa using (run l).length_le)
    ⟨_, fun l => (poly _).trans (Nat.pow_le_pow_left (Nat.add_le_add_right (length_le_scale l) 2) _)⟩
  have time : ExponentAtMost (fun n => (T n + 1) * (Nat.log 2 (n + 2) + 1) ^ k) a :=
    (((((exponentAtMost_power (by linarith)).const_mul _).add_const (by linarith) _).add_const (by linarith) 1).mul_small
      (((ExponentAtMost.id.add_const zero_le_one 2).log.add_const le_rfl 1).pow_small k))
  obtain ⟨C, le⟩ := time.bigO_power lt
  refine ⟨M.program, M.factor + 1, C, fun x => ?_⟩
  have same : bits (x.map Bool.toNat) = x := by
    simp only [bits, List.map_map]
    exact (List.map_congr_left fun b _ => by cases b <;> rfl).trans (List.map_id x)
  have out := hM (x.map Bool.toNat)
  rw [same, Machine.Outputs, Machine.wordLength, scale_bits, Nat.mul_add_one, List.length_map] at out
  have out := out.mono (le_trans (by rw [Nat.log2_eq_log_two]) (le x.length))
  by_cases mem : x ∈ L <;> simpa [mem] using out
/-- So does a uniform RAM that meets all the hypotheses of Theorem 10.3 (b). -/
theorem short_words {L : Lang} {a b : ℝ} (h : L ∈ DTIME (power a)) (ha : 1 ≤ a) (lt : a < b) :
    ∃ (R : RAM) (w : ℕ → ℕ), R.IsUniform ∧ RAM.InputFits w (fun _ => 1) ∧ ExponentAtMost w 0 ∧
      (∀ g ∈ [w, fun _ => 1], ConstructibleIn g fun n => n) ∧ R.Decides w (fun _ => 1) L (power b) := by
  obtain ⟨p, d, C, decides⟩ := ordinary_word_ram_decides h ha lt
  obtain ⟨R, c, one, uniform, simulates⟩ := exists_ram_simulating p
  have short := exponentAtMost_logarithm d
  refine ⟨R, fun n => c * (d * n.log2 + d + (n.log2 + c)), uniform, fun n => ?_, ?_, ?_, C, fun x t late => ?_⟩
  · have wide : n.log2 + 1 ≤ c * (d * n.log2 + d + (n.log2 + c)) := le_trans (by omega) (Nat.le_mul_of_pos_left _ one)
    have := Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right Nat.two_pos wide)
    dsimp only
    omega
  · simp only [Nat.log2_eq_log_two] at short ⊢
    exact (short.add (ExponentAtMost.id.log.add_const le_rfl c)).const_mul c
  · simp only [List.forall_mem_cons]
    exact ⟨(constructible_logarithm d).longer short c, InTime.const _, nofun⟩
  · rw [simulates _ x _ t ((decides x).mono late)]
    split <;> simp [*]

/-- The input `11011` in cells of three bits, with two input bits in a cell: cells 0 to 4 hold `000`, `110`, `010`, `100` and `000`. -/
theorem initialMemory_example :
    ([0, 1, 2, 3, 4].map fun a => (RAM.initialMemory 3 2 [true, true, false, true, true] (wordOf 3 a)).val.val) = [0, 6, 2, 4, 0] := by
  decide

/-! ## QBF -/

/-- The order of the quantifiers matters: `∀ a ∃ b, a ≠ b` is true, and `∃ b ∀ a, a ≠ b` is false. -/
theorem qbf_example :
    let differ : ProofSystems.CNF (Binary ℕ) := [[(⟨0⟩, true), (⟨1⟩, true)], [(⟨0⟩, false), (⟨1⟩, false)]]
    encode (([(true, ⟨0⟩), (false, ⟨1⟩)], differ) : QuantifiedFormula) ∈ QBF ∧
      encode (([(false, ⟨1⟩), (true, ⟨0⟩)], differ) : QuantifiedFormula) ∉ QBF := by
  simp [encode_mem_QBF, QuantifiedFormula.IsClosed, QuantifiedFormula.Holds, ProofSystems.CNF.Holds, ProofSystems.Clause.Holds,
    exists_or]

/-- The lower bound does not come from the test that no variable is quantified twice. It also holds if this is allowed. -/
theorem repeated_quantifiers {ε : ℝ} (pos : 0 < ε) (small : ε < 1 / 3) :
    encode '' {Φ : QuantifiedFormula | (∀ C ∈ Φ.2, ∀ l ∈ C, l.1 ∈ Φ.1.map Prod.snd) ∧
      QuantifiedFormula.Holds Φ.2 Φ.1 fun _ => false} ∉ DTIME (power (4 / 3 - ε)) :=
  AgreesWithQBF.not_mem_DTIME (fun Φ closed => encode_injective.mem_set_image.trans <|
    (and_congr_left' (iff_of_true closed.2 closed)).trans (encode_mem_QBF Φ).symm) pos small

/-- The length of a formula as it is usually counted: its clauses, and the binary digits of all occurrences of variables. -/
def QuantifiedFormula.length (Φ : QuantifiedFormula) : ℕ :=
  (Φ.1.map fun q => q.2.val.log2 + 1).sum + (Φ.2.map fun C => (C.map fun l => l.1.val.log2 + 1).sum + 1).sum

/-- The code of a formula is neither succinct nor padded, so the exponent 4/3 refers to the usual length. -/
theorem codeLength_formula (Φ : QuantifiedFormula) : Φ.length ≤ codeLength Φ ∧ codeLength Φ ≤ 10 * Φ.length + 3 := by
  have pair {α β : Type} [Coded α] [Coded β] (p : α × β) : (enc p).size = (enc p.1).size + (enc p.2).size + 1 := rfl
  have list {α : Type} [Coded α] (w : α → ℕ) (c : ℕ) (h : ∀ a, w a ≤ (enc a).size ∧ (enc a).size < c * w a) (l : List α) :
      (l.map w).sum < (enc l).size ∧ (enc l).size ≤ c * (l.map w).sum + 1 := by
    induction l with
    | nil => exact ⟨Nat.one_pos, Nat.le_add_left ..⟩
    | cons a l ih => have := h a; rw [size_enc_cons, List.map_cons, List.sum_cons, mul_add]; omega
  have bit : ∀ b : Bool, 1 ≤ (enc b).size ∧ (enc b).size < 4 * 1 := by rintro (_ | _) <;> exact ⟨by decide, by decide⟩
  have name (v : Binary ℕ) : v.val.log2 + 1 < (enc v).size ∧ (enc v).size ≤ 4 * (v.val.log2 + 1) + 1 := by
    have := list _ 4 bit ((List.range (v.val.log2 + 1)).map v.val.testBit)
    rwa [show (List.map _ _).sum = v.val.log2 + 1 by simp [Function.comp_def]] at this
  have quantifiers := list (fun q : Bool × Binary ℕ => q.2.val.log2 + 1) 10
    (fun q => by have := bit q.1; have := name q.2; simp only [pair q]; omega) Φ.1
  have clause := list (fun l : Binary ℕ × Bool => l.1.val.log2 + 1) 10
    fun l => by have := bit l.2; have := name l.1; simp only [pair l]; omega
  have matrix := list (fun C : List (Binary ℕ × Bool) => (C.map fun l => l.1.val.log2 + 1).sum + 1) 10
    (fun C => by have := clause C; omega) Φ.2
  have total {a b c d : ℕ} (h : b < a ∧ a ≤ 10 * b + 1) (h' : d < c ∧ c ≤ 10 * d + 1) :
      b + d ≤ a + c + 1 ∧ a + c + 1 ≤ 10 * (b + d) + 3 := by omega
  rw [codeLength_eq_size]
  exact total quantifiers matrix

end SizeDepth
