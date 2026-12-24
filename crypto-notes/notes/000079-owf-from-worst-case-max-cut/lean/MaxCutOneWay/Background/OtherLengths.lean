import MaxCutOneWay.Background.Spelling
import MerklePuzzles.Cost.Calls
import MerklePuzzles.Cost.Noticeable
import MerklePuzzles.Models.Programs
import Shared.Complexity.WordRAM.Fast.Subroutine
import Shared.Probability.Triangular

/-!
# Calling a program at another length

A reduction at the length `N` can run a given program at a length that it computes, or even guesses. It simulates the
program with a clock. The length of the program's words then varies, so the reduction draws long random words and
shortens them.
-/

noncomputable section
namespace MaxCutOneWay
open MerklePuzzles MerklePuzzles.Programs Filter
open Complexity.WordRAM (Machine)

/-- A uniform number below `R` is uniform modulo any divisor of `R`. -/
theorem law_ofNat_of_dvd {m R : ℕ} [NeZero m] [NeZero R] (dvd : m ∣ R) :
    (law fun v : Fin R => Fin.ofNat m v) = unif (Fin m) := by
  obtain ⟨k, rfl⟩ : ∃ k, R = k * m := dvd.imp fun _ eq => eq.trans (mul_comm ..)
  have : NeZero k := ⟨left_ne_zero_of_mul (NeZero.ne (k * m))⟩
  exact (law_equiv finProdFinEquiv.symm fun p : Fin k × Fin m => p.2).trans ((law_snd fun v : Fin m => v).trans law_id)

theorem ofList_cells_eq_bitAt {X : Type} [Written X] (x : X) (i : ℕ) :
    ofList (cells x) i = (bitAt (wires x) i).toNat := by
  rw [ofList_cells, Words.ofBits, bitAt]
  split_ifs <;> rfl

/-- What the machine prints in `t` steps on the input `x`, if its random words are the numbers `r`, shortened. -/
def printed (M : Machine) (x : List ℕ) {t : ℕ} (r : Fin t → ℕ) : List ℕ :=
  (M.program.run (M.wordLength x) x (List.ofFn fun j => r j % 2 ^ M.wordLength x) t).output

theorem law_printed (M : Machine) (x : List ℕ) (t : ℕ) {R : ℕ} [NeZero R] (multiple : 2 ^ M.wordLength x ∣ R) :
    (law fun r : Fin t → Fin R => printed M x fun j => r j) = M.program.outputLaw (M.wordLength x) x t := by
  rw [Complexity.WordRAM.Program.outputLaw, ← law_comp (law_pi_unif (K := fun _ => Fin R)
    (K' := fun _ => Fin (2 ^ M.wordLength x)) fun _ : Fin t => law_ofNat_of_dvd multiple)]
  rfl

variable [Scale] {Z V : ℕ → Type} [∀ N, Stored (Z N)] [∀ N, Stored (V N)] {a : ℝ}

/-- Finitely many lengths do not matter. -/
theorem samples_of_eventually_eq [Model] {f g : ∀ N, Z N → Law (V N)} (h : Samples a f)
    (eq : ∀ᶠ N in atTop, ∀ z, f N z = g N z) : Samples a g := by
  obtain ⟨N₀, eq⟩ := eventually_atTop.1 eq
  obtain ⟨r, sampler, ε, param, grows, fast, small, close⟩ := h.sampler
  refine ⟨⟨r, sampler, fun N => if N₀ ≤ N then ε N else 1, param, grows, fast,
    small.of_eventually_le ((eventually_ge_atTop N₀).mono fun _ large => (ite_eq_left large).le), fun N z => ?_⟩, h.input⟩
  dsimp only
  split_ifs with large
  exacts [eq N large z ▸ close N z, close_one _ _]

/-- One computable number is a multiple of the number of the machine's words, on all inputs of scale at most `t`. -/
theorem exists_multiple_of_words [Model] (M : Machine) (t : ℕ → ℕ) [param : Param t] :
    ∃ R : ℕ → ℕ, Param R ∧ (∀ N, NeZero (R N)) ∧
      ∀ N x, Complexity.WordRAM.scale x ≤ t N → 2 ^ M.wordLength x ∣ R N := by
  obtain ⟨_, next⟩ : Poly fun N => t N + 1 := Param.poly
  obtain ⟨h, _, _, grows, enough⟩ := exists_two_pow_ge _ next
  have := Param.pow (m := fun _ => 2) (k := h) grows.poly
  refine ⟨fun N => (2 ^ h N * 2) ^ (M.factor + 1), inferInstance, fun N => ⟨by positivity⟩, fun N x le => ?_⟩
  have bits : (Complexity.WordRAM.scale x).log2 ≤ h N := by
    rw [Nat.log2_eq_log_two, ← Nat.pow_le_pow_iff_right one_lt_two]
    exact (Nat.pow_log_le_add_one 2 _).trans ((Nat.succ_le_succ le).trans (enough N))
  exact (pow_dvd_pow 2 (Nat.mul_le_mul_left _ (Nat.succ_le_succ bits))).trans
    (dvd_of_eq (pow_mul' 2 (M.factor + 1) (h N + 1)))

/-! ## The simulation -/

attribute [local instance] programs
variable (sized : Sized Z a) (t : ℕ → ℕ) [param : Param t] [clock : Grows t a]
include sized

/-- What a program computes from the layout of its input is fast in the model of programs. -/
theorem fast_of_timed {F : Routine} (timed : Timed a F) : Fast a fun N (z : Z N) (i : Fin (t N)) => F N (word z) i := by
  obtain ⟨m, w, zero⟩ := sized.width
  have reads : Limit m a := RunsAsProgram.limit w.runs w.grows
  have writes : Limit t a := RunsAsProgram.limit param.runs clock
  have runs : RunsAsProgram a fun N x => Words.take (t N) (F N (Words.take (m N) x)) :=
    ⟨(RunsAsProgram.copy writes).timed.comp (timed.comp (RunsAsProgram.copy reads).timed), _, reads.add writes, fun N =>
      ⟨fun x y same => by rw [take_congr (m := m N) fun i lt => same i (by omega)], fun _ _ le => ite_eq_right (by omega)⟩⟩
  exact ⟨sized, .infer, _, runs, fun N z => by rw [Words.take_eq_self (zero N z), word_array]⟩

section
variable {input : ∀ N, Z N → List ℕ} (length : Local fun N z => (input N z).length)
  (entries : Local fun N (p : Z N × ℕ) => ofList (input N p.1) p.2)
include length entries

/-- A program can write down a list whose length and entries are easy to compute. -/
theorem exists_timed_list : ∃ list : ℕ → Words → List ℕ,
    Timed a list ∧ (∀ N x, (list N x).length ≤ t N) ∧ ∀ N z, list N (word z) = (input N z).take (t N) := by
  have limit : Limit t a := RunsAsProgram.limit param.runs clock
  have array : Local fun N z (i : Fin (t N)) => ofList (input N z) i.val := by locality
  obtain ⟨L, counts, count⟩ := (length.fast sized (.infer clock.nonneg)).routine
  obtain ⟨E, reads, read⟩ := (array.fast sized .infer).routine
  have cut : Timed a fun N (p : ℕ × Words) => List.ofFn fun i : Fin (min p.1 (t N)) => p.2 i := by
    obtain ⟨T, grows, le, size⟩ :=
      ((limit.withInput.map fun q : (ℕ × Words) × ℕ => min q.1.1 q.2).mono clock.nonneg).covering clock
    have short (p : Length × ℕ × Words) : min p.2.1 (t p.1.N) ≤ T p.1.N := (min_le_right ..).trans (le _)
    exact ⟨T, grows, Complexity.WordRAM.Fast.ofFn size (size.lam (by fast) short) short⟩
  refine ⟨_, cut.comp (((RunsAsProgram.timed counts).map fun x => x 0).pair (RunsAsProgram.timed reads)),
    fun N x => List.length_ofFn.trans_le (min_le_right ..), fun N z => ?_⟩
  have size : L N (word z) 0 = (input N z).length := congrFun (count N z) 0
  refine List.ext_getElem (by simp [size, min_comm]) fun i _ lt => ?_
  obtain ⟨early, inside⟩ := lt_min_iff.1 (lt.trans_eq List.length_take)
  simp only [List.getElem_ofFn, read, word_array _ (ofList (input N z))]
  simp [Words.take, ofList, early, inside]

/-- Run a machine for `t` steps, with given numbers as its random words. -/
theorem fast_machine (M : Machine) {stream : ∀ N, Z N → Fin (t N) → ℕ} (given : Local stream) :
    Fast a fun N z (i : Fin (t N)) => ofList (printed M ((input N z).take (t N)) (stream N z)) i := by
  have limit : Limit t a := RunsAsProgram.limit param.runs clock
  obtain ⟨list, reading, short, same⟩ := exists_timed_list sized t length entries
  obtain ⟨S, draws, drawn⟩ := (given.fast sized .infer).routine
  -- Find the length of the machine's words, shorten the numbers, and run it.
  have modulus : Timed a fun N x => 2 ^ M.wordLength (list N x) :=
    let ⟨T, grows, le, fast⟩ := reading.covering clock
    ⟨T, grows, M.fast_modulus fast fun _ => (short ..).trans (le _)⟩
  have shorten : Timed a fun N (p : Words × ℕ) => List.ofFn fun j : Fin (t N) => p.1 j % p.2 :=
    ((Timed.toList limit).comp (.take limit (fun _ (p : Words × ℕ) j => p.1 j % p.2) (.instant (by fast)))).congr
      fun N p => by simp [toList, Words.take]
  have words := shorten.comp ((RunsAsProgram.timed draws).pair modulus)
  have output : Timed a fun N x => printed M (list N x) fun j : Fin (t N) => S N x j :=
    let ⟨T, grows, le, fast⟩ := (reading.pair (words.pair (limit.timed.ignoreInput.mono clock.nonneg))).covering clock
    ⟨T, grows, M.fast_output fast.fst (fun _ => (short ..).trans (le _)) fast.snd.fst fast.snd.snd fun _ => le _⟩
  refine (fast_of_timed sized t ((Timed.ofList limit).comp output)).of_eq fun N z => ?_
  have entry (j : Fin (t N)) : S N (word z) j = stream N z j := by
    rw [drawn]
    exact (congrArg _ (by rw [zero_mul, zero_add]; rfl)).trans (word_entry (stream N z) j 0)
  rw [List.take_of_length_le (l := printed ..) (M.program.length_output_le ..)]
  simp only [same, entry]

/-- Run a randomized machine for `t` steps. -/
theorem samples_machine (M : Machine) (small : ∀ᶠ N in atTop, ∀ z, Complexity.WordRAM.scale (input N z) ≤ t N) :
    Samples a fun N z => (M.program.outputLaw (M.wordLength (input N z)) (input N z) (t N)).map
      fun output (i : Fin (t N)) => ofList output i := by
  have := clock.nonneg
  obtain ⟨R, _, _, multiple⟩ := exists_multiple_of_words M t
  have drawing : Samples a fun N (_ : Z N) => unif (Fin (t N) → Fin (R N)) := .unif
  have running := fast_machine (sized.prod drawing.output) t (input := fun N p => input N p.1)
    (by locality) (by locality) M (stream := fun _ p j => (p.2 j).val) (by locality)
  refine samples_of_eventually_eq (drawing.map (g := fun N z r (i : Fin (t N)) =>
    ofList (printed M ((input N z).take (t N)) fun j => r j) i) running) (small.mono fun N small z => ?_)
  rw [List.take_of_length_le ((Complexity.WordRAM.length_le_scale _).trans (small z)),
    ← law_printed M _ _ (multiple N _ (small z))]
  rfl

end

/-- **A reduction can call a program at the length `len`,** if it can write the argument and has the time. The answer is
padded to `t` bits. -/
theorem samples_at_length {n : ℕ → ℕ} {X Y : ℕ → Type} [∀ m, Written (X m)] [∀ m, Written (Y m)]
    {A : ∀ m, X m → Law (Y m)} {T : ℕ → ℝ} (program : InTime n A T) (len : ∀ N, Z N → ℕ) (arg : ∀ N z, X (len N z))
    (hlen : Local len) (words : Local fun N z => n (len N z)) (spells : Spells arg)
    (large : ∀ m, ∀ᶠ N in atTop, ∀ z, m ≤ len N z)
    (small : ∀ᶠ N in atTop, ∀ z,
      len N z ≤ t N ∧ n (len N z) ≤ t N ∧ Written.length (X (len N z)) + 2 ≤ t N ∧ T (len N z) ≤ t N) :
    Samples a fun N z => (A (len N z) (arg N z)).map fun y (i : Fin (t N)) => bitAt (wires y) i := by
  obtain ⟨M, runs⟩ := program
  obtain ⟨m, runs⟩ := eventually_atTop.1 runs
  obtain ⟨_, _⟩ := spells
  -- The program gets its length and its scale, followed by the bits of the argument.
  let input N z := len N z :: n (len N z) :: cells (arg N z)
  have length : Local fun N z => (input N z).length :=
    .formula (fun N z => Written.length (X (len N z)) + 2) fun N z => by simp [input]
  have entries : Local fun N (p : Z N × ℕ) => ofList (input N p.1) p.2 :=
    .formula (fun N p => if p.2 = 0 then len N p.1 else if p.2 = 1 then n (len N p.1)
      else (bitAt (wires (arg N p.1)) (p.2 - 2)).toNat)
      fun | _, (_, 0) | _, (_, 1) => rfl | N, (z, i + 2) => (ofList_cells_eq_bitAt (arg N z) i).symm
  have simulated := samples_machine sized t length entries M <| small.mono fun N small z => by
    obtain ⟨_, _, _, -⟩ := small z
    refine Complexity.WordRAM.scale_le_iff.2 ⟨by simpa [input], ?_⟩
    simp only [input, List.forall_mem_cons, cells, List.forall_mem_map]
    exact ⟨‹_›, ‹_›, fun b _ => by have := b.toNat_le; omega⟩
  refine samples_of_eventually_eq (simulated.step fun _ _ output i => decide (output i = 1)) ?_
  filter_upwards [large m, small] with N large small z
  rw [((runs _ (large z) (arg N z)).mono (Nat.floor_le_of_le (small z).2.2.2)).2]
  exact Law.ext' fun φ => by simp [ofList_cells_eq_bitAt]

end MaxCutOneWay
