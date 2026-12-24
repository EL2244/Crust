import MaxCutOneWay.Background.Strings
import MerklePuzzles.Models.BothModels
import Shared.Complexity.WordRAM.Fast.Turing

/-!
# Circuits and programs simulate Turing machines

Whatever a Turing machine computes in polynomial time has circuits of polynomial size and a program of polynomial time.
The shared library has both simulations, and this file restates them in the calculus of costs. So a reduction can
evaluate an efficient function, and an attacker in probabilistic polynomial time is one of our programs.
-/

noncomputable section
namespace MaxCutOneWay
open MerklePuzzles Complexity Cryptography Filter

/-! ## Two normal forms -/

/-- The machine can be given the plain string, in place of its code. -/
theorem exists_machine_on_bits {F : ∀ n, BitString n → BitString n} (h : Efficient F) :
    ∃ (M : TuringMachine) (c : ℕ), ∀ n x, M.Outputs (List.ofFn x) (List.ofFn (F n x)) ((n + 2) ^ c) := by
  let G (l : List Bool) : BitString l.length := F l.length fun i => l.getD i false
  have value : PTime enc G := h.call PTime.self.length (by ptime)
  obtain ⟨M, c, outputs⟩ := polyTime_iff_outputs.1 (PTime.ofFn (f := G) PTime.self.length value.unlam).polyTime
  refine ⟨M, c, fun n x => ?_⟩
  generalize bits : List.ofFn x = l
  obtain rfl : n = l.length := by rw [← bits, List.length_ofFn]
  obtain rfl : x = fun i => l.getD i.val false := funext fun i => by simpa using congrArg (·.getD i.val false) bits
  exact outputs l

/-- An algorithm in probabilistic polynomial time is an efficient function of one string of `n ^ c` bits, which consists
of its input and then coins. -/
theorem exists_efficient_of_ppt {A : ∀ n, Str n → Law (Str n)} (h : PPT A) :
    ∃ (c : ℕ) (F : ∀ m, Str m → Str m), Efficient F ∧
      ∀ᶠ n in atTop, ∀ x, A n x = law fun (coins : BitString (n ^ c)) (i : Fin n) =>
        orZero (F (n ^ c) fun j => if j.val < n then orZero x j else F2.ofBool (coins j)) i := by
  obtain ⟨r, g, hr, hg, same⟩ := PSample.common (Z := fun n _ => Str n) (f := A) (ppt_iff.1 h) (by ptime)
  obtain ⟨c, long⟩ := (polyBounded_of_pbound (PTime.self.addNat hr).pbound).exists_le_pow
  -- The function finds `n` as a root of the length of its argument.
  let G (n m : ℕ) (z : Str m) : Str m := fun i => orZero (g n (fun j => orZero z j) fun j => orZero z (n + j)) i
  have run : Efficient fun n => Function.uncurry (g n) := by efficient
  have tosses : PTime enc fun m : ℕ => r ((c + 1).nthRoot m) := hr.pull _ (PTime.self.nthRoot _)
  refine ⟨c + 1, fun m => G ((c + 1).nthRoot m) m, by dsimp only [G]; efficient [run.call₂],
    (eventually_ge_atTop 2).mono fun n two x => ?_⟩
  -- The `r n` coins that it uses are at distinct places, so they are uniform.
  have fits : n + r n ≤ n ^ (c + 1) := (long n two).trans (Nat.pow_le_pow_right (by omega) c.le_succ)
  let place (j : Fin (r n)) : Fin (n ^ (c + 1)) := ⟨n + j, by omega⟩
  have distinct : Function.Injective place := fun _ _ eq => Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))
  have uniform : (law fun (coins : BitString (n ^ (c + 1))) j => F2.ofBool (coins (place j))) = unif (Str (r n)) :=
    (law_comp (law_coordinates distinct) fun (coins : BitString (r n)) j => F2.ofBool (coins j)).trans
      (Circuits.law_coins _)
  rw [same, ← law_comp uniform]
  refine law_congr fun coins => funext fun i => ?_
  dsimp only
  rw [Nat.nthRoot_pow c.add_one_ne_zero, orZero_of_lt _ (by omega)]
  refine .trans (congrFun (congrArg₂ (g n) (funext fun j => ?_) (funext fun j => ?_)) i) (orZero_fin _ i).symm
  · rw [orZero_of_lt _ (by omega), ite_eq_left j.2, orZero_fin]
  · rw [orZero_of_lt _ (place j).2, ite_eq_right (Nat.le_add_right ..).not_gt]

/-! ## The simulations -/

variable [Scale] {a : ℝ} {m : ℕ → ℕ}

open Programs in
/-- A program simulates the machine. Like a circuit of the model, it finds its input at the even places of an array. -/
theorem runsAsProgram_of_machine {F : ∀ n, BitString n → BitString n} {M : TuringMachine} {c : ℕ}
    (outputs : ∀ n x, M.Outputs (List.ofFn x) (List.ofFn (F n x)) ((n + 2) ^ c)) (hm : Limit m a)
    (clock : Grows (fun N => (m N + 2) ^ c) a) :
    RunsAsProgram a fun N x => Words.ofBits (F (m N) fun i => (x (2 * i)).testBit 0) := by
  have := hm.grows
  obtain ⟨T, grows, le, length⟩ := ((hm.timed.ignoreInput (α := Words)).mono hm.grows.nonneg).covering
    (m := fun N => m N + (m N + 2) ^ c) .infer
  have reads (N : ℕ) : m N ≤ T N := (Nat.le_add_right ..).trans (le N)
  have input : WordRAM.Fast (fun p : Length × Words => T p.1.N)
      fun p => List.ofFn fun i : Fin (m p.1.N) => (p.2 (2 * i)).testBit 0 :=
    WordRAM.Fast.ofFn length (WordRAM.Fast.lam length (by fast) fun _ => reads _) fun _ => reads _
  have run := WordRAM.Fast.turing input ((length.addNat (.const 2)).powConst c)
    (fun _ => List.length_ofFn.trans_le (reads _)) (fun _ => (Nat.le_add_left ..).trans (le _)) fun _ => outputs _ _
  have output : Programs.Timed a fun N (x : Words) =>
      (List.ofFn (F (m N) fun i => (x (2 * i)).testBit 0)).map Bool.toNat :=
    ⟨T, grows, run.map (φ := fun _ b => b.toNat) (by fast) fun _ => List.length_ofFn.trans_le (reads _)⟩
  have asArray {n : ℕ} (s : BitString n) : ofList (((List.ofFn s).map Bool.toNat).take n) = Words.ofBits s :=
    funext fun i => by by_cases lt : i < n <;> simp [ofList, Words.ofBits, lt]
  refine ⟨((Programs.Timed.ofList hm).comp output).congr fun _ _ => asArray _, _, hm.add hm,
    fun N => ⟨fun x y same => ?_, fun x i le => dite_eq_right (by omega)⟩⟩
  exact congrArg (fun s => Words.ofBits (F (m N) s)) (funext fun i => by rw [same _ (by omega)])

attribute [local instance] circuitsAndPrograms

theorem fast_of_efficient_bits {F : ∀ n, BitString n → BitString n} (h : Efficient F) [param : Param m]
    (grows : Grows m a) : ∃ c ≥ (1 : ℝ), Fast (c * a) fun N => F (m N) := by
  -- The machine takes time `n ^ c`, and the circuit has size `n ^ d`.
  obtain ⟨M, c, outputs⟩ := exists_machine_on_bits h
  obtain ⟨s, ⟨d, small⟩, circuit⟩ := h.polySize
  refine ⟨1 + c + d, by linarith [c.cast_nonneg (α := ℝ), d.cast_nonneg (α := ℝ)], ?_⟩
  have nonneg := grows.nonneg
  have := mul_nonneg c.cast_nonneg nonneg
  have := mul_nonneg d.cast_nonneg nonneg
  have shifted : Grows (fun N => m N + 2) a := .infer
  have clock : Grows (fun N => (m N + 2) ^ c) ((1 + c + d) * a) := (shifted.pow c).mono
  have size : Grows (fun N => s (m N)) ((1 + c + d) * a) :=
    ((Grows.add (hf := grows.pow d) (hg := .const d)).mono).of_le fun _ => small _
  have length : Grows m ((1 + c + d) * a) := grows.mono
  have asCircuit := Circuits.HasCircuits.of_hasCirc (r := fun _ => 0) (g := fun N p => F (m N) p.1) length size
    fun _ => (circuit _).comp_proj IsProj.id.fst
  have asProgram := runsAsProgram_of_machine outputs (Programs.RunsAsProgram.limit param.runs.2 length) clock
  have run : Fast ((1 + c + d) * a) fun N (p : BitString (m N) × BitString 0) => F (m N) p.1 := by
    refine ⟨.infer, .infer, fun N x => Words.ofBits (F (m N) fun i => (x (2 * i)).testBit 0), ⟨asCircuit, asProgram⟩,
      fun N ⟨x, coins⟩ => ?_⟩
    rw [word_withCoins, word_bitString]
    simp [Words.withCoins, Circuits.testBit_ofBits, -Nat.testBit_zero]
  exact run.call fun _ x => (x, fun _ => false)

variable (m) in
/-- **An efficient function has a polynomial cost in both models.** -/
theorem fast_of_efficient {F : ∀ n, Str n → Str n} (h : Efficient F) [Param m] (grows : Grows m a) :
    ∃ c ≥ (1 : ℝ), Fast (c * a) fun N => F (m N) := by
  have onBits : Efficient fun n (x : BitString n) i => F2.toBool (F n (fun j => F2.ofBool (x j)) i) :=
    have : PTime (ext enc BitString) fun p => F p.1 fun j => F2.ofBool (p.2 j) := h.call (by ptime) (by ptime)
    efficient_iff.2 (PTime.lam (by ptime) this.unlam.f2ToBool)
  obtain ⟨c, one, run⟩ := fast_of_efficient_bits onBits grows
  have : a ≤ c * a := le_mul_of_one_le_left grows.nonneg one
  have converted := (run.call fun N (x : Str (m N)) i => F2.toBool (x i)).step fun _ _ y i => F2.ofBool (y i)
  exact ⟨c, one, converted.of_eq fun N x => by simp only [F2.ofBool_toBool]⟩

/-- **An algorithm in probabilistic polynomial time is a program of polynomial time,** in any scale. -/
theorem inTime_of_ppt {A : ∀ n, Str n → Law (Str n)} (h : PPT A) (length : Grows (fun N => N) a) :
    ∃ c : ℝ, MerklePuzzles.InTime scale A fun N => (scale N : ℝ) ^ (c * a + 1) := by
  obtain ⟨c, F, deterministic, same⟩ := exists_efficient_of_ppt h
  obtain ⟨d, one, evaluate⟩ := fast_of_efficient (fun N => N ^ c) deterministic (length.pow c)
  have nonneg := length.nonneg
  have := mul_nonneg c.cast_nonneg nonneg
  have : c * a ≤ d * (c * a) := le_mul_of_one_le_left this one
  have strings : Readable (fun N => Fin N → F2) (a + d * (c * a)) := .infer
  have coins : KnownLength (fun N => N ^ c) (a + d * (c * a)) := .infer
  -- Put the coins after the input, evaluate the function, and keep a prefix of its value.
  have run := ((evaluate.mono (b := a + d * (c * a))).call fun N (p : Str N × BitString (N ^ c)) j =>
    if j.val < N then orZero p.1 j else F2.ofBool (p.2 j)).step fun N _ y (i : Fin N) => orZero y i
  have reading :=
    ((strings.read.comp Local.id.fst).pair Local.id.snd).fast (strings.known.spelled.prod coins.sized) run.input
  have writing := strings.write.fast run.output strings.known.sized
  have realized := Realized.of_fast coins _ (writing.comp (run.comp reading))
  obtain ⟨M, runs⟩ := (realized.explicit (b := (1 + d * c) * a + 1) strings.known strings.known (by linarith)).1
  refine ⟨1 + d * c, M, ?_⟩
  filter_upwards [runs, same] with N runs same x
  rw [same x]
  exact runs x

end MaxCutOneWay
