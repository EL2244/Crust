import MerklePuzzles.Models.Programs.Lists
import MerklePuzzles.Models.Programs.Operations
import Shared.Complexity.WordRAM.Fast.Subroutine

/-!
# From a program to a routine

The reduction calls the eavesdropper many times, and has longer words than she does. So it simulates her program, with a
fresh memory for each call and with her random words put together from coins.
-/

noncomputable section
namespace MerklePuzzles.Programs
open Complexity Words Filter

/-! ## Random words from coins -/

/-- The random word number `j`, made from `w` of the coins at the odd places of an array. -/
def randomWord (w : ℕ) (x : Words) (j : ℕ) : ℕ := .ofBits fun i : Fin w => x (2 * (i + w * j) + 1) = 1

theorem randomWord_lt (w : ℕ) (x : Words) (j : ℕ) : randomWord w x j < 2 ^ w := Nat.ofBits_lt_two_pow _

theorem testBit_randomWord {w i : ℕ} (x : Words) (j : ℕ) (lt : i < w) :
    (randomWord w x j).testBit i = decide (x (2 * (i + w * j) + 1) = 1) := Nat.testBit_ofBits_lt _ i lt

/-- The words are independent and uniform. -/
theorem law_randomWord {m : ℕ} (x : BitString m) (t w : ℕ) :
    (law fun (coins : BitString (t * w)) (j : Fin t) =>
      (⟨randomWord w (withCoins x coins) j, randomWord_lt ..⟩ : Fin (2 ^ w))) = unif _ := by
  refine law_bijective ((Fintype.bijective_iff_injective_and_card _).2
    ⟨fun c c' eq => funext fun k => ?_, by simp [pow_mul']⟩)
  have odd (c : BitString (t * w)) (k : Fin (t * w)) : decide (withCoins x c (2 * k + 1) = 1) = c k := by
    simp [withCoins, ofBits, show (2 * k.val + 1) / 2 = k by omega]
  obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective k
  have coin (c : BitString (t * w)) := (testBit_randomWord _ j i.2).trans (odd c (finProdFinEquiv (j, i)))
  rw [← coin c, ← coin c', Fin.mk.inj (congrFun eq j)]

variable [Scale] {a : ℝ} {l t w : ℕ → ℕ}

/-- A word is put together from its top digit down. -/
protected theorem Timed.randomWord (hw : Limit w 0) (poly : Poly fun N => 2 ^ w N) :
    Timed 0 fun N (p : Words × ℕ) => randomWord (w N) p.1 p.2 := by
  have step := hw.withInput.map fun q : ((Words × ℕ) × ℕ × ℕ) × ℕ =>
    2 * q.1.2.2 + (decide (q.1.1.1 (2 * (q.2 - (q.1.2.1 + 1) + q.2 * q.1.1.2) + 1) = 1)).toNat
  refine (scan (fun N (p : Words × ℕ) k => randomWord (w N) p.1 p.2 / 2 ^ (w N - k)) hw
    ((instant (.const 0)).congr fun _ _ => (Nat.div_eq_of_lt (randomWord_lt ..)).symm) step (fun N p k lt => ?_) poly
    fun _ _ _ le _ _ _ => (Nat.div_le_self ..).trans ((randomWord_lt ..).le.trans le)).congr (by simp)
  dsimp only
  rw [← testBit_randomWord _ _ (by omega), Nat.toNat_testBit, show w N - k = w N - (k + 1) + 1 by omega, pow_succ,
    ← Nat.div_div_eq_div_mul, Nat.div_add_mod]

/-! ## The simulation -/

/-- What a program prints in a call that has `n ^ (a + o(1))` steps. -/
theorem Timed.call {input stream : ℕ → Words → List ℕ} (p : WordRAM.Program) (hw : Timed 0 fun N (_ : Unit) => 2 ^ w N)
    (hl : Limit l a) (ht : Limit t a) (hinput : Timed a input) (length : ∀ N x, (input N x).length = l N)
    (hstream : Timed a stream) : Timed a fun N x => (p.run (w N) (input N x) (stream N x) (t N)).output := by
  obtain ⟨T, grows, le, given⟩ :=
    (((hw.pair ht.timed).ignoreInput.mono hinput.nonneg).pair (hinput.pair hstream)).covering (hl.add ht).grows
  have steps (N : ℕ) : t N ≤ T N := le_of_add_le_right (le N)
  have run := WordRAM.Fast.run p given.fst.fst given.snd.fst (fun _ => (length ..).trans_le (le_of_add_le_left (le _)))
    given.snd.snd given.fst.snd fun _ => steps _
  exact ⟨T, grows, run.output fun _ => (p.length_output_le ..).trans (steps _)⟩

variable (M : WordRAM.Machine)

/-- The length of the words of `M` on inputs of `l N` bits. -/
def wordLength (l : ℕ → ℕ) (N : ℕ) : ℕ := (M.factor + 1) * ((max (l N + 2) (scale N)).log2 + 1)

/-- The words of `M` are polynomially large, so a program can compute how many there are. -/
theorem Timed.words (hl : Limit l a) : Timed 0 fun N (_ : Unit) => 2 ^ wordLength M l N := by
  have round : WordRAM.Fast (fun _ => 0) fun s : ℕ => 2 ^ s.log2 :=
    .two_pow (n := fun s => s + 1) (by fast) (by fast) fun s => Nat.log2_eq_log_two ▸ Nat.pow_log_le_add_one 2 s
  have top := (hl.timed.pair length_and_scale).map fun p => max (p.1 + 2) p.2.2
  refine ((top.map _ round).map fun s => (s * 2) ^ (M.factor + 1)).congr fun N _ => ?_
  rw [wordLength, pow_mul', pow_succ 2]

theorem Limit.wordLength (hl : Limit l a) : Limit (wordLength M l) 0 := by
  have words := Timed.words M hl
  simpa only [Nat.log2_two_pow] using Limit.mk (words.map fun s => s.log2) (small_log2 words.poly).grows

/-- Run `M` for `t` steps, with the input at the even places of the array and the coins at the odd places. -/
def simulate (l t : ℕ → ℕ) (N : ℕ) (x : Words) : List ℕ :=
  (M.program.run (wordLength M l N) (N :: scale N :: toList (l N) fun i => x (2 * i))
    (toList (t N) (randomWord (wordLength M l N) x)) (t N)).output

theorem Timed.simulate (hl : Limit l a) (ht : Limit t a) : Timed a (simulate M l t) := by
  have list {m : ℕ → ℕ} (hm : Limit m a) (e : Routine) (he : Timed 0 fun N (p : Words × ℕ) => e N p.1 p.2) :
      Timed a fun N x => Programs.toList (m N) (e N x) :=
    ((toList hm).comp (take hm e he)).congr fun N x => by simp [Programs.toList, Words.take]
  have nonneg := hl.grows.nonneg
  have bits := list hl (fun _ x i => x (2 * i)) (instant (by fast))
  have input := ((length_and_scale.mono nonneg).pair bits).map fun p => p.1.1 :: p.1.2 :: p.2
  have stream := list ht _ (Timed.randomWord (hl.wordLength M) (words M hl).poly)
  exact call M.program (words M hl) (hl.add ((Limit.const 2).mono nonneg)) ht input (by simp) stream

/-- The simulation has the distribution of the program's output. -/
theorem law_simulate {X : ℕ → Type} [∀ N, Written (X N)] (N : ℕ) (x : X N) :
    let l N := Written.length (X N)
    (law fun coins : BitString (t N * wordLength M l N) => simulate M l t N (withCoins (wires x) coins)) =
      M.program.outputLaw (M.wordLength (N :: scale N :: cells x)) (N :: scale N :: cells x) (t N) := by
  intro l
  have input {r : ℕ} (coins : BitString r) : (toList (l N) fun i => withCoins (wires x) coins (2 * i)) = cells x := by
    rw [← toList_wires]
    exact congrArg _ (funext fun i => by simp [withCoins])
  have words : M.wordLength (N :: scale N :: cells x) = wordLength M l N := by
    rw [WordRAM.Machine.wordLength, scale_input, wordLength]
  rw [words, WordRAM.Program.outputLaw, ← law_comp (law_randomWord (wires x) (t N) (wordLength M l N))]
  exact congrArg law (funext fun coins => by rw [simulate, input]; rfl)

/-- **A program is a routine of the model,** if a bound `t` on its time can be computed. -/
theorem exists_routine {X Y : ℕ → Type} [∀ N, Written (X N)] [∀ N, Written (Y N)] {A : ∀ N, X N → Law (Y N)} {T : ℕ → ℝ}
    (hX : Limit (fun N => Written.length (X N)) a) (ht : Limit t a) (h : InTime scale A T)
    (late : ∀ᶠ N in atTop, T N ≤ t N) :
    ∃ r F, Limit r a ∧ RunsAsProgram a F ∧ ∀ᶠ N in atTop, ∀ x,
      (law fun coins : BitString (r N) => F N (withCoins (wires x) coins)) = (A N x).map fun y => ofBits (wires y) := by
  obtain ⟨M, runs⟩ := h
  have hr := (ht.mul (hX.wordLength M)).mono (add_zero a).le
  have hw := ((hX.add hr).add (hX.add hr)).add ht
  have short (N x) : (simulate M (fun N => Written.length (X N)) t N x).length ≤ t N := M.program.length_output_le ..
  have timed := ((Timed.ofList ht).comp (Timed.simulate M hX ht)).congr
    fun N x => congrArg ofList (List.take_of_length_le (short N x))
  refine ⟨_, _, hr, ⟨timed.comp (RunsAsProgram.copy hw).timed, _, hw, fun N => ⟨?reads, ?writes⟩⟩, ?law⟩
  case reads => exact fun x y eq => by rw [take_congr eq]
  case writes => exact fun x i le => congrArg (Option.getD · 0) (List.getElem?_eq_none ((short ..).trans (by omega)))
  filter_upwards [runs, late] with N runs late x
  have output := (law_simulate M N x).trans ((runs x).mono (Nat.floor_le_of_le late)).2
  have array := congrArg (Law.map · ofList) output
  simp only [law, Law.map_map, ofList_cells] at array
  refine Eq.trans (congrArg law (funext fun coins => ?_)) array
  rw [take_withCoins _ _ (by omega)]

end MerklePuzzles.Programs
