import RamSpace.Languages

/-!
# Section 7.2: the lower bound

A string `x = 1ᵈ0 1ʷ0 1ᵃ0 …` names a Turing machine `d`, a word length `w` and a time `a³`. It belongs to the diagonal language
if the simulation of that many steps fits in `|x|` bits and the word RAM so described rejects `x` within them.

The paper runs the simulation on any string and stops it when it misbehaves. Here nothing has to be stopped: the time is part
of the input, and the universal machine has a budget, so that every string describes some `w`-bit machine.
-/

namespace RamSpace

open Complexity Context

variable {w : ℕ}

def Machine.ofAnswers (f : Fin 6 → Word w → Word w → Word w) : Machine w :=
  ⟨f 0 0 0, (f 1 · 0), (f 2 · 0), f 3, (f 4 · 0), (f 5 · 0)⟩

theorem Machine.answer_ofAnswers (f : Fin 6 → Word w → Word w → Word w) (k : Fin 6) (u v : Word w) :
    (ofAnswers f).answer k u v = f k (if k = 0 then 0 else u) (if k = 3 then v else 0) := by fin_cases k <;> rfl

/-- The `w`-bit machine that the Turing machine with the description `d` specifies for `x`, on a budget of `|x|` bits. -/
noncomputable def described (d w : ℕ) (x : List Bool) : Machine w :=
  .ofAnswers fun k u v => readWord w ((universal d (query k u v ++ x) x.length).getD [])

/-- The simulation of `a³` steps with words of `w` bits fits in `n` bits. -/
def Affordable (w a n : ℕ) : Prop := 0 < w ∧ 0 < a ∧ cubeSpace a w ≤ n

def diagonal : Lang := {x |
  let d := leadingOnes x
  let w := leadingOnes (afterUnary x)
  let a := leadingOnes (afterUnary (afterUnary x))
  Affordable w a x.length ∧ (described d w x).HaltsWith false (a ^ 3)}

theorem mem_diagonal {d a : ℕ} {x padding : List Bool} (h : x = unary d ++ (unary w ++ (unary a ++ padding))) :
    x ∈ diagonal ↔ Affordable w a x.length ∧ (described d w x).HaltsWith false (a ^ 3) := by
  obtain ⟨rfl, rfl, rfl⟩ : leadingOnes x = d ∧ leadingOnes (afterUnary x) = w ∧ leadingOnes (afterUnary (afterUnary x)) = a := by
    simp [h]
  rfl

/-! ## The diagonal language is in linear space -/

section

variable {ι : Type} {Γ : Context ι} {x : ι → List Bool} {d w a : ι → ℕ}

theorem oracle_described (hx : Γ.Reads x) (hd : Γ.Computes d) (hw : Γ.Computes w) (fits : Γ.Fits w)
    (linear : Γ.Fits fun i => (x i).length) : Γ.Oracle fun i => described (d i) (w i) (x i) := by
  simp only [Oracle, described, Machine.answer_ofAnswers, query]
  space
  exact Computes.reads (by space)

theorem decides_haltsWith {M : ∀ i, Machine (w i)} {t : ι → ℕ} (b : Bool) (ht : Γ.Computes t)
    (states : (Γ.ext fun i => Fin (t i)).Computes fun p => (M p.1).state (p.2 + 1)) :
    Γ.Decides fun i => (M i).HaltsWith b (t i) := by
  have earlier := states.pull (Δ := (Γ.ext fun i => Fin (t i)).ext fun p => Fin p.2)
    (Extends.refl.weaken.weaken.ext (β := fun i => Fin (t i)) (x := fun q => ⟨q.2, q.2.2.trans q.1.2.2⟩) (by space))
  unfold Machine.HaltsWith
  space

theorem decides_rejects (hx : Γ.Reads x) (hd : Γ.Computes d) (hw : Γ.Computes w) (ha : Γ.Computes a)
    (linear : Γ.Fits fun i => (x i).length) (affordable : ∀ i, Affordable (w i) (a i) (x i).length) :
    Γ.Decides fun i => (described (d i) (w i) (x i)).HaltsWith false (a i ^ 3) := by
  choose w_pos a_pos cube using affordable
  have room := linear.of_le cube
  have oracle := oracle_described hx hd hw (room.of_le fun i => (le_cubeSpace (a_pos i) (w_pos i)).2) linear
  exact decides_haltsWith false (ha.pow_const 3) (oracle.weaken.state_in_cube hw.weaken ha.weaken (by space)
    (fun p => w_pos p.1) (fun p => a_pos p.1) (fun p => p.2.2) room.weaken)

end

theorem diagonal_mem : diagonal ∈ DSPACE fun n => n := by
  let Γ := initial (fun x : List Bool => x) fun x => x.length
  have hx : Γ.Reads fun x => x := .input (Fits.space.of_le fun _ => natSize_le_self _)
  refine Decides.mem_DSPACE (Decides.and_then (Γ := Γ) (by unfold Affordable cubeSpace; space) ?_)
  have hx := fun {ι} (φ : ι → _) => hx.pull (Extends.refl.comap φ)
  exact decides_rejects (hx _) (hx _).leadingOnes (hx _).afterUnary.leadingOnes (hx _).afterUnary.afterUnary.leadingOnes .space
    fun x => x.2

/-! ## No fast word RAM decides it -/

/-- On inputs that are long compared with its words, the universal machine reproduces a given word RAM. -/
theorem RAM.exists_described (R : RAM) :
    ∃ d c : ℕ, ∀ x : List Bool, c * R.w x.length ≤ x.length → described d (R.w x.length) x = R.machine x := by
  obtain ⟨T, c, run⟩ := R.uniform
  obtain ⟨d, C, runs⟩ := exists_description T
  refine ⟨d, C * (c + 10), fun x long => ?_⟩
  have answers (k u v) : universal d (query k u v ++ x) x.length = some (wordBits ((R.machine x).answer k u v)) := by
    refine runs _ _ _ _ (run x k u v) (le_trans ?_ long)
    have := (natSize_add_le (query k u v).length x.length).trans
      (Nat.add_le_add (natSize_le_self _) (natSize_le_succ (R.le_two_pow _)))
    have := R.two_le x.length
    rw [mul_assoc, Nat.add_mul c]
    simp only [query, List.length_append, length_unary, length_wordBits] at *
    exact Nat.mul_le_mul_left C (by omega)
  simp only [described, answers, Option.getD_some, readWord_wordBits]
  rfl

/-- **The diagonalization.** If a word RAM decides the diagonal language, then the space bound of its simulation is at least
linear, at every input length. -/
theorem diagonal_hard {R : RAM} {t : ℕ → ℕ} (decides : R.Decides diagonal t) :
    ∃ c, ∀ n, n < c * spaceBound (t n) (R.w n) := by
  obtain ⟨d, c, same⟩ := R.exists_described
  refine ⟨c + d + 12, fun n => Nat.lt_of_not_le fun long => ?_⟩
  have pos := decides.pos n
  have two_le := R.two_le n
  obtain ⟨a, time, cube⟩ : ∃ a, t n ≤ a ^ 3 ∧ cubeSpace a (R.w n) ≤ 8 * spaceBound (t n) (R.w n) :=
    ⟨_, cubeRoot_le.1 le_rfl, cubeSpace_le pos two_le⟩
  have a_pos : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have := (le_cubeSpace (w := R.w n) a_pos (by omega)).1
  have word := le_spaceBound pos two_le
  have := Nat.mul_le_mul_left c word
  have := Nat.le_mul_of_pos_right d (m := spaceBound (t n) (R.w n)) (by omega)
  simp only [Nat.add_mul] at long
  -- The string of length `n` that names this word RAM, its word length and its running time.
  obtain ⟨x, hx, rfl⟩ : ∃ x, x = unary d ++ (unary (R.w n) ++ (unary a ++ .replicate (n - (d + R.w n + a + 3)) false)) ∧
    x.length = n := ⟨_, rfl, by simp; omega⟩
  have contrary := mem_diagonal hx
  rw [same x (by omega), and_iff_right ⟨by omega, a_pos, by omega⟩, (decides x).iff time] at contrary
  simp at contrary

/-- **Theorem 1.2.** -/
theorem lower_bound : LowerBound := by
  refine ⟨diagonal, diagonal_mem, fun R t ε hε short fast decides => ?_⟩
  obtain ⟨c, large⟩ := diagonal_hard decides
  obtain ⟨n, small⟩ := (spaceBound_sublinear hε short fast c).exists
  exact (large n).not_ge small

end RamSpace
