import RamSpace.Background.Numerals
import RamSpace.Space
import RamSpace.Statements

/-!
# Section 7.1: deciding languages

The simulator computes one state after another in the same space, until it finds a halting one. So it need not know the running
time. Queries about the machine are answered by running the Turing machine of the word RAM.
-/

namespace RamSpace

open Complexity Context

theorem Machine.HaltsWith.pos {w t : ℕ} {M : Machine w} {b : Bool} (h : M.HaltsWith b t) : 1 ≤ t :=
  let ⟨_, lt, _⟩ := h
  Nat.zero_lt_of_lt lt

theorem RAM.Decides.pos {R : RAM} {K : Lang} {t : ℕ → ℕ} (h : R.Decides K t) (n : ℕ) : 1 ≤ t n := by
  simpa using (h (.replicate n false)).pos

theorem Machine.HaltsWith.iff {w t t' : ℕ} {M : Machine w} {b b' : Bool} (h : M.HaltsWith b t) (le : t ≤ t') :
    M.HaltsWith b' t' ↔ b = b' := by
  obtain ⟨i, lt, halts, first, rfl⟩ := h
  refine ⟨fun ⟨i', _, halts', first', output⟩ => ?_, fun output => ⟨i, lt.trans_le le, halts, first, output⟩⟩
  rcases lt_trichotomy i i' with lt | rfl | lt
  exacts [(nomatch halts.symm.trans (first' i lt)), output, nomatch halts'.symm.trans (first i' lt)]

section

variable {ι : Type} {Γ : Context ι} {w t : ι → ℕ} {M : ∀ i, Machine (w i)}

theorem Context.Oracle.of_machine {T : TuringMachine} {x : ι → List Bool} {σ : ι → ℕ}
    (run : ∀ i k u v, OutputsInSpace T (query k u v ++ x i) (wordBits ((M i).answer k u v)) (σ i)) (room : Γ.Fits σ)
    (hx : Γ.Reads x) (hw : Γ.Computes w) (fits : Γ.Fits w) : Γ.Oracle M := by
  have printed := Computes.of_machine (Γ := Γ.ext fun i => Fin 6 × Word (w i) × Word (w i))
    (fun q => run q.1 q.2.1 q.2.2.1 q.2.2.2) (by unfold query; space) (by space) (by simp only [length_wordBits]; space)
  have answer := printed.reads.readWord hw.weaken fits.weaken
  simp only [readWord_wordBits] at answer
  exact answer

/-- The output of a machine that halts within `t` steps is computed, although `t` is not known. -/
theorem Context.Oracle.output {b : ι → Bool} (hM : Γ.Oracle M) (hw : Γ.Computes w) (two_le : ∀ i, 2 ≤ w i)
    (room : Γ.Fits fun i => spaceBound (t i) (w i)) (h : ∀ i, (M i).HaltsWith (b i) (t i)) : Γ.Computes b := by
  -- The first halting state is number `T i + 1 ≤ t i`.
  have pos (i) := (h i).pos
  choose T early halts first output using h
  -- Each state up to that one is computed within the bound.
  have states : (Γ.ext fun i => Fin (T i + 1)).Computes fun p => (M p.1).state (p.2 + 1) :=
    hM.weaken.state hw.weaken (by space) (fun _ => two_le _) (fun _ => Nat.succ_pos _)
      (room.weaken.of_le fun p => spaceBound_le_spaceBound (p.2.2.trans_le (early p.1)) le_rfl)
  have hT : Γ.Computes T := .least (fun i n => ((M i).state (n + 1)).getLsbD 0 = true)
    (fun i n le => by rcases le.lt_or_eq with lt | rfl <;> simp [*, Nat.ne_of_lt])
    (room.of_le fun i => (Nat.size_le_size (early i).le).trans (natSize_le_spaceBound (pos i) (two_le i))) (by space)
  have last := states.pull (Extends.refl.ext (β := fun i => Fin (T i + 1)) (x := fun i => Fin.last (T i)) hT)
  exact (last.getLsbD (.const 1)).congr fun i => (output i).symm

end

theorem costly_operations : CostlyOperations := by
  intro w σ M T K t two_le long constructible run decides
  let Γ := initial (fun x => x) fun x => spaceBound (t x.length) (w x.length) + σ x.length
  have room : Γ.Fits fun x => spaceBound (t x.length) (w x.length) := Fits.space.of_le fun _ => Nat.le_add_right ..
  have fits : Γ.Fits fun x => w x.length := room.of_le fun x => le_spaceBound (decides x).pos (two_le _)
  have hx : Γ.Reads fun x => x := fits.reads_input fun _ => long _
  have hw := constructible.computes hx fits
  have oracle : Γ.Oracle M := .of_machine run (Fits.space.of_le fun _ => Nat.le_add_left ..) hx hw fits
  exact Decides.mem_DSPACE (oracle.output hw (fun _ => two_le _) room decides)

/-- **Theorem 1.1.** The space `O(w)` of a query is within the bound. -/
theorem simulation : Simulation := by
  intro R K t constructible decides
  obtain ⟨T, c, run⟩ := R.uniform
  have mem := costly_operations R.w (fun n => c * R.w n) R.machine T K t R.two_le R.le_two_pow constructible run decides
  refine mem_DSPACE_of_le mem (c + 1) fun n => ?_
  linarith [Nat.mul_le_mul_left c (le_spaceBound (decides.pos n) (R.two_le n)), c.zero_le]

/-- A constant factor in the word length does not affect the bound. -/
theorem RAM.simulation_of_longer (R : RAM) {K : Lang} {t w : ℕ → ℕ} {c : ℕ} (longer : ∀ n, R.w n = c * w n)
    (long : ∀ n, n ≤ 2 ^ w n) (constructible : SpaceConstructible w) (decides : R.Decides K t) :
    K ∈ DSPACE fun n => spaceBound (t n) (w n) := by
  obtain ⟨k, le⟩ := spaceBound_const_mul c
  have pos : 0 < c := Nat.pos_of_mul_pos_right (longer 0 ▸ Nat.zero_lt_of_lt (R.two_le 0))
  have : SpaceConstructible R.w := funext longer ▸ constructible.const_mul long pos
  exact mem_DSPACE_of_le (simulation R K t this decides) k fun n => longer n ▸ le _ _

theorem logarithmic_words : LogarithmicWords := fun R K t constructible decides ⟨c, short⟩ =>
  let ⟨k, le⟩ := spaceBound_of_log c
  mem_DSPACE_of_le (simulation R K t constructible decides) k fun n => le _ _ (short n)

theorem polynomial_operations : PolynomialOperations := by
  intro w M T K t k two_le long constructible ⟨c, short⟩ run decides
  obtain ⟨C, words⟩ := spaceBound_of_log c
  obtain ⟨C', operations⟩ := pow_log_le c k
  exact mem_DSPACE_of_le (costly_operations w (w · ^ k) M T K t two_le long constructible run decides) (C + C') fun n =>
    Nat.add_mul .. ▸ Nat.add_le_add (words _ _ (short n)) ((Nat.pow_le_pow_left (short n) k).trans (operations _))

end RamSpace
