import RamSpace.Hierarchy
import RamSpace.IndexTapes.Primes
import RamSpace.Trials

/-!
# Section 7.3: random-access Turing machines

The method is that of the paper.

1. Reduce the addresses modulo a prime `q` of `O(log t)` bits (`IndexTapes.Residues`, and `IndexTapes.HighFirst` for the
   other order of the bits). What results is a machine with words of `O(log t)` bits (`IndexTapes.FreeHeads`), so the
   simulation finds its answer: `decides_answers`.
2. For more than half of these primes the answer is right (`IndexTapes.Primes`): `answers_iff_majority`.
3. Go through the primes, reusing the same space, and take the majority. Try longer and longer times (`Trials`) until a
   majority has halted with the same answer.
-/

namespace RamSpace

open Complexity Context Finset
open Nat (primesLE)

namespace RandomAccessTM

variable (T : RandomAccessTM) {ι : Type} {Γ : Context ι}

/-- The run with residues is simulated. -/
theorem decides_answers (b : Bool) {x : ι → List Bool} {q L : ι → ℕ} (hx : Γ.Reads x) (hq : Γ.Computes q) (hL : Γ.Computes L)
    (prime : ∀ i, (q i).Prime) (small : ∀ i, q i ≤ 2 ^ T.primeBits (L i)) (pos : ∀ i, L i ≠ 0)
    (room : ∀ c c', Γ.Fits fun i => spaceBound (2 ^ L i - 1) (c + c' * L i)) :
    Γ.Decides fun i => T.stateMod (x i) (q i) (2 ^ L i - 1) = .inr b := by
  have nonzero (i) : NeZero (q i) := ⟨(prime i).ne_zero⟩
  have steps (i) : 1 ≤ 2 ^ L i - 1 := Nat.le_sub_one_of_lt (Nat.one_lt_two_pow (pos i))
  have fits : Γ.Fits L := (room 2 1).of_le fun i => le_trans (by omega) (le_spaceBound (steps i) (by omega))
  refine T.decides_stateMod (b := fun i => T.primeBits (L i) + 1) hx hq
    (by unfold primeBits; space) ((hL.two_pow fits).sub (.const 1)) steps (fun i => ?_) (fun c c' => ?_) _
  · have : 2 ^ L i ≤ 2 ^ T.primeBits (L i) := Nat.pow_le_pow_right two_pos (by unfold primeBits; omega)
    have := small i; have := Nat.two_pow_pos (L i)
    omega
  · exact (room (c + c' * (4 * T.tapes + 7)) (6 * c')).of_le fun i => le_of_eq (congrArg _ (by unfold primeBits; ring))

theorem state_run_of_le {x : List Bool} {t t' : ℕ} {answer : Bool} (h : (T.run x t).state = .inr answer) (le : t ≤ t') :
    (T.run x t').state = .inr answer := by
  induction t', le using Nat.le_induction with
  | base => exact h
  | succ t' _ ih => simp only [run, ih]

/-- The machine has halted with the answer `b` if and only if most runs with residues have. -/
theorem answers_iff_majority (x : List Bool) {t L : ℕ} {b : Bool} (long : x.length ≤ t) (lt : t < 2 ^ L) :
    (T.run x t).state = .inr b ↔ #(primesLE (2 ^ T.primeBits L)) <
      2 * #{q ∈ primesLE (2 ^ T.primeBits L) | T.stateMod x q t = .inr b} := by
  have most := T.most_faithful x long lt
  generalize primesLE _ = primes at most ⊢
  refine ⟨fun answers => ?_, fun majority => by_contra fun other => ?_⟩
  · have := card_filter_add_card_filter_not (s := primes) fun q => T.stateMod x q t = .inr b
    simp only [answers, ne_eq] at most
    omega
  · have : #{q ∈ primes | T.stateMod x q t = .inr b} ≤ #{q ∈ primes | T.stateMod x q t ≠ (T.run x t).state} :=
      card_le_card fun q mem => by simp only [mem_filter] at mem ⊢; exact ⟨mem.1, mem.2 ▸ Ne.symm other⟩
    omega

/-- The primes with a property are counted. The property is tested only for primes. -/
theorem computes_card_primes {n : ι → ℕ} (r : ι → ℕ → Prop) [∀ i, DecidablePred (r i)] (hn : Γ.Computes n)
    (h : ((Γ.ext fun i => Fin (n i + 1)).comap (Subtype.val (p := fun p => p.2.val.Prime))).Decides fun p => r p.1.1 p.1.2) :
    Γ.Computes fun i => #{q ∈ primesLE (n i) | r i q} := by
  have prime : (Γ.ext fun i => Fin (n i + 1)).Decides fun p => p.2.val.Prime := by space
  have test := prime.and_then (q := fun p => r p.1 p.2) h
  simp only [Nat.primesLE_eq_filter_range, filter_filter]
  exact .recurrence (fun i m => #{q ∈ range m | q.Prime ∧ r i q}) (fun i q m => m + if q.val.Prime ∧ r i q then 1 else 0)
    (fun i q => by simp only [card_filter, sum_range_succ]) hn.succ.fits
    (fun i m le => Nat.size_le_size ((card_filter_le ..).trans ((card_range m).trans_le le))) hn.succ (.const 0) (by space)

end RandomAccessTM

open RandomAccessTM in
/-- **Theorem 7.1**, for Turing machines. The trial `L` is the vote after `2 ^ L - 1` steps. -/
theorem random_access_simulation : RandomAccessSimulation := by
  intro T K t long decides
  refine mem_DSPACE_of_trials long (fun b x L => #(primesLE (2 ^ T.primeBits L)) <
    2 * #{q ∈ primesLE (2 ^ T.primeBits L) | T.stateMod x q (2 ^ L - 1) = .inr b}) ?_ ?_ ?_
  · intro b x L enough majority
    rw [← T.answers_iff_majority x (by omega) (by omega)] at majority
    exact Sum.inr_injective ((T.state_run_of_le majority (le_max_left _ (t x.length))).symm.trans
      (T.state_run_of_le (decides x) (le_max_right ..)))
  · intro x L enough
    have := long x.length
    rw [← T.answers_iff_majority x (by omega) (by omega), T.state_run_of_le (decides x) (by omega)]
  · intro b ι Γ x L hx hL fits enough room
    have pos (i) : L i ≠ 0 := fun zero => by have := zero ▸ enough i; omega
    have limit : Γ.Computes fun i => 2 ^ T.primeBits (L i) := by unfold primeBits; space
    -- The simulator counts the primes, and those for which the run with residues gives the answer `b`.
    have primes := computes_card_primes (fun _ _ => True) limit (.const True)
    have candidate := (Computes.var (Γ := Γ) (β := fun i => Fin (2 ^ T.primeBits (L i) + 1))).finVal
    have e := ((Extends.refl (Γ := Γ)).weaken (δ := fun i => Fin (2 ^ T.primeBits (L i) + 1))).comap
      (Subtype.val (p := fun p => p.2.val.Prime))
    have votes := computes_card_primes (fun i q => T.stateMod (x i) q (2 ^ L i - 1) = .inr b) limit
      (T.decides_answers b (hx.pull e) (candidate.comap _) (hL.pull e) (·.2) (fun p => Nat.le_of_lt_succ p.1.2.2)
        (fun _ => pos _) fun c c' => (room c c').pull e)
    exact (primes.lt ((Computes.const 2).mul votes)).congr fun _ => by rw [filter_true]

/-- **Its corollary**, for Turing machines. -/
theorem random_access_lower_bound : RandomAccessLowerBound :=
  ⟨diagonal, diagonal_mem, fun T _ _ => not_decides_diagonal
    (fun _ _ _ h le x => T.state_run_of_le (h x) (le _)) (random_access_simulation T)⟩

end RamSpace
