import OneWayToHiding.Line.Cuts
import OneWayToHiding.Line.Positions

/-! # Any walk on a line, without memory (Lemma 11.3)

Suppose that one circuit makes up to L steps of any walk on 32 L positions. Then a circuit of about the same cost does so on 2^r
such intervals at once. Three runs of it make L steps on the whole stretch, and 2^r repetitions make 2^r L steps. So each level
multiplies the length of the line by 2^r, and the cost of a step only by a constant. Moving the data costs about 2^r for each step
and level. With r levels we reach 2^(r²) positions at the cost 2^O(r) for a step. -/

noncomputable section
namespace OneWayToHiding.Line
open Function
variable {a b h j k m s N L T : ℕ} {G : Type}

abbrev Transition (a b : ℕ) (G : Type) : Type := Oracles a b → Site G × Site G → Site G × Site G

variable {𝓣 : Set (Transition a b G)}

/-- Each edge is cut, or its transition is an involution in `𝓣`. -/
def Allowed (𝓣 : Set (Transition a b G)) (W : Oracles a b → Walk (Site G)) : Prop :=
  ∀ e, (W · e) ∈ insert (fun _ => id) 𝓣 ∧ ∀ o, Involutive (W o e)

theorem Allowed.only {W : Oracles a b → Walk (Site G)} (H : Allowed 𝓣 W) (keep : ℤ → Prop) :
    Allowed 𝓣 fun o => only keep (W o) := fun e => by
  by_cases kept : keep e <;> simp only [Line.only, kept, ite_true, ite_false]
  exacts [H e, ⟨.inl rfl, fun _ _ => rfl⟩]

/-- To make `T` steps of any walk on at most `N` positions. -/
def walks (𝓣 : Set (Transition a b G)) (N T : ℕ) : Tasks a b G := fun A M =>
  Short N A ∧ ∃ W odd, Allowed 𝓣 W ∧ M = fun o => run (within A (W o)) odd T

/-- The same for a walk on `N'` positions that is cut into intervals of `N`. -/
def cutWalks (𝓣 : Set (Transition a b G)) (N' N T : ℕ) : Tasks a b G := fun A M =>
  Short N' A ∧ ∃ W odd offset, Allowed 𝓣 W ∧ M = fun o => run (cut N offset (within A (W o))) odd T

variable [Finite G]

theorem Handles.intervals (H : Handles h (j + 2) (walks 𝓣 N T) m s) (pos : 0 < N) (hj : N ≤ 2 ^ j) (r : ℕ)
    (hk : 2 * (j + (r + 1) + 2) + 1 ≤ 2 ^ k) (hm : j + 4 + k ≤ m) :
    Handles h (j + (r + 1) + 2) (cutWalks 𝓣 (2 ^ r * N) N T) (m + (r + 1) + 2) s := by
  refine H.pieces (fun A M task x hx y hy => (task.1 x hx y hy).trans_le (Int.ofNat_le.2 hj)) hk hm ?_
  rintro A _ ⟨short, W, odd, offset, allowed, rfl⟩
  obtain ⟨digits, apart⟩ := exists_digits (r + 1)
  have hN : (0 : ℤ) < N := by omega
  have close {x y} (hx : x ∈ A) (hy : y ∈ A) : (x - offset) / N - (y - offset) / N < (2 ^ (r + 1) : ℕ) := by
    have near := short x hx y hy
    rw [Int.natCast_mul] at near
    have := Int.ediv_le_ediv hN (show x - offset ≤ y - offset + (2 ^ r : ℕ) * N by omega)
    rw [Int.add_mul_ediv_right _ _ hN.ne'] at this
    have := Nat.two_pow_pos r
    rw [Nat.pow_succ]; generalize 2 ^ r = count at *; omega
  have same {x y} (hx : x ∈ A) (hy : y ∈ A) : digits ((x - offset) / N) = digits ((y - offset) / N) ↔ _ :=
    ⟨apart _ _ (close hx hy) (close hy hx), congrArg digits⟩
  refine ⟨fun x => digits ((x - offset) / N), fun i => ⟨_, ⟨fun x hx y hy => ?_, W, odd, allowed, rfl⟩, fun o Φ x hx hi => ?_⟩⟩
  · have first := Int.emod_def (x - offset) N
    rw [(same hx.1 hy.1).1 (hx.2.trans hy.2.symm)] at first
    have := Int.emod_def (y - offset) N
    have := Int.emod_lt_of_pos (x - offset) hN
    have := Int.emod_nonneg (y - offset) hN.ne'
    omega
  · refine run_within (fun e touches => ?_) T (fun _ _ => rfl) x ⟨hx, hi⟩
    have := @same e (e + 1)
    simp only [only, Set.mem_ofPred_eq] at touches ⊢
    clear * - this touches; grind

/-- One level of the recursion lengthens the line 2^r times, and costs three runs. -/
theorem Handles.lengthen (H : Handles h (j + 2) (walks 𝓣 (32 * L) T) m s) (le : T ≤ L) (pos : 0 < L) (hj : 32 * L ≤ 2 ^ j) (r : ℕ)
    (hk : 2 * (j + (r + 1) + 2) + 1 ≤ 2 ^ k) (hm : j + 4 + k ≤ m) :
    Handles h (j + (r + 1) + 2) (walks 𝓣 (2 ^ r * (32 * L)) T) (m + r + 5) (s + s + s) := by
  have one := H.intervals (by omega) hj r hk hm
  refine (one.andThen one fun _ _ task => task).andThen (one.mono (fun _ _ => id) (Nat.le_succ _) le_rfl) ?_
  rintro A _ ⟨short, W, odd, allowed, rfl⟩
  refine ⟨_, _, ⟨_, _, ⟨short, W, odd, 0, allowed, rfl⟩,
    ⟨short, fun o => cut (32 * L : ℕ) 0 (W o), !odd, 16 * L, allowed.only _, rfl⟩, fun _ => rfl⟩,
    ⟨short, W, odd, 16 * L, allowed, rfl⟩, fun o => ?_⟩
  have comm : within A (cut (32 * L : ℕ) 0 (W o)) = cut (32 * L : ℕ) 0 (within A (W o)) := only_comm ..
  simp only [comm]
  exact run_eq_three_cuts (fun e => (allowed.only _ e).2 o) le pos odd

/-- Any number of steps, in runs of `L` and a shorter run. -/
theorem prolong (H : ∀ T ≤ L, Handles h j (walks 𝓣 N T) m s) (pos : 0 < L) (T : ℕ) :
    Handles h j (walks 𝓣 N T) (m + 1) (T / L * (s + overhead m) + s) := by
  have runs : Handles h j (walks 𝓣 N (L * (T / L))) m _ := (H L le_rfl).iterate (T / L) <| by
    rintro A _ ⟨short, W, odd, allowed, rfl⟩
    exact ⟨_, ⟨short, W, odd, allowed, rfl⟩, fun _ => iterate_mul ..⟩
  refine runs.andThen (H (T % L) (Nat.mod_lt T pos).le) ?_
  rintro A _ ⟨short, W, odd, allowed, rfl⟩
  exact ⟨_, _, ⟨short, W, odd, allowed, rfl⟩, ⟨short, W, odd, allowed, rfl⟩, fun _ => by
    simp only [run, ← iterate_add, Nat.mod_add_div]⟩

/-- From one edge to 32 positions. -/
theorem first_level (H : Handles h 4 (walks 𝓣 2 1) m 0) (hm : 11 ≤ m) : ∀ T ≤ 1, Handles h 9 (walks 𝓣 32 T) (m + 8) 0 := by
  have halves := Handles.intervals (j := 2) (k := 5) H two_pos (by decide) 4 (by decide) hm
  have step : Handles h 9 (walks 𝓣 32 1) (m + 8) 0 := halves.andThen halves <| by
    rintro A _ ⟨short, W, odd, allowed, rfl⟩
    exact ⟨_, _, ⟨short, W, odd, odd.toNat, allowed, rfl⟩, ⟨short, W, odd, (!odd).toNat, allowed, rfl⟩,
      fun _ => run_one_eq_two_cuts ..⟩
  intro T le
  obtain rfl | rfl : T = 1 ∨ T = 0 := by omega
  · exact step
  refine step.mono ?_ le_rfl le_rfl
  rintro A _ ⟨short, W, odd, allowed, rfl⟩
  exact ⟨short, _, odd, allowed.only fun _ => False, funext fun _ => (run_only_false ..).symm⟩

theorem levels {r : ℕ} (H : Handles h 4 (walks 𝓣 2 1) m 0) (hm : r + 11 ≤ m) (i : ℕ) : ∀ T ≤ 2 ^ (i * r),
    Handles h (7 + i * (r + 1) + 2) (walks 𝓣 (32 * 2 ^ (i * r)) T) (m + 8 + i * (r + 6))
      (2 ^ r * overhead (m + 8 + i * (r + 6))) := by
  induction i with
  | zero =>
    simp only [Nat.zero_mul]
    exact fun T le => (first_level H (by omega) T le).mono (fun _ _ => id) le_rfl (Nat.zero_le _)
  | succ i ih =>
    intro T le
    have pos := Nat.two_pow_pos (i * r)
    have hj : 32 * 2 ^ (i * r) ≤ 2 ^ (7 + i * (r + 1)) :=
      (pow_add 2 5 _).ge.trans (Nat.pow_le_pow_right two_pos (by rw [mul_add]; omega))
    have hk : 2 * (7 + i * (r + 1) + (r + 1) + 2) + 1 ≤ 2 ^ (i + r + 5) := by
      have : (i + 1) * (r + 1) ≤ 2 ^ i * 2 ^ r := Nat.mul_le_mul Nat.lt_two_pow_self Nat.lt_two_pow_self
      rw [Nat.succ_mul] at this
      rw [pow_add, pow_add]; omega
    have longer := prolong (fun T le => (ih T le).lengthen le pos hj r hk (by simp only [mul_add]; omega)) pos T
    have length : 2 ^ ((i + 1) * r) = 2 ^ (i * r) * 2 ^ r := by rw [Nat.succ_mul, pow_add]
    rw [length] at le ⊢
    rw [show 2 ^ r * (32 * 2 ^ (i * r)) = 32 * (2 ^ (i * r) * 2 ^ r) by ring] at longer
    rw [show 7 + (i + 1) * (r + 1) = 7 + i * (r + 1) + (r + 1) by ring,
      show m + 8 + (i + 1) * (r + 6) = m + 8 + i * (r + 6) + r + 5 + 1 by ring]
    refine longer.mono (fun _ _ => id) le_rfl ?_
    generalize m + 8 + i * (r + 6) = M
    have := overhead_add M r
    have := overhead_add (M + r) 5
    have := overhead_succ (M + r + 5)
    generalize 2 ^ r * overhead M = s at *
    refine (add_le_add (Nat.mul_le_mul_right _ (Nat.div_le_of_le_mul le)) (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos r))).trans ?_
    rw [← mul_add]
    exact Nat.mul_le_mul_left _ (by omega)

/-- **Lemma 11.3,** in asymptotic form. If one transition fits a buffer of 2^m qubits, then on a line of 32 · 2^(r²) positions
every 2^(r²) steps cost the overhead of a buffer of 2^(m + r² + O(r)) qubits. -/
theorem walk_on_line {r : ℕ} (H : Handles h 4 (walks 𝓣 2 1) m 0) (hm : r + 11 ≤ m) (T : ℕ) :
    Handles h (7 + r * (r + 1) + 2) (walks 𝓣 (32 * 2 ^ (r * r)) T) (m + 9 + r * (r + 7))
      ((T / 2 ^ (r * r) + 1) * overhead (m + 9 + r * (r + 7))) := by
  rw [show m + 9 + r * (r + 7) = m + 8 + r * (r + 6) + r + 1 by ring]
  refine (prolong (levels H hm r) (Nat.two_pow_pos _) T).mono (fun _ _ => id) (by omega) ?_
  generalize m + 8 + r * (r + 6) = M
  have := overhead_add M r
  have := overhead_succ (M + r)
  have := overhead_mono (Nat.le_add_right M r)
  rw [Nat.succ_mul]
  exact add_le_add (Nat.mul_le_mul_left _ (by omega)) (by omega)

end OneWayToHiding.Line
