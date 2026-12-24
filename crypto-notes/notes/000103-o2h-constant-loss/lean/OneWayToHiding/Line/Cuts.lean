import Mathlib

/-! # A walk on a line is three walks on short intervals

For a few steps the position stays near where it was. But a circuit cannot just load that neighbourhood, because afterwards it
could not forget which neighbourhood it had loaded. It needs pieces of the line that the position does not leave.

The paper gets them by tiling space and time with diamonds. We use instead that the walk can be run backwards, as Haah, Hastings,
Kothari and Low do for lattice Hamiltonians. Cut the line in two ways, with the cuts far apart. Then run forwards with the first
cuts, backwards with both, and forwards with the second. Near each cut, two of the three runs cancel. -/

noncomputable section
namespace OneWayToHiding.Line
open Function
variable {V : Type}

/-- A walk on a line (Definition 11.2). Its state has a part in `V` at each position, and the transition of the edge `e` acts on
the parts at `e` and `e + 1`. -/
abbrev Walk (V : Type) : Type := ℤ → V × V → V × V

/-- A half-step applies the transitions of the odd edges, or those of the even edges. -/
def half (W : Walk V) (odd : Bool) (Φ : ℤ → V) (x : ℤ) : V :=
  if x % 2 = odd.toNat then (W x (Φ x, Φ (x + 1))).1 else (W (x - 1) (Φ (x - 1), Φ x)).2

/-- `T` steps, each of which begins with the half-step `odd`. -/
def run (W : Walk V) (odd : Bool) (T : ℕ) : (ℤ → V) → ℤ → V := (half W (!odd) ∘ half W odd)^[T]

open Classical in
/-- The walk with all other edges cut. -/
def only (keep : ℤ → Prop) (W : Walk V) : Walk V := fun e => if keep e then W e else id

/-- The walk confined to the positions `A`. -/
abbrev within (A : Set ℤ) (W : Walk V) : Walk V := only (fun e => e ∈ A ∧ e + 1 ∈ A) W

/-- The walk cut into intervals of `N` positions, one of which starts at `offset`. -/
abbrev cut (N offset : ℤ) (W : Walk V) : Walk V := only (fun e => (e - offset) / N = (e + 1 - offset) / N) W

variable {W W' : Walk V} {odd : Bool} {Φ Φ' : ℤ → V} {e x : ℤ}

theorem only_comm (keep keep' : ℤ → Prop) (W : Walk V) : only keep (only keep' W) = only keep' (only keep W) := by
  funext e; simp only [only]; split_ifs <;> rfl

/-! ## Half-steps -/

theorem half_left (h : e % 2 = odd.toNat) : half W odd Φ e = (W e (Φ e, Φ (e + 1))).1 := ite_eq_left h

theorem half_right (h : e % 2 = odd.toNat) : half W odd Φ (e + 1) = (W e (Φ e, Φ (e + 1))).2 := by
  rw [half, ite_eq_right (by omega), add_sub_cancel_right]

theorem exists_edge (odd : Bool) (x : ℤ) : ∃ e : ℤ, e % 2 = odd.toNat ∧ (e = x ∨ e + 1 = x) :=
  have := odd.toNat_le
  ⟨x - (x + odd.toNat) % 2, by omega, by omega⟩

theorem half_half (h : ∀ e, Involutive (W e)) (odd : Bool) (Φ : ℤ → V) : half W odd (half W odd Φ) = Φ := funext fun x => by
  obtain ⟨e, parity, rfl | rfl⟩ := exists_edge odd x <;> simp only [half_left parity, half_right parity, Prod.eta, h e _]

/-- If the transitions are involutions, then starting with the other half-step runs the walk backwards. -/
theorem run_run (h : ∀ e, Involutive (W e)) (odd : Bool) (T : ℕ) (Φ : ℤ → V) : run W (!odd) T (run W odd T Φ) = Φ :=
  LeftInverse.iterate (fun Φ => by simp only [comp_apply, Bool.not_not, half_half h]) T Φ

/-! ## What a run depends on -/

/-- The walks and their states agree up to the distance `r` from `x`. -/
def AgreeNear (x r : ℤ) (W W' : Walk V) (Φ Φ' : ℤ → V) : Prop :=
  (∀ e, x - r ≤ e → e < x + r → W e = W' e) ∧ ∀ y, x - r ≤ y → y ≤ x + r → Φ y = Φ' y

theorem AgreeNear.half {r : ℤ} (h : AgreeNear x (r + 1) W W' Φ Φ') (odd : Bool) :
    AgreeNear x r W W' (half W odd Φ) (half W' odd Φ') := by
  refine ⟨fun e _ _ => h.1 e (by omega) (by omega), fun y _ _ => ?_⟩
  simp only [Line.half]
  rw [h.1 y, h.1 (y - 1), h.2 y, h.2 (y + 1), h.2 (y - 1)] <;> omega

/-- Nothing travels faster than one position in a half-step. -/
theorem AgreeNear.run {T : ℕ} (h : AgreeNear x (2 * T) W W' Φ Φ') : run W odd T Φ x = run W' odd T Φ' x := by
  induction T generalizing Φ Φ' with
  | zero => exact h.2 x (by omega) (by omega)
  | succ T ih =>
    rw [show 2 * ((T + 1 : ℕ) : ℤ) = 2 * T + 1 + 1 by omega] at h
    exact ih ((h.half odd).half !odd)

/-- Nothing crosses a cut. -/
theorem run_within {A : Set ℤ} (same : ∀ e, e ∈ A ∨ e + 1 ∈ A → W e = within A W' e) (T : ℕ) (h : ∀ x ∈ A, Φ x = Φ' x) :
    ∀ x ∈ A, run W odd T Φ x = run (within A W') odd T Φ' x := by
  have once {Φ Φ' : ℤ → V} (odd) (h : ∀ x ∈ A, Φ x = Φ' x) : ∀ x ∈ A, half W odd Φ x = half (within A W') odd Φ' x := by
    intro x hx
    obtain ⟨e, parity, rfl | rfl⟩ := exists_edge odd x
    · by_cases next : e + 1 ∈ A <;> simp [half_left parity, same e (.inl hx), only, hx, next, h]
    · by_cases prev : e ∈ A <;> simp [half_right parity, same e (.inr hx), only, hx, prev, h]
  induction T generalizing Φ Φ' with
  | zero => exact h
  | succ T ih => exact ih (once _ (once odd h))

theorem run_only_false (W : Walk V) (A : Set ℤ) (odd : Bool) (T : ℕ) : run (within A (only (fun _ => False) W)) odd T = id :=
  have none (odd) : half (within A (only (fun _ => False) W)) odd = id := by funext Φ x; simp [half, only]
  by rw [run, none, none]; exact iterate_id T

/-! ## Cutting the line -/

/-- **Three runs.** -/
theorem run_eq_three (h : ∀ e, Involutive (W e)) {keep keep' : ℤ → Prop} {T : ℕ}
    (far : ∀ e e', ¬keep e → ¬keep' e' → 12 * T ≤ e - e' ∨ 12 * T ≤ e' - e) (odd : Bool) :
    run W odd T = run (only keep' W) odd T ∘ run (only keep' (only keep W)) (!odd) T ∘ run (only keep W) odd T := by
  funext Φ x
  have back (keep) (e) : Involutive (only keep W e) := by unfold only; split_ifs; exacts [h e, fun _ => rfl]
  have near {W₁ W₂ W₃ W₁' W₂' W₃' : Walk V}
      (same : ∀ e, x - 6 * T ≤ e → e < x + 6 * T → W₁ e = W₁' e ∧ W₂ e = W₂' e ∧ W₃ e = W₃' e) :
      run W₃ odd T (run W₂ (!odd) T (run W₁ odd T Φ)) x = run W₃' odd T (run W₂' (!odd) T (run W₁' odd T Φ)) x :=
    AgreeNear.run ⟨fun e _ _ => (same e (by omega) (by omega)).2.2, fun y _ _ =>
      AgreeNear.run ⟨fun e _ _ => (same e (by omega) (by omega)).2.1, fun z _ _ =>
        AgreeNear.run ⟨fun e _ _ => (same e (by omega) (by omega)).1, fun _ _ _ => rfl⟩⟩⟩
  by_cases clear : ∀ e, x - 6 * T ≤ e → e < x + 6 * T → keep' e
  · -- There is no cut of the second kind near x, so the first two runs cancel.
    refine Eq.trans ?_ (near (W₁ := only keep W) (W₂ := only keep W) (W₃ := W) fun e lo hi => by simp [only, clear e lo hi])
    rw [run_run (back keep)]
  · -- Otherwise there is none of the first kind, so the last two runs cancel.
    have clear (e) (lo : x - 6 * T ≤ e) (hi : e < x + 6 * T) : keep e :=
      by_contra fun no => clear fun e' _ _ => by_contra fun no' => by have := far e e' no no'; omega
    refine Eq.trans ?_ (near (W₁ := W) (W₂ := only keep' W) (W₃ := only keep' W) fun e lo hi => by simp [only, clear e lo hi])
    have := run_run (back keep') (!odd) T (run W odd T Φ)
    rw [Bool.not_not] at this
    rw [this]

/-- For `T` steps, intervals of 32 T positions will do. -/
theorem run_eq_three_cuts (h : ∀ e, Involutive (W e)) {T L : ℕ} (le : T ≤ L) (pos : 0 < L) (odd : Bool) :
    run W odd T = run (cut (32 * L : ℕ) (16 * L) W) odd T ∘ run (cut (32 * L : ℕ) (16 * L) (cut (32 * L : ℕ) 0 W)) (!odd) T ∘
      run (cut (32 * L : ℕ) 0 W) odd T := by
  have boundary {N y : ℤ} (hN : 0 < N) (ne : (y - 1) / N ≠ y / N) : N ∣ y := Int.dvd_of_emod_eq_zero <| by_contra fun no => by
    have := Int.emod_nonneg y hN.ne'
    have := Int.emod_lt_of_pos y hN
    have := Int.emod_def y N
    exact ne ((Int.ediv_emod_unique (r := y % N - 1) hN).2 ⟨by omega, by omega, by omega⟩).1
  refine run_eq_three h (fun e e' cut cut' => by_contra fun close => ?_) odd
  have first : ((32 * L : ℕ) : ℤ) ∣ e + 1 - 0 := boundary (by omega) (by rwa [show e + 1 - 0 - 1 = e - 0 by omega])
  have second : ((32 * L : ℕ) : ℤ) ∣ e' + 1 - 16 * L :=
    boundary (by omega) (by rwa [show e' + 1 - 16 * L - 1 = e' - 16 * L by omega])
  have := Int.le_of_dvd (by omega) (Int.dvd_sub first second)
  omega

/-- One step is two walks on intervals of two positions. -/
theorem run_one_eq_two_cuts (W : Walk V) (odd : Bool) :
    run W odd 1 = run (cut 2 (!odd).toNat W) odd 1 ∘ run (cut 2 odd.toNat W) odd 1 := by
  have one (c odd : Bool) : half (cut 2 c.toNat W) odd = if c = odd then half W odd else id := by
    funext Φ x
    obtain ⟨e, parity, ends⟩ := exists_edge odd x
    have : (e - c.toNat) / 2 = (e + 1 - c.toNat) / 2 ↔ c = odd := by cases c <;> cases odd <;> simp at parity ⊢ <;> omega
    split_ifs with same <;> rcases ends with rfl | rfl <;>
      simp only [half_left parity, half_right parity, only, this] <;> simp [same]
  cases odd <;> simp only [run, one] <;> rfl

/-- On two positions, a step is one transition. -/
theorem run_one_edge {A : Set ℤ} (two : ∀ x ∈ A, x = e ∨ x = e + 1) (W : Walk V) (odd : Bool) (Φ : ℤ → V) :
    (run (within A W) odd 1 Φ e, run (within A W) odd 1 Φ (e + 1)) = within A W e (Φ e, Φ (e + 1)) := by
  have before : e - 1 ∉ A := fun h => by have := two _ h; omega
  have after : e + 1 + 1 ∉ A := fun h => by have := two _ h; omega
  have other {odd : Bool} (h : e % 2 ≠ odd.toNat) (Φ : ℤ → V) :
      half (within A W) odd Φ e = Φ e ∧ half (within A W) odd Φ (e + 1) = Φ (e + 1) := by
    have := odd.toNat_le
    rw [half, ite_eq_right h, half_left (by omega)]
    simp [only, before, after]
  have parity : e % 2 = (!odd).toNat ↔ e % 2 ≠ odd.toNat := by cases odd <;> simp
  show (half _ (!odd) (half _ odd Φ) e, half _ (!odd) (half _ odd Φ) (e + 1)) = _
  by_cases h : e % 2 = odd.toNat
  · simp only [other fun h' => parity.1 h' h, half_left h, half_right h]
  · simp only [other h, half_left (parity.2 h), half_right (parity.2 h)]

end OneWayToHiding.Line
