import ManyRounds.Hint.Loop.Nesting

/-! # From the last stage back to the first

Each layer of garbling raises the size to a constant power. The number of stages is constant too. -/

noncomputable section
namespace ManyRounds.Loop
open Pke Finset Function Classical

/-- A dialogue that works in size T, with error ε, and whose seeds can be stretched at the security level E. -/
structure Sound {Ω I : Type} [Finite Ω] [Nonempty Ω] [Fintype I] {R n : ℕ} {Q : Fin R → Type} [∀ j, Fintype (Q j)]
    (Δ : Dialogue Ω I Q n) (T E : ℕ) (ε : ℝ) : Prop where
  two : 2 ≤ T
  seeds : n ≤ T
  data : Fintype.card I ≤ T
  questions : ∀ j, Fintype.card (Q j) ≤ T
  efficient : Δ.Efficient T
  hidden : Δ.Hides ε
  rare : (unif Ω).pr (fun ω => ¬Δ.good ω) ≤ ε
  floor : 1 / (T : ℝ) ≤ ε
  generators : HasGenerators n E

variable {Ω I Λ : Type} [Finite Ω] [Nonempty Ω] [Fintype I] [Bits Λ] {R n T T' E s : ℕ} {Q : Fin R → Type}
  [∀ j, Fintype (Q j)] {Δ : Dialogue Ω I Q n} {ε δ : ℝ}

theorem Sound.mono (h : Sound Δ T E ε) (le : T ≤ T') : Sound Δ T' E ε :=
  ⟨h.two.trans le, h.seeds.trans le, h.data.trans le, fun j => (h.questions j).trans le, h.efficient.mono le,
    h.hidden, h.rare, le_trans (one_div_le_one_div_of_le (by exact_mod_cast lt_of_lt_of_le two_pos h.two)
      (by exact_mod_cast le)) h.floor, h.generators⟩

/-- One layer of garbling raises the size to this power. -/
def blowup : ℕ := 6 * exists_garbling.choose + 4

theorem delivery_one_stage_earlier {j : Fin R} (sound : Sound Δ T E ε) (hΛ : len Λ ≤ 2 * T)
    (level : s + T ^ blowup ≤ 2 ^ E) (later : Delivery Λ Δ.good (Δ.data (j + 1)) (Δ.data R) T (s + T ^ blowup) δ) :
    Nonempty (Delivery Λ Δ.good (Δ.data j) (Δ.data R) (T ^ blowup) s (δ + 8 * ε)) := by
  obtain ⟨two, hn, hI, hQ, efficient, hidden, rare, floor, generators⟩ := sound
  obtain ⟨advance, advance_size, advances⟩ := efficient.advance j
  obtain ⟨coins, message⟩ := later.short
  replace hQ := hQ j
  obtain ⟨T', hT'⟩ : ∃ T', T' = (T ^ 6) ^ exists_garbling.choose := ⟨_, rfl⟩
  have room : T' + 2 * T ≤ T ^ blowup ∧ T' * T ≤ T ^ blowup := by
    have pos : 0 < T' := hT' ▸ Nat.pow_pos (Nat.pow_pos (by omega))
    have : T' * (1 + 2 * T) ≤ T' * T ^ 4 := Nat.mul_le_mul_left _ (by monomial_bound two)
    have := Nat.le_mul_of_pos_left T pos
    rw [blowup, pow_add, pow_mul, ← hT']
    constructor <;> nlinarith
  have circuit : HasCirc (fun p : ((I → F2) × (I → F2 → Λ) × later.Coins) × (Q j → F2) =>
      later.send (advance (p.1.1, p.2), p.1.2)) (T ^ 6) :=
    (later.send_size.comp ((advance_size.comp_proj (IsProj.id.fst.fst.prodMk IsProj.id.snd)).prodMk
      (IsProj.id.fst.snd.hasCirc (s := 0)))).mono (by monomial_bound two)
  obtain ⟨G⟩ := exists_garbling.choose_spec circuit (by monomial_bound two) (by monomial_bound two)
    (by simp only [len_prod, len_fun, len_F2, ZMod.card]; monomial_bound two) (by monomial_bound two)
    (by monomial_bound two) generators (by rw [← hT']; omega)
  rw [← hT'] at G
  have error : (T' / 2 ^ E : ℝ) ≤ 1 / T := by
    rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast lt_of_lt_of_le two_pos two), one_mul]
    exact_mod_cast (by omega : T' * T ≤ 2 ^ E)
  let weaker : Delivery Λ Δ.good (Δ.data (j + 1)) (Δ.data R) T (s + T') δ :=
    { later with hides := fun Y Y' agree D small => later.hides Y Y' agree D fun v => (small v).mono (by omega) }
  obtain ⟨X⟩ := weaker.garbled advances G efficient hidden rare (by omega) (error.trans floor)
  exact ⟨X.mono room.1 le_rfl⟩

/-- The sender can deliver the true strings when m stages are still ahead of him. -/
theorem exists_delivery [AddCommGroup Λ] [LinearBits Λ] [Finite Λ] (sound : Sound Δ T E ε) (hΛ : len Λ ≤ 2 * T) {j m : ℕ}
    (ahead : j + m = R) (level : s + m * T ^ (6 * blowup ^ m) ≤ 2 ^ E) :
    Nonempty (Delivery Λ Δ.good (Δ.data j) (Δ.data R) (T ^ (6 * blowup ^ m)) s (8 * m * ε)) := by
  induction m generalizing j s with
  | zero =>
    obtain ⟨X⟩ := delivery_in_the_clear (Λ := Λ) (s := s) Δ.good (Δ.data R) sound.two sound.data hΛ
    rw [show j = R from ahead]
    exact ⟨X.mono le_rfl (by simp)⟩
  | succ m ih =>
    have pos : 0 < blowup := Nat.succ_pos _
    have base : T ≤ T ^ (6 * blowup ^ m) := Nat.le_self_pow (Nat.ne_of_gt (Nat.mul_pos (by decide) (Nat.pow_pos pos))) _
    rw [pow_succ, ← mul_assoc, pow_mul] at level ⊢
    have grows := Nat.mul_le_mul_left m (Nat.le_self_pow (Nat.ne_of_gt pos) (T ^ (6 * blowup ^ m)))
    rw [Nat.succ_mul m] at level
    obtain ⟨later⟩ := ih (j := j + 1) (s := s + (T ^ (6 * blowup ^ m)) ^ blowup) (by omega) (by omega)
    obtain ⟨X⟩ := delivery_one_stage_earlier (j := ⟨j, by omega⟩) (sound.mono base) (by omega) (by omega) later
    exact ⟨X.mono le_rfl (by push_cast; linarith)⟩

end ManyRounds.Loop
