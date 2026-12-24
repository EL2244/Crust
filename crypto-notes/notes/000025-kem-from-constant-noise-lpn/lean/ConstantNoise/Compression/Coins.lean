import ConstantNoise.Compression.Registers

/-! # From the stream of coins to exact randomness

Compress threads a state of coins and registers through its work. Whatever has been drawn so far, the unread coins are uniform
and, up to a small loss for each draw, the registers are good. So each use of the state can be replaced by fresh randomness.
This file has the rules for doing so. -/

noncomputable section
namespace ConstantNoise.Compression
variable {α β ρ : Type} {j l n K reads reads' draws draws' : ℕ} {ν : Fin 32 → Law ℕ}

/-! ## Counting draws -/

/-- The number of draws since the last filling, after `n` draws in all. It is 16 before the first. -/
def phase (n : ℕ) : ℕ := (n + 15) % 16 + 1

/-- The coins that the fillings for `n` draws consume. -/
def fillings (n : ℕ) : ℕ := 26 * 512 * ((n + 15) / 16)

/-- The probability that one of the first `n` draws has a wrong digit is at most this. -/
def digitLoss (n : ℕ) : ℝ := 32 * (2 ^ 255 * (n / 16 : ℕ) + 2 ^ (16 * (n % 16))) / 2 ^ 416

theorem digitLoss_succ (n : ℕ) : digitLoss n + 32 * drawLoss (n % 16) ≤ digitLoss (n + 1) := by
  unfold digitLoss drawLoss
  by_cases last : n % 16 = 15
  · rw [last, show (n + 1) % 16 = 0 by omega, show (n + 1) / 16 = n / 16 + 1 by omega, Nat.cast_succ]
    linarith
  · have pos : (0 : ℝ) < 2 ^ (16 * (n % 16)) := by positivity
    rw [show (n + 1) % 16 = n % 16 + 1 by omega, show (n + 1) / 16 = n / 16 by omega, Nat.mul_succ, pow_add _ (16 * _)]
    linarith

theorem digitLoss_mono : Monotone digitLoss :=
  monotone_nat_of_le_succ fun n => le_trans (le_add_of_nonneg_right (by unfold drawLoss; positivity)) (digitLoss_succ n)

/-! ## The law of the state -/

/-- Independent registers with the laws `ν` and `K` uniform unread coins, `j` draws after a filling. -/
def stateLaw (ν : Fin 32 → Law ℕ) (K j : ℕ) : Law CoinState := (Law.pi ν).bind fun R => law fun x : Str K => ⟨tape x, R, j⟩

theorem stateLaw_read (enough : wholePieces l ≤ K) : (stateLaw ν K j).map (fun s => (s.unread.take l, s.skip l)) =
    (unif (Str l)).bind fun u => (stateLaw ν (K - wholePieces l) j).map (u, ·) := by
  refine Law.ext' fun φ => Eq.trans ?_ (Law.ex_comm (Law.pi ν) (unif (Str l)) _)
  exact (Law.pi ν).ex_congr fun R => ex_unif_take_drop (le_wholePieces l) enough fun u rest => φ (u, ⟨rest, R, j⟩)

theorem stateLaw_fill (enough : 26 * 512 ≤ K) :
    (stateLaw ν K 16).map CoinState.refill = stateLaw (fun _ => law (num : Str 416 → ℕ)) (K - 26 * 512) 0 := by
  let place (q : Fin 32 × Fin 416) : Fin (26 * 512) := ⟨512 * (q.2 / 16) + 16 * q.1 + q.2 % 16, by omega⟩
  have distinct : Function.Injective place := fun a b e => by simp only [place, Prod.ext_iff, Fin.ext_iff] at e ⊢; omega
  refine Law.ext' fun φ => ?_
  rw [stateLaw, stateLaw, ← law_pi_eq_pi, ← law_comp (law_select distinct)]
  simp only [Law.ex_map, Law.ex_bind, ex_law, CoinState.refill, ite_true, Law.ex_const]
  exact ex_unif_take_drop le_rfl enough fun u rest => φ ⟨rest, fun r => num fun j => u (place (r, j)), 0⟩

/-- Before a draw, the registers are filled if they are used up. -/
theorem stateLaw_refill (good : ∀ r, GoodRegister (phase n) (ν r)) (enough : fillings (n + 1) ≤ K + fillings n) :
    ∃ ν' : Fin 32 → Law ℕ, (∀ r, GoodRegister (n % 16) (ν' r)) ∧
      (stateLaw ν K (phase n)).map CoinState.refill = stateLaw ν' (K + fillings n - fillings (n + 1)) (n % 16) := by
  by_cases empty : n % 16 = 0
  · have more : fillings (n + 1) = 26 * 512 + fillings n := by unfold fillings; omega
    rw [empty, show phase n = 16 by unfold phase; omega, more, Nat.add_sub_add_right]
    exact ⟨_, fun _ => goodRegister_fresh, stateLaw_fill (by omega)⟩
  · have unused : phase n ≠ 16 := by unfold phase; omega
    rw [show fillings (n + 1) = fillings n by unfold fillings; omega, show n % 16 = phase n by unfold phase; omega,
      Nat.add_sub_cancel]
    exact ⟨ν, good, by simp only [stateLaw, Law.bind_map, law_map, CoinState.refill, ite_eq_right unused]⟩

/-- One digit from each register. -/
def drawAll (b : Fin 32 → ℕ) (s : CoinState) : (Fin 32 → ℕ) × CoinState :=
  (fun r => (drawDigit s.draws (b r) (s.registers r)).1,
    ⟨s.unread, fun r => (drawDigit s.draws (b r) (s.registers r)).2, s.draws + 1⟩)

def digitsBelow (b : Fin l → ℕ) : Law (Fin l → ℕ) := Law.pi fun i => digitBelow (b i)

theorem stateLaw_draw (lt : j < 16) (good : ∀ r, GoodRegister j (ν r)) {b : Fin 32 → ℕ} (bounds : ∀ r, 0 < b r ∧ b r ≤ 8192)
    (K : ℕ) : ∃ ν' : (Fin 32 → ℕ) → Fin 32 → Law ℕ, (∀ x ∈ (digitsBelow b).support, ∀ r, GoodRegister (j + 1) (ν' x r)) ∧
      Close (32 * drawLoss j) ((stateLaw ν K j).map (drawAll b))
        ((digitsBelow b).bind fun x => (stateLaw (ν' x) K (j + 1)).map (x, ·)) := by
  simp only [GoodRegister.eq_1 j, ite_eq_left lt] at good
  choose next stays close using fun r => good r (b r) (bounds r).1 (bounds r).2
  refine ⟨fun x r => next r (x r), fun x mem r => ?_, ?_⟩
  · obtain ⟨d, e⟩ := mem_support_law.1 (Law.mem_support_pi.1 mem r)
    exact stays r _ (by have := bounds r; omega)
  have all := (Close.pi close).bind_left fun y =>
    law fun x : Str K => (fun r => (y r).1, (⟨tape x, fun r => (y r).2, j + 1⟩ : CoinState))
  simp only [Law.pi_bind, Law.pi_map] at all
  exact all.mono (by simp)

/-! ## Replacing the state by fresh randomness -/

/-- The result of `run` has the law `ideal`, up to the loss of its draws. This holds in every good state that has enough coins
for `reads` direct reads and for `draws` draws. -/
def Yields (reads draws : ℕ) (run : CoinState → ρ) (ideal : Law ρ) : Prop :=
  ∀ (n K : ℕ) (ν : Fin 32 → Law ℕ), (∀ r, GoodRegister (phase n) (ν r)) → reads + fillings (n + draws) ≤ K + fillings n →
    Close (digitLoss (n + draws) - digitLoss n) ((stateLaw ν K (phase n)).map run) ideal

theorem Yields.const (x : ρ) : Yields reads draws (fun _ => x) (.pure x) := fun _ _ _ _ _ =>
  .of_eq (Law.map_const _ x) (sub_nonneg.2 (digitLoss_mono (Nat.le_add_right _ _)))

/-- Compress starts with empty registers. -/
theorem Yields.start {run : CoinState → ρ} {ideal : Law ρ} (h : Yields reads draws run ideal)
    (enough : reads + fillings draws ≤ K) :
    Close (digitLoss draws) ((law (tape : Str K → Tape)).map fun coins => run ⟨coins, 0, 16⟩) ideal := by
  have close := h 0 K (fun _ => .pure 0) (fun _ => goodRegister_empty _) (by rw [Nat.zero_add]; omega)
  rw [Nat.zero_add, stateLaw, Law.pi_pure] at close
  exact close.mono (sub_le_self _ (by unfold digitLoss; positivity))

/-- `step` is as good as a fresh sample from `μ`, whatever computation comes after it. -/
def Draws (reads draws : ℕ) (step : CoinState → α × CoinState) (μ : Law α) : Prop :=
  ∀ (ρ : Type) (reads' draws' : ℕ) (run : α × CoinState → ρ) (ideal : α → Law ρ),
    (∀ a ∈ μ.support, Yields reads' draws' (fun s => run (a, s)) (ideal a)) →
      Yields (reads + reads') (draws + draws') (fun s => run (step s)) (μ.bind ideal)

namespace Draws
variable {step step' : CoinState → α × CoinState} {μ μ' : Law α}

theorem congr (h : Draws reads draws step μ) (steps : ∀ s, step s = step' s) (laws : μ = μ') : Draws reads draws step' μ' :=
  laws ▸ funext steps ▸ h

theorem pure (a : α) : Draws 0 0 (fun s => (a, s)) (.pure a) := by
  intro ρ reads draws run ideal later
  rw [Nat.zero_add, Nat.zero_add]
  exact later a (by simp)

theorem bind {next : α → CoinState → β × CoinState} {κ : α → Law β} (h : Draws reads draws step μ)
    (h' : ∀ a, Draws reads' draws' (next a) (κ a)) :
    Draws (reads + reads') (draws + draws') (fun s => next (step s).1 (step s).2) (μ.bind κ) := by
  intro ρ _ _ run ideal later
  rw [Nat.add_assoc, Nat.add_assoc]
  exact h ρ _ _ (fun p => run (next p.1 p.2)) (fun a => (κ a).bind ideal) fun a first =>
    h' a ρ _ _ run ideal fun b second => later b (Law.mem_support_bind.2 ⟨a, first, second⟩)

theorem map (h : Draws reads draws step μ) (f : α → β) : Draws reads draws (fun s => (f (step s).1, (step s).2)) (μ.map f) :=
  h.bind fun a => pure (f a)

theorem read (l : ℕ) : Draws (wholePieces l) 0 (fun s => (s.unread.take l, s.skip l)) (unif (Str l)) := by
  intro ρ reads draws run ideal later n K ν good enough
  rw [Nat.zero_add] at enough ⊢
  have fits : wholePieces l ≤ K := by unfold fillings at enough; omega
  rw [← Law.map_map _ _ run, stateLaw_read fits]
  exact Close.bind_support (unif (Str l)) fun u mem => later u mem n (K - wholePieces l) ν good (by omega)

/-- One byte for each position, of which only the lowest bits count. -/
theorem bytes {bits : ℕ} (few : bits ≤ 8) (f : Fin l → ℕ → α) :
    Draws (wholePieces (8 * l)) 0 (fun s => (fun i => f i (s.byte bits i), s.skip (8 * l)))
      (Law.pi fun i => law fun coin : Str bits => f i (num coin)) := by
  let place (q : Fin l × Fin bits) : Fin (8 * l) := ⟨8 * q.1 + q.2, by omega⟩
  have distinct : Function.Injective place := fun a b e => by simp only [place, Prod.ext_iff, Fin.ext_iff] at e ⊢; omega
  refine ((read (8 * l)).map fun u i => f i (num fun j => u (place (i, j)))).congr (fun _ => rfl) ?_
  exact (law_comp (law_select distinct) fun x i => f i (num (x i))).trans (law_pi_eq_pi fun i coin => f i (num coin))

/-- One draw of 32 digits. -/
theorem draw {b : Fin 32 → ℕ} (bounds : ∀ r, 0 < b r ∧ b r ≤ 8192) :
    Draws 0 1 (fun s => drawAll b s.refill) (digitsBelow b) := by
  intro ρ reads draws run ideal later n K ν good enough
  rw [← Nat.add_assoc] at enough ⊢
  have fits : fillings (n + 1) ≤ K + fillings n := by unfold fillings at enough ⊢; omega
  obtain ⟨ν₁, good₁, refilled⟩ := stateLaw_refill good fits
  obtain ⟨ν₂, good₂, drawn⟩ := stateLaw_draw (by omega) good₁ bounds (K + fillings n - fillings (n + 1))
  rw [show n % 16 + 1 = phase (n + 1) by unfold phase; omega] at good₂ drawn
  rw [← refilled] at drawn
  have rest := Close.bind_support (digitsBelow b) fun x mem =>
    later x mem (n + 1) (K + fillings n - fillings (n + 1)) (ν₂ x) (good₂ x mem) (by omega)
  exact ((drawn.map run).trans rest).mono (by linarith [digitLoss_succ n])

theorem digits (count : ℕ) (length : l = 32 * count) {b : ℕ → ℕ} (bounds : ∀ i, 0 < b i ∧ b i ≤ 8192) :
    Draws 0 count (fun s => (fun i : Fin l => (s.digits count b).1 i, (s.digits count b).2)) (digitsBelow fun i => b i) := by
  induction count generalizing l b with
  | zero =>
    obtain rfl : l = 0 := length
    exact (pure fun _ => 0).congr (fun _ => rfl) (Law.pi_of_isEmpty _ _).symm
  | succ count ih =>
    obtain rfl : l = 32 + 32 * count := by omega
    have all := (draw (b := fun r => b r) fun _ => bounds _).bind fun x =>
      (ih rfl (b := fun i => b (32 + i)) fun _ => bounds _).map (Fin.append x)
    rw [Nat.add_comm 1] at all
    refine all.congr (fun s => ?_) (pi_append fun i : Fin (32 + 32 * count) => digitBelow (b i)).symm
    simp only [CoinState.digits, drawAll, drawDigit, leadingDigit, Prod.mk.injEq, and_true]
    funext i
    induction i using Fin.addCases <;> simp

end Draws

end ConstantNoise.Compression
