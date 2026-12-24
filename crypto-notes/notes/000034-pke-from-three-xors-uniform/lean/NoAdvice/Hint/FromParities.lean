import NoAdvice.Hint.EveryBit
import NoAdvice.Hint.KeyHidden
import NoAdvice.Hint.Puzzles
import NoAdvice.Hint.Writing

/-! # The hint problem is hard on average

Noisy parities give puzzles that are hard to solve (`Puzzles`). Many of them give one very hard bit (`EveryBit`). The
weak pseudorandom function, at a smaller scale, lengthens the labels (`LongLabels`). -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
namespace NoAdvice
open Pke Unif Puzzle

variable {r d : ℕ} {N : Type} [Finite N] [Nonempty N] {ν : N → F2}

section Steps
variable {α : Type} {e : α → Unif.Tree} {J : α → Type} [∀ a, Coded (J a)] [∀ a, Fintype (J a)] {n M : α → ℕ}
  [∀ a, NeZero (n a)]

theorem Puzzle.ptime_sums {c : ∀ a, Fin (r + 1) × ZMod (n a) → F2} (hn : PTime e n) (hc : PTime e c) :
    PTime e fun a => sums (c a) := by
  unfold sums
  ptime

theorem Puzzle.ptime_decrypt (hn : PTime e n) (hM : PTime e M) (hJ : Listed e J) : PTime
    (ext e fun a => Public (Fin (r + 1)) (J a) (n a) (M a) × (Fin (r + 1) × ZMod (n a) → F2)) fun p => decrypt p.2 := by
  unfold decrypt votes
  ptime [ptime_parity, ptime_sums]

theorem Puzzle.ptime_draw [Coded N] (ν : N → F2) (hn : PTime e n) (hM : PTime e M) (hJ : Listed e J) :
    (Coins e fun a => Secret (Fin (r + 1)) N (J a) (n a) (M a)) ∧
      PTime (ext e fun a => Secret (Fin (r + 1)) N (J a) (n a) (M a)) fun q => draw ν q.2 := by
  unfold draw encrypt steps
  constructor <;> ptime [ptime_parity]

theorem Puzzle.ptime_forge {Y : ∀ a, Fin (r + 1) × ZMod (n a) → F2 → J a → F2} {i : ∀ a, Fin (r + 1) × J a} {δ : α → F2}
    {y : ∀ a, (Fin (r + 1) → ZMod (n a)) × F2} (hn : PTime e n) (hY : PTime e Y) (hi : PTime e i) (hδ : PTime e δ)
    (hy : PTime e y) : PTime e fun a => forge (Y a) (i a) (δ a) (y a) := by
  obtain ⟨v, hv, eq⟩ : ∃ v : ∀ a, ZMod (n a), PTime e v ∧ ∀ a, ((y a).1 (i a).1 - if δ a = 1 then 1 else 0) = v a :=
    ⟨fun a => (y a).1 (i a).1 - if δ a = 1 then 1 else 0, by ptime, fun _ => rfl⟩
  simp only [forge, eq]
  ptime

variable [HasInput α] {T : ℕ → ℕ} {u E : α → ℕ}

/-- The puzzles are hard to solve, since a solution would reveal the key of the parities. -/
theorem ParitiesHard.hardToSolve (h : ParitiesHard r ν d T) (pos : 0 < d) {η : ℝ} (bias : 0 < η)
    (noise : ((unif N).pr fun z => ν z = 1) = 1 / 2 - η) (hT : Regime T) (hu : PTime e fun a => 2 ^ u a)
    (budget : WithinBudget T u) (hM : PTime e M) (hJ : Listed e J)
    (few : ∀ a, Nat.card (Slot (Fin (r + 1)) (J a) (M a)) < 2 ^ u a * 2 ^ (u a / d))
    (many : ∀ a, (E a + 2 : ℕ) ≤ M a * (η ^ 2 * (1 / (2 ^ u a : ℕ) * (1 / 2))))
    (bits : ∀ a, Fintype.card ((Fin (r + 1) × ZMod (2 ^ u a)) × J a) ≤ 2 ^ E a) :
    HardToSolve e (fun a => puzzle decrypt (draw (R := Fin (r + 1)) (J := J a) (n := 2 ^ u a) (M := M a) ν))
      fun _ ω => (draw ν ω.1).2 := fun D => by
  have hidden (β : F2) := h.key_hidden (e := ext e fun _ => Unif.Tree)
    (I := fun p => Slot (Fin (r + 1)) (J p.1) (M p.1))
    (Ξ := fun p => (Fin (r + 1) × ZMod (2 ^ u p.1) → F2 → J p.1 → F2) × (Slot (Fin (r + 1)) (J p.1) (M p.1) → F2)) pos
    (by linarith) hT hu.weaken (fun p => budget p.1) (by ptime) (fun p => few p.1) (by ptime)
    (fun p ξ y => sums fun v => D.guess p.2 (((β, fun i => forge ξ.1 i.1 (ξ.2 i) (y i)), ξ.1), v))
    (by ptime [ptime_sums, ptime_forge]) (c := 1 / 8) (by norm_num)
  refine ((hidden 0).and (hidden 1)).mono fun ⟨a, s⟩ ⟨h₀, h₁⟩ => ?_
  refine (pr_solved_le fun y v => D.guess s (y, v)).trans
    ((add_le_add ((pr_decrypt_ne bias.le noise (many a)).trans (mul_one_div_two_pow_le (a := 2) (bits a) (by omega)))
      (Finset.sum_le_sum (g := fun _ => 1 / 8) fun β _ => ?_)).trans (by simp; norm_num))
  rcases F2.eq_zero_or_one β with rfl | rfl
  exacts [h₀, h₁]

end Steps

/-- The sizes: labels have at most s = 2^(u/3d) bits, and each of their bits is encrypted about s times. -/
theorem puzzle_sizes (r : ℕ) (pos : 0 < d) {η : ℝ} (bias : 0 < η) : ∃ u₀, ∀ u ≥ u₀, ∀ κ ≤ 2 ^ (u / (3 * d)),
    (r + 1) * (κ + κ) * (2 ^ u * 2 ^ (u / (3 * d))) < 2 ^ u * 2 ^ (u / d) ∧ (r + 1) * 2 ^ u * (κ + κ) ≤ 2 ^ (u + u) ∧
      (u + u + 2 : ℕ) ≤ (2 ^ u * 2 ^ (u / (3 * d)) : ℕ) * (η ^ 2 * (1 / (2 ^ u : ℕ) * (1 / 2))) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / η ^ 2)
  obtain ⟨u₀, root⟩ := exists_linear_le_root (4 * k + (2 * r + 3)) (show 0 < 3 * d by omega)
  refine ⟨u₀, fun u large κ short => ?_⟩
  have big := root u large
  have cube : (2 ^ (u / (3 * d))) ^ 3 ≤ 2 ^ (u / d) := (pow_mul ..).ge.trans (Nat.pow_le_pow_right two_pos
    ((Nat.le_div_iff_mul_le pos).2 ((mul_assoc ..).le.trans (Nat.div_mul_le_self ..))))
  have spos := Nat.two_pow_pos (u / (3 * d))
  generalize 2 ^ (u / (3 * d)) = s at *
  rw [add_mul] at big
  have blocks : 2 * r + 3 ≤ s := (Nat.le_mul_of_pos_right _ u.succ_pos).trans ((Nat.le_add_left ..).trans big)
  have few : (r + 1) * (κ + κ) * s < 2 ^ (u / d) :=
    calc _ ≤ (r + 1) * (s + s) * s := by gcongr
      _ = (2 * r + 2) * s ^ 2 := by ring
      _ < s * s ^ 2 := Nat.mul_lt_mul_of_pos_right blocks (by positivity)
      _ ≤ _ := le_trans (le_of_eq (by ring)) cube
  refine ⟨lt_of_eq_of_lt (by ring) (Nat.mul_lt_mul_of_pos_left few (Nat.two_pow_pos u)), ?_, ?_⟩
  · rw [pow_add]
    exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_left (2 ^ u)
      ((Nat.le_mul_of_pos_right _ spos).trans (few.le.trans (Nat.pow_le_pow_right two_pos (Nat.div_le_self ..)))))
  · have enough : (4 * k * (u + 1) : ℝ) ≤ s := by exact_mod_cast (Nat.le_add_right ..).trans big
    rw [div_lt_iff₀ (by positivity)] at hk
    refine le_of_le_of_eq (b := s * η ^ 2 / 2) ?_ (by push_cast; field_simp)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right enough (sq_nonneg η),
      mul_le_mul_of_nonneg_left hk.le (Nat.cast_nonneg (α := ℝ) u)]

/-- **Noisy parities and a weak pseudorandom function give a hard hint problem** (Proposition 12.2). The parities have
blocks of 2^u bits, the keys of the function are much shorter, and the labels are much longer. -/
theorem exists_hint (r : ℕ) (pos : 0 < d) (noise : ((unif N).pr fun z => ν z = 1) < 1 / 2) : ∃ F u₀, 0 < F ∧
    ∀ {T}, Regime T → ParitiesHard r ν d T → ∀ {α : Type} [HasInput α] {e : α → Unif.Tree} {u y n w D : α → ℕ},
      PTime e (fun a => 2 ^ u a) → PTime e (fun a => 2 ^ y a) → Listed e (fun a => V (4 * n a + 3)) → WithinBudget T u →
      (∀ a, u₀ ≤ u a ∧ F * u a ≤ y a ∧ w a ≤ u a / (3 * d) ∧ y a ≤ 4 * n a + 3) → HasFunction e n w D →
      HasHint e y := by
  let _ := Coded.ofFinite N
  obtain ⟨u₀, sizes⟩ := puzzle_sizes r pos (sub_pos.2 noise)
  -- The circuit for the labels depends only on the numbers (u, M, κ, π).
  let e₀ (p : ℕ × ℕ × ℕ × ℕ) : Unif.Tree := enc (2 ^ p.1, p.2)
  have hn : PTime e₀ fun p => 2 ^ p.1 := PTree.self.fst
  have hM : PTime e₀ fun p => p.2.1 := PTree.self.snd.fst
  have hκ : PTime e₀ fun p => p.2.2.1 := PTree.self.snd.snd.fst
  have hπ : PTime e₀ fun p => p.2.2.2 := PTree.self.snd.snd.snd
  have hI : Listed e₀ fun p => Fin (r + 1) × ZMod (2 ^ p.1) := by ptime
  have hν := (PTime.fintypeCard hI).mulNat hn
  obtain ⟨c, long⟩ :=
    exists_long_hint (e := e₀) (fun p => combinedLabels (ν := Fintype.card (Fin (r + 1) × ZMod (2 ^ p.1)) * 2 ^ p.1)
      (decrypt (R := Fin (r + 1)) (J := Fin p.2.2.1 ⊕ Fin p.2.2.1) (n := 2 ^ p.1) (M := p.2.1))) (by ptime)
      (by ptime) hκ hπ hn (ptime_combinedLabels (φ := fun p : ℕ × ℕ × ℕ × ℕ => decrypt (M := p.2.1)) hν hI (.fin hκ)
        (ptime_decrypt hn hM ((Listed.fin hκ).sum (.fin hκ))))
  refine ⟨3 * c + 1, u₀ + 4, Nat.succ_pos _, fun {T} hT hard α _ e u y n w D hu hy points budget fits function => ?_⟩
  obtain ⟨κ, π, f, hκ', hπ', short, -, program, secure⟩ := function
  have le {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  have narrow (a) : 2 ^ w a ≤ 2 ^ u a := le ((fits a).2.2.1.trans (Nat.div_le_self ..))
  have hM' : PTime e fun a => 2 ^ u a * 2 ^ (u a / (3 * d)) :=
    hu.mulNat (.powNat (.const 2) ((hu.log2.congr fun _ => Nat.log2_two_pow.symm).divNat (.const _))
      (hu.pbound.two_pow_of_le fun _ => Nat.div_le_self ..))
  let p (a : α) : ℕ × ℕ × ℕ × ℕ := (u a, 2 ^ u a * 2 ^ (u a / (3 * d)), κ a, π a)
  have hp : PTree e fun a => e₀ (p a) := hu.pair (hM'.pair (hκ'.pair hπ'))
  have fit (a) := sizes (u a) (by have := (fits a).1; omega) (κ a) ((short a).1.trans (le (fits a).2.2.1))
  have puzzles := hard.hardToSolve (J := fun a => Fin (κ a) ⊕ Fin (κ a)) (E := fun a => u a + u a) pos (sub_pos.2 noise)
    (sub_sub_cancel ..).symm hT hu budget hM' (by ptime) (fun a => by simpa using (fit a).1) (fun a => (fit a).2.2)
    fun a => by simpa using (fit a).2.1
  have hJ := (Listed.fin hκ').sum (.fin hκ')
  have hI' : Listed e fun a => Fin (r + 1) × ZMod (2 ^ u a) := hI.pull p hp
  have hν' := (PTime.fintypeCard hI').mulNat hu
  obtain ⟨coins, hdraw⟩ := ptime_draw (r := r) ν hu hM' hJ
  have oneBit := puzzles.combined (budget.negligible hT e) hu hI' (.fin hκ') coins (ptime_decrypt hu hM' hJ) hdraw
  have inhabited (a) : Nonempty (Fin (Fintype.card (Fin (r + 1) × ZMod (2 ^ (p a).1)) * 2 ^ (p a).1)) :=
    ⟨⟨0, Nat.mul_pos Fintype.card_pos (Nat.two_pow_pos _)⟩⟩
  refine long p (v₀ := fun _ => none) oneBit
    (secure.fewer_points points (.fin hy) fun a => by simpa using le (fits a).2.2.2) (program.mono narrow) hp hy .none
    (by ptime) (ptime_combinedDraw (draw := fun _ => draw ν) hν' hI' hdraw) fun a => ?_
  have size : (e₀ (p a)).size + 1 ≤ 2 ^ (3 * u a) := by
    have pos := Nat.two_pow_pos (u a)
    have := Nat.mul_le_mul_left (2 ^ u a) (le (Nat.div_le_self (u a) (3 * d)))
    have := Nat.le_mul_of_pos_left (2 ^ u a) pos
    have := (short a).1.trans (narrow a)
    have := (short a).2.trans (narrow a)
    have := le (show u a + u a + 4 ≤ 3 * u a by have := (fits a).1; omega)
    rw [pow_add, pow_add] at this
    show (enc (2 ^ u a)).size +
      ((enc (2 ^ u a * 2 ^ (u a / (3 * d)))).size + ((enc (κ a)).size + (enc (π a)).size + 1) + 1) + 1 + 1 ≤ _
    simp only [size_enc_nat]
    omega
  exact (Nat.pow_le_pow_left size c).trans ((pow_mul ..).ge.trans (le (le_trans (by nlinarith) (fits a).2.1)))

end NoAdvice
