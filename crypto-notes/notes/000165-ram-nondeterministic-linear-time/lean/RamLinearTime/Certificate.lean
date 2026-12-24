import RamLinearTime.Certificate.Packets
import RamLinearTime.Certificate.Recursion
import RamLinearTime.Background.LogStar

/-!
# The certificate is short, and its replays are fast

This is Section 5 of the paper, with the count of Lemma 6.2. No machine appears in it.

1. `exists_scale`: some cut of the steps into phases and blocks leaves few records within a phase.
2. `routing`: the records are bundled into packets, which form a sparse network between the blocks.
3. `exists_xors`: on any such network, a few XORs let every block be replayed by rerunning a small fraction of the others. This is the
   coding scheme. It rests on exchanging letters (`Certificate.Orbits`), random labels (`Certificate.Labels`) and a recursion through the
   phases (`Certificate.Recursion`).

The number of blocks is three exponentials above the number of phases, so there is room for `Θ(log* t)` rounds in the first step.
-/

namespace RamLinearTime

open Finset Certificate

/-- **A plan at one scale,** with `a` phases of `b` blocks each. It lists the records that stay within a phase. Beyond that, both its XORs
and its replays are about as long as one phase. -/
theorem exists_plan_of_scale (cell : ℕ → ℕ) {a b A B L : ℕ} (large : 16 ≤ a) (blocks : A = 2 ^ 2 ^ 2 ^ a) (phases : A = a * b)
    (pos : 0 < B) (packets : B = A ^ 2 * L) : ∃ P : Plan cell, P.blocks * P.blockLength = A * B ∧ P.names = A ^ 4 ∧
      P.size ≤ #{i ∈ records cell (A * B) B | i / (B * b) = nextAccess cell i / (B * b)} + 3 * (B * b) ∧
      ∀ q, P.work q ≤ 3 * (B * b) := by
  have some : 0 < A := blocks ▸ Nat.two_pow_pos _
  have net : Phased (network cell A B L) A (2 * A ^ 2) a (· / b) :=
    ⟨sparse_network pos packets, some, fun _ _ => Nat.div_le_div_right, fun p lt => Nat.div_lt_of_lt_mul (by rwa [mul_comm, ← phases])⟩
  obtain ⟨xors, K, termsPos, terms, short, tests⟩ := exists_xors net large blocks
  choose rerun mem replayable few using tests
  refine ⟨⟨routing cell pos packets, _, K, termsPos, terms, rerun, fun q lt => ⟨mem q lt, replayable q⟩⟩, rfl, rfl, ?_, fun q => ?_⟩
  · have within := (Nat.mul_le_mul_right L (card_image_le (f := ({·} : ℕ → Finset ℕ)))).trans
      (card_packets_between (cell := cell) (A := A) (B := B) fun p q => p / b = q / b)
    have coded : #xors * L ≤ 2 * (B * b) :=
      calc _ ≤ b * (2 * A ^ 2) * L :=
            Nat.mul_le_mul_right L (Nat.le_of_mul_le_mul_left (c := a) (by rwa [← mul_assoc, ← phases, mul_comm a]) (by omega))
        _ = _ := by rw [packets]; ring
    have blanks : B ≤ B * b := Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left (phases ▸ some))
    simp only [Nat.div_div_eq_div_mul, ← packets] at within
    refine (Nat.mul_le_mul_right L (card_union_le ..)).trans ?_
    rw [add_mul, listed]
    omega
  · have few : #(rerun q) * K ≤ b := Nat.le_of_mul_le_mul_left (c := a) (by rw [← phases, mul_comm]; exact few q) (by omega)
    calc _ ≤ #(rerun q) * K * B + #(rerun q) * (2 * A ^ 2) * L * K :=
          Nat.add_le_add (Nat.mul_le_mul_right B (Nat.le_mul_of_pos_right _ termsPos))
            (Nat.mul_le_mul_right K (Nat.mul_le_mul_right L (net.card_reader_mem _)))
      _ = 3 * (B * (#(rerun q) * K)) := by rw [packets]; ring
      _ ≤ _ := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left B few)

theorem tower_dvd_tower : ∀ {j k : ℕ}, j ≤ k → tower j ∣ tower k
  | 0, _, _ => by simp
  | _ + 1, _ + 1, le => by simpa only [tower_succ] using pow_dvd_pow 2 (tower_strictMono.monotone (Nat.le_of_succ_le_succ le))

/-- **The best of `g` rounds saves a factor of order `g`.** Round `h` has `tower (g + 3 h)` phases. -/
theorem exists_plan_of_rounds (cell : ℕ → ℕ) {g t : ℕ} (large : 16 ≤ g) (pos : 0 < t) (dvd : tower (4 * g) ^ 3 ∣ t) :
    ∃ P : Plan cell, P.blocks * P.blockLength = t ∧ P.names ≤ tower (4 * g) ^ 4 ∧ P.size * g ≤ 4 * t ∧ ∀ q, P.work q * g ≤ 4 * t := by
  have cube {h : ℕ} (le : h ≤ g) : tower (g + 3 * h) ^ 3 ∣ t := (pow_dvd_pow_of_dvd (tower_dvd_tower (by omega)) 3).trans dvd
  obtain ⟨h, lt, few⟩ := exists_scale cell t (g := g) (by omega) (fun h => t / tower (g + 3 * h)) fun h h' le le' =>
    Nat.div_dvd_div_left ((dvd_pow_self _ (by omega)).trans (cube le')) (tower_dvd_tower (by omega))
  have phases : g ≤ tower (g + 3 * h) := le_trans (by omega) (lt_tower _).le
  have blocks : tower (g + 3 * (h + 1)) = 2 ^ 2 ^ 2 ^ tower (g + 3 * h) := by simp only [← tower_succ]; rfl
  have names : tower (g + 3 * (h + 1)) ≤ tower (4 * g) := tower_strictMono.monotone (by omega)
  obtain ⟨b, perPhase⟩ : tower (g + 3 * h) ∣ tower (g + 3 * (h + 1)) := tower_dvd_tower (by omega)
  obtain ⟨L, steps⟩ := cube (h := h + 1) lt
  generalize tower (g + 3 * h) = a, tower (g + 3 * (h + 1)) = A at *
  obtain ⟨B, packets, rfl⟩ : ∃ B, B = A ^ 2 * L ∧ t = A * B := ⟨_, rfl, by rw [steps]; ring⟩
  have total : A * B = B * b * a := by rw [perPhase]; ring
  rw [Nat.mul_div_cancel_left B (Nat.pos_of_mul_pos_right pos), Nat.div_eq_of_eq_mul_left (by omega) total] at few
  have phase : B * b * g ≤ A * B := total ▸ Nat.mul_le_mul_left _ phases
  obtain ⟨P, steps, eq, size, work⟩ := exists_plan_of_scale cell (large.trans phases) blocks perPhase (Nat.pos_of_mul_pos_left pos) packets
  refine ⟨P, steps, eq ▸ Nat.pow_le_pow_left names 4, (Nat.mul_le_mul_right g size).trans ?_,
    fun q => (Nat.mul_le_mul_right g (work q)).trans ?_⟩
  · rw [add_mul, mul_assoc 3]; omega
  · rw [mul_assoc 3]; omega

/-- **Every pattern of memory accesses has a good plan.** It covers the steps `0, …, t`; its names are so short that `log* t` of them
fit in a word; and both its XORs and its replays are `O(t / log* t)`. -/
theorem exists_plan : ∃ C t₀ : ℕ, ∀ (cell : ℕ → ℕ) (t : ℕ), t₀ ≤ t → ∃ P : Plan cell,
    (t < P.blocks * P.blockLength ∧ P.blocks * P.blockLength ≤ 2 * t) ∧ P.names ^ logStar t ≤ t ∧
    P.size * logStar t ≤ C * t ∧ ∀ q < P.blocks, P.work q * logStar t ≤ C * t := by
  obtain ⟨t₀, large⟩ := Filter.eventually_atTop.1 (eventually_le_logStar 128)
  refine ⟨72, t₀, fun cell t le => ?_⟩
  -- Take about `(log* t) / 8` rounds. The number `A` of blocks in the last is then two exponentials below `t`, with much to spare.
  obtain ⟨g, sixteen, below, above⟩ : ∃ g, 16 ≤ g ∧ 4 * g + 2 < logStar t ∧ logStar t ≤ 9 * g :=
    ⟨logStar t / 8, by have := large t le; omega⟩
  have plans (t') := exists_plan_of_rounds cell (t := t') sixteen
  have room : 2 ^ 2 ^ tower (4 * g) < t := by simpa only [tower_succ] using lt_logStar_iff.1 below
  have many := lt_tower (4 * g)
  generalize tower (4 * g) = A at plans room many
  have tiny {e : ℕ} (le : e ≤ 24 * A) : A ^ e ≤ t :=
    calc A ^ e ≤ 2 ^ (A * e) := pow_mul 2 A e ▸ Nat.pow_le_pow_left Nat.lt_two_pow_self.le e
      _ ≤ 2 ^ (24 * A ^ 2) := Nat.pow_le_pow_right Nat.two_pos ((Nat.mul_le_mul_left A le).trans_eq (by ring))
      _ ≤ t := (Nat.pow_le_pow_right Nat.two_pos (sq_le_two_pow (by omega))).trans room.le
  -- Round `t` up to a multiple of `A³`.
  obtain ⟨t', dvd, lt, le⟩ : ∃ t', A ^ 3 ∣ t' ∧ t < t' ∧ t' ≤ t + t :=
    ⟨A ^ 3 * (t / A ^ 3 + 1), dvd_mul_right .., Nat.lt_mul_div_succ t (Nat.pow_pos (by omega)),
      Nat.add_le_add (Nat.mul_div_le t (A ^ 3)) (tiny (by omega))⟩
  obtain ⟨P, steps, names, size, work⟩ := plans t' (by omega) dvd
  have gain {x : ℕ} (h : x * g ≤ 4 * t') : x * logStar t ≤ 72 * t :=
    (Nat.mul_le_mul_left x above).trans (by rw [mul_left_comm]; omega)
  exact ⟨P, by omega, (Nat.pow_le_pow_left names _).trans (pow_mul A 4 _ ▸ tiny (by omega)), gain size, fun q _ => gain (work q)⟩

end RamLinearTime
