import MALowerBound.Definitions.Classes
import MALowerBound.Background.MerlinArthur
import Shared.Complexity.Machines.Composition
import Shared.Complexity.Machines.OnePass
import Shared.Complexity.Machines.Time

/-! # Padding and time

If one language `U` is in NP or in MA, then `padded U k` is verified in time `n ^ (c k)`, with `c` independent of `k`.
The reason is that a single machine does the work for all `k`, and `k` can be put in front of its input in linear time.
-/

noncomputable section

namespace MALowerBound

open Complexity TuringMachine

/-- A fixed string is put in front of the input of a machine at a linear cost. -/
theorem exists_machine_with_prefix (u : List Bool) (M : TuringMachine) : ∃ (N : TuringMachine) (c : ℕ), ∀ x y t,
    M.Outputs (u ++ x) y t → N.Outputs x y (c * (x.length + 1) + t) := by
  induction u generalizing M with
  | nil => exact ⟨M, 0, by simp⟩
  | cons b u ih =>
    obtain ⟨P, prepends⟩ := OnePass.exists_machine (Q := Unit) (K := Unit) (fun q b _ => (q, fun _ => .keep, b)) () b
    obtain ⟨PM, composed⟩ := exists_comp P M
    obtain ⟨N, c, hN⟩ := ih PM
    refine ⟨N, c + 4 * u.length + 9, fun x y t h => (hN x y _ (composed (prepends (u ++ x)) (t := t) ?_)).mono ?_⟩
    · rwa [OnePass.output_of_copies fun _ _ => rfl]
    · rw [List.length_append]
      nlinarith [Nat.zero_le (u.length * x.length), Nat.zero_le x.length]

theorem codeLength_pair {X Y : Type} [Coded X] [Coded Y] (x : X) (y : Y) :
    codeLength (x, y) = codeLength x + codeLength y + 1 := congrArg (· + 1) List.length_append

/-- A test `q` in polynomial time is given `x`, further data `y`, and `|x| ^ k` in unary. If `y` has length
`O(|x| ^ j)` and `k ≤ j`, then the test takes time `O(|x| ^ ((c + 1) * j))`, where `c` depends only on `q`. -/
theorem exists_machine_padded {Y : Type} [Coded Y] (q : List Bool → ℕ → Y → Bool)
    (hq : PolyTime fun p : List Bool × ℕ × Y => q p.1 p.2.1 p.2.2) :
    ∃ c, ∀ k j B, 1 ≤ k → k ≤ j → ∃ (M : TuringMachine) (C : ℕ), ∀ x y, ∃ t,
      M.Outputs (encode (x, y)) [q x (x.length ^ k) y] t ∧
      (codeLength y ≤ B * (x.length ^ j + 1) → t ≤ C * (x.length ^ ((c + 1) * j) + 1)) := by
  have pad := PTime.paddedBy_bound fun p : ℕ × List Bool × Y => p.2.1.length ^ p.1
  obtain ⟨M, c, computes⟩ : PolyTimeIn (fun p : ℕ × List Bool × Y => p.2.1.length ^ p.1)
      fun p => q p.2.1 (p.2.1.length ^ p.1) p.2.2 :=
    (polyTimeIn_pow_iff (by ptime) (by ptime)).2 (hq.call (x := fun p : ℕ × List Bool × Y => (p.2.1, _, p.2.2))
      (.pair (by ptime) (pad.pair (by ptime))))
  obtain ⟨D, d, decodes⟩ := PTime.exists_machine (x := fun b : Bool => encode b) (y := fun b => [b])
    (.cons (.of_encode PTree.self) .nil)
  obtain ⟨MD, composed⟩ := exists_comp M D
  refine ⟨c, fun k j B pos le => ?_⟩
  obtain ⟨N, c', hN⟩ := exists_machine_with_prefix (true :: encode k) MD
  let K := codeLength k + B + 5
  refine ⟨N, (c' + 3 + 5 ^ d) * K ^ (c + 1) * 2 ^ c, fun x y =>
    ⟨_, hN (encode (x, y)) _ _ (composed (computes (k, x, y)) (decodes _)), fun short => ?_⟩⟩
  -- Every term of the time is at most a multiple of `z ^ (c + 1)`.
  have small : (encode (q x (x.length ^ k) y)).length + 2 ≤ 5 := by cases q x (x.length ^ k) y <;> decide
  have linear : x.length ≤ x.length ^ j := Nat.le_self_pow (by omega) _
  have padding : x.length ^ k ≤ x.length ^ j := by
    rcases x.length.eq_zero_or_pos with zero | long
    exacts [by simp [zero, Nat.zero_pow pos], Nat.pow_le_pow_right long le]
  have input : codeLength (k, x, y) + x.length ^ k + 1 ≤ K * (x.length ^ j + 1) := by
    simp only [codeLength_pair, K]
    linarith [codeLength_bits x, Nat.zero_le (codeLength k * x.length ^ j)]
  generalize hz : K * (x.length ^ j + 1) = z at input
  have first : codeLength (x, y) + 1 ≤ z ^ (c + 1) :=
    le_trans (by rw [codeLength_pair] at input; omega) (Nat.le_self_pow c.succ_ne_zero z)
  have one : 1 ≤ z ^ (c + 1) := by omega
  calc _ ≤ c' * z ^ (c + 1) + (2 * z ^ (c + 1) + z ^ (c + 1) + 5 ^ d * z ^ (c + 1)) :=
        add_le_add (Nat.mul_le_mul_left _ first) <| add_le_add (add_le_add (Nat.mul_le_mul_left _ <|
          (Nat.pow_le_pow_left input c).trans (Nat.pow_le_pow_right (by omega) c.le_succ)) one)
          ((Nat.pow_le_pow_left small d).trans (Nat.le_mul_of_pos_right _ one))
    _ = (c' + 3 + 5 ^ d) * K ^ (c + 1) * (x.length ^ j + 1) ^ (c + 1) := by rw [← hz, mul_pow]; ring
    _ ≤ _ := by
        rw [mul_assoc _ (2 ^ _), pow_mul']
        exact Nat.mul_le_mul_left _ (by simpa using add_pow_le (x.length ^ j).zero_le zero_le_one (c + 1))

/-- A bound that is polynomial in the padded input is `n ^ O(k)`. -/
theorem le_poly_of_padded {l : List Bool × ℕ → ℕ} (h : PTime enc l) :
    ∃ d, ∀ k x, 1 ≤ k → l (x, x.length ^ k) ≤ poly ((d + 1) * k) x.length := by
  obtain ⟨d, le⟩ := h.pbound.le_poly_of_size_le (m := fun p => max p.1.length p.2) 6 fun ⟨x, s⟩ => by
    have := codeLength_bits x
    rw [← codeLength_eq, codeLength_pair, codeLength_eq s, size_enc_nat]
    dsimp only
    omega
  refine ⟨d, fun k x pos => (le _).trans ?_⟩
  dsimp only
  rw [max_eq_right (Nat.le_self_pow (by omega) _), poly, poly, pow_mul']
  have : d + 1 ≤ (d + 1) * k := Nat.le_mul_of_pos_right _ pos
  rcases (x.length ^ k).eq_zero_or_pos with zero | long
  · have : (x.length ^ k) ^ d ≤ 1 := by simpa using Nat.pow_le_pow_left (zero.trans_le zero_le_one) d
    omega
  · have := Nat.pow_le_pow_right long (Nat.le_add_right d 1)
    omega

variable {U : Lang}

theorem padded_mem_NTIME (h : U ∈ NP) : ∃ c, ∀ k, 1 ≤ k → padded U k ∈ NTIME fun n => n ^ (c * k) := by
  classical
  obtain ⟨q, l, hq, hl, short, iff⟩ :=
    (PIn.of_mem (f := fun p : List Bool × ℕ => encode p) h PTime.self.encode).verifier (C := P)
  obtain ⟨d, le⟩ := le_poly_of_padded hl
  obtain ⟨c, machine⟩ := exists_machine_padded (fun x s w => decide (q (x, s) w)) <| PTime.polyTime <|
    (pIn_P.1 hq).pull (fun p : List Bool × ℕ × List Bool => ⟨(p.1, p.2.1), p.2.2⟩)
      ((PTree.self.fst.node PTree.self.snd.fst).node PTree.self.snd.snd)
  refine ⟨(c + 1) * (d + 1), fun k pos => ?_⟩
  have k_le : k ≤ (d + 1) * k := Nat.le_mul_of_pos_left _ d.succ_pos
  replace le := fun x => le k x pos
  rw [mul_assoc]
  generalize (d + 1) * k = j at *
  obtain ⟨M, C, outputs⟩ := machine k j (4 * j + 4) pos k_le
  refine ⟨M, C + j + 1, fun x => (iff (x, _)).trans (exists_congr fun w => ?_)⟩
  obtain ⟨t, out, time⟩ := outputs x w
  refine ⟨fun valid => ?_, fun accepted => by simpa using out.unique accepted.2⟩
  have length : w.length ≤ x.length ^ j + j := (short _ w valid).trans (le x)
  have below : x.length ^ j ≤ x.length ^ ((c + 1) * j) := pow_mul' x.length .. ▸ Nat.le_self_pow c.succ_ne_zero _
  have spare := Nat.zero_le (j * x.length ^ ((c + 1) * j))
  specialize time (by nlinarith only [codeLength_bits w, length, Nat.zero_le (j * x.length ^ j)])
  rw [decide_eq_true valid] at out
  exact ⟨by grind, out.mono (by grind)⟩

theorem padded_mem_MATIME (h : U ∈ MA) : ∃ c, ∀ k, 1 ≤ k → padded U k ∈ MATIME fun n => n ^ (c * k) := by
  classical
  obtain ⟨V⟩ := mem_MA_iff.1 h
  obtain ⟨d, le⟩ := le_poly_of_padded (l := fun p => V.length (encode p)) (by ptime)
  let verdict (x : List Bool) (s : ℕ) (y : List Bool × List Bool) : Bool :=
    V.Accepts (encode (x, s)) y.1 (coinBlock (V.length (encode (x, s))) 0 y.2)
  obtain ⟨c, machine⟩ := exists_machine_padded verdict (by simp only [verdict]; polytime)
  refine ⟨(c + 1) * (d + 1), fun k pos => ?_⟩
  have k_le : k ≤ (d + 1) * k := Nat.le_mul_of_pos_left _ d.succ_pos
  replace le := fun x => le k x pos
  rw [mul_assoc]
  generalize (d + 1) * k = j at *
  obtain ⟨M, C, outputs⟩ := machine k j (8 * j + 8) pos k_le
  refine ⟨M, fun x w r => verdict x (x.length ^ k) (w, r), j, C + j + 1, fun x => ⟨?_, fun w r hw hr => ?_, ?_⟩⟩
  · have below : x.length ^ j ≤ x.length ^ ((c + 1) * j) := pow_mul' x.length .. ▸ Nat.le_self_pow c.succ_ne_zero _
    grind [poly]
  · obtain ⟨t, out, time⟩ := outputs x (w, r)
    rw [poly] at hw hr
    exact out.mono ((time (by grind [codeLength_pair w r, codeLength_bits w, codeLength_bits r])).trans (by grind))
  · simp only [verdict, decide_eq_true_eq,
      fun w => coinProb_coinBlock (le x) (V.Accepts (encode (x, x.length ^ k)) w)]
    exact ⟨fun hx => (V.complete _ hx).imp fun w h => ⟨h.1.trans (le x), h.2⟩, fun hx w _ => V.sound _ hx w⟩

end MALowerBound
