import RangeAvoidance.HardLanguage.StackMachine
import Shared.Complexity.Classes.Oracle
import Shared.Complexity.PolyTime.Binary.Nat
import Shared.Complexity.PolyTime.Tactic

/-!
# Short descriptions of circuits (Lemma 11.1)

The instructions and the addresses of a program are the digits of one number. For a circuit of size `2 ^ m / m` this number
has fewer bits than the truth table, since an address has only `m - log m + O(1)` bits.
-/

noncomputable section

namespace RangeAvoidance

open Complexity Filter

/-- The lowest `n` digits of `D` in the base `b`. -/
def lowDigits (b n D : ℕ) : List ℕ := Nat.digitsAppend b n (D % b ^ n)

theorem lowDigits_eq {b : ℕ} (hb : 1 < b) (n D : ℕ) : lowDigits b n D = (List.range n).map fun k => D % b ^ n / b ^ k % b := by
  refine List.ext_getElem ((Nat.length_digitsAppend hb n (Nat.mod_lt _ (by positivity))).trans (by simp)) fun k _ _ => ?_
  simp only [List.getElem_map, List.getElem_range, ← Nat.getD_digits _ _ hb, lowDigits, Nat.digitsAppend, List.getElem_append]
  split <;> simp [*]

/-- Any digits can be put below a given number. -/
theorem exists_digits {b : ℕ} (hb : 1 < b) (high n : ℕ) (l : List ℕ) (short : l.length ≤ n) (small : ∀ d ∈ l, d < b) :
    ∃ D k, D / b ^ n = high ∧ lowDigits b n D = l ++ List.replicate k 0 := by
  obtain ⟨low, lt : low < b ^ n, eq⟩ := (Nat.bijOn_digitsAppend hb n).surjOn
    (a := l ++ List.replicate (n - l.length) 0) ⟨by simp [short], by grind⟩
  refine ⟨low + b ^ n * high, n - l.length, ?_, by rw [lowDigits, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt, eq]⟩
  rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt lt, zero_add]

/-- The value at `x` of the circuit with `m` inputs and size `s` that the number `D` describes. -/
def described (A : Lang) (m s D : ℕ) (x : List Bool) : Bool :=
  Stack.result A (lowDigits 20 (4 * s + 1) D) (lowDigits (m + s + 2) (s + 1) (D / 20 ^ (4 * s + 1))) x

theorem exists_description {A : Lang} {m s : ℕ} {f : (Fin m → Bool) → Bool} (h : InOracleSize A f s) :
    ∃ D < (m + s + 2) ^ (s + 1) * 20 ^ (4 * s + 1), ∀ x, described A m s D (List.ofFn x) = f x := by
  obtain ⟨ops, addresses, valid, small, short, few, right⟩ := Stack.exists_program h
  obtain ⟨high, _, zero, eq⟩ := exists_digits (by omega) 0 _ _ few small
  obtain ⟨D, _, div, eq'⟩ := exists_digits (by omega) high _ _ short valid
  refine ⟨D, (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))).1 ?_, fun x => by rw [described, div, eq, eq', right]⟩
  exact div ▸ Nat.lt_of_div_eq_zero (Nat.pow_pos (by omega)) zero

/-- For the size `2 ^ m / m`, the descriptions have fewer than `2 ^ m` bits. -/
theorem descriptions_le {m s : ℕ} (large : 640000 ≤ m) (size : s = 2 ^ m / m) :
    (m + s + 2) ^ (s + 1) * 20 ^ (4 * s + 1) ≤ 2 ^ (2 ^ m - 1) := by
  have grows (k : ℕ) : (k + 6 + 2) * (k + 6) ≤ 2 ^ (k + 6) := by
    induction k with
    | zero => decide
    | succ k ih => rw [show k + 1 + 6 = k + 6 + 1 from rfl, Nat.pow_succ]; nlinarith
  have many : m + 2 ≤ s := by
    have := grows (m - 6)
    rw [Nat.sub_add_cancel (by omega)] at this
    exact size ▸ (Nat.le_div_iff_mul_le (by omega)).2 this
  have fits : m * s ≤ 2 ^ m := size ▸ Nat.mul_div_le _ _
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have address : (k + 1 + s + 2) * 20 ^ 4 ≤ 2 ^ k := by
    have := Nat.mul_le_mul_right s large
    rw [Nat.pow_succ] at fits
    omega
  calc _ ≤ (k + 1 + s + 2) ^ (s + 1) * 20 ^ (4 * (s + 1)) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ 2 ^ (k * (s + 1)) := by rw [Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]; exact Nat.pow_le_pow_left address _
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by rw [Nat.succ_mul] at fits; rw [Nat.mul_succ]; omega)

/-! ## Descriptions are evaluated in polynomial time -/

variable {α : Type} {e : α → Tree} {x : α → List Bool}

theorem Stack.oTime_result (A : Lang) {ops addresses : α → List ℕ} (hops : PTime e ops) (hadds : PTime e addresses)
    (hx : PTime e x) : OTime e (fun a => Stack.result A (ops a) (addresses a) (x a)) fun _ => A.boolIndicator := by
  let state (a : α) (i : ℕ) := Stack.run A ((ops a).take i) ([], [], false :: true :: x a, addresses a)
  have next (a i) (hi : i < (ops a).length) :
      state a (i + 1) = Stack.step (A.boolIndicator (state a i).2.1) (state a i) ((ops a).getD i 0) := by
    simp only [state, List.take_succ_eq_append_getElem hi, Stack.run_append]
    simp [Stack.run, hi]
  -- A step makes no list longer by more than one.
  let Small (a : α) (n : ℕ) (S : Stack.State) := S.1.length ≤ n ∧ S.2.1.length ≤ n ∧ S.2.2.1.length ≤ n ∧
    S.2.2.2.Sublist (addresses a)
  have small (a i) (hi : i ≤ (ops a).length) : Small a ((x a).length + 2 + i) (state a i) := by
    induction i with
    | zero => simp [Small, state, Stack.run]
    | succ i ih =>
      obtain ⟨_, _, _, rest⟩ := ih (by omega)
      have tail := (List.tail_sublist _).trans rest
      rw [next a i hi, Stack.step]
      repeat' split
      all_goals refine ⟨?_, ?_, ?_, ‹_›⟩ <;> (try simp) <;> omega
  have lists := SmallIf.length_le (show PTime e fun a => (x a).length + 2 + (ops a).length by ptime).pbound (Bounded.const Bool)
  obtain ⟨b, hb, le⟩ := lists.prod <| lists.prod <| lists.prod
    (show SmallIf e fun a (l : List ℕ) => l.Sublist (addresses a) from ⟨_, hadds.size, fun _ _ => size_enc_le_of_sublist⟩)
  have last := OTime.recurrence_of_small (O := fun _ => A.boolIndicator) (σ := state)
    (fun a i S => Stack.step (A.boolIndicator S.2.1) S ((ops a).getD i 0)) next hops.length
    (show PTime e fun a => (([], [], false :: true :: x a, addresses a) : Stack.State) by ptime)
    ((OTime.ask (q := fun p : Σ _ : Σ _ : α, ℕ, Stack.State => p.2.2.1) (by ptime)).apply
      (fun p answer => Stack.step answer p.2 ((ops p.1.1).getD p.1.2 0)) (by unfold Stack.step Stack.gateValue; ptime))
    hb fun a i hi => le a _ (let ⟨_, _, _, rest⟩ := small a i hi; ⟨by omega, by omega, by omega, rest⟩)
  exact (last.apply fun _ S => S.1.headD false).congr fun a => by simp only [state, List.take_length, Stack.result]

theorem ptime_lowDigits {b n D : α → ℕ} (hb : PTime e b) (hn : PTime e n) (hD : BTime e D) (base : ∀ a, 1 < b a) :
    PTime e fun a => lowDigits (b a) (n a) (D a) := by
  have : PTime (ext e fun _ => ℕ) fun p => D p.1 % b p.1 ^ n p.1 / b p.1 ^ p.2 % b p.1 :=
    .modBinary ((hD.modNat (hb.btime.powNat hn)).weaken.divNat (hb.weaken.btime.powNat .var)) hb.weaken fun p => (base p.1).le
  simp only [lowDigits_eq (base _)]
  ptime

theorem oTime_described (A : Lang) {m s D : α → ℕ} (hm : PTime e m) (hs : PTime e s) (hD : BTime e D) (hx : PTime e x) :
    OTime e (fun a => described A (m a) (s a) (D a) (x a)) fun _ => A.boolIndicator :=
  Stack.oTime_result A (ptime_lowDigits (.const 20) (by ptime) hD fun _ => by omega)
    (ptime_lowDigits (by ptime) (by ptime) (hD.divNat ((BTime.const 20).powNat (by ptime))) fun _ => by omega) hx

end RangeAvoidance
