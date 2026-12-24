import ThresholdCircuits.Simulation.Arithmetic
import ThresholdCircuits.Regions.Tiles

/-!
# Strings and totals in a random memory

The calls of a program share a uniformly random memory, which plays the part of the machine's guess. A call "writes" by
testing that the memory holds what it wants to write, and this scales its term by a known power of 2. In this way the
calls can send strings to their neighbours, and keep running totals.
-/

noncomputable section

namespace ThresholdCircuits.Simulation

open Finset
open Nat (ofBits)

variable {α A G V Test : Type}

/-- The probability that the memory holds given letters at given places. -/
theorem sum_agree [Fintype α] [DecidableEq α] [Fintype A] [DecidableEq A] (p : α → Prop) [DecidablePred p] (x : α → A) :
    Fintype.card A ^ #{i | p i} * ∑ z : α → A, (if ∀ i, p i → z i = x i then 1 else 0 : ℤ) =
      Fintype.card A ^ Fintype.card α := by
  simp only [← Fintype.prod_boole]
  rw [← Fintype.prod_sum fun i a => if p i → a = x i then (1 : ℤ) else 0, ← prod_const, prod_filter, ← prod_mul_distrib,
    ← card_univ (α := α), ← prod_const]
  exact prod_congr rfl fun i _ => by by_cases h : p i <;> simp [h]

/-- The running totals along a row of vertices are determined by the increments. -/
theorem sum_accumulators [Fintype Test] [DecidableEq Test] {n w : ℕ} (stat : Fin n → Test → ℕ)
    (small : ∀ k, ∑ i, stat i k < 2 ^ w) (g : (Test → ℕ) → ℤ) :
    ∑ acc : Fin (n + 1) → Test → Bits w,
      (if ∀ k, ofBits (acc 0 k) = 0 ∧ ∀ i : Fin n, ofBits (acc i.succ k) = ofBits (acc i.castSucc k) + stat i k
        then g fun k => ofBits (acc (.last n) k) else 0) = g fun k => ∑ i, stat i k := by
  have le (i k) : Fin.partialSum (stat · k) i ≤ ∑ j, stat j k :=
    ((List.take_sublist ..).sum_le_sum fun _ _ => Nat.zero_le _).trans_eq List.sum_ofFn
  choose acc value unique using fun i k => existsUnique_word ((le i k).trans_lt (small k))
  rw [Fintype.sum_eq_single acc, ite_eq_left (by simp [value, Fin.partialSum_succ])]
  · simp [value, Fin.partialSum, List.take_of_length_le, List.sum_ofFn]
  refine fun acc' ne => ite_eq_right fun h => ne (funext₂ fun i k => unique i k _ ?_)
  induction i using Fin.induction with
  | zero => simpa using (h k).1
  | succ i ih => exact ((h k).2 i).trans (by rw [Fin.partialSum_succ, ih])

variable {N B ℓ : ℕ}

/-- The block `z` begins with the length of the string `l`, and then has `n` letters of it. -/
abbrev Stores (n : ℕ) (z : Fin (B + 1) → Bits N) (l : List (Bits N)) : Prop :=
  ∀ t : Fin (B + 1), t ≤ n → z t = (numeral N l.length :: l).getD t default

/-- A block stores only one string. -/
theorem Stores.unique (hB : B < 2 ^ N) {n n' : ℕ} {z : Fin (B + 1) → Bits N} {l l' : Str (Bits N) B}
    (h : Stores n z l.1) (h' : Stores n' z l'.1) (hn : l.1.length ≤ n) (hn' : l'.1.length ≤ n') : l.1 = l'.1 := by
  have same (t : ℕ) (h₁ : t ≤ l.1.length) (h₂ : t ≤ l'.1.length) :=
    (h ⟨t, Nat.lt_succ_of_le (h₁.trans l.2)⟩ (h₁.trans hn)).symm.trans (h' _ (h₂.trans hn'))
  exact List.ext_getElem (numeral_inj (l.2.trans_lt hB) (l'.2.trans_lt hB) (same 0 (by omega) (by omega)))
    fun t h₁ h₂ => by simpa [h₁, h₂] using same (t + 1) h₁ h₂

variable [Fintype G] [DecidableEq G]

/-- A tile that finds its strings in the blocks `z`. It pads those that it sends to the length `ℓ`, so that the number
of bits that it writes depends only on `ℓ`. -/
def readTile (ℓ : ℕ) (T : (G × Bool → List (Bits N)) → ℤ) (z : G × Bool → Fin (B + 1) → Bits N) : ℤ :=
  ∑ s : G × Bool → Str (Bits N) B,
    (∏ k, if Stores (bif k.2 then ℓ else (s k).1.length) (z k) (s k).1 then 1 else 0) * T fun k => (s k).1

/-- **Tiles that share a block for each edge sum over all matching strings,** up to a power of 2. -/
theorem sum_readTile [Fintype V] [DecidableEq V] {Label : Type} (hB : B < 2 ^ N) (act : G → V → V)
    (T : V → Label → (G × Bool → List (Bits N)) → ℤ) (d : V → Label) {ℓ : V → ℕ} (hℓ : ∀ v, ℓ v ≤ B)
    (short : ∀ v s, T v (d v) s ≠ 0 → ∀ k, (s k).length ≤ ℓ v) :
    Fintype.card (Bits N) ^ (Fintype.card G * ∑ v, (ℓ v + 1)) * ∑ z : (G × V) × Fin (B + 1) → Bits N,
        ∏ v, readTile (ℓ v) (T v (d v)) (fun k t => z ((k.1, bif k.2 then v else act k.1 v), t)) =
      Fintype.card (Bits N) ^ Fintype.card ((G × V) × Fin (B + 1)) *
        ∑ s : V → G × Bool → Str (Bits N) B, tileValue act T fun v => (d v, s v) := by
  classical
  have written : #{i : (G × V) × Fin (B + 1) | i.2 ≤ ℓ i.1.2} = Fintype.card G * ∑ v, (ℓ v + 1) := by
    have block (v : V) : ∑ t : Fin (B + 1), (if t ≤ ℓ v then 1 else 0) = ℓ v + 1 := by
      simpa [hℓ v] using Fin.card_filter_val_lt (n := B + 1) (m := ℓ v + 1)
    simp only [card_filter, Fintype.sum_prod_type, block, sum_const, card_univ, smul_eq_mul]
  simp only [readTile, Fintype.prod_sum, prod_mul_distrib, Fintype.prod_boole]
  rw [← written, sum_comm, mul_sum, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_mul, ← mul_assoc, tileValue, ← boole_mul, ← mul_assoc]
  refine mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun ne => ?_)
  replace short (v : V) := short v _ (prod_ne_zero_iff.1 ne v (mem_univ v))
  split_ifs with matched
  · -- The receivers only repeat the tests of the senders.
    rw [mul_one, ← sum_agree (fun i : (G × V) × Fin (B + 1) => i.2 ≤ ℓ i.1.2) fun i =>
      (numeral N (s i.1.2 (i.1.1, true)).1.length :: (s i.1.2 (i.1.1, true)).1).getD i.2 default]
    refine congrArg _ (sum_congr rfl fun z _ =>
      if_congr ⟨fun h i => h i.1.2 (i.1.1, true) i.2, fun h v ⟨g, sends⟩ t => ?_⟩ rfl rfl)
    cases sends
    · simp only [show (s v (g, false)).1 = _ from matched v g]
      exact fun ht => h ((g, act g v), t) (ht.trans (short ..))
    · exact h ((g, v), t)
  rw [mul_zero, sum_eq_zero (s := (univ : Finset (_ → Bits N))), mul_zero]
  exact fun z _ => ite_eq_right fun h => matched fun v g =>
    (h v (g, false)).unique hB (h (act g v) (g, true)) le_rfl (short ..)

/-- Finding `q` strings in the memory costs a constant for each of their bits. -/
theorem cheap_readTile {Ω Ω' ι ι' : Type} {cells : Ω → ι → ℕ} {cells' : Ω' → ι' → ℕ} {S m q : ℕ}
    {T : Ω → (G × Bool → List (Bits N)) → ℤ} (cheap : CheapOnStrings (bitCode N) cells S m T)
    (short : ∀ ω s, T ω s ≠ 0 → ∀ k, (s k).length ≤ ℓ) (hq : Fintype.card (G × Bool) = q) (hℓ : ℓ ≤ B) (N0 : 0 < N)
    {φ : Ω' → Ω} {z : Ω' → G × Bool → Fin (B + 1) → Bits N} (hφ : ∀ i, IsCell cells' fun ω => cells (φ ω) i)
    (hz : ∀ k t, IsLetter (bitCode N) cells' (z · k t)) :
    Cheap cells' ((B + 1) ^ q * (S + 13 * (q * ((ℓ + 1) * N)) + 1) + 1) (m + 5 * (q * ((ℓ + 1) * N)) + 1)
      fun ω => readTile ℓ (T (φ ω)) (z ω) := by
  have term : CheapOnStrings (bitCode N) cells' (q * ((ℓ + 1) * (N * 9 + 1) + 1) + 1 + S)
      (q * ((ℓ + 1) * (N * 2 + 1) + 1) + 1 + m)
      fun ω s => (∏ k, if Stores (bif k.2 then ℓ else (s k).length) (z ω k) (s k) then 1 else 0) * T (φ ω) s := by
    intro _ _ cells₂ ψ s hψ hs
    have entry := cheap _ _ cells₂ (fun ω => φ (ψ ω)) s (fun i => (hφ i).comp hψ) hs
    choose n hs using hs
    by_cases hn : ∀ k, n k ≤ ℓ
    swap
    · exact (Cheap.const 0).congr fun ω => by_contra fun ne =>
        hn fun k => (hs k).length ω ▸ short _ _ (right_ne_zero_of_mul ne) k
    refine .mul (hq ▸ .prod_univ fun k => ?_) entry
    have le : (bif k.2 then ℓ else n k) ≤ ℓ := by cases k.2; exacts [hn k, le_rfl]
    have letters := Cheap.prod_univ fun t : Fin ((bif k.2 then ℓ else n k) + 1) =>
      IsLetter.eq (fun j => (hz k ⟨t, by omega⟩ j).comp hψ) (((hs k).cons (.const (numeral N (n k)))).getD t default)
    refine (letters.mono ?_ ?_).congr fun ω => ?_
    iterate 2 exact Nat.succ_le_succ (Nat.mul_le_mul_right _ (by simpa using le))
    simp only [Stores, (hs k).length]
    split_ifs with stores
    · exact (prod_eq_one fun t _ => ite_eq_left (stores _ t.is_le)).symm
    · obtain ⟨t, ht, ne⟩ := not_forall₂.1 stores
      exact (prod_eq_zero (mem_univ ⟨t, by omega⟩) (ite_eq_right ne)).symm
  have := Nat.le_mul_of_pos_right (q * (ℓ + 1)) N0
  refine (term.sum (ℓ := ℓ) (fun ω s ne => short _ s (right_ne_zero_of_mul ne)) B).mono ?_ ?_ <;> rw [hq]
  · refine Nat.succ_le_succ (Nat.mul_le_mul_left _ ?_)
    simp only [bitCode]
    linarith only [this, Nat.zero_le (q * ℓ), Nat.zero_le (q * N)]
  · simp only [bitCode]
    linarith only [this, Nat.zero_le (q * ℓ), Nat.zero_le (q * N)]

end ThresholdCircuits.Simulation
