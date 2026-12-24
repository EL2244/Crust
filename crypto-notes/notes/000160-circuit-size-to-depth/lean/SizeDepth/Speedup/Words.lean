import SizeDepth.Uniform.Numbers
import SizeDepth.Uniform.Recursion

/-!
# The main theorem for sequences of words

A step of a machine produces a few words of `d` bits, where a gate produces one bit. We write the words one after another and
apply the main theorem to this sequence of bits. It is longer by a factor `O(d)`, so `H` grows by the fourth root of that.
-/

noncomputable section

namespace SizeDepth

open Complexity

variable {Ω ι ν ρ : Type} [Coded ι] [Coded ν] [DecidableEq ν] [Finite ρ] {e : Ω → Tree} {x : Ω → ι → Bool}
  {v : Ω → ρ → ℕ → ℕ} {d g w t k N H : Ω → ℕ}

/-- The parameters together with a number below `n`. -/
abbrev Below (n : Ω → ℕ) : Type := {p : Σ _ : Ω, Binary ℕ // p.2.val < n p.1}

/-- The first `k` terms of a sequence, followed by zeros. -/
def upTo (k : ℕ) (f : ℕ → ℕ) (i : ℕ) : ℕ := if i < k then f i else 0

/-- The answers to the questions "was the word `r` of step `i` equal to `a`?" for the steps before `k`. -/
def history (v : ρ → ℕ → ℕ) (k : ℕ) (question : ρ × Binary ℕ × Binary ℕ) : Bool :=
  upTo k (v question.1) question.2.1.val = question.2.2.val

/-- A numbering of a finite type. -/
def number (r : ρ) : ℕ := Finite.equivFin ρ r

theorem number_lt (r : ρ) : number r < Nat.card ρ := Fin.isLt _

@[simp] theorem number_inj {r s : ρ} : number r = number s ↔ r = s := by simp [number, Fin.val_inj]

namespace Words

open Classical in
/-- The words of the first `t` steps, written one after another with `w` digits each. -/
def bit (v : ρ → ℕ → ℕ) (w t n : ℕ) : Bool :=
  n / w / Nat.card ρ < t ∧ ∃ r, n / w % Nat.card ρ = number r ∧ (v r (n / w / Nat.card ρ)).testBit (n % w) = true

/-- The place of digit `l` of the word `r` of step `i`. -/
def place (w i : ℕ) (r : ρ) (l : ℕ) : ℕ := l + w * (number r + Nat.card ρ * i)

theorem bit_place (v : ρ → ℕ → ℕ) {w t i l : ℕ} (r : ρ) (hi : i < t) (hl : l < w) :
    bit v w t (place w i r l) = (v r i).testBit l := by
  have hr := number_lt r
  simp [bit, place, Nat.add_mul_div_left _ _ (show 0 < w by omega), Nat.add_mul_div_left _ _ (show 0 < Nat.card ρ by omega),
    Nat.div_eq_of_lt hl, Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hr, hi]

theorem place_lt {w k i l : ℕ} (r : ρ) (hi : i < k) (hl : l < w) : place w i r l < w * (Nat.card ρ * k) := by
  have digits {a b m n : ℕ} (ha : a < m) (hb : b < n) : a + m * b < m * n :=
    Nat.lt_of_lt_of_le (by rw [Nat.mul_succ]; omega) (Nat.mul_le_mul_left m hb)
  exact digits hl (digits (number_lt r) hi)

/-- Formulas for the first `N` bits give formulas for the words that lie among them. -/
theorem checkable_upTo (hw : PTime e w) (short : HasBits w d) (lt : ∀ ω r, ∀ i < t ω, v ω r i < 2 ^ w ω)
    (hk : BTime e k) (early : ∀ ω, k ω ≤ t ω) (among : ∀ ω, w ω * (Nat.card ρ * k ω) ≤ N ω)
    (bits : Definable (ext e fun _ => Binary ℕ) (fun p => p.2.val < N p.1 ∧ bit (v p.1) (w p.1) (t p.1) p.2.val = true) ν
      (fun p => x p.1) (fun p => d p.1) fun p => g p.1)
    (r : ρ) : CheckableSeq e (fun ω => upTo (k ω) (v ω r)) ν x d g := by
  refine Checkable.of_bits (Q := fun p l => p.2.val < k p.1 ∧ place (w p.1) p.2.val r l < N p.1 ∧
      bit (v p.1) (w p.1) (t p.1) (place (w p.1) p.2.val r l) = true) hw.weaken (short.comp _) (fun p => ?_)
    (.and (.of_pdec (by polytime)) (bits.pull
      (fun q : Σ _ : (Σ _ : Ω, Binary ℕ), Binary ℕ => ⟨q.1.1, ⟨place (w q.1.1) q.1.2.val r q.2.val⟩⟩)
      (.ext_mk (by ptree) (by polytime)))) fun p l hl => ?_ <;> simp only [upTo] <;> split
  · exact lt _ _ _ (‹_ < _›.trans_le (early _))
  · exact Nat.two_pow_pos _
  · rename_i hi
    simp [hi, (place_lt r hi hl).trans_le (among _), bit_place _ r (hi.trans_le (early _)) hl]
  · simp [*]

variable [Coded ρ]

/-- Questions about the earlier steps are answered from the earlier bits. -/
theorem definable_history (hd : PTime e d) (lt : ∀ ω r, ∀ i < t ω, v ω r i < 2 ^ d ω) (hk : BTime e k)
    (early : ∀ ω, k ω ≤ t ω) (among : ∀ ω, d ω * (Nat.card ρ * k ω) ≤ N ω) :
    Definable (ext e fun _ => ρ × Binary ℕ × Binary ℕ) (fun p => history (v p.1) (k p.1) p.2 = true) Empty
      (fun p => Sum.elim (x p.1) fun j : Binary ℕ => decide (j.val < N p.1) && bit (v p.1) (d p.1) (t p.1) j.val)
      (fun p => d p.1) fun _ => 0 := by
  have past (r) : CheckableSeq e (fun ω => upTo (k ω) (v ω r)) Empty
      (fun ω => Sum.elim (x ω) fun j : Binary ℕ => decide (j.val < N ω) && bit (v ω) (d ω) (t ω) j.val) d fun _ => 0 :=
    checkable_upTo hd (.of_le_two_pow fun _ => Nat.lt_two_pow_self.le) lt hk early among
      ((Definable.lookup (i := fun p => Sum.inr p.2) (.inr .var)).congr (by simp)) r
  exact Definable.congr (P := fun p => ∃ r, p.2.1 = r ∧ upTo (k p.1) (v p.1 r) p.2.2.1.val = p.2.2.2.val)
    (.exists_finite fun r => .and (.of_pdec (by polytime)) (past r).eq) (by simp [history])

/-- If each word is found from the earlier steps, then each bit is found from the earlier bits. -/
theorem definable_bit (hd : PTime e d) (ht : BTime e t) (lt : ∀ ω r, ∀ i < t ω, v ω r i < 2 ^ d ω)
    (step : ∀ r, Checkable (sub (ext e fun _ => Binary ℕ) fun p => p.2.val < t p.1) (fun p => v p.1.1 r p.1.2.val) Empty
      (fun p => Sum.elim (x p.1.1) (history (v p.1.1) p.1.2.val)) (fun p => d p.1.1) fun _ => 0) :
    Definable (ext e fun _ => Binary ℕ) (fun p => bit (v p.1) (d p.1) (t p.1) p.2.val = true) Empty
      (fun p => Sum.elim (x p.1) fun j : Binary ℕ => decide (j.val < p.2.val) && bit (v p.1) (d p.1) (t p.1) j.val)
      (fun p => d p.1) fun _ => 0 := by
  classical
  refine Definable.congr ?_ fun _ => decide_eq_true_iff
  refine .guard (by polytime) (.exists_finite fun r => .and (.of_pdec (by polytime)) ?_)
  refine .subst_right (y := fun p => history (v p.1.1) (p.1.2.val / d p.1.1 / Nat.card ρ)) ?_ ?_
  · -- Guess the word in which the bit lies.
    have word := (step r).pull (e' := sub (ext e fun _ => Binary ℕ) fun p => p.2.val / d p.1 / Nat.card ρ < t p.1)
      (fun p => ⟨⟨p.1.1, ⟨p.1.2.val / d p.1.1 / Nat.card ρ⟩⟩, p.2⟩) (.sub_mk (.ext_mk (by ptree) (by polytime)))
    exact word.guess (P := fun p a => a.testBit (p.1.2.val % d p.1.1) = true) (n := fun p => 2 ^ d p.1.1) (by polytime)
      (.of_le_two_pow fun _ => le_rfl) (fun p => lt _ _ _ p.2) (.of_pdec (by polytime [ptime_testBit]))
  · exact definable_history (Ω := {p : Σ _ : Ω, Binary ℕ // p.2.val / d p.1 / Nat.card ρ < t p.1})
      (v := fun p => v p.1.1) (k := fun p => p.1.2.val / d p.1.1 / Nat.card ρ) (N := fun p => p.1.2.val)
      (t := fun p => t p.1.1) (x := fun p => x p.1.1) hd.weaken.restrict (fun p => lt p.1.1) (by polytime) (fun p => p.2.le)
      fun p => (Nat.mul_le_mul_left _ (Nat.mul_div_le ..)).trans (Nat.mul_div_le ..)

/-- A fourth root of `m d`, rounded up. -/
theorem exists_root (m : ℕ) (hd : PTime e d) : ∃ (root : Ω → ℕ) (c : ℕ), PTime e root ∧
    ∀ ω, d ω * m ≤ root ω ^ 4 ∧ root ω ^ 3 ≤ c * (d ω + 1) ∧ d ω + root ω + 1 ≤ c * (d ω + 1) := by
  refine ⟨fun ω => Nat.nthRoot 4 (d ω * m) + 1, 8 * m + 2, by polytime, fun ω => ?_⟩
  have above := Nat.lt_pow_nthRoot_add_one (n := 4) (by omega) (d ω * m)
  have below := Nat.pow_nthRoot_le (n := 4) (a := d ω * m) (by omega)
  dsimp only
  generalize Nat.nthRoot 4 (d ω * m) = r at *
  have cube : (r + 1) ^ 3 ≤ 8 * (d ω * m) + 1 := by
    obtain rfl | pos := r.eq_zero_or_pos
    · simp
    · have := Nat.pow_le_pow_left (show r + 1 ≤ 2 * r by omega) 3
      have := Nat.pow_le_pow_right pos (show 3 ≤ 4 by omega)
      rw [Nat.mul_pow] at *
      omega
  have := Nat.le_self_pow (n := 3) (by omega) (r + 1)
  have : (8 * m + 2) * (d ω + 1) = 8 * (d ω * m) + 2 * d ω + 8 * m + 2 := by ring
  omega

end Words

variable [Coded ρ]

/-- The earlier words can be looked up in the history. -/
theorem checkable_history (r : ρ) :
    CheckableSeq e (fun ω => upTo (k ω) (v ω r)) ν (fun ω => Sum.elim (x ω) (history (v ω) (k ω))) d g :=
  (Definable.lookup (i := fun p => Sum.inr (r, p.1.2, p.2)) (by polytime)).congr (by simp [history])

theorem le_mul_succ_sq {H d : ℕ} (pos : 0 < H) : d ≤ H * (d + 1) ^ 2 :=
  (d.le_succ.trans (Nat.le_self_pow (by omega) _)).trans (Nat.le_mul_of_pos_left _ pos)

open Words in
/-- **The main theorem for words.** Each of `H⁴` steps produces a fixed number of words of `d ≥ log H` bits. If formulas of
depth `O(d)` check each word given the earlier steps, then the words are checked from the input alone by formulas in which a
path passes `O(H d²)` nodes and sums over `O(H³ d³)` bits. -/
theorem Checkable.recursion (hH : BTime e H) (hd : PTime e d) (pos : ∀ ω, 0 < H ω) (log : ∀ ω, H ω ≤ 2 ^ d ω)
    (lt : ∀ ω r, ∀ i < H ω ^ 4, v ω r i < 2 ^ d ω)
    (step : ∀ r, Checkable (sub (ext e fun _ => Binary ℕ) fun p => p.2.val < H p.1 ^ 4) (fun p => v p.1.1 r p.1.2.val) Empty
      (fun p => Sum.elim (x p.1.1) (history (v p.1.1) p.1.2.val)) (fun p => d p.1.1) fun _ => 0)
    (r : ρ) :
    CheckableSeq e (fun ω => upTo (H ω ^ 4) (v ω r)) SumVariable x (fun ω => H ω * (d ω + 1) ^ 2)
      fun ω => H ω ^ 3 * (d ω + 1) ^ 3 := by
  obtain ⟨root, c, hroot, bounds⟩ := exists_root (Nat.card ρ) hd
  have ht : BTime e fun ω => H ω ^ 4 := by polytime
  have bitStep := (definable_bit hd ht lt step).of_le (d' := fun p => d p.1 + root p.1) (fun _ => Nat.le_add_right ..)
    fun _ => le_rfl
  -- The main theorem, for a sequence of `(H · root)⁴` bits.
  have bits := Definable.recursion (e := sub (ext e fun _ => Binary ℕ) fun p => p.2.val < (H p.1 * root p.1) ^ 4)
    (x := fun p => x p.1.1) (z := fun p => bit (v p.1.1) (d p.1.1) (H p.1.1 ^ 4)) (H := fun p => H p.1.1 * root p.1.1)
    (d := fun p => d p.1.1 + root p.1.1) (k := fun p => p.1.2.val)
    (bitStep.pull (fun q : Below fun p : Below fun ω => (H ω * root ω) ^ 4 => (H p.1.1 * root p.1.1) ^ 4 =>
      ⟨q.1.1.1.1, q.1.2⟩) (by ptree)) (by polytime) (by polytime)
    (fun p => Nat.pow_add .. ▸ Nat.mul_le_mul (log _) Nat.lt_two_pow_self.le) (by polytime) fun p => p.2
  refine checkable_upTo (t := fun ω => H ω ^ 4) (N := fun ω => (H ω * root ω) ^ 4) hd
    ((HasBits.of_le_two_pow fun _ => Nat.lt_two_pow_self.le).mono fun ω => le_mul_succ_sq (pos ω)) lt ht (fun _ => le_rfl)
    (fun ω => ?_) (.guard (by polytime) (bits.mono ⟨c * c, fun ⟨⟨ω, _⟩, _⟩ => ?_⟩ ⟨c ^ 3, fun ⟨⟨ω, _⟩, _⟩ => ?_⟩)) r
    <;> obtain ⟨long, cube, sum⟩ := bounds ω
  · rw [← Nat.mul_assoc, Nat.mul_comm (H ω), Nat.mul_pow]
    exact Nat.mul_le_mul_right _ long
  · calc H ω * root ω * (d ω + root ω + 1) ≤ H ω * (c * (d ω + 1)) * (c * (d ω + 1)) := by gcongr; omega
      _ = c * c * (H ω * (d ω + 1) ^ 2) := by ring
      _ ≤ _ := Nat.le_add_right ..
  · calc (H ω * root ω) ^ 3 * (d ω + root ω + 1) ^ 2 ≤ H ω ^ 3 * (c * (d ω + 1)) * (c * (d ω + 1)) ^ 2 := by
          rw [Nat.mul_pow (H ω)]; gcongr
      _ = c ^ 3 * (H ω ^ 3 * (d ω + 1) ^ 3) := by ring

end SizeDepth
