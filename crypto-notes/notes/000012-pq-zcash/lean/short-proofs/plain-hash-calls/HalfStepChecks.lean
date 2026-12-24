import ThreeTermSum
/-! Any list of half-steps a += b + m; d = (d ^ a) >>> r; c += d; b = (b ^ c) >>> r',
with only the sums stored, is checked by going through the additions in order. -/
open Finset
namespace HashRowRounds
variable {w : ℕ}
def bit (u : BitVec w) : Bits := fun t => if u.getLsbD t then 1 else 0

lemma val_bit (u : BitVec w) : val w (bit u) = u.toNat := by
  have h : ∀ n, val n (bit u) = u.toNat % 2 ^ n := by
    intro n
    induction n with
    | zero => simp [val, Nat.mod_one]
    | succ n ih =>
      rw [val_succ, ih, Nat.mod_pow_succ, ← Nat.toNat_testBit, mul_comm, bit, BitVec.getLsbD]
      cases u.toNat.testBit n <;> rfl
  rw [h, Nat.mod_eq_of_lt u.isLt]

/-- XOR is the sum of forms. -/
theorem bit_xor (u v : BitVec w) : bit (u ^^^ v) = bit u + bit v := by
  ext t
  simp only [bit, BitVec.getLsbD_xor, Pi.add_apply]
  cases u.getLsbD t <;> cases v.getLsbD t <;> rfl

/-- A rotation permutes forms. -/
theorem bit_rot (u : BitVec w) (r : ℕ) {t : ℕ} (ht : t < w) : bit (u.rotateRight r) t = bit u ((t + r) % w) := by
  have hr : r % w < w := Nat.mod_lt _ (by omega)
  simp only [bit, BitVec.getLsbD_rotateRight, ← Nat.add_mod_mod t r w]
  rcases Nat.lt_or_ge t (w - r % w) with h | h
  · simp [h, Nat.mod_eq_of_lt (show t + r % w < w by omega), add_comm, -Nat.add_mod_mod, -Nat.mod_add_mod]
  · have : (t + r % w) % w = t - (w - r % w) := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    simp [Nat.not_lt.mpr h, ht, this, -Nat.add_mod_mod]

theorem block_bv (hw : 0 < w) (a b m o : BitVec w) :
    (∀ t < w, E w (bit a) (bit b) (bit m) (bit o) t = 0) ↔ o = a + b + m := by
  rw [block w _ _ _ _ hw, ← BitVec.toNat_inj]
  simp [val_bit]

/-- Each row is needed: strike row t0 and a false sum of 0 + 0 + 0 passes the others. -/
theorem row_needed {t0 : ℕ} (h0 : t0 < w) : ∃ o : Bits, (∀ t < w, t ≠ t0 → E w 0 0 0 o t = 0) ∧ E w 0 0 0 o t0 ≠ 0 := by
  have k : ∀ u v : ZMod 2, u * u + u + v = v := by decide
  have e : ∀ (o : Bits) t, t < w → E w 0 0 0 o t = o (if t + 1 < w then t + 1 else 0) := fun o t ht => by
    split_ifs with h
    · simp [E_mid w 0 0 0 o h, c, r, y, sh, k]
    · simp [E_top w 0 0 0 o (t := t) (by omega), c, r, y, sh]
  refine ⟨fun i => if i = if t0 + 1 < w then t0 + 1 else 0 then 1 else 0, fun t ht hne => ?_, by simp [e _ _ h0]⟩
  rw [e _ _ ht, if_neg]
  split_ifs <;> first | omega | simp

/-- the rows A B + C of a two-term sum o = s + y -/
def E2 (w : ℕ) (s y o : Bits) (t : ℕ) : ZMod 2 :=
  if t + 1 < w then (o t + y t) * (o t + s t) + (s t + y t + o t + (s (t + 1) + y (t + 1) + o (t + 1))) else s 0 + y 0 + o 0

lemma sound2 (hw : 0 < w) (s y o : Bits) (h : ∀ t < w, E2 w s y o t = 0) : val w o = (val w s + val w y) % 2 ^ w := by
  have st : ∀ s y o : ZMod 2, s.val + y.val + (s + y + o).val = o.val + 2 * ((o + y) * (o + s) + (s + y + o)).val := by decide
  have k : ∀ u v x : ZMod 2, u + (v + x) = 0 → x = u + v := by decide
  have nx : ∀ n, val n s + val n y = val n o + 2 ^ n * (s n + y n + o n).val → val (n + 1) s + val (n + 1) y =
      val (n + 1) o + 2 ^ (n + 1) * ((o n + y n) * (o n + s n) + (s n + y n + o n)).val := fun n g => by
    have e := st (s n) (y n) (o n)
    simp only [val_succ, pow_succ]
    zify at *
    linear_combination g + 2 ^ n * e
  have inv : ∀ n < w, val n s + val n y = val n o + 2 ^ n * (s n + y n + o n).val := by
    intro n
    induction n with
    | zero =>
      intro _
      have := h (w - 1) (by omega)
      rw [E2, if_neg (by omega)] at this
      simp [val, this]
    | succ n ih =>
      intro hn
      have := h n (by omega)
      rw [E2, if_pos hn] at this
      rw [k _ _ _ this]; exact nx n (ih (by omega))
  obtain ⟨n, rfl⟩ : ∃ n, w = n + 1 := ⟨w - 1, by omega⟩
  rw [nx n (inv n (by omega)), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (val_lt _ _)]

def d2 (s y : Bits) : ℕ → ZMod 2
  | 0 => 0
  | t + 1 => (s t + d2 s y t) * (y t + d2 s y t) + d2 s y t

theorem block2_bv (hw : 0 < w) (s y o : BitVec w) : (∀ t < w, E2 w (bit s) (bit y) (bit o) t = 0) ↔ o = s + y := by
  rw [← BitVec.toNat_inj, BitVec.toNat_add, ← val_bit, ← val_bit, ← val_bit]
  generalize bit s = s, bit y = y, bit o = o
  refine ⟨sound2 hw s y o, fun h => ?_⟩
  have k1 : ∀ s y : ZMod 2, s + y + (s + y + 0) = 0 := by decide
  have k2 : ∀ s y d s' y' : ZMod 2, (s + y + d + y) * (s + y + d + s) +
    (s + y + (s + y + d) + (s' + y' + (s' + y' + ((s + d) * (y + d) + d)))) = 0 := by decide
  have h' : ∀ t < w, E2 w s y (fun t => s t + y t + d2 s y t) t = 0 := fun t _ => by
    rw [E2]; split_ifs; exacts [k2 _ _ _ _ _, k1 _ _]
  have e := val_inj w _ _ (h.trans (sound2 hw s y _ h').symm)
  intro t ht
  rw [← h' t ht, E2, E2]
  split_ifs with g
  · rw [e t ht, e _ g]
  · rw [e 0 hw]

structure Half (w : ℕ) where
  (a b c d : Fin 16) (m : BitVec w) (r r' : ℕ)
abbrev St (w : ℕ) := Fin 16 → BitVec w
def Half.newd (s : Half w) (v : St w) (o : BitVec w) : BitVec w := (v s.d ^^^ o).rotateRight s.r
/-- the state as forms in the stored sums o, c -/
def Half.put (s : Half w) (v : St w) (o c : BitVec w) : St w :=
  Function.update (Function.update (Function.update (Function.update v s.a o) s.d (s.newd v o)) s.c c) s.b
    ((v s.b ^^^ c).rotateRight s.r')
def Half.run (s : Half w) (v : St w) : St w :=
  s.put v (v s.a + v s.b + s.m) (v s.c + s.newd v (v s.a + v s.b + s.m))
def Rows : List (Half w × BitVec w × BitVec w) → St w → Prop
  | [], _ => True
  | (s, o, c) :: L, v => (∀ t < w, E w (bit (v s.a)) (bit (v s.b)) (bit s.m) (bit o) t = 0) ∧
    (∀ t < w, E2 w (bit (v s.c)) (bit (s.newd v o)) (bit c) t = 0) ∧ Rows L (s.put v o c)

theorem steps (hw : 0 < w) (L : List (Half w × BitVec w × BitVec w)) (v : St w) (h : Rows L v) :
    L.foldl (fun v x => x.1.put v x.2.1 x.2.2) v = (L.map (·.1)).foldl (fun v s => s.run v) v := by
  induction L generalizing v with
  | nil => rfl
  | cons x L ih =>
    obtain ⟨s, o, c⟩ := x
    obtain ⟨h1, h2, h3⟩ := h
    rw [block_bv hw] at h1
    rw [block2_bv hw] at h2
    subst h1 h2
    exact ih _ h3

theorem steps_complete (hw : 0 < w) (S : List (Half w)) (v : St w) : ∃ L, L.map (·.1) = S ∧ Rows L v := by
  induction S generalizing v with
  | nil => exact ⟨[], rfl, trivial⟩
  | cons s S ih =>
    obtain ⟨L, e, h⟩ := ih (s.run v)
    exact ⟨(s, _, _) :: L, by simp [e], (block_bv hw _ _ _ _).mpr rfl, (block2_bv hw _ _ _).mpr rfl, h⟩
end HashRowRounds
