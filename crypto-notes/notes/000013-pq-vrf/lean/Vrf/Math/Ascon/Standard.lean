import Vrf.Math.Ascon.Statement
import Standards.Sp800232.Lemmas
/-! On bits the polynomial rounds are those of SP 800-232. -/
namespace Vrf.Ascon
open Standards.Sp800232 hiding State const

theorem lane_xor (x y) : lane (x ^^^ y) = lane x + lane y := by
  ext j; simp only [lane, BitVec.getLsbD_xor, Pi.add_apply]; cases x.getLsbD j.val <;> cases y.getLsbD j.val <;> rfl
theorem lane_and (x y) : lane (x &&& y) = lane x * lane y := by
  ext j; simp only [lane, BitVec.getLsbD_and, Pi.mul_apply]; cases x.getLsbD j.val <;> cases y.getLsbD j.val <;> rfl
theorem lane_ones : lane (18446744073709551615#64) = 1 := by
  ext j; revert j; decide +kernel
theorem lane_rot (x : BitVec 64) (n : ℕ) (j) : lane (x.rotateRight n) j = lane x (j + n) := by
  have := ZMod.val_lt j
  simp only [lane, BitVec.getLsbD_rotateRight, ZMod.val_add, ZMod.val_natCast]
  by_cases h : j.val < 64 - n % 64
  · simp only [h, if_true]; rw [show (j.val + n % 64) % 64 = n % 64 + j.val by omega]
  · simp only [h, if_false, this, decide_true, Bool.true_and]
    rw [show (j.val + n % 64) % 64 = j.val - (64 - n % 64) by omega]
theorem lane_const (r : ℕ) : lane (rc r) = const r 2 := by ext j; simp only [lane, const, true_and]
/-- The constants in the form that the code computes. -/
theorem rc_toNat {r : ℕ} (h : r < 12) : (rc r).toNat = 0xf0 - 15 * r := by interval_cases r <;> rfl

theorem table : Table := fun x => by
  have : ∀ a b c d e : Bool, let bits := fun (y : _root_.Vector Bool 5) (i : Fin 5) => if y[i] then (1 : ZMod 2) else 0
    sbox (bits #v[a, b, c, d, e]) = bits (SBOX #v[a, b, c, d, e]) := by decide +kernel
  rw [show x = #v[x[0], x[1], x[2], x[3], x[4]] by ext i; match i with | 0 | 1 | 2 | 3 | 4 => rfl | _ + 5 => omega]
  exact this ..
theorem strings : Strings := by
  refine ⟨fun s => funext fun i => funext fun j => ?_, fun S => _root_.Vector.ext fun n h => ?_⟩
  · have := j.val_lt
    have a : Fin.ofNat 5 ((64 * i.val + j.val) / 64) = i := Fin.ext (by simp; omega)
    have b : ((64 * i.val + j.val : ℕ) : ZMod 64) = j := by
      rw [Nat.cast_add, Nat.cast_mul, show ((64 : ℕ) : ZMod 64) = 0 from rfl, zero_mul, zero_add, ZMod.natCast_zmod_val]
    simp only [ofString, string, Vector.getElem_ofFn, a, b]
    generalize s i j = x; revert x; decide
  · have e : 64 * (n / 64 % 5) + n % 64 = n := by omega
    simp [ofString, string, ZMod.val_natCast, e]

/-- Five words as a state of bits. -/
def ofWords (S : Words) : State (ZMod 2) := fun i => lane S[i]
theorem ofString_state (S : Words) : ofString (state S) = ofWords S := by
  ext i j
  have := j.val_lt
  simp [ofString, ofWords, lane, getElem_state, Nat.mul_add_div, Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this, BitVec.getLsbD_eq_getElem this]
theorem ofWords_words (s) : ofWords (words (string s)) = s := by rw [← ofString_state, state_words, strings.1]
theorem ofWords_p_C (r S) : ofWords (p_C (rc r) S) = ofWords S + const r := by
  ext i j; fin_cases i <;> simp [ofWords, p_C, lane_xor, lane_const] <;> simp [const]
theorem ofWords_p_S (S) : ofWords (p_S S) = layer sbox (ofWords S) := by
  ext i j
  have h := j.val_lt
  have := congrFun (table #v[S[0][j.val], S[1][j.val], S[2][j.val], S[3][j.val], S[4][j.val]]) i
  refine Eq.trans ?_ (this.symm.trans (congrArg (sbox · i) (funext fun a => ?_)))
  · simp [ofWords, lane, p_S, BitVec.getLsbD_eq_getElem h]
  · simp only [column, ofWords, lane, BitVec.getLsbD_eq_getElem h]; fin_cases a <;> rfl
theorem ofWords_p_L (S) : ofWords (p_L S) = lin (ofWords S) := by
  ext i j
  fin_cases i <;> simp [ofWords, p_L, Sigma0, Sigma1, Sigma2, Sigma3, Sigma4, lin, spread, turns, lane_xor, lane_rot]
theorem ofWords_p (r S) : ofWords (p (rc r) S) = round r (ofWords S) := by
  simp only [p, Function.comp, ofWords_p_L, ofWords_p_S, ofWords_p_C, round]
theorem layers : Layers := fun s => by
  have e (r : Fin 12) : c 12 r = rc r := by simp [rc]
  simp only [onBits, ofString_state, e, ofWords_p, ofWords_p_L, ofWords_p_S, ofWords_p_C, ofWords_words, and_self, implies_true]
theorem fwd_last (n) (h : 1 ≤ n ∧ n ≤ 12) (s) : fwd (12 - n) n s = ofString (Ascon_p n (string s)) := by
  have e (i : Fin n) : c n i = rc (12 - n + i) := by
    rw [rc, dite_eq_left (by omega)]; simp only [c]; congr 1; omega
  rw [Ascon_p_eq, ofString_state]
  exact foldl_finRange (fun i S => fwd (12 - n) i s = ofWords S) _ (ofWords_words s).symm fun i S h => by rw [fwd, h, e, ofWords_p]
theorem perm_eq (s) : perm s = fwd 0 12 s := by unfold perm; exact (fwd_last 12 (by omega) s).symm
theorem standard : Standard := ⟨fwd_last, fun s => (perm_eq s).symm⟩
end Vrf.Ascon
