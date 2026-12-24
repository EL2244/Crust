import Vrf.Transparency.Proof.AesBytes
/-! AES's constraints are exact. -/
noncomputable section
namespace Vrf.Transparency.Aes
open Vrf.Vole Nets Function Transparency.Lists
open Faest hiding Block roundKey

/-! ## The cipher on bytes -/
theorem sbox_eq (b : B8) : sbox b = aff (b ^ 254) + byte 0x63 := by rw [aff, GF.add_assoc, GF.add_self, GF.add_zero, sbox_affine]
def grow (k : List B8) (i : ℕ) : List B8 :=
  let tmp := Faest.word k (i - 1)
  let tmp := if i % 4 = 0 then addBytes ((rotWord tmp).map sbox) [rcon (i / 4 - 1), 0, 0, 0] else tmp
  let tmp := if 4 > 6 ∧ i % 4 = 4 then tmp.map sbox else tmp
  k ++ addBytes (Faest.word k (i - 4)) tmp
def upTo (key : List B8) (n : ℕ) : List B8 := (List.range' 4 n).foldl grow key
theorem upTo_succ (key : List B8) (n : ℕ) : upTo key (n + 1) = grow (upTo key n) (4 + n) := by
  rw [upTo, List.range'_1_concat, List.foldl_append]; rfl
theorem word_eq {k : List B8} {i : ℕ} (h : 4 * i + 4 ≤ k.length) :
    Faest.word k i = [k.getD (4 * i) 0, k.getD (4 * i + 1) 0, k.getD (4 * i + 2) 0, k.getD (4 * i + 3) 0] := by
  refine List.ext_getElem (by simp [Faest.word]; omega) fun j h1 h2 => ?_
  have : j < 4 := h2
  have g : ∀ j (h : j < k.length), k[j] = k.getD j 0 := fun j h => (List.getD_eq_getElem _ _ h).symm
  interval_cases j <;> simp only [Faest.word, List.getElem_take, List.getElem_drop, g] <;> rfl
/-- The next byte of the schedule. -/
def next (k : List B8) (i : ℕ) (j : Fin 4) : B8 := k.getD (4 * i + j) 0 + if i % 4 = 0 then
  aff (k.getD (4 * (i + 3) + (j + 1 : Fin 4)) 0 ^ 254) + byte 0x63 + (if j = 0 then rcon (i / 4) else 0) else k.getD (4 * (i + 3) + j) 0
theorem grow_eq {k : List B8} {n : ℕ} (h : k.length = 16 + 4 * n) :
    grow k (4 + n) = k ++ [next k n 0, next k n 1, next k n 2, next k n 3] := by
  have a : 4 + n - 1 = n + 3 := by omega
  have b : 4 + n - 4 = n := by omega
  have c : (4 + n) % 4 = n % 4 := by omega
  have d : (4 + n) / 4 - 1 = n / 4 := by omega
  simp only [grow, a, b, c, d, word_eq (show 4 * (n + 3) + 4 ≤ k.length by omega), word_eq (show 4 * n + 4 ≤ k.length by omega), next]
  by_cases e : n % 4 = 0 <;> simp [e, addBytes, rotWord, sbox_eq]
theorem upTo_length {key : List B8} (h : key.length = 16) (n : ℕ) : (upTo key n).length = 16 + 4 * n := by
  induction n with
  | zero => exact h
  | succ n ih => rw [upTo_succ, grow_eq ih]; simp [ih]; omega
theorem upTo_stays {key : List B8} (h : key.length = 16) {n m i : ℕ} (l : n ≤ m) (hi : i < 16 + 4 * n) :
    (upTo key m).getD i 0 = (upTo key n).getD i 0 := by
  induction l with
  | refl => rfl
  | step l ih => rw [upTo_succ, grow_eq (upTo_length h _), List.getD_append _ _ _ _ (by rw [upTo_length h]; have := l; simp at this; omega), ih]
theorem expanded_next (k : BitVec 128) {i : ℕ} (hi : i < 40) (j : Fin 4) :
    (expanded k).getD (4 * (i + 4) + j) 0 = next (expanded k) i j := by
  have h : (bytesOf k).length = 16 := Enc.tab_length _ _
  have e : expanded k = upTo (bytesOf k) 40 := expanded_eq k
  have s := fun n (hn : n < 16 + 4 * i) => upTo_stays h hi.le hn
  rw [e, upTo_stays h (show i + 1 ≤ 40 from hi) (by omega), upTo_succ, grow_eq (upTo_length h _),
    List.getD_append_right _ _ _ _ (by rw [upTo_length h]; omega), upTo_length h, show 4 * (i + 4) + j - (16 + 4 * i) = j by omega]
  unfold next
  rw [s _ (by omega), s _ (by omega), s _ (by omega)]
  fin_cases j <;> rfl
theorem expanded_low (k : BitVec 128) {i : ℕ} (hi : i < 16) : (expanded k).getD i 0 = (bytesOf k).getD i 0 :=
  expanded_eq k ▸ upTo_stays (n := 0) (m := 40) (Enc.tab_length _ _) (Nat.zero_le _) hi
def rk (k : BitVec 128) (r : ℕ) (p : Fin 16) : B8 := (expanded k).getD (16 * r + p) 0
def bytes (a : Block) (p : Fin 16) : B8 := (bytesOf (spelled.symm a)).getD p 0
theorem bytes_bits (a : Block) (p o) : byteBits (bytes a p) o = a (p, o) :=
  (blockBits_bytes _ (p, o)).symm.trans (congrFun (spelled.apply_symm_apply a) _)
def shift (k : BitVec 128) (r : ℕ) : Fin 16 → B8 := rk k (r + 1) + fun _ => byte 0x63
def upB (k : BitVec 128) (r : ℕ) (s : Fin 16 → B8) : Fin 16 → B8 := linear (r < 9) s + shift k r
def downB (k : BitVec 128) (r : ℕ) (s : Fin 16 → B8) : Fin 16 → B8 := invFun (linear (r < 9)) (s + shift k r)
def inv (s : Fin 16 → B8) : Fin 16 → B8 := fun p => s p ^ 254
def T (k : BitVec 128) (a : Block) : ℕ → Fin 16 → B8 | 0 => rk k 0 + bytes a | r + 1 => upB k r (inv (T k a r))
theorem twice (s t : Fin 16 → B8) : s + t + t = s := funext fun p => by simp only [Pi.add_apply]; grind
theorem down_up (k r s) : downB k r (upB k r s) = s := by rw [downB, upB, twice, leftInverse_invFun (linear_bij _).1]
theorem up_down (k r s) : upB k r (downB k r s) = s := by rw [downB, upB, rightInverse_invFun (linear_bij _).2, twice]
theorem inv_inv' (s) : inv (inv s) = s := funext fun _ => inv_inv _
theorem sub_shift {s : List B8} (h : s.length = 16) (i : Fin 16) : (subShift 4 s).getD i 0 = sbox (s.getD (5 * i : Fin 16) 0) := by
  rw [← getD_subShift h, show 13 * (5 * i) = i by revert i; decide]
theorem T_state (k a) {r : ℕ} (hr : r < 10) : T k a r = state k a r := by
  have K : (expanded k).length = 176 := length_schedule k
  have m : (bytesOf (spelled.symm a)).length = 16 := Enc.tab_length _ _
  have len := fun r hr => roundKey_length (N := 4) (m := 11) (j := r) K hr
  induction r with
  | zero => funext p; rw [state, roundState, getD_addBytes m (len 0 (by decide)), getD_roundKey, GF.add_comm]; rfl
  | succ r ih =>
    funext p
    have l := length_roundState K m (show r < 11 by omega)
    rw [state, roundState, getD_addBytes (mixColumns_length _ _) (len _ (by omega)), getD_roundKey, mixColumns,
      Enc.tab_getD _ _ p.2, T, ih (by omega)]
    have b0 : below p 0 = p := by simp only [below]; apply Fin.ext; simp; omega
    have i : ∀ t, 4 * (p / 4) + (p % 4 + t) % 4 = (below p t).val := fun t => by simp only [below]; omega
    have three : byte 3 = byte 2 + 1 := by decide
    simp only [i, sub_shift l, sbox_eq, b0, upB, linear, show r < 9 by omega, decide_true, if_true, Pi.add_apply, shift, rk, inv,
      state, three]
    grind
theorem last_round {K m : List B8} (hK : K.length = 176) (hm : m.length = 16) (p : Fin 16) :
    (encrypt 4 10 K m).getD p 0 = sbox ((roundState 4 K m 9).getD (5 * p : Fin 16) 0) + K.getD (16 * 10 + p) 0 := by
  rw [encrypt, getD_addBytes (subShift_length _ _) (roundKey_length (N := 4) (m := 11) (j := 10) hK (by decide)), getD_roundKey,
    sub_shift (length_roundState hK hm (by decide))]
theorem T_last (k a y) : aesPerm k a = y ↔ bytes y = T k a 10 := by
  have e : ∀ p o, aesPerm k a (p, o) = byteBits (T k a 10 p) o := fun p o => by
    have : aesPerm k a = blockBits (aes 128 k (spelled.symm a)) :=
      (congrArg _ (spelled.apply_symm_apply a).symm).trans (aesPerm_apply k _)
    rw [this, aes_expanded, blockBits_ofBytes, T, T_state k a (by decide)]
    refine congrArg (byteBits · o) ((last_round (m := bytesOf (spelled.symm a)) (length_schedule k) (Enc.tab_length _ _) p).trans ?_)
    simp only [sbox_eq, upB, linear, shift, rk, inv, state, Pi.add_apply, Nat.lt_irrefl, decide_false,
      Bool.false_eq_true, if_false]
    grind
  refine ⟨fun h => funext fun p => byteBits_inj (funext fun o => ?_), fun h => funext fun ⟨p, o⟩ => ?_⟩
  · rw [bytes_bits, ← h, e]
  · rw [e, ← h, bytes_bits]

/-! ## The constraints on strings of bits -/
variable {K : Type} [Field K] [Algebra F2 K] {x : Bits Str}
theorem key_known (x : Bits Str) : curry (inK K x ∘ .inl) = known ∘ rk (spelled.symm (x ∘ .inl)) 0 := by
  funext p o
  rw [comp, known, rk, Nat.mul_zero, Nat.zero_add, expanded_low _ p.2]
  exact congrArg _ (bytes_bits (x ∘ .inl) p o).symm
theorem schedule_known (k) (hk : k = spelled.symm (x ∘ .inl))
    (H : ∀ (r : Fin 10) j, schedule (inK K x) (4 * r + 3) j = known ((expanded k).getD (4 * (4 * r + 3) + j) 0) →
      (fun o => inK K x (.inr (.inl (r, j, o)))) = known ((expanded k).getD (4 * (4 * r + 3) + j) 0 ^ 254)) (i : ℕ) :
    i < 44 → ∀ j, schedule (inK K x) i j = known ((expanded k).getD (4 * i + j) 0) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi j
    rcases lt_or_ge i 4 with h | h
    · have : schedule (inK K x) i j = curry (inK K x ∘ .inl) (Fin.ofNat 16 (4 * i + j)) := by interval_cases i <;> rfl
      rw [this, key_known, ← hk, comp, rk, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mul_zero, Nat.zero_add]
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [expanded_next k (by omega), next, ← known_add, ← ih i (by omega) (by omega)]
    unfold schedule at *
    rw [words, Pi.add_apply]
    congr 1
    split_ifs with e z
    all_goals try exact ih (i + 3) (by omega) (by omega) j
    all_goals
      have r : 4 * (Fin.ofNat 10 (i / 4)).val + 3 = i + 3 := by rw [Fin.val_ofNat]; omega
      have := H (Fin.ofNat 10 (i / 4)) (j + 1) (by rw [r]; exact ih (i + 3) (by omega) (by omega) _)
      rw [r] at this
      simp only [this]
      simp only [z, if_true, if_false, bmap_known aff_add, known_add, ← known_zero]
theorem subkey_known {k} (h : ∀ i < 44, ∀ j, schedule (inK K x) i j = known ((expanded k).getD (4 * i + j) 0)) {r : ℕ} (hr : r < 11) :
    subkey (inK K x) r = known ∘ rk k r := funext fun p => by
  rw [subkey, h _ (by omega), comp, rk, Fin.val_ofNat]; congr 2; omega
section Call
variable {X : Str → K} {k : BitVec 128} (h : ∀ r < 11, subkey X r = known ∘ rk k r)
theorem known_plus (s t : Fin 16 → B8) : (known ∘ s + known ∘ t : Bytes K) = known ∘ (s + t) := funext fun _ => known_add _ _
theorem binv_comp (s : Fin 16 → B8) : (binv ∘ known ∘ s : Bytes K) = known ∘ inv s := funext fun _ => binv_known _
theorem inv_add (m : Bool) (a b) : invFun (linear m) (a + b) = invFun (linear m) a + invFun (linear m) b :=
  (linear_bij m).1 (by simp only [linear_add, rightInverse_invFun (linear_bij m).2 _])
include h
theorem up_known {r} (hr : r < 10) (s) : up X r (known ∘ s) = known ∘ upB k r s := by
  rw [up, smap_known (linear_add _), h _ (by omega)]; exact (congrArg _ (known_plus _ fun _ => byte 0x63)).trans (known_plus _ _)
theorem down_known {r} (hr : r < 10) (s) : down X r (known ∘ s) = known ∘ downB k r s := by
  rw [down, h _ (by omega)]
  exact (congrArg _ ((congrArg _ (known_plus _ fun _ => byte 0x63)).trans (known_plus _ _))).trans (smap_known (inv_add _) _)
theorem meet_iff {e} (he : e + 1 < 10) (s t) : (∀ b p, meet X (e + 2) (known ∘ s) (known ∘ t) b p = 0) ↔
    t = upB k (e + 1) (inv (upB k e (inv s))) := by
  simp only [meet, Nat.add_sub_cancel, show e + 2 - 1 = e + 1 from rfl, down_known h he, binv_comp, down_known h (show e < 10 by omega),
    comp, Bool.forall_bool, if_true, Bool.false_eq_true, if_false, half_known, known_eq_zero]
  refine ⟨fun g => ?_, fun g => ?_⟩
  · rw [← show _ = inv s from funext fun p => of_halves (g.1 p) (g.2 p), up_down, inv_inv', up_down]
  · rw [g, down_up, inv_inv', down_up]; exact ⟨fun p => (inv_all _).2.1, fun p => (inv_all _).2.2.1⟩
theorem check_iff (hk : curry (X ∘ .inl) = known ∘ rk k 0) (a y : Block) {m : Mid → K} {M : Fin 2 → Fin 16 → B8} {ν : Fin 16 → B8}
    (hm : ∀ i, (fun p o => m (.inl (i, p, o))) = known ∘ M i) (hν : ∀ p, norm (fun j => m (.inr (p, j))) = known (ν p)) :
    (∀ n p, check a y X m n p = 0) ↔ let s := upB k 6 (inv (M 1)); let v := fun p => sixteenth (s p) * ν p
      M 0 = T k a 3 ∧ M 1 = upB k 5 (inv (upB k 4 (inv (upB k 3 (inv (M 0)))))) ∧
      bytes y = upB k 9 (inv (upB k 8 (inv (upB k 7 v)))) ∧ ∀ p, s p * s p * v p + s p = 0 := by
  have pub : ∀ z : Block, (fun p o => algebraMap F2 K (z (p, o))) = known ∘ bytes z := fun z => by
    funext p o; rw [comp, known, bytes_bits]
  have v : ∀ s : Fin 16 → B8, (fun p => bmul (frob 4 ((known ∘ s : Bytes K) p)) (known (ν p))) = known ∘ fun p => sixteenth (s p) * ν p :=
    fun s => funext fun p => by rw [comp, frob_known, bmul_known]; rfl
  have three : ∀ P : Fin 3 → Prop, (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 := fun P => by simp [Fin.forall_fin_succ]
  simp only [check, Sum.forall, Prod.forall, three, hk, hm, hν, pub, known_plus, binv_comp, v,
    up_known h (show 0 < 10 by omega), up_known h (show 3 < 10 by omega), up_known h (show 6 < 10 by omega),
    up_known h (show 7 < 10 by omega), Matrix.cons_val, forall_const,
    meet_iff h (show 1 + 1 < 10 by omega), meet_iff h (show 4 + 1 < 10 by omega), meet_iff h (show 8 + 1 < 10 by omega), and_assoc]
  simp only [comp, frob_known, bmul_known, half_known, known_eq_zero]; rfl
theorem check_sound (hk : curry (X ∘ .inl) = known ∘ rk k 0) (a y : Block) (m : Bits Mid)
    (g : ∀ n p, check a y X (inK K m) n p = 0) : aesPerm k a = y := by
  choose M hM using fun i p => byteBits_surj fun o => m (.inl (i, p, o))
  choose ν hν using fun p => byteBits_surj (norm (K := F2) fun j => m (.inr (p, j)))
  obtain ⟨a0, a1, a2, a3⟩ := (check_iff h hk a y (M := M) (ν := ν) (fun i => by funext p o; simp [known, hM])
    fun p => norm_known (hν p).symm).1 g
  rw [T_last, a2, show (fun p => _ * ν p) = inv _ from funext fun p => of_half (a3 p) fun z => by
    rw [z]; exact GF.zero_mul _, a1, a0]
  rfl
theorem check_honest (hk : curry (X ∘ .inl) = known ∘ rk k 0) (a : Block) (n p) :
    check a (aesPerm k a) X (inK K (middle k a)) n p = 0 := by
  refine (check_iff h hk a _ (M := fun i => T k a (3 * i + 3)) (ν := fun p => (T k a 7 p * sixteenth (T k a 7 p)) ^ 254)
    (fun i => by rw [T_state k a (by omega)]; rfl) fun p => norm_known ?_).2 ⟨rfl, rfl, ?_, fun p => (inv_all (T k a 7 p)).2.2.2.1⟩ n p
  · rw [T_state k a (by omega)]; exact Classical.epsilon_spec (inv_all _).2.2.2.2
  · have : (fun p => sixteenth (T k a 7 p) * (T k a 7 p * sixteenth (T k a 7 p)) ^ 254) = inv (T k a 7) := funext fun p =>
      of_half (inv_all (T k a 7 p)).2.2.2.1 fun z => by rw [z]; exact GF.zero_mul _
    exact ((T_last k a _).1 rfl).trans (congrArg (fun v => upB k 9 (inv (upB k 8 (inv (upB k 7 v))))) this).symm
end Call

/-! ## Degrees -/
theorem deg_words {k : K → Bytes K} {h : K → Fin 10 → Fin 4 → By K} (a : ∀ p, Deg 1 (k · p)) (b : ∀ r j, Deg 1 (h · r j)) (i : ℕ) :
    ∀ j, Deg 1 fun t => words (k t) (h t) i j := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro j
    rcases lt_or_ge i 4 with c | c
    · interval_cases i <;> exact a _
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' c
    simp only [words, Pi.add_apply]
    refine (ih i (by omega) j).add ?_
    split_ifs
    exacts [(((b _ _).bmap _).add (.const _ _)).add (.const _ _), ih _ (by omega) j]
section
variable {X : K → Str → K} (hX : ∀ i, Math.Sumcheck.IsPoly 1 (X · i))
include hX
theorem deg_schedule (i j) : Deg 1 fun t => schedule (X t) i j := deg_words (fun _ _ => hX _) (fun _ _ _ => hX _) i j
theorem deg_up {d} (l : 1 ≤ d) {S : K → Bytes K} (h : ∀ p, Deg d (S · p)) (r p) : Deg d fun t => up (X t) r (S t) p :=
  (deg_smap h _ p).add (((deg_schedule hX _ _).mono l).add (.const _ _))
theorem deg_down {d} (l : 1 ≤ d) {S : K → Bytes K} (h : ∀ p, Deg d (S · p)) (r p) : Deg d fun t => down (X t) r (S t) p :=
  deg_smap (S := fun t => S t + _) (fun q => (h q).add (((deg_schedule hX _ _).mono l).add (.const _ _))) _ p
theorem deg_meet {S U : K → Bytes K} (h : ∀ p, Deg 8 (S · p)) (g : ∀ p, Deg 1 (U · p)) (e b p) :
    Deg 15 fun t => meet (X t) e (S t) (U t) b p := by
  have v := deg_down hX (d := 7) (by decide) (S := fun t => binv ∘ down (X t) (e - 1) (U t))
    (fun q => (deg_down hX le_rfl g _ q).binv) (e - 2) p
  cases b
  exacts [(h p).half v, v.half (h p)]
theorem deg_check (a y) {m : K → Mid → K} (hm : ∀ i, Math.Sumcheck.IsPoly 1 (m · i)) (n p) :
    Deg 15 fun t => check a y (X t) (m t) n p := by
  have mid : ∀ i p, Deg 1 fun t o => m t (.inl (i, p, o)) := fun _ _ _ => hm _
  have s := deg_up hX (d := 7) (by decide) (S := fun t => binv ∘ fun p o => m t (.inl (1, p, o))) (fun q => (mid 1 q).binv) 6
  have v := fun p => ((s p).frob 4).bmul (e := 1) (s' := fun t => norm fun j => m t (.inr (p, j)))
    fun _ => .sum _ fun j _ => (hm _).mul (.const 0 _)
  rcases n with ⟨i, b⟩ | _
  · have k : ∀ q, Deg 1 fun t => (curry (X t ∘ .inl) + fun p o => algebraMap F2 K (a (p, o)) : Bytes K) q :=
      fun q => Deg.add (s := fun t => curry (X t ∘ .inl) q) (fun _ => hX _) (.const _ _)
    have a0 := deg_meet hX (fun q => (deg_up hX (d := 7 * 1) (by decide)
      (S := fun t => binv ∘ (curry (X t ∘ .inl) + fun p o => algebraMap F2 K (a (p, o)))) (fun q => (k q).binv) 0 q).mono (by decide))
      (U := fun t p o => m t (.inl (0, p, o))) (mid 0) 3 b p
    have a1 := deg_meet hX (fun q => (deg_up hX (d := 7 * 1) (by decide) (S := fun t => binv ∘ fun p o => m t (.inl (0, p, o)))
      (fun q => (mid 0 q).binv) 3 q).mono (by decide)) (U := fun t p o => m t (.inl (1, p, o))) (mid 1) 6 b p
    have a2 := deg_meet hX (deg_up hX (d := 7 + 1) (by decide) (S := fun t p => bmul (frob 4 (up (X t) 6
      (binv ∘ fun p o => m t (.inl (1, p, o))) p)) (norm fun j => m t (.inr (p, j)))) v 7)
      (U := fun _ p o => algebraMap F2 K (y (p, o))) (fun _ => .const _ _) 10 b p
    fin_cases i <;> simp only [check, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
    exacts [a0, a1, a2]
  · exact (s p).half (v p)
end

theorem line_check (a y n p o) : LineDeg 15 fun x : Str ⊕ Mid → K => check a y (x ∘ .inl) (x ∘ .inr) n p o := fun w v => by
  have line : ∀ i, Math.Sumcheck.IsPoly 1 fun t => (w + t • v) i := fun i => by
    simpa [mul_comm] using (Math.Sumcheck.IsPoly.const 1 (w i)).add (Math.Sumcheck.IsPoly.id.smul (v i))
  obtain ⟨g, c, e⟩ := deg_check (X := fun t => (w + t • v) ∘ .inl) (fun i => line (.inl i)) a y
    (m := fun t => (w + t • v) ∘ .inr) (fun i => line (.inr i)) n p o
  exact ⟨g, c, fun t => by simpa only using e t⟩
theorem exact : Exact := fun K X S _ _ P => by
  have line : ∀ {ι : Type} (w v : ι → K) i, Math.Sumcheck.IsPoly 1 fun t => (w + t • v) i := fun w v i => by
    simpa [mul_comm] using (Math.Sumcheck.IsPoly.const 1 (w i)).add (Math.Sumcheck.IsPoly.id.smul (v i))
  have kf : ∀ p k, spelled.symm ((keys K S P).fill p k ∘ .inl) = k := fun p k => spelled.symm_apply_apply k
  have idx : ∀ (r : Fin 10) (j : Fin 4), 4 * (4 * r.val + 3) + j.val = 16 * r + 12 + j := fun r j => by omega
  have sf := fun p k => schedule_known (K := K) (x := (keys K S P).fill p k) k (kf p k).symm fun r j _ => by rw [idx]; rfl
  have hf := fun p k r (hr : r < 11) => subkey_known (sf p k) hr
  have k0 : ∀ p k, curry (inK K ((keys K S P).fill p k) ∘ .inl) = known ∘ rk k 0 := fun p k =>
    (key_known _).trans (congrArg (known ∘ rk · 0) (kf p k))
  have ss : ∀ p (x : Bits Str), (∀ n, (keys K S P).keyCheck p n (inK K x) = 0) → ∀ r < 11,
      subkey (inK K x) r = known ∘ rk (spelled.symm (x ∘ .inl)) r := fun p x h r hr =>
    subkey_known (schedule_known _ rfl fun r j e => by
      obtain ⟨v, hv⟩ := byteBits_surj fun o => x (.inr (.inl (r, j, o)))
      have hv : (fun o => inK K x (.inr (.inl (r, j, o)))) = known v := by funext o; simp [known, hv]
      have a : half (schedule (inK K x) (4 * r + 3) j) _ = 0 := funext fun o => h (.inl (r, j, false, o))
      have b : half _ (schedule (inK K x) (4 * r + 3) j) = 0 := funext fun o => h (.inl (r, j, true, o))
      rw [hv, e, half_known, known_eq_zero] at a b
      rw [hv, of_halves a b]) hr
  refine ⟨fun p k h => ⟨fun n => ?_, kf p k⟩, fun p x h => ⟨⟨?_, ?_⟩, fun j => ?_⟩, fun p k a _ h n => ?_, fun p x a m h g => ?_,
    fun p n w v => ?_, fun j w v => deg_schedule (line w v) _ _ _, fun p a n w v => ?_⟩
  · rcases n with ⟨r, j, b, o⟩ | ⟨i, n, q⟩
    · have e : (fun o => inK K ((keys K S P).fill p k) (.inr (.inl (r, j, o)))) = known ((expanded k).getD (16 * r + 12 + j) 0 ^ 254) := rfl
      simp only [keys] at e ⊢
      erw [sf p k _ (by omega), e, idx]
      cases b <;> simp [half_known, (inv_all _).2.1, (inv_all _).2.2.1, known_zero]
    · have := congrFun (check_honest (hf p k) (k0 p k) (![P.r₀, P.r₁] i + p.β) n q.1) q.2
      rw [show aesPerm k (![P.r₀, P.r₁] i + p.β) = ![p.c₀, p.c₁] i by fin_cases i; exacts [h.1, h.2]] at this
      exact this
  · exact check_sound (ss p x h) (key_known x) _ _ (fun m => x (.inr (.inr (0, m)))) fun n q => funext fun o => h (.inr (0, n, q, o))
  · exact check_sound (ss p x h) (key_known x) _ _ (fun m => x (.inr (.inr (1, m)))) fun n q => funext fun o => h (.inr (1, n, q, o))
  · exact congrFun (congrFun (ss p x h j.1 j.1.2) j.2.1) j.2.2
  · have := congrFun (check_honest (hf p k) (k0 p k) (a.1 + p.β) n.1 n.2.1) n.2.2
    rw [show aesPerm k (a.1 + p.β) = a.2 from h] at this
    exact this
  · exact check_sound (ss p x h) (key_known x) _ _ m fun n q => funext fun o => g (n, q, o)
  · rcases n with ⟨r, j, b, o⟩ | ⟨i, n, q⟩
    · have s := deg_schedule (line w v) (4 * r + 3) j
      have u : Deg 1 fun t o => (w + t • v) (.inr (.inl (r, j, o))) := fun _ => line w v _
      cases b
      exacts [((s.half u).mono (by decide) : Deg 15 _) o, ((u.half s).mono (by decide) : Deg 15 _) o]
    · exact deg_check (X := fun t => w + t • v) (line w v) (![P.r₀, P.r₁] i + p.β) (![p.c₀, p.c₁] i)
        (m := fun t m => (w + t • v) (.inr (.inr (i, m)))) (fun _ => line w v _) n q.1 q.2
  · exact line_check _ _ n.1 n.2.1 n.2.2 w v
theorem live : Live := fun K X S _ _ P a k h => by
  have z : blockBits 0 = 0 := funext fun p => by simp [blockBits]
  obtain rfl : k = 0 := blockBits_bijective.1 ((funext fun p => congrFun h (.inl p)).trans z.symm)
  have : ∃ o, byteBits (Enc.inv8 ((expanded 0).getD (16 * 1 + 12 + 0) 0)) o ≠ 0 := by
    rw [expanded_eq]; unfold keyExpansion; simp only [funext fun b => (sbox_affine b).trans (congrArg sboxAffine (Enc.pow254 b))]
    decide +kernel
  obtain ⟨o, ho⟩ := this
  exact ho (Enc.pow254 _ ▸ congrFun h (.inr (.inl (1, 0, o))))
end Vrf.Transparency.Aes
