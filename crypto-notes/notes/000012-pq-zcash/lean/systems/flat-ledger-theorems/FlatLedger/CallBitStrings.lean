import FlatLedger.CallInputParsing
/-! All calls as bit strings, the inputs of one function H. Long inputs (tx, en): data, zero fill, length in bits, tag,
byte 0x9F. The order of fields in ser is a free choice of the encoding. Calls in range have distinct strings. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace FlatLedger.Gate.OneCallLayout
@[irreducible] def str (n : ℕ) (l : Lane) : List F := (List.range n).map l
theorem str_len (n l) : (str n l).length = n := by simp [str]
theorem str_inj {n a b} : str n a = str n b ↔ Ag n a b := by simp [str, Ag]
theorem str_cat (n m a b) : str (n + m) (cat n a b) = str n a ++ str m b := by
  simp only [str, List.range_add, List.map_append, List.map_map]
  congr 1 <;> refine List.map_congr_left fun i hi => ?_
  · exact if_pos (List.mem_range.mp hi)
  · simp [cat]
theorem lane_str (n l i) : lane (str n l) i = if i < n then l i else 0 := by
  unfold lane str; split_ifs with c
  · rw [List.getD_eq_getElem _ _ (by simpa using c)]; simp
  · exact List.getD_eq_default _ _ (by simpa using c)
theorem str_app {n a b r r'} (e : str n a ++ r = str n b ++ r') : Ag n a b ∧ r = r' :=
  (List.append_inj e (by rw [str_len, str_len])).imp_left str_inj.mp
theorem flat_app (k : ℕ) (r r' : List F) : ∀ L L' : List (List F), L.length = L'.length → (∀ x ∈ L, x.length = k) →
    (∀ x ∈ L', x.length = k) → L.flatten ++ r = L'.flatten ++ r' → L = L' ∧ r = r'
  | [], [], _, _, _, e => ⟨rfl, e⟩
  | [], _ :: _, h, _, _, _ => by cases h
  | _ :: _, [], h, _, _, _ => by cases h
  | a :: L, b :: L', h, x, y, e => by
    simp only [List.flatten_cons, List.append_assoc, List.forall_mem_cons] at e x y
    obtain ⟨e1, e2⟩ := List.append_inj e (x.1.trans y.1.symm)
    obtain ⟨e3, e4⟩ := flat_app k r r' L L' (by simpa using h) x.2 y.2 e2
    exact ⟨by rw [e1, e3], e4⟩
def tail (ι t : ℕ) : List F := str 64 (cat 51 (bits ι) (cat 5 (bits t) (bits 0x9F)))
def long (m : List F) (t : ℕ) : List F := (m ++ List.replicate ((1088 - (m.length + 64) % 1088) % 1088) 0) ++ tail m.length t
section
variable [CmWidth]
open CmWidth (w)
abbrev Sd := Signed (Bv w) (List F) (List F)
def ser (pid : Bv 248) (s : Sd) : List F :=
  str 248 (ex pid) ++ (str 8 (bits s.n) ++ (str 64 (bits (s.vbal + 2 ^ 63).toNat) ++ (str 256 (bits s.a) ++ (str 56 (bits s.chg) ++
    ((s.outs.map fun c => str w (ex c)).flatten ++ (s.ents.flatten ++ s.rest))))))
def enc (pid : Bv 248) : Cl → List F
  | .tx s => long (ser pid s) 16
  | .en d => long d 17
  | c => str 1088 (inp pid c)
/-- The format of signed data; entries have eL bits. -/
structure TxF (eL : ℕ) (s : Sd) : Prop where
  n : s.n ≤ 16
  vbal : s.vbal.natAbs < 2 ^ 51
  a : s.a < 2 ^ 256
  chg : s.chg < 2 ^ 56
  outs : s.outs.length + 1 = s.n
  ents : s.ents.length + 1 = s.n
  ent : ∀ e ∈ s.ents, e.length = eL
  rest : s.rest.length < 2 ^ 50
def InL (eL : ℕ) : Cl → Prop
  | .tx s => TxF eL s
  | .en d => d.length < 2 ^ 51
  | c => InR c
omit [CmWidth] in
theorem flat_len (k : ℕ) : ∀ L : List (List F), (∀ x ∈ L, x.length = k) → L.flatten.length = L.length * k
  | [], _ => by simp
  | a :: L, h => by
    rw [List.forall_mem_cons] at h
    rw [List.flatten_cons, List.length_append, flat_len k L h.2, h.1, List.length_cons]; ring
theorem outs_len (l : List (Bv w)) : ∀ x ∈ l.map fun c => str w (ex c), x.length = w := fun x hx => by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; exact str_len _ _
theorem ser_len {eL} (he : eL < 2 ^ 40) (pid) {s} (f : TxF eL s) : (ser pid s).length < 2 ^ 51 := by
  have := f.n; have := f.outs; have := f.ents; have := f.rest
  have a : s.ents.length * eL ≤ 16 * 2 ^ 40 := Nat.mul_le_mul (by omega) he.le
  have b : s.outs.length * w ≤ 16 * 488 := Nat.mul_le_mul (by omega) CmWidth.hi
  simp only [ser, List.length_append, str_len, flat_len _ _ f.ent, flat_len _ _ (outs_len _), List.length_map]
  omega
/-- Signed data parse uniquely, with pid. -/
theorem ser_inj {eL pid pid' s s'} (f : TxF eL s) (f' : TxF eL s') (e : ser pid s = ser pid' s') : pid = pid' ∧ s = s' := by
  obtain ⟨e0, e⟩ := str_app e
  obtain ⟨e1, e⟩ := str_app e
  obtain ⟨e2, e⟩ := str_app e
  obtain ⟨e3, e⟩ := str_app e
  obtain ⟨e4, e⟩ := str_app e
  rw [ag_bits] at e1 e2 e3 e4
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, -⟩ := f
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, -⟩ := f'
  have n : s.n = s'.n := by omega
  obtain ⟨e5, e⟩ := flat_app w _ _ _ _ (by simp; omega) (outs_len _) (outs_len _) e
  obtain ⟨e6, e7⟩ := flat_app eL _ _ _ _ (by omega) a7 b7 e
  have e5 := List.map_injective_iff.mpr (fun a b h => (ag_ex le_rfl a b).mp (str_inj.mp h)) e5
  have v : s.vbal = s'.vbal := by omega
  rw [Nat.mod_eq_of_lt a3, Nat.mod_eq_of_lt b3] at e3
  rw [Nat.mod_eq_of_lt a4, Nat.mod_eq_of_lt b4] at e4
  refine ⟨(ag_ex le_rfl _ _).mp e0, ?_⟩
  cases s; cases s'; simp_all
omit [CmWidth] in
theorem tail_inj {x x' ι ι' t t'} (e : x ++ tail ι t = x' ++ tail ι' t') :
    x = x' ∧ ι % 2 ^ 51 = ι' % 2 ^ 51 ∧ t % 2 ^ 5 = t' % 2 ^ 5 := by
  obtain ⟨a, b⟩ := List.append_inj' e (by rw [tail, tail, str_len, str_len])
  rw [tail, tail, str_inj, ag_cat (by omega), ag_cat (by omega), ag_bits, ag_bits] at b
  exact ⟨a, b.1, b.2.1⟩
omit [CmWidth] in
theorem long_inj {m m' t t'} (h : m.length < 2 ^ 51) (h' : m'.length < 2 ^ 51) (e : long m t = long m' t') : m = m' := by
  obtain ⟨a, b, -⟩ := tail_inj e
  exact (List.append_inj a (by omega)).1
omit [CmWidth] in
theorem str_blk (y y' ι t) : str 1088 (blk y y' ι t) = (str 512 y ++ str 512 y') ++ tail ι t := by
  rw [List.append_assoc, tail, ← str_cat, ← str_cat]; rfl
theorem enc_tail (pid c) : ∃ x ι, enc pid c = x ++ tail ι (tag c) := by
  cases c
  case tx => exact ⟨_, _, rfl⟩
  case en => exact ⟨_, _, rfl⟩
  all_goals exact ⟨_, _, str_blk _ _ _ _⟩
theorem kinds (pid eL) (c : Cl) : (∃ s, c = .tx s) ∨ (∃ d, c = .en d) ∨
    (enc pid c = str 1088 (inp pid c) ∧ (InL eL c → InR c) ∧ tag c % 2 ^ 5 ≠ 16 ∧ tag c % 2 ^ 5 ≠ 17) := by
  cases c
  case tx => exact .inl ⟨_, rfl⟩
  case en => exact .inr (.inl ⟨_, rfl⟩)
  case nd f _ _ _ => cases f <;> exact .inr (.inr ⟨rfl, id, by simp [tag]⟩)
  all_goals exact .inr (.inr ⟨rfl, id, by simp [tag]⟩)
/-- No collision comes from the encoding: calls in range have distinct strings. -/
theorem enc_inj {eL} (he : eL < 2 ^ 40) (pid) (c c' : Cl) (r : InL eL c) (r' : InL eL c') (e : enc pid c = enc pid c') : c = c' := by
  obtain ⟨x, ι, a⟩ := enc_tail pid c
  obtain ⟨x', ι', a'⟩ := enc_tail pid c'
  have t := (tail_inj (a.symm.trans (e.trans a'))).2.2
  rcases kinds pid eL c with ⟨s, rfl⟩ | ⟨s, rfl⟩ | k <;> rcases kinds pid eL c' with ⟨s', rfl⟩ | ⟨s', rfl⟩ | k'
  · rw [(ser_inj r r' (long_inj (ser_len he pid r) (ser_len he pid r') e)).2]
  · simp [tag] at t
  · exact absurd t.symm k'.2.2.1
  · simp [tag] at t
  · rw [long_inj r r' e]
  · exact absurd t.symm k'.2.2.2
  · exact absurd t k.2.2.1
  · exact absurd t k.2.2.2
  · exact inp_inj pid _ _ (k.2.1 r) (k'.2.1 r') (str_inj.mp (k.1.symm.trans (e.trans k'.1)))
/-- The calls nk, cm, nf, dm, tx bind pid. -/
theorem pid_bound {p p' : Bv 248} : (∀ k k', enc p (.nk k) = enc p' (.nk k') → p = p') ∧
    (∀ o a j v o' a' j' v', enc p (.cm o a j v) = enc p' (.cm o' a' j' v') → p = p') ∧
    (∀ k c f k' c' f', enc p (.nf k c f) = enc p' (.nf k' c' f') → p = p') ∧
    (∀ k f k' f', enc p (.dm k f) = enc p' (.dm k' f') → p = p') ∧ ∀ s s', enc p (.tx s) = enc p' (.tx s') → p = p' := by
  refine ⟨?_, ?_, ?_, ?_, fun s s' e => ?_⟩
  iterate 4
    intros; rename_i e
    simp (disch := omega) only [enc, inp, fld, blk, str_inj, ag_cat, ag_ex, Nat.reduceSub] at e
    tauto
  simp only [enc, long, ser, List.append_assoc] at e
  exact (ag_ex le_rfl _ _).mp (str_app e).1
/-- Every string is a whole number of blocks of 1,088 bits. -/
theorem enc_blocks (pid c) : 0 < (enc pid c).length ∧ (enc pid c).length % 1088 = 0 := by
  have l : ∀ m t, 0 < (long m t).length ∧ (long m t).length % 1088 = 0 := fun m t => by
    simp only [long, tail, List.length_append, List.length_replicate, str_len]; omega
  rcases kinds pid 0 c with ⟨s, rfl⟩ | ⟨s, rfl⟩ | k
  exacts [l _ _, l _ _, by rw [k.1, str_len]; omega]
end
/-- The sponge on such strings; on one block it is the call hh of four rows. -/
def kec (s : List F) : Bv 512 :=
  res 512 (store (sponge (perm 3) (fun j => load (lane ((s.drop (1088 * j)).take 1088))) (s.length / 1088 - 1)))
theorem kec_blk (y y' ι t) : kec (str 1088 (blk y y' ι t)) = hh (blk y y' ι t) := by
  have : lane (str 1088 (blk y y' ι t)) = blk y y' ι t := funext fun i => by
    rw [lane_str]; split_ifs with c
    · rfl
    · simp only [blk, cat]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact (fill_bits (k := 8) (n := i) (by norm_num) _ (by omega) (by omega)).symm
  rw [kec, str_len, Nat.div_self (by norm_num), Nat.sub_self, sponge, mul_zero, List.drop_zero,
    List.take_of_length_le (str_len _ _).le, this, hh]
theorem kec_h (pid lg c) (r : InR c) : kec (enc pid c) = h pid lg c := by
  rw [h_inp pid lg c r]
  rcases kinds pid 0 c with ⟨s, rfl⟩ | ⟨s, rfl⟩ | k
  exacts [r.elim, r.elim, by rw [k.1]; exact kec_blk _ _ _ _]
end FlatLedger.Gate.OneCallLayout
