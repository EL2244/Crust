import Proof.WitnessLosses
import LedgerRules.SigWordsComplete
/-! ReadStatement.verify accepts what the model's verifier accepts, over any compression. -/
namespace ReadStatement.SignerCheck
open TowerField List WordSigSet
open Leaf (D Dg n64)
open CompiledCircuits hiding Lay
open ChainSigSet (kL kh khN ad pop bitsOf fsum)
open LedgerRules.ChainCircuits (ofBits)
local notation "tb" => List.map UInt64.toBitVec
abbrev N := UInt64.ofNat
variable (f : Cf) (k : W) (g : List U)
def khU (l : List U) : W := (chunk f 0 10 0 ((l.length - 1) / 8) (8 * l.length) 0 k l).2
def thU (l : List U) : List U := (khU f k l).l.take 3
def adU (t l r : ℕ) : U := N (t + 16 * l + 2 ^ 14 * r)
def sl (o l : ℕ) : List U := (g.drop o).take l
def up1 (adr : ℕ → ℕ → List U) (i o : ℕ) (w : List U) (j : ℕ) : List U := adr (j + 1) (i / 2 ^ (j + 1)) ++ if i.testBit j then sl g (o + 3 * j) 3 ++ thU f k w else thU f k w ++ sl g (o + 3 * j) 3
def trU (ix : U) (fb i : ℕ) : List U := let z := fb / 256 ^ i
  ((range 8).foldl (up1 f k g (fun j b => [ix, adU 6 j (1024 * i) ^^^ N (2 ^ 14 * b)]) (z % 256) (11 + 27 * i)) ([ix, adU 5 0 (1024 * i + z % 256)] ++ sl g (8 + 27 * i) 3)).drop 2
def dgU (y : W) (j : ℕ) : ℕ := if j < 64 then (y.a.toNat / 2 ^ j % 2) + 2 * (y.b.toNat / 2 ^ j % 2) else y.c.toNat / 2 ^ (j - 64) % 2 + 2 * (y.c.toNat / 2 ^ (j - 52) % 2)
def chU (l o i : ℕ) (p : ℕ × ℕ) : List U := (range p.1).foldr (fun u v => thU f k ([N i, adU 1 l u] ++ v ++ [N (2 ^ p.2), N (2 ^ p.2 / 2 ^ 64)])) (sl g (o + 1 + 3 * p.2) 3)
def lyU (a : ℕ × ℕ) (s : Bool × ℕ × ℕ × List U) : Bool × ℕ × ℕ × List U := let l := a.2; let o := s.2.1; let i := s.2.2.1; let dg := (range 76).map (dgU (khU f k (N i :: (adU 4 l 0 ^^^ g[o]!) :: s.2.2.2.drop 2)))
  let e := (dg ++ [(84 - dg.sum) % 4]).zipIdx.flatMap (chU f k g l o i)
  (s.1 && g[o]!.toNat % 2 ^ 32 = 0 && dg.sum ≤ 84 && 81 ≤ dg.sum, o + 232 + 3 * a.1, i / 2 ^ a.1, (range a.1).foldl (up1 f k g (fun j b => [N b, adU 3 l j]) i (o + 232)) (N i :: adU 2 l 1 :: thU f k (N i :: adU 2 l 0 :: e.take 117) ++ e.drop 117))
attribute [local irreducible] range chunk setId hs foldr foldl val UInt64.ofNat take drop sum zipIdx in
theorem verify_eq (c key m) : verify c f key m g = let k := (f ⟨0, N (64 + 2 ^ 32), IV, w4 g 0, setId c⟩).1; let h := f ⟨0, N (64 + 2 ^ 32 * 10), k, ⟨g[4]!, (8 : U) ^^^ g[7]!, g[5]!, g[6]!⟩, m⟩; let fb := val (h.1.bytes.drop 8 ++ h.2.bytes.take 8)
    let tr := (range 26).map (trU f k g h.1.a fb); let r := hs.zipIdx.foldr (lyU f k g) (true, 710, h.1.a.toNat, 0 :: 0 :: thU f k (h.1.a :: adU 7 0 0 :: (tr.take 13).flatten) ++ thU f k (h.1.a :: adU 7 0 1 :: (tr.drop 13).flatten))
    (g.length = 3686 && g[7]!.toNat % 2 ^ 32 = 0 && fb / 2 ^ 208 % 2 ^ 11 = 0 && r.1 && khU f k r.2.2.2 = key) := by
  unfold verify trU lyU chU dgU up1 thU khU adU sl; rfl
local notation "A" => kL (cf f)
variable {f k g}
theorem d4_eq (l o) : ChainSigSet.d4 A (tb l) o = toD (w4 l o) := by simp only [ChainSigSet.d4, show (A).c 0 = (0 : U).toBitVec from rfl, getD_map]; rfl
theorem khN_eq : ∀ n k l, toD (chunk f 0 10 0 n (8 * l.length) 0 k l).2 = khN A n (toD k) (tb l)
  | 0, _, _ => by rw [khN, d4_eq, d4_eq, length_map]; rfl
  | n + 1, k, l => by rw [khN, d4_eq, d4_eq, ← map_drop, chunk, show 8 * l.length - 64 = 8 * (l.drop 8).length by simp; omega]; exact khN_eq n _ _
theorem kh_eq (l) : toD (khU f k l) = kh A (toD k) (tb l) := by rw [kh, length_map]; exact khN_eq ..
theorem th_eq (l) : tb (thU f k l) = flat [th A (toD k) (tb l)] := by rw [th, ← kh_eq]; rfl
theorem ad_eq {t l} (r) (b : l < 1024) (a : t < 16 := by decide) : (adU t l r).toBitVec = ad A t l r := by
  have := @HiddenVerifierText.xa 14 r t (by omega); have := @HiddenVerifierText.xa 4 l t a; have := @HiddenVerifierText.xa 14 r (2 ^ 4 * l + t) (by omega)
  refine .trans ?_ BitVec.ofNat_xor; rw [show t + 2 ^ 14 * r = 2 ^ 14 * r ^^^ t by omega, Nat.xor_assoc, Nat.xor_comm t]; exact congrArg (BitVec.ofNat 64) (by simp_all; omega)
theorem n0 (b) : (A).n 0 b = (N (ofBits b)).toBitVec := BitVec.shiftLeft_zero _
theorem n14 (b) : (A).n 14 b = (N (2 ^ 14 * ofBits b)).toBitVec := BitVec.eq_of_toNat_eq (by simp [kL, n64, Nat.shiftLeft_eq]; omega)
theorem ad_x {t l} (i) {b} (z : ofBits b < 1024) (h : l < 1024) (a : t < 16 := by decide) : (adU t l (1024 * i + ofBits b)).toBitVec = (A).x (ad A t l (1024 * i)) ((A).n 14 b) := by
  rw [← ad_eq _ h a, n14]; generalize ofBits b = u at *; refine .trans ?_ BitVec.ofNat_xor
  have := @HiddenVerifierText.xa 24 i (t + 16 * l) (by omega); have := @HiddenVerifierText.xa 14 u (t + 16 * l) (by omega); have := @HiddenVerifierText.xa 24 i (2 ^ 14 * u + (t + 16 * l)) (by omega)
  rw [show t + 16 * l + 2 ^ 14 * (1024 * i) = 2 ^ 24 * i ^^^ (t + 16 * l) by omega, Nat.xor_assoc, Nat.xor_comm (t + _)]; exact congrArg (BitVec.ofNat 64) (by simp_all; omega)
theorem ob_cons (b l) : ofBits (b :: l) = 2 * ofBits l + b.toNat := rfl
theorem ob_drop : ∀ n l, ofBits (drop n l) = ofBits l / 2 ^ n
  | 0, _ | _ + 1, [] => by simp [ofBits]
  | n + 1, b :: l => by rw [drop_succ_cons, ob_drop n, ob_cons, Nat.pow_succ', ← Nat.div_div_eq_div_mul]; congr 1; cases b <;> simp; omega
theorem ob_take : ∀ n l, ofBits (take n l) = ofBits l % 2 ^ n
  | 0, _ | _ + 1, [] => by simp [ofBits, Nat.mod_one]
  | n + 1, b :: l => by rw [take_succ_cons, ob_cons, ob_take n, ob_cons, Nat.pow_succ', Nat.mod_mul]; cases b <;> simp [Nat.add_comm, Nat.add_mul_div_left]
theorem ob_app : ∀ a l, ofBits (a ++ l) = ofBits a + 2 ^ a.length * ofBits l
  | [], _ => by simp [ofBits]
  | b :: a, l => by rw [cons_append, ob_cons, ob_cons, ob_app a, length_cons]; ring
theorem ob_bits (x : K) : ofBits (bitsOf x) = x.toNat := by
  have : ∀ n y, ofBits ((range n).map (Nat.testBit y)) = y % 2 ^ n := fun n y => by
    induction n with
    | zero => simp [ofBits, Nat.mod_one]
    | succ n ih => rw [range_succ, map_append, ob_app, ih, Nat.mod_pow_succ, length_map, length_range, ← Nat.toNat_testBit]; simp [ofBits]
  exact (this 64 _).trans (Nat.mod_eq_of_lt x.isLt)
theorem cut3 {o x l} {r : List K} (h : (tb g).drop o = flat (x :: l) ++ r) : tb (sl g o 3) = flat [x] ∧ (tb g).drop (o + 3) = flat l ++ r := ⟨by rw [sl, map_take, map_drop, h]; rfl, by rw [← drop_drop, h]; rfl⟩
theorem climb_eq {a a' i o r} (h : ∀ j < 1024, ∀ b, tb (a' j (ofBits b)) = [(a j b).1, (a j b).2]) : ∀ ss bs j w, j + ss.length < 1024 → ss.length ≤ bs.length → ofBits bs = i / 2 ^ j → (tb g).drop (o + 3 * j) = flat ss ++ r →
    climb A (toD k) a j (tb w) bs ss = tb ((range' j ss.length).foldl (up1 f k g a' i o) w)
  | [], bs, _, _, _, _, _, _ => by cases bs <;> rfl
  | s :: ss, b :: bs, j, w, l, n, e, d => by
    have e' : ofBits bs = i / 2 ^ (j + 1) := (ob_drop 1 (b :: bs)).trans (by rw [e, Nat.div_div_eq_div_mul]; rfl)
    have t : i.testBit j = b := by rw [Nat.testBit_eq_decide_div_mod_eq, ← e, ob_cons]; cases b <;> simp
    obtain ⟨c, d⟩ := cut3 (x := s) d; simp only [length_cons] at l n
    rw [climb, length_cons, range'_succ, foldl_cons, ← climb_eq h ss bs (j + 1) _ (by omega) (by omega) e' d, up1, t, ← e', map_append]; erw [h _ (by omega)]
    cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false, map_append, c, th_eq] <;> rfl
theorem flat_len (l : List (L K)) : (flat l).length = 3 * l.length := by induction l <;> simp_all [flat]; omega
theorem trees_eq {ix : U} {fb r} : ∀ (l : List (L K × List (L K))) bs i, (∀ t ∈ l, t.2.length = 8) → 8 * l.length ≤ bs.length → ofBits bs = fb / 256 ^ i → (tb g).drop (8 + 27 * i) = l.flatMap (fun y => flat (y.1 :: y.2)) ++ r →
    trees A (toD k) 8 ix.toBitVec i bs l = (range' i l.length).map (fun j => tb (trU f k g ix fb j)) ∧ (tb g).drop (8 + 27 * (i + l.length)) = r
  | [], _, _, _, _, _, d => ⟨rfl, d⟩
  | t :: l, bs, i, s, n, e, d => by
    have s8 := s t (.head _); rw [flatMap_cons, append_assoc] at d; obtain ⟨c, d⟩ := cut3 (x := t.1) d; simp only [length_cons] at n
    have z : ofBits (bs.take 8) = fb / 256 ^ i % 256 := by rw [ob_take, e]; rfl
    obtain ⟨u, v⟩ := trees_eq (ix := ix) (fb := fb) (r := r) l (bs.drop 8) (i + 1) (fun _ m => s _ (.tail _ m)) (by simp; omega) (by rw [ob_drop, e, Nat.div_div_eq_div_mul]; rfl)
      (by rw [show 8 + 27 * (i + 1) = 8 + 27 * i + 3 + 24 by omega, ← drop_drop, d]; exact drop_left' (by rw [flat_len, s8]))
    refine ⟨congrArg₂ cons ?_ u, by rw [← v, length_cons]; congr 1; omega⟩
    dsimp only [trU]; rw [map_drop, show range 8 = range' 0 t.2.length by rw [s8]; rfl]; rw [← climb_eq (a := fun j b => (ix.toBitVec, (A).x (ad A 6 j (1024 * i)) ((A).n 14 b))) (fun j l b => by rw [map_cons, map_cons, UInt64.toBitVec_xor, ad_eq (f := f) _ l, ← n14 (f := f)]; rfl) t.2 (bs.take 8) 0 _ (by omega) (by simp; omega) (by simpa using z) (by rw [← d]; congr 1; omega)]
    rw [map_append, ← z, c, ← ad_x i (by omega) (by omega)]; rfl
theorem tot_sum (y) : tot y = ((range 128).map (digit y)).sum := by
  have : ∀ n x, fsum 1 n x = ((range n).map fun j => (Nat.testBit x j).toNat).sum := fun n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => intro x; rw [range_succ_eq_map, map_cons, sum_cons, map_map, fsum, ih, Nat.toNat_testBit]; simp [Function.comp_def, Nat.testBit_succ]
  rw [show range 128 = range 64 ++ (range 64).map (64 + ·) from @range_add 64 64, map_append, sum_append, map_map, map_congr_left (g := fun j => (y.a.getLsbD j).toNat + 2 * (y.b.getLsbD j).toNat) fun j m => by simp [digit, bt, mem_range.1 m],
    map_congr_left (f := _ ∘ _) (g := fun j => (y.c.getLsbD j).toNat + 2 * (y.d.getLsbD j).toNat) fun j m => by simp [digit, bt]]
  simp only [tot, pop, this, sum_map_add, sum_map_mul_left]; rfl
section
attribute [local irreducible] range tot digit khU thU kh sum
theorem digits (y : W) (h : sumOk 84 (slack 77 84 (cut 77 (toD y)))) : let dg := (range 76).map (dgU y); (dg.sum ≤ 84 ∧ 81 ≤ dg.sum) ∧ dg ++ [(84 - dg.sum) % 4] = (range 77).map (digit (slack 77 84 (cut 77 (toD y)))) := by
  intro dg; have l := cut_low 77 (toD y); have z := fun i => Low.digit (v := 76) (by decide) l (i := i)
  have e : dg = (range 76).map (digit (cut 77 (toD y))) := map_congr_left fun j m => by
    have := mem_range.1 m; have q : ∀ i < 12, (WordSigSet.mk 77).getLsbD i = true := by decide
    simp only [dgU, digit, bt, cut, ← Nat.toNat_testBit]; split; rfl
    rw [BitVec.getLsbD_and, BitVec.getLsbD_and, q _ (by omega), BitVec.getLsbD_ushiftRight, show 77 - 65 + (j - 64) = j - 52 by omega, Bool.and_true, Bool.and_true]; rfl
  have s : dg.sum = tot (cut 77 (toD y)) := by
    rw [tot_sum, e, show range 128 = range 76 ++ (range 52).map (76 + ·) from @range_add 76 52, map_append, sum_append, map_map, sum_eq_zero (l := map (_ ∘ _) _) (forall_mem_map.2 fun j _ => by simp [digit, z]), Nat.add_zero]
  rw [sumOk, beq_iff_eq, slack, (put_ok (by decide) l ..).2, Nat.toNat_testBit, Nat.toNat_testBit] at h
  refine ⟨by omega, ?_⟩; rw [s, e, range_succ (n := 76), map_append, slack]; generalize cut 77 (toD y) = x at *; refine congrArg₂ (· ++ ·) ?_ ?_
  · refine map_congr_left fun j m => ?_
    have := mem_range.1 m; have q : ∀ i < 12, ∀ b : Bool, (if b then BitVec.twoPow 64 (77 - 65) else 0).getLsbD i = false := by decide
    simp only [digit, bt, put]; split; rfl; rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, q _ (by omega), q _ (by omega), Bool.xor_false, Bool.xor_false]
  · have := z 76 (by decide); have q : ∀ b : Bool, (if b then BitVec.twoPow 64 (77 - 65) else 0).getLsbD (76 - 64) = b := by decide
    simp only [digit, bt, put, map_cons, map_nil, Nat.reduceLT, ite_false, BitVec.getLsbD_xor, q] at this ⊢; simp only [this, Bool.false_xor, Nat.toNat_testBit]; exact congrArg ([·]) (by omega)
theorem ends_eq {l o bs y r} (h : l < 1024) : ∀ (vs : List (L K)) j, j + vs.length ≤ 77 → (tb g).drop (o + 1 + 3 * j) = flat vs ++ r →
    flat ((vs.zipIdx j).map fun v => run (WordSigSet.step A (toD k) l bs · · (tg v.2)) (digit y v.2) v.1) = tb ((((range' j vs.length).map (digit y)).zipIdx j).flatMap (chU f k g l o (ofBits bs)))
  | [], _, _, _ => rfl
  | v :: vs, j, n, d0 => by
    obtain ⟨c, d⟩ := cut3 (x := v) d0; clear d0; simp only [length_cons] at n; have t : ∀ j < 77, tg j = ((N (2 ^ j)).toBitVec, (N (2 ^ j / 2 ^ 64)).toBitVec) := by decide +kernel
    rw [length_cons, range'_succ, map_cons, zipIdx_cons, zipIdx_cons, flatMap_cons, map_append]; erw [← ends_eq h vs (j + 1) (by omega) d]
    refine congrArg (· ++ _) (?_ : flat [_] = tb _); have := digit_le y j; dsimp only [chU]; rw [t j (by omega)]; generalize sl g _ 3 = w at c; generalize digit y j = p at this
    induction p generalizing v w with
    | zero => rw [range_zero]; exact c.symm
    | succ p ih =>
      rw [run, range_succ, foldr_append]; refine ih _ _ ?_ (by omega); have b := (by decide : ∀ p < 3, ofBits [p == 1, p == 2] = p) p this
      rw [foldr_cons, foldr_nil, th_eq, map_append, map_append]; erw [c, WordSigSet.step, ← ad_x 0 (by omega) h, b, Nat.zero_add, n0]; rfl
theorem ctr_ok {x : U} (h : x.toBitVec &&& 0xffffffff = 0) : x.toNat % 2 ^ 32 = 0 := by
  have := congrArg BitVec.toNat h; rw [BitVec.toNat_and] at this; erw [Nat.and_two_pow_sub_one_eq_mod _ 32] at this; exact this
theorem walk_eq {ak} : ∀ (ys : List (WordSigSet.Lay K)) bs o x, ys.length ≤ 1024 → (∀ y ∈ ys, y.vs.length = 77 ∧ y.path.length < 1024 ∧ y.ctr &&& 0xffffffff = 0) → (ys.map (·.path.length)).sum ≤ bs.length → (tb g).drop o = ys.flatMap (fun y => y.ctr :: (flat y.vs ++ flat y.path)) →
    walk (cf f) (toD k) 77 84 ys bs (tb x) = some ak → let r := (ys.map (·.path.length)).reverse.zipIdx.foldr (lyU f k g) (true, o, ofBits bs, x); r.1 = true ∧ toD (khU f k r.2.2.2) = ak
  | [], _, _, _, _, _, _, _, w => ⟨rfl, (kh_eq _).trans (Option.some.inj w)⟩
  | y :: ys, bs, o, x, n, s, b, d, w => by
    obtain ⟨s1, s2, s3⟩ := s y (.head _); simp only [length_cons, map_cons, sum_cons, flatMap_cons, cons_append, append_assoc] at n b d
    have c : g[o]!.toBitVec = y.ctr := by have := congrArg head? d; rw [head?_drop, getElem?_map] at this; obtain ⟨_, a, e⟩ := Option.map_eq_some_iff.1 this; simp [a, e]
    have d1 : (tb g).drop (o + 1 + 3 * 0) = _ := (drop_drop (i := 1) (j := o) ..).symm.trans (congrArg (drop 1) d)
    have d2 : (tb g).drop (o + 232 + 3 * 0) = _ := (drop_drop (i := 231) (j := o + 1) ..).symm.trans ((congrArg (drop 231) d1).trans (drop_left' (by rw [flat_len, s1])))
    have m : msg (cf f) (toD k) 77 84 ys.length bs (tb x) y.ctr = slack 77 84 (cut 77 (toD (khU f k (N (ofBits bs) :: (adU 4 ys.length 0 ^^^ g[o]!) :: x.drop 2)))) := by
      rw [kh_eq, map_cons, map_cons, UInt64.toBitVec_xor, ad_eq (f := f) _ (by omega), c, map_drop, ← n0 (f := f)]; rfl
    rw [walk, m] at w; split at w; swap; cases w
    obtain ⟨⟨u1, u2⟩, u⟩ := digits _ ‹_›; have e := ends_eq (f := f) (k := k) (l := ys.length) (bs := bs) (y := msg (cf f) (toD k) 77 84 ys.length bs (tb x) y.ctr) (by omega) y.vs 0 (by omega) d1; rw [s1, ← range_eq_range', m, ← u] at e
    rw [map_cons, reverse_cons, zipIdx_append, foldr_append, length_reverse, length_map, Nat.zero_add]
    simp only [zipIdx_singleton, foldr_cons, foldr_nil, lyU, ctr_ok (c ▸ s3), u1, u2, decide_true, Bool.and_true, ← ob_drop]
    refine walk_eq ys _ _ _ (by omega) (fun _ m => s _ (.tail _ m)) (by simp; omega) ((drop_drop ..).symm.trans ((congrArg _ d2).trans (drop_left' (flat_len _)))) (.trans (congrArg _ ?_) w)
    rw [@range_eq_range' y.path.length, ← climb_eq (a := fun j b => ((A).n 0 b, ad A 3 ys.length j)) (fun j l b => by rw [← ad_eq _ (by omega), n0]; rfl) y.path bs 0 _ (by omega) (by omega) (by simp) d2, up, two, one, ends, e]
    simp only [map_cons, map_append, cons_append, th_eq, map_take, map_drop, ad_eq (f := f) (t := 2) _ (show ys.length < 1024 by omega), n0]
end
def enc (s : Sig K) : List K := s.p.l ++ s.r.l ++ (s.fors.flatMap (fun y => flat (y.1 :: y.2)) ++ s.lays.flatMap fun y => y.ctr :: (flat y.vs ++ flat y.path))
theorem val_app (a b) : val (a ++ b) = val a + 256 ^ a.length * val b := by induction a <;> simp_all [val]; ring
theorem val8 (v : U) : val ((range 8).map fun i => (v >>> .ofNat (8 * i)).toUInt8) = v.toNat := by
  have := v.toNat_lt; simp [val, range, range.loop, Nat.shiftRight_eq_div_pow]; omega
attribute [local irreducible] lyU trU thU khU val setId walk trees in
theorem verify_of {c key m s} (h : WordSigSet.verify (cf f) ⟨⟨84, 8, 26, hs, toD (setId c)⟩, 77, 11⟩ (toD key) (toD m) s = true) : verify c f key m ((enc s).map (⟨·⟩)) = true := by
  generalize e : (enc s).map _ = g; replace e : tb g = enc s := by simp [← e, Function.comp_def]
  simp only [WordSigSet.verify, Sig.shape, Sig.ctrs, Bool.and_eq_true, beq_iff_eq, all_cons, all_map, all_eq_true, Function.comp] at h
  obtain ⟨⟨⟨⟨⟨s1, s2⟩, s3⟩, c1, c2⟩, z⟩, w⟩ := h
  have l1 : s.fors.length = 26 := by simpa using congrArg length s1
  have l2 : s.lays.length = 12 := by simpa [hs] using congrArg length s2
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, g', rfl⟩ : ∃ a0 a1 a2 a3 a4 a5 a6 a7 g', g = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: g' := by
    simp only [enc, D.l, cons_append, nil_append, map_eq_cons_iff] at e; obtain ⟨_, _, rfl, -, _, _, rfl, -, _, _, rfl, -, _, _, rfl, -, _, _, rfl, -, _, _, rfl, -, _, _, rfl, -, _, _, rfl, -⟩ := e; exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩
  have d := congrArg (drop (8 + 27 * 0)) e; obtain ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩, fo, la⟩ := s
  simp only [enc, D.l, cons_append, nil_append, map_cons, cons.injEq] at e; obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, -⟩ := e
  set g := a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: g'; let k := (f ⟨0, N (64 + 2 ^ 32), IV, w4 g 0, setId c⟩).1; let h := f ⟨0, N (64 + 2 ^ 32 * 10), k, ⟨a4, 8 ^^^ a7, a5, a6⟩, m⟩; let fb := val (h.1.bytes.drop 8 ++ h.2.bytes.take 8)
  let bs := [h.1.b.toBitVec, h.1.c.toBitVec, h.1.d.toBitVec, h.2.a.toBitVec].flatMap bitsOf; let ib := bitsOf h.1.a.toBitVec
  change ∀ x ∈ (bs.drop 208).take 11, _ at z; change walk _ (toD k) 77 84 la ib (halves A (toD k) ib (trees A (toD k) 8 ((A).n 0 ib) 0 bs fo)) = _ at w
  have b : ofBits bs = fb / 256 ^ 0 := by
    have q : h.1.bytes.drop 8 ++ h.2.bytes.take 8 = [h.1.b, h.1.c, h.1.d, h.2.a].flatMap fun v => (range 8).map fun i => (v >>> .ofNat (8 * i)).toUInt8 := rfl
    have : ∀ x, (bitsOf x).length = 64 := fun _ => by simp [bitsOf]
    simp only [fb, q]; simp only [bs, flatMap_cons, flatMap_nil, append_nil, ob_app, val_app, ob_bits, val8, this, length_map, length_range, UInt64.toNat_toBitVec]; omega
  have i : (A).n 0 ib = h.1.a.toBitVec := by simp [kL, ib, ob_bits, n64]
  obtain ⟨t, d⟩ := trees_eq (f := f) (k := k) (ix := h.1.a) fo bs 0 (fun _ m => eq_of_mem_replicate (s1 ▸ mem_map_of_mem m)) (l1 ▸ (by simp [bs, bitsOf] : 8 * 26 ≤ _)) b d
  have p : ∀ y ∈ la, y.path.length < 1024 := fun y m => (by decide : ∀ x ∈ hs.reverse, x < 1024) _ (s2 ▸ mem_map_of_mem m)
  erw [l1] at t d; let tr := (range 26).map (trU f k g h.1.a fb)
  have r := walk_eq (g := g) la ib 710 (0 :: 0 :: thU f k (h.1.a :: adU 7 0 0 :: (tr.take 13).flatten) ++ thU f k (h.1.a :: adU 7 0 1 :: (tr.drop 13).flatten)) (by erw [l2]; decide) (fun y m => ⟨s3 y m, p y m, c2 y m⟩) (by erw [s2]; simp [ib, bitsOf, hs]) d (.trans (congrArg _ (by
    simp only [halves, keyI, i, t, tr, map_cons, map_append, cons_append, th_eq, map_flatten, map_take, map_drop, map_map, ← range_eq_range', ad_eq (f := f) (t := 7) _ (show 0 < 1024 by decide)]; rfl)) w)
  erw [s2, reverse_reverse, ob_bits] at r
  have n : g.length = 3686 := by
    have := congrArg length d; rw [length_drop, length_map, length_flatMap, map_congr_left (g := (232 + 3 * ·) ∘ (·.path.length)) fun y m => by simp [flat_len, s3 y m]; omega, ← map_map] at this; erw [s2] at this
    exact (Nat.sub_eq_iff_eq_add (Nat.le_of_lt (Nat.lt_of_sub_pos (this ▸ by decide)))).1 this
  have y : fb / 2 ^ 208 % 2 ^ 11 = 0 := by
    rw [Nat.pow_zero, Nat.div_one] at b; rw [← b, ← ob_drop, ← ob_take]; generalize take 11 _ = l at z; induction l <;> simp_all [ofBits]
  rw [verify_eq]; exact Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨decide_eq_true n, decide_eq_true (ctr_ok c1)⟩, decide_eq_true y⟩, r.1⟩, decide_eq_true (congrArg ofD r.2)⟩
end ReadStatement.SignerCheck
