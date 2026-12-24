import FlatLedger.RealWidthFormats
import FlatLedger.PrunedValidator
/-! Non-vacuity at real widths with a real input: a deposit in block 0, spent in era 1 (path of 39 nodes, one read of 28
nodes), witnesses in range, no collision, for any width of cm. H shows tag, number, one inherited bit and first bits. -/
open Classical TapeTheorems
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
namespace FlatLedger.SpendWidths
open Par Gate Gate.OneCallLayout
section gen
variable {W : Type} {P : Par W}
def nc (P : Par W) (tr : Bool) (lf : ℕ → W) (d p : ℕ) : P.Cl := .nd tr (d + 1) (P.tn tr lf d (2 * p)) (P.tn tr lf d (2 * p + 1))
theorem tc (tr lf d) : ∀ p, ∀ c ∈ P.tcalls tr lf d p, ∃ e < d, ∃ q, c = nc P tr lf e q := by
  induction d with
  | zero => exact fun _ _ h => nomatch h
  | succ d ih =>
    intro p c h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨d, by omega, p, rfl⟩
    · rcases List.mem_append.mp h with h | h <;> obtain ⟨e, a, b⟩ := ih _ c h <;> exact ⟨e, by omega, b⟩
theorem pc (tr lf k) : ∀ d, ∀ c ∈ P.pcalls tr d (P.tn tr lf d 0) (path P tr lf d k 0), ∃ e < d + k, c = nc P tr lf e 0 := by
  induction k with
  | zero => exact fun _ _ h => nomatch h
  | succ k ih =>
    intro d c h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨d, by omega, rfl⟩
    · obtain ⟨e, a, b⟩ := ih (d + 1) c h; exact ⟨e, by omega, b⟩
theorem flat (tr) {lf lf' : ℕ → W} {m} (h : ∀ p, m ≤ p → lf' p = lf 2) (h' : ∀ p, 2 ≤ p → lf p = lf 2) (d) :
    ∀ p q, m ≤ p → 2 ≤ q → P.tn tr lf' d p = P.tn tr lf d q := by
  induction d with
  | zero => exact fun p q a b => (h p a).trans (h' q b).symm
  | succ d ih => intro p q a b; rw [tn, tn, ih _ (2 * q) (by omega) (by omega), ih _ (2 * q + 1) (by omega) (by omega)]
theorem ports_ct (r : P.Req) (A s l σ k ν wd) (w : P.Wit) (a : w.σ = σ) (b : w.k = k) :
    (r.ports A s l σ k ν wd).ct = P.sxor w.σ (P.st w.k) := by rw [a, b]; rfl
theorem cms2 (r : P.Req) (A s l fee) (n : r.n = 2) :
    (r.form A s l fee).cms = [P.com (r.ow0 A) (r.a A) 0 (r.w - fee), P.com (r.outs 1).ow (r.a A) 1 (r.outs 1).v] := by
  simp only [Req.form, Form.cms, Req.sd, n]; rfl
end gen
irreducible_def H1 (s : List Gate.F) : Bv 512 :=
  res 512 (cat 1 0 (cat 56 (lane (s.drop (s.length - 64))) (cat 1 (fun _ => lane s 57) (lane s))))
theorem shown (x ι t i) (hi : i < 56) : ex (H1 (x ++ tail ι t)) (i + 1) = cat 51 (bits ι) (cat 5 (bits t) (bits 0x9F)) i := by
  rw [H1_def, ex_res (by omega), List.length_append, tail, str_len, Nat.add_sub_cancel, List.drop_left, cat, if_neg (by omega),
    cat, Nat.add_sub_cancel, if_pos hi, lane_str, if_pos (by omega)]
theorem sig {x x' ι ι' t t'} (e : ∀ i < 56, ex (H1 (x ++ tail ι t)) (i + 1) = ex (H1 (x' ++ tail ι' t')) (i + 1)) :
    ι % 2 ^ 51 = ι' % 2 ^ 51 ∧ t % 2 ^ 5 = t' % 2 ^ 5 := by
  have : Ag 56 _ _ := fun i hi => (shown x ι t i hi).symm.trans ((e i hi).trans (shown x' ι' t' i hi))
  rw [ag_cat (by omega), ag_cat (by omega), ag_bits, ag_bits] at this
  exact ⟨this.1, this.2.1⟩
theorem deep (y y' ι t) {i} (hi : i < 190) : ex (H1 (str 1088 (blk y y' ι t))) (57 + i + 1) = y i := by
  rw [H1_def, ex_res (by omega), cat, if_neg (by omega), cat, if_neg (by omega), cat, if_neg (by omega), lane_str,
    if_pos (by omega), blk, cat, if_pos (by omega)]; congr 1; omega
theorem lab (y y' ι t) : ex (H1 (str 1088 (blk y y' ι t))) 57 = y 57 := by
  rw [H1_def, ex_res (by omega), cat, if_neg (by omega), cat, if_neg (by omega), cat, if_pos (by omega), lane_str,
    if_pos (by omega), blk, cat, if_pos (by omega)]
variable [CmWidth]
def Z : Side := ⟨0, H1, Slh.const word128 0, Unit, Unit, Unit, Unit, fun _ _ _ => [], fun _ _ => none, id, 8, 0, by norm_num,
  fun r => r.map fun _ => 1, fun _ => by simp, fun _ _ _ => some 512, fun _ _ => true⟩
noncomputable abbrev P := par Z
theorem tags {c c' : Cl} (e : ∀ i < 56, ex (P.h c) (i + 1) = ex (P.h c') (i + 1)) : tag c % 2 ^ 5 = tag c' % 2 ^ 5 := by
  obtain ⟨x, ι, a⟩ := enc_tail 0 c
  obtain ⟨x', ι', a'⟩ := enc_tail 0 c'
  change ∀ i < 56, ex (H1 (enc 0 c)) (i + 1) = ex (H1 (enc 0 c')) (i + 1) at e
  rw [a, a'] at e; exact (sig e).2
theorem named {x y : Bv 512} (e : P.name x = P.name y) : ∀ i < 57, ex x (i + 1) = ex y (i + 1) := fun i hi =>
  (deep (ex x) 0 0 12 (by omega)).symm.trans (((bits_iff Z _ _).mp e _ (by omega)).trans (deep (ex y) 0 0 12 (by omega)))
theorem not0 (c : Cl) : P.name (P.h c) ≠ P.name 0 := fun e => by
  obtain ⟨x, ι, a⟩ := enc_tail 0 c
  have : Ag 5 (bits (tag c)) (bits 0) := fun i hi => by
    have k := named e (51 + i) (by omega)
    change ex (H1 (enc 0 c)) _ = _ at k
    rw [a, shown _ _ _ _ (by omega), cat, if_neg (by omega), cat, Nat.add_sub_cancel_left, if_pos hi] at k
    rw [k]; simp [ex, Gate.bits]
  rw [ag_bits] at this
  cases c <;> simp only [tag] at this <;> first | omega | split_ifs at this

def bt (b : Bool) : Gate.F := bif b then 1 else 0
def kb (b : Bool) : Bv 256 := fun _ => bt b
def s (i : ℕ) : Bv 256 := kb (i == 1)
noncomputable def A (b : Bool) : P.Acct := ⟨0, 0, 0, 0, fun _ => (), fun _ => (), kb b⟩
noncomputable def rc (b : Bool) : Bv 256 := (A b).rcm0 []
noncomputable def pk0 : Bv 512 := P.pk (P.kd 0 0) 0 0
noncomputable def ow (b : Bool) : Bv 512 := P.h (.ow (rc b) pk0)
noncomputable def r1 : P.Req := ⟨2, -13, [0], kb true, 10, 1, 5, fun _ => none, fun _ => .pay pk0 () 3 (rc true) () ()⟩
noncomputable def n1 : P.InR := r1.change (A true) 1
noncomputable def r : Bool → P.Req
  | true => r1
  | false => ⟨2, 0, [], kb false, 7, 1, 40000, fun i => bif i == 1 then some n1 else none, fun _ => .pay pk0 () 2 (rc false) () ()⟩
def l (b : Bool) : ℕ := bif b then 0 else 33280
noncomputable def f (b : Bool) : P.Form := (r b).form (A b) s (l b) 1
noncomputable def q (b : Bool) : P.Ports := (r b).ports (A b) s (l b) 0 0 0 0
noncomputable def a (b : Bool) : ℕ := (r b).a (A b)
noncomputable def pl (b : Bool) : P.Plan := (r b).plan (A b)
noncomputable def o : P.Opening := (A false).op n1
noncomputable irreducible_def F0 : List ℕ := Par.F (P := P) [⟨0, f true⟩] 0
noncomputable irreducible_def lf : Bool → ℕ → Bv 512 := fun tr => bif tr then fun j => P.h (P.fcall F0 j) else nleaf (P := P) [⟨0, f true⟩]
noncomputable irreducible_def pth (tr : Bool) (k : ℕ) : List (Bool × Bv 512) := path P tr (lf tr) 0 k 0
noncomputable def rd : Read (Bv 512) := ⟨P.key F0 0, P.key F0 1, P.key F0 2, P.key F0 3, pth true 28⟩
noncomputable def dum (i : ℕ) : P.InW := ⟨false, 0, 0, rc true, 0, 0, 0, 0, s i, [], fun _ => rd⟩
noncomputable def w (b : Bool) : P.Wit := ⟨0, 0, 0, 0, kb b, (r b).w, 1, (r b).lmax, fun _ => ow b,
  fun j => bif j == 0 then (r b).w - 1 else ((r b).outs 1).v,
  fun i => bif !b && i == 1 then ⟨true, 0, 0, rc true, 9, a true, 0, 0, 0, pth false 39, fun _ => rd⟩ else dum i⟩
noncomputable def V : View P := ⟨33281, [(⟨0, f true⟩, q true), (⟨33280, f false⟩, q false)], 2, fun u => A (u == 1),
  [(1, r true), (0, r false)], [o]⟩
noncomputable def can : ℕ → ℕ → Bool → Cl
  | 1, _, _ => .vk 0 | 2, _, _ => .kd (P.h (.vk 0)) 0 | 3, _, _ => .ak 0 (P.kd 0 0) | 4, _, _ => .nk 0
  | 5, _, _ => .pk (P.h (.ak 0 (P.kd 0 0))) (P.h (.nk 0)) | 6, _, b => .ow (rc b) pk0
  | 7, ι, b => .cm (ow b) (if ι = 0 then 0 else a b) (if ι = 2 ∨ ι = 3 then 1 else 0) ι
  | 10, ι, _ => .nf o.kx o.cm ι | 11, ι, b => .dm (kb b) ι | 13, _, b => .B (kb b) ((pl b).D 2) 2
  | 14, ι, b => .D ((pl b).D (ι - 1)) ((pl b).c (ι - 1)) ι
  | 15, ι, b => if ι = 0 then .fe0 (ow b) (r b).w 1 (r b).lmax else .fe1 (P.h (.fe0 (ow b) (r b).w 1 (r b).lmax)) (pl b).id
  | 23, ι, b => nc P false (lf false) (ι - 1) (bif b then 0 else 1)
  | 25, ι, b => nc P true (lf true) (ι - 1) (bif b then 1 else 0)
  | _, _, b => P.fcall F0 (bif b then 1 else 0)
def Can (c : Cl) : Prop := enc 0 c = str 1088 (inp 0 c) ∧ (fld 0 c).2.2 < 2 ^ 51 ∧
  ∃ b, (fld 0 c).1 57 = bt b ∧ c = can (tag c % 2 ^ 5) (fld 0 c).2.2 b
theorem Can.eq {c c'} (a : Can c) (b : Can c') (e : ∀ i < 57, ex (P.h c) (i + 1) = ex (P.h c') (i + 1)) : c = c' := by
  have t := tags fun i hi => e i (by omega)
  change ∀ i < 57, ex (H1 (enc 0 c)) (i + 1) = ex (H1 (enc 0 c')) (i + 1) at e
  obtain ⟨a1, a2, x, a3, a4⟩ := a
  obtain ⟨b1, b2, y, b3, b4⟩ := b
  rw [a1, b1, inp, inp] at e
  have d := e 56 (by omega)
  rw [lab, lab, a3, b3] at d
  obtain rfl : x = y := by revert d; cases x <;> cases y <;> decide
  rw [str_blk, str_blk] at e
  have := (sig fun i hi => e i (by omega)).1
  rw [Nat.mod_eq_of_lt a2, Nat.mod_eq_of_lt b2] at this
  rw [a4, b4, t, this]
theorem free {c} (h : enc 0 c = str 1088 (inp 0 c)) (h' : (fld 0 c).2.2 < 2 ^ 51)
    (e : ∀ b, c = can (tag c % 2 ^ 5) (fld 0 c).2.2 b) : Can c :=
  ⟨h, h', (bit01 _).elim (fun x => ⟨false, x, e _⟩) fun x => ⟨true, x, e _⟩⟩
theorem lrc (b) : ex (rc b) 57 = bt b := (ex_res (by omega)).trans (lab (ex (kb b)) _ _ _)
theorem low (b) : ex (ow b) 57 = bt b := (lab (ex (rc b)) _ _ _).trans (lrc b)
theorem ow0 (b) : (r b).ow0 (A b) = ow b := by cases b <;> rfl
theorem lfe (b x y z) : ex (P.h (.fe0 (ow b) x y z)) 57 = bt b := (lab (ex (ow b)) _ _ _).trans (low b)
theorem plE (b) : pl b = ⟨kb b, 2, (pl b).c, ow b, (r b).w, 1, (r b).lmax, (pl b).id⟩ := by cases b <;> rfl
theorem lD (b) : ∀ i, ex ((pl b).D i) 57 = bt b
  | 0 => by rw [plE, Plan.D]; exact (lab _ _ _ _).trans (lfe b _ _ _)
  | i+1 => by rw [Plan.D]; exact (lab _ _ _ _).trans (lD b i)
theorem ltn (tr) (g : ℕ → Bv 512) : ∀ d p, ex (P.tn tr g d p) 57 = ex (g (p * 2 ^ d)) 57
  | 0, p => by rw [tn, pow_zero, mul_one]
  | d+1, p => by rw [tn, show p * 2 ^ (d + 1) = 2 * p * 2 ^ d by ring, ← ltn tr g d]; exact lab _ _ _ _
theorem n2 (b) : (r b).n = 2 := by cases b <;> rfl
theorem fn (b) : (f b).sd.n = 2 := n2 b
theorem fl (b) : (f b).l = l b := rfl
theorem ixl (b) : P.ix (l b) = bif b then 0 else 1 := (by cases b <;> decide : (l b - 512) / 2 ^ 15 = _)
theorem pbl (b) : P.pb (l b) = false := (by cases b <;> decide : decide ((l b - 512) / 2 ^ 15 < (l b + 4096 - 1) / 2 ^ 15) = false)
theorem cms (b) : (f b).cms = [P.com (ow b) (a b) 0 ((r b).w - 1), P.com (ow b) (a b) 1 ((r b).outs 1).v] := by
  rw [f, cms2 _ _ _ _ _ (n2 b), ow0, show ((r b).outs 1).ow = ow b by cases b <;> rfl, a]
theorem ocm : o.cm = P.com (ow true) (a true) 0 9 := rfl
theorem lf0 : lf false 0 = P.leaf o.cm 0 := by
  rw [ocm]; simp [lf_def, nleaf, notes, era, cms, r, r1]
theorem lfN (p) (h : 2 ≤ p) : lf false p = 0 := by
  by_cases c : 0 = p / 536870912
  · have : 2 ≤ p % 536870912 := by omega
    simp [lf_def, nleaf, notes, era, cms, ← c, List.getElem?_eq_none, this]
  · simp [lf_def, nleaf, notes, era, c]
theorem F0len : F0.length = 2 := by rw [F0_def, F_length]; simp [era, fn]
theorem pad (j) (h : 1 ≤ j) : P.fcall F0 j = .fl P.top P.top P.top P.top := by
  have k : ∀ i, 3 ≤ i → P.key F0 i = P.top := fun i hi => List.getD_eq_default _ _ (by simp [F0len]; omega)
  rw [fcall, k _ (by omega), k _ (by omega), k _ (by omega), k _ (by omega)]
theorem lfF (j) : lf true j = P.h (P.fcall F0 j) := by rw [lf_def]; rfl
theorem lfF' (j) : Z.H (enc Z.pid (P.fcall F0 j)) = lf true j := (lfF j).symm
theorem ltop : cat 256 (bits P.top) (bits P.top) 57 = bt true := (by decide : cat 256 (bits (2 ^ 256 - 1)) (bits (2 ^ 256 - 1)) 57 = bt true)
theorem lkey (x) : cat 256 (bits (P.key F0 (3 * 0))) x 57 = bt false := by simp [cat, key, Gate.bits, bt]
theorem cfl (j) : Can (P.fcall F0 j) := by
  cases j with
  | zero => exact ⟨rfl, (by norm_num : 0 < 2 ^ 51), false, lkey 0, rfl⟩
  | succ j => rw [pad _ (by omega)]; exact ⟨rfl, (by norm_num : 0 < 2 ^ 51), true, ltop, (pad 1 le_rfl).symm⟩
theorem two (tr p) (h : 2 ≤ p) : lf tr p = lf tr 2 ∧ ex (lf tr p) 57 = bt tr := by
  cases tr
  · rw [lfN p h, lfN 2 le_rfl]; exact ⟨rfl, rfl⟩
  · rw [lfF, lfF, pad p (by omega), pad 2 (by omega)]; exact ⟨rfl, (lab _ _ _ _).trans ltop⟩
theorem zero (tr) : ex (lf tr 0) 57 = bt (!tr) := by
  cases tr
  · rw [lf0, ocm]
    have k : ∀ x : Bv 512, ex (OneCallLayout.lf (res CmWidth.w (ex x)) 0) 57 = ex x 57 := fun x => by
      have := CmWidth.lo
      rw [OneCallLayout.lf, ex_res (by omega), cat, if_pos (by omega), ex_res (by omega)]
    exact (k _).trans ((lab _ _ _ _).trans (low true))
  · rw [lfF]; exact (lab _ _ _ _).trans (lkey 0)
theorem cn1 (tr d) (h : d < 40) : Can (nc P tr (lf tr) d 1) :=
  ⟨rfl, by show d + 1 < _; omega, tr, (ltn _ _ _ _).trans (two _ _ (Nat.le_mul_of_pos_right _ (by positivity))).2, by cases tr <;> rfl⟩
theorem cnc (tr d p) (h : d < 40) : Can (nc P tr (lf tr) d p) := by
  cases p with
  | zero => exact ⟨rfl, by show d + 1 < _; omega, !tr, (ltn _ _ _ _).trans (by rw [mul_zero, zero_mul]; exact zero tr), by cases tr <;> rfl⟩
  | succ p =>
    have k := flat (P := P) tr (fun p h => (two tr p h).1) (fun p h => (two tr p h).1) d
    rw [nc, k (2 * (p + 1)) (2 * 1) (by omega) le_rfl, k (2 * (p + 1) + 1) (2 * 1 + 1) (by omega) (by omega)]; exact cn1 tr d h
theorem cemp (d p) (h : d < 40) : Can (nc P false (fun _ => 0) d p) := by
  have k := flat (P := P) false (m := 0) (lf' := fun _ => 0) (fun p _ => (lfN 2 le_rfl).symm) (fun p h => (two false p h).1) d
  rw [nc, k _ (2 * 1) (by omega) le_rfl, k _ (2 * 1 + 1) (by omega) (by omega)]; exact cn1 false d h
theorem cdm (i g) (h : g < 2 ^ 51) : Can (.dm (s i) g) := ⟨rfl, h, i == 1, rfl, rfl⟩
theorem cnf (i) (h : i < 2 ^ 51) : Can (.nf o.kx o.cm i) := free rfl h fun _ => rfl
theorem cB (b) : Can (.B (kb b) ((pl b).D 2) 2) := ⟨rfl, (by norm_num : 2 < 2 ^ 51), b, rfl, rfl⟩
theorem ckey : ∀ c ∈ P.kcalls 0 0, Can c := by
  simp only [kcalls, List.forall_mem_cons]
  refine ⟨?_, ?_, by simp⟩ <;> exact free rfl (by simp [fld]) fun _ => rfl
theorem cplan (b) : ∀ c ∈ (pl b).calls, Can c := by
  intro c hc
  rw [Plan.calls, show (pl b).θ = kb b by rw [plE], show (pl b).n = 2 by rw [plE], show (pl b).ow0 = ow b by rw [plE],
    show (pl b).w = (r b).w by rw [plE], show (pl b).cap = 1 by rw [plE], show (pl b).lmax = (r b).lmax by rw [plE]] at hc
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with (rfl | rfl | rfl) | ⟨i, hi, rfl⟩
  exacts [cB b, ⟨rfl, by simp [fld], b, lfe b _ _ _, rfl⟩, ⟨rfl, by simp [fld], b, low b, rfl⟩,
    ⟨rfl, by change i + 1 < _; omega, b, lD b i, rfl⟩]
theorem cop (v x) (h : Can (.cm (ow true) x 0 v)) : ∀ c ∈ (⟨P.kd 0 0, 0, 0, rc true, v, x, 0⟩ : P.Opening).calls, Can c := by
  simp only [Opening.calls, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ⟨rfl, by simp [fld], true, lrc _, rfl⟩, h, by simp⟩ <;> exact free rfl (by simp [fld]) fun _ => rfl
theorem co : ∀ c ∈ o.calls, Can c := cop 9 (a true) ⟨rfl, (by norm_num : 9 < 2 ^ 51), true, low _, rfl⟩
theorem cpth (tr k) (h : k < 40) : ∀ c ∈ P.pcalls tr 0 (lf tr 0) (pth tr k), Can c := fun c hc => by
  rw [pth_def] at hc
  obtain ⟨e, x, rfl⟩ := pc tr (lf tr) k 0 c hc
  exact cnc _ _ _ (by omega)
theorem chE : V.ch = [⟨0, f true⟩, ⟨33280, f false⟩] := rfl
theorem pre0 : pre V.ch (l true) = [] := by simp [chE, Par.pre, l]
theorem pre1 : pre V.ch (l false) = [⟨0, f true⟩] := by simp [chE, Par.pre, l]
theorem nl : nleaf (P := P) [⟨0, f true⟩] = lf false := by rw [lf_def]; rfl
theorem cv (b) : ∀ c ∈ vcalls V.ch (l b), Can c := by
  intro c hc
  cases b
  · rw [vcalls, pre1, ixl, nl] at hc
    simp only [cond_false, List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil, ← F0_def, fileCalls, lfF',
      List.mem_append, List.mem_map] at hc
    rcases hc with hc | hc | ⟨j, -, rfl⟩
    · obtain ⟨e, x, p, rfl⟩ := tc _ _ _ _ c hc; exact cnc _ _ _ (by omega)
    · obtain ⟨e, x, p, rfl⟩ := tc _ _ _ _ c hc; exact cnc _ _ _ (by omega)
    · exact cfl j
  · rw [vcalls, pre0, ixl, show nleaf (P := P) [] = fun _ => 0 from funext fun p => by simp [nleaf, notes]] at hc
    simp only [cond_true, List.range_zero, List.flatMap_nil, List.append_nil] at hc
    obtain ⟨e, x, p, rfl⟩ := tc _ _ _ _ c hc; exact cemp _ _ (by omega)
theorem ins (b i) : (w b).ins i = dum i ∧ (r b).ins i = none ∨ b = false ∧ i = 1 := by
  cases b
  · by_cases c : i = 1
    · exact .inr ⟨rfl, c⟩
    · have : (i == 1) = false := by simpa using c
      exact .inl (by simp [w, r, this, c])
  · exact .inl ⟨rfl, rfl⟩
theorem op1 : (w false).op 1 = o := rfl
theorem wpl (b) : (w b).plan (f b).sd = pl b := by
  have : (w b).c = (pl b).c := funext fun i => by
    rcases ins b i with ⟨x, y⟩ | ⟨rfl, rfl⟩
    · simp [Wit.c, pl, Req.plan, x, y, dum]
    · rw [Wit.c, op1]; rfl
  rw [Wit.plan, this, plE b, fn]; rfl
theorem yc (b i g) (h : g < 2 ^ 51) : Can ((w b).ycall i g) ∧ (r b).y (A b) s i g = P.h ((w b).ycall i g) := by
  rcases ins b i with ⟨x, y⟩ | ⟨rfl, rfl⟩
  · rw [Wit.ycall, Req.y, x, y]; exact ⟨cdm i g h, rfl⟩
  · rw [Wit.ycall, op1]; exact ⟨cnf g h, rfl⟩
theorem rdE (b i g) : ((w b).ins i).read g = rd := by
  rcases ins b i with ⟨x, -⟩ | ⟨rfl, rfl⟩
  exacts [by rw [x]; rfl, rfl]
theorem rcE : P.rcall rd = P.fcall F0 0 := rfl
theorem fa (b) : (f b).sd.a = a b := rfl
theorem cw (b) : ∀ c ∈ (w b).calls (f b), Can c := by
  intro c hc
  have ix : P.ix (l b) ≤ 1 := by rw [ixl]; cases b <;> exact of_decide_eq_true rfl
  simp only [Wit.calls, wpl, Wit.inCalls, fn, fl, fa, rdE, rcE, lfF', List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with (hc | hc) | ⟨i, hi, ((hc | rfl | rfl | rfl) | hc) | ⟨g, -, rfl | hc⟩⟩
  · exact ckey c hc
  · exact cplan b c hc
  · rcases ins b i with ⟨x, -⟩ | ⟨rfl, rfl⟩
    · rw [Wit.op, x] at hc
      exact cop 0 0 ⟨rfl, (by norm_num : 0 < 2 ^ 51), true, low _, rfl⟩ c hc
    · exact co c hc
  · exact (yc _ _ _ (by omega)).1
  · exact (yc _ _ _ (by omega)).1
  · refine ⟨rfl, ?_, b, low b, ?_⟩ <;> cases b <;> interval_cases i <;> first | rfl | exact of_decide_eq_true rfl
  · rcases ins b i with ⟨x, -⟩ | ⟨rfl, rfl⟩
    · rw [x] at hc; cases hc
    · rw [op1, show ((w false).ins 1).β = 0 from rfl, show OneCallLayout.lf o.cm 0 = lf false 0 from lf0.symm] at hc; exact cpth false 39 (by omega) c hc
  · exact cfl 0
  · exact cpth true 28 (by omega) c hc
theorem call : ∀ c ∈ V.all [w true, w false], Can c := by
  intro c hc
  simp only [View.all, View.wide, List.mem_append, List.mem_flatMap] at hc
  rcases hc with (((⟨x, hx, hc⟩ | ⟨x, hx, hc⟩) | ⟨x, -, hc⟩) | ⟨x, hx, hc⟩) | ⟨x, hx, hc⟩
  · rcases List.mem_pair.mp hx with rfl | rfl
    exacts [cv true c (fl true ▸ hc), cv false c (fl false ▸ hc)]
  · rcases List.mem_pair.mp hx with rfl | rfl
    exacts [cplan true c hc, cplan false c hc]
  · exact ckey c hc
  · obtain rfl := List.mem_singleton.mp hx
    rcases List.mem_append.mp hc with hc | hc
    · exact co c hc
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc
      exact cnf g ((List.mem_range.mp hg).trans (by norm_num))
  · rcases List.mem_pair.mp hx with rfl | rfl
    exacts [cw true c hc, cw false c hc]
theorem ix51 (b) : P.ix (l b) < 2 ^ 51 := by rw [ixl]; cases b <;> exact of_decide_eq_true rfl
theorem y0 (b i) : (q b).y0 i = P.h ((w b).ycall i (P.ix (l b))) := (yc b i _ (ix51 b)).2
theorem y1 (b i) : (q b).y1 i = 0 := by simp only [q, Req.ports, pbl]; rfl
theorem nf0 (b i) : (f b).nf0 i = P.name (P.h ((w b).ycall i (P.ix (l b)))) := congrArg P.name (y0 b i)
theorem plB (b) : (pl b).B = P.h (.B (kb b) ((pl b).D 2) 2) := by
  rw [Plan.B, show (pl b).θ = kb b by rw [plE], show (pl b).n = 2 by rw [plE]]
theorem qB (b) : (q b).B = (pl b).B := rfl
theorem ok (b) : (r b).Ok := by
  cases b <;> exact ⟨of_decide_eq_true rfl, of_decide_eq_true rfl, of_decide_eq_true rfl, of_decide_eq_true rfl, of_decide_eq_true rfl, of_decide_eq_true rfl, of_decide_eq_true rfl, of_decide_eq_true rfl⟩
theorem fmt (b) : TxF 0 (f b).sd :=
  req_fmt Z (A b) (ok b) (by rw [n2]; norm_num) (fun _ _ _ => by cases b <;> rfl) (by cases b <;> exact of_decide_eq_true rfl)
theorem txl (b) : (ser Z.pid (f b).sd).length = 632 + CmWidth.w + (r b).rest.length := by
  have x := (fmt b).outs
  rw [fn] at x
  simp only [ser, List.length_append, str_len, flat_len _ _ (fmt b).ent, flat_len _ _ (outs_len _), List.length_map]
  rw [show (f b).sd.rest = (r b).rest from rfl, show (f b).sd.outs.length = 1 by omega]; omega
theorem s1 : NoColl (fun c => P.bits (P.h c)) V.short := by
  have k : ∀ c ∈ V.short, (∃ b, c = .tx (f b).sd) ∨ c = .nm 0 ∨ ∃ d, Can d ∧ c = .nm (P.h d) := by
    have t : ∀ b, ∀ c ∈ tieCalls (f b) (q b), (∃ b, c = .tx (f b).sd) ∨ c = .nm 0 ∨ ∃ d, Can d ∧ c = .nm (P.h d) := by
      intro b c hc
      simp only [tieCalls, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, y0, y1, qB, plB] at hc
      rcases hc with (rfl | rfl) | ⟨i, -, rfl | rfl⟩
      exacts [.inl ⟨b, rfl⟩, .inr (.inr ⟨_, cB b, rfl⟩), .inr (.inr ⟨_, (yc b i _ (ix51 b)).1, rfl⟩), .inr (.inl rfl)]
    intro c hc
    simp only [View.short, List.mem_append, List.mem_flatMap] at hc
    rcases hc with (⟨x, hx, hc⟩ | ⟨x, hx, hc⟩) | ⟨x, hx, hc⟩
    · rcases List.mem_pair.mp hx with rfl | rfl
      exacts [t true c hc, t false c hc]
    · rcases List.mem_pair.mp hx with rfl | rfl
      exacts [t true c (List.mem_append_left _ hc), t false c (List.mem_append_left _ hc)]
    · obtain rfl := List.mem_singleton.mp hx
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc
      exact .inr (.inr ⟨_, cnf g ((List.mem_range.mp hg).trans (by norm_num)), rfl⟩)
  intro a ha b hb e
  have u := fun i (hi : i < 56) => (bits_iff Z _ _).mp e i (by omega)
  have t := tags u
  rcases k a ha with ⟨b0, rfl⟩ | rfl | ⟨c, x, rfl⟩ <;> rcases k b hb with ⟨b', rfl⟩ | rfl | ⟨d, y, rfl⟩
  · have := (sig u).1
    rw [txl, txl] at this
    have rl : ∀ b, (r b).rest.length = bif b then 1 else 0 := fun b => by cases b <;> rfl
    have hi := CmWidth.hi
    rw [rl, rl] at this
    obtain rfl : b0 = b' := by cases b0 <;> cases b' <;> simp only [cond_true, cond_false] at this <;> first | rfl | omega
    rfl
  exacts [by simp [tag] at t, by simp [tag] at t, by simp [tag] at t, rfl, absurd e.symm (not0 d), by simp [tag] at t,
    absurd e (not0 c), by rw [x.eq y (named e)]]
theorem tie (b) : Tie (f b) (q b) := ⟨fun _ _ => rfl, fun hp => (Bool.false_ne_true ((pbl b).symm.trans (fl b ▸ hp))).elim, rfl⟩
theorem mok (b) : Mined.Ok (P := P) ⟨l b, f b⟩ :=
  ⟨le_rfl, Nat.lt_add_of_pos_right (of_decide_eq_true rfl), Nat.one_pos, (by norm_num : 1 < 2 ^ 51), (fmt b).vbal, (fmt b).outs,
    fun _ _ _ => by simp [f, Req.form, pbl], (by cases b <;> decide : l b / 2 ^ 15 + 1 < 2 ^ 10), ⟨512, rfl, by rw [fl, ixl]; cases b <;> exact of_decide_eq_true rfl⟩,
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true (fmt b), rfl⟩⟩
theorem ne01 (b) : (f b).nf0 0 ≠ (f b).nf0 1 := fun e => by
  have := (yc b 0 _ (ix51 b)).1.eq (yc b 1 _ (ix51 b)).1 (named ((nf0 b 0).symm.trans (e.trans (nf0 b 1))))
  cases b
  · cases this
  · exact absurd (congrFun (Call.dm.inj this).1 0) (of_decide_eq_true rfl)
theorem valid : Valid V.len V.ch := by
  refine ⟨by simp [chE], by rw [chE]; simp [V], fun x h => ?_, ?_, fun t => ?_⟩
  · rcases List.mem_pair.mp h with rfl | rfl
    exacts [mok true, mok false]
  · simp [chE, slots, Mined.slots, fn, List.range_succ, Passes, Mined.slot, filed, fl, ixl, pbl, era, ne01]
  · refine le_trans ((List.filter_sublist.map _).sum_le_sum fun _ _ => Nat.zero_le _) (by simp [chE, fn])
theorem clean : V.Clean := ⟨valid, ⟨List.nodup_singleton _, fun x h v => by
    rcases List.mem_pair.mp h with rfl | rfl
    exacts [List.cons_ne_nil _ _, absurd v (of_decide_eq_true rfl)]⟩,
  fun x h => by rcases List.mem_pair.mp h with rfl | rfl <;> exact tie _,
  fun x h => by rcases List.mem_pair.mp h with rfl | rfl; exacts [ok true, ok false]⟩
theorem rng : o.Rng := change_rng (fm Z) (ok true) (A true) 1
theorem ver (m) : P.Ver 0 m 0 := by
  have : msb 128 128 (ex (0 : Bv 256)) = 0 := funext fun i => by simp only [msb, ex]; split_ifs <;> rfl
  change (Slh.const word128 0).Verify _ (msb 128 128 (ex (0 : Bv 256))) _ _
  rw [this]
  exact Slh.const_verify ..
theorem clb (tr k) : (pth tr k).length = k ∧ P.climb tr 0 (lf tr 0) (pth tr k) = P.tn tr (lf tr) k 0 := by
  rw [pth_def]
  have := climb_path (P := P) tr (lf tr) k 0 0
  rw [zero_add, Nat.zero_div, tn] at this
  exact ⟨path_length _ _ _ _ _, this⟩
theorem gap : rd.Gap (o.nf 0) := by
  obtain ⟨j, hj, x⟩ := has_gap (P := P) F0 (o.nf 0) (name_pos _) (name_lt _) fun hm => by
    rw [F0_def] at hm
    obtain ⟨x, hx, i, -, -, e⟩ := mem_F.mp hm
    obtain rfl := List.mem_singleton.mp hx
    rw [filed, if_pos (by exact (rfl : P.era 0 = P.ix 0))] at e
    cases (yc true i _ (ix51 _)).1.eq (cnf 0 (by norm_num)) (named ((nf0 true i).symm.trans e))
  rw [F0len] at hj
  interval_cases j
  exacts [.inl x, .inr (.inl x), .inr (.inr x)]
theorem real {b i} (h : ((w b).ins i).real = true) : b = false ∧ i = 1 :=
  (ins b i).resolve_left fun x => by rw [x.1] at h; cases h
theorem rel (b rt R) (h : b = false → rt = P.tn false (lf false) 39 0 ∧ R = [P.tn true (lf true) 28 0]) :
    Rel ⟨f b, rt, R⟩ (q b) (w b) ∧ (w b).Rng (f b) := by
  refine ⟨⟨fun i _ x => ?_, fun i _ => y0 b i, fun i _ => ?_, fun i _ x => ?_, fun i _ x g _ hg => ?_, ?_, ?_, le_rfl, ?_, (ok b).wlt,
    ?_, ?_, (ok b).lmx, ?_, ?_, ?_, ?_, fun i _ x => ?_⟩, fun i _ => ?_⟩
  · obtain ⟨rfl, rfl⟩ := real x
    rw [op1, show ((w false).ins 1).β = 0 from rfl, ← lf0, show ((w false).ins 1).path = pth false 39 from rfl, (clb _ _).1,
      (clb _ _).2]
    exact ⟨of_decide_eq_true rfl, rfl, (h rfl).1.symm⟩
  · simp only [y1, fl, pbl]; rfl
  · rcases ins b i with ⟨y, -⟩ | ⟨rfl, rfl⟩
    exacts [by rw [y]; rfl, nomatch x]
  · obtain ⟨rfl, rfl⟩ := real x
    simp only [fl, ixl, cond_false, Nat.lt_one_iff] at hg
    rw [hg, rdE, op1, rcE, ← lfF, show rd.path = pth true 28 from rfl, (clb _ _).1, (clb _ _).2, (h rfl).2]
    exact ⟨gap, rfl, List.getElem?_cons_zero⟩
  · simp only [cms, fn, fa]; simp [List.range_succ, w]
  · cases b <;> rfl
  · cases b <;> exact of_decide_eq_true rfl
  · simp only [fn]; cases b <;> exact of_decide_eq_true rfl
  · simp only [fl]; cases b <;> exact of_decide_eq_true rfl
  · simp only [fn]; cases b <;> exact of_decide_eq_true rfl
  · simp only [wpl, qB]
  · rw [show (w b).vk = 0 from rfl, show (w b).σ = 0 from rfl]; exact ver _
  · rw [q]; exact ports_ct _ _ _ _ _ _ _ _ _ rfl rfl
  · obtain ⟨rfl, rfl⟩ := real x
    rw [op1]; rfl
  · have k := fun j => (key_le (P := P) F0 (fun y hy => View.filed_le clean 0 y (by
      rw [F0_def] at hy
      obtain ⟨x, hx, h⟩ := mem_F.mp hy
      exact mem_F.mpr ⟨x, List.mem_singleton.mp hx ▸ List.mem_cons_self, h⟩)) j).trans_lt (fm Z).top
    simp only [rdE]
    refine and_assoc.mp (and_assoc.mp ⟨?_, fun _ _ => ⟨⟨k 0, k 1, k 2, k 3⟩, (clb true 28).1.le⟩⟩)
    rcases ins b i with ⟨y, -⟩ | ⟨rfl, rfl⟩
    exacts [by rw [y]; simp [dum], ⟨rng.2, (clb false 39).1.le⟩]
theorem toyS : V.Clean ∧ V.Rng (fm Z) ∧ V.WitsR [w true, w false] ∧ NC P (V.all [w true, w false]) ∧ ¬ V.ShortCol ∧ o ∈ V.named ∧
    ((w false).ins 1).real = true ∧ (w false).op 1 = o ∧ P.ix (f false).l = 1 ∧ pool V.ch = 11 := by
  refine ⟨clean, ⟨fun x h => form_fmt Z (valid.each x h), fun x h => ?_, fun _ h => List.mem_singleton.mp h ▸ rng⟩,
    .cons (rel true _ _ (nomatch ·)) (.cons (rel false _ _ fun _ => ?_) .nil),
    fun a ha b hb e => (call a ha).eq (call b hb) fun i hi => congrFun e ⟨i + 1, by have := CmWidth.lo; omega⟩, fun h => h s1,
    List.mem_singleton_self _, rfl, op1, by rw [fl, ixl]; rfl, of_decide_eq_true rfl⟩
  · rcases List.mem_pair.mp h with rfl | rfl
    exacts [fmt true, fmt false]
  · simp only [fl, pre1, ixl, root, nl, cond_false, List.range_one, List.map_cons, List.map_nil, ← F0_def, fileRoot, lfF', and_self]
end FlatLedger.SpendWidths
