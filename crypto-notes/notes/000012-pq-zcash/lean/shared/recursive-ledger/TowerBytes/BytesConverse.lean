import TowerBytes.NodeByteCheck
/-! The converse: a table that meets the rows gives bytes on which the program's run accepts, with the table's own calls. -/
namespace TowerProofs.ByteImages
open SlotProgramsModel TowerProofs.BlakeCipher
open Rows (D In Out)
/-! bytes -/
theorem orsh {x y k : UInt64} {A} (j) (e : k.toNat = 8 * j ∧ j ≤ 7) (hy : y.toNat = A / 256 ^ j % 256) (hx : x.toNat = A % 256 ^ j) : (x ||| y <<< k).toNat = A % 256 ^ (j + 1) := by
  have p : 2 ^ (8 * j) = 256 ^ j := pow_mul ..
  have := Nat.mul_le_mul (show y.toNat ≤ 255 by omega) (Nat.pow_le_pow_right (show 0 < 256 by omega) e.2)
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, e.1, Nat.mod_eq_of_lt (show 8 * j < 64 by omega), Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq, p]; omega), Nat.or_comm,
    ← Nat.shiftLeft_add_eq_or_of_lt (by rw [p, hx]; exact Nat.mod_lt _ (by positivity)), Nat.shiftLeft_eq, p, Nat.mod_pow_succ, hx, hy, add_comm, mul_comm]
theorem w64_nat {b l o A} (H : ∀ k, (u8 b (o + k) l).toNat = A / 256 ^ k % 256) : (w64 b l o).toNat = A % 256 ^ 8 :=
  orsh 7 (by decide) (H 7) <| orsh 6 (by decide) (H 6) <| orsh 5 (by decide) (H 5) <| orsh 4 (by decide) (H 4) <| orsh 3 (by decide) (H 3) <| orsh 2 (by decide) (H 2) <| orsh 1 (by decide) (H 1) <| (H 0).trans (by simp)
theorem rq_val {b o n} {a : Q} (h : ∀ j < n, (b.get! (o + j)).toNat = BitVec.toNat a / 256 ^ j % 256) (r : BitVec.toNat a < 256 ^ n) (s : o + n ≤ b.size) : rq b o n = a := by
  have H : ∀ k, (u8 b (o + k) (o + n)).toNat = BitVec.toNat a / 256 ^ k % 256 := fun k => by
    unfold u8; split
    · rw [UInt8.toNat_toUInt64, h k (by omega)]
    · rw [Nat.div_eq_of_lt (r.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))]; rfl
  rw [rq, min_eq_left s]
  exact (congrArg₂ q2 (BitVec.eq_of_toNat_eq (w64_nat (A := BitVec.toNat a >>> 0) H)) (BitVec.eq_of_toNat_eq (w64_nat (A := BitVec.toNat a >>> 64) fun k => by
    rw [add_assoc, H, pow_add, ← Nat.div_div_eq_div_mul, Nat.shiftRight_eq_div_pow]; rfl))).trans (q2_eta a)
/-- the words (value, bytes) are read one after the other from offset i -/
def RdL (inp : Nat → Nat → Q) : Nat → List (Q × Nat) → Prop
  | _, [] => True
  | i, e :: l => inp i e.2 = e.1 ∧ RdL inp (i + e.2) l
def byt : List (Q × Nat) → Nat → UInt8
  | [], _ => 0
  | e :: l, j => if j < e.2 then .ofNat (BitVec.toNat e.1 / 256 ^ j) else byt l (j - e.2)
def len (l : List (Q × Nat)) : Nat := (l.map (·.2)).sum
def ser (l : List (Q × Nat)) : ByteArray := ⟨(Array.range (len l)).map (byt l)⟩
theorem byt_ok {b} : ∀ l o, (∀ e ∈ l, BitVec.toNat e.1 < 256 ^ e.2) → o + len l ≤ b.size → (∀ j < len l, b.get! (o + j) = byt l j) → RdL (rq b) o l
  | [], _, _, _, _ => trivial
  | e :: l, o, r, s, h => have u : len (e :: l) = e.2 + len l := rfl
    ⟨rq_val (fun j k => by rw [h j (by omega), byt, if_pos k]; rfl) (r _ (.head _)) (by omega),
      byt_ok l _ (fun e m => r e (.tail _ m)) (by omega) fun j k => by rw [add_assoc, h _ (by omega), byt, if_neg (by omega), Nat.add_sub_cancel_left]⟩
theorem rdr_ok {S : List Q} {b ρ} (h : RdL (rq b) 0 ρ) : RdL (rdr S.toArray b) 0 (S.map (·, 16) ++ ρ) := by
  have a : ∀ ρ o, RdL (rq b) o ρ → RdL (rdr S.toArray b) (16 * S.length + o) ρ := fun ρ => by
    induction ρ with
    | nil => exact fun _ => id
    | cons e l ih => exact fun o h => ⟨by simpa [rdr] using h.1, add_assoc _ o _ ▸ ih _ h.2⟩
  have c : ∀ T U : List Q, S = U ++ T → RdL (rdr S.toArray b) (16 * U.length) (T.map (·, 16) ++ ρ) := fun T => by
    induction T with
    | nil => exact fun U e => by rw [List.append_nil] at e; exact e ▸ a _ _ h
    | cons x T ih => exact fun U e => ⟨by simp [rdr, e], by simpa [Nat.mul_add] using ih (U ++ [x]) (by simp [e])⟩
  exact c S [] rfl
/-! the run -/
variable (R : Raw) (B : In × Out → Prop) (v : Nat → Q)
/-- v obeys the op -/
def Det : Op → Prop
  | .rd x n k => BitVec.toNat (v x + k : Q) < 256 ^ n
  | .row p n _ _ => rowv R (val R v) p n = 0
  | .dv x a b _ => v x = val R v a * (val R v b)⁻¹
  | .mx x b c d _ => [val R v c, val R v d] = if val R v b = 0 then [v x, v (x + 1)] else [v (x + 2), v (x + 3)]
  | .cl p a o => ∃ y, B (cin R v p a, y) ∧ ∀ e ∈ cout o y, v e.1 = e.2
  | _ => False
def rds : Op → List (Q × Nat)
  | .rd x n k => [(v x + k, n)]
  | .mx x b .. => if val R v b = 0 then [(v (x + 2), 16), (v (x + 3), 16)] else [(v x, 16), (v (x + 1), 16)]
  | _ => []
variable {R B v} {tv inp}
theorem put_ext : ∀ (l : List (Nat × Q)) {df df' w}, mark df (l.map (·.1)) = some df' → df.size = w.size → Ext df w v → (∀ e ∈ l, v e.1 = e.2) → Ext df' (put w l) v
  | [], _, _, _, m, _, x, _ => by cases m; exact x
  | e :: l, df, _, w, m, z, x, a => by
    obtain ⟨f, m⟩ := Option.ite_none_right_eq_some.1 m
    have s := (Array.getElem?_eq_some_iff.1 f).1
    refine put_ext l (w := w.setIfInBounds e.1 e.2) m (by simp [z]) (fun y d => ?_) fun e m => a e (.tail _ m)
    rw [gset s] at d; rw [gset (z ▸ s)]; by_cases u : y = e.1
    · rw [if_pos u, u, a _ (.head _)]
    · rw [if_neg u] at d ⊢; exact x y d
theorem run_back : ∀ l {df w fv i}, seq R l (some df) fv.size = true → Z df w → Fv R df w fv fv.size → Ext df w v → (∀ o ∈ l, Det R B v o) → RdL inp i (l.flatMap (rds R v)) → (run R tv inp l w fv i).Runs B true
  | [], _, _, _, _, _, _, _, _, _, _ => .ret
  | o :: l, df, w, fv, i, s, z, f, x, D, r => by
    have nx : ∀ {u : List (Nat × Q)} {fv' j}, seq R l (mark df (u.map (·.1))) fv'.size = true → (∀ e ∈ u, v e.1 = e.2) → (∀ v, Ext df w v → (∀ e ∈ u, v e.1 = e.2) → ∀ g < fv'.size, fv'.getD g 0 = val R v g) →
        RdL inp j (l.flatMap (rds R v)) → (run R tv inp l (put w u) fv' j).Runs B true := fun {u _ _} s a f r => by
      cases m : mark df (u.map (·.1)) <;> rw [m] at s; · cases l <;> cases s
      have p := put_ok _ m z
      exact run_back l s p.1 (fun v x g a _ => f v (p.2 v x).1 (p.2 v x).2 g a) (put_ext _ m z.1 x a) (fun o m => D o (.tail _ m)) r
    have d := D o (.head _)
    rcases o with _ | ⟨p, n, _ | o, e⟩ | _ | _ | _ | _ | _ <;> simp only [seq, Bool.and_eq_true, decide_eq_true_eq] at s <;> rw [run]
    · exact nx s.2 (List.forall_mem_singleton.2 (by rw [r.1, add_assoc, CharTwo.add_self_eq_zero, add_zero])) (fun v x _ g a => f v x g a a.ne) r.2
    · obtain ⟨q, k⟩ := EV_ok s.1.1.1 f
      have := rowv_ok s.1.1.2 (q ▸ k v x); rw [k v x _ (q.symm ▸ s.1.2) s.1.2.ne] at this
      rw [if_pos ((add_right_cancel this).trans d)]
      exact nx (u := []) (q.symm ▸ s.2) nofun (fun v x _ g a => k v x g a (q ▸ a).ne) r
    · obtain ⟨⟨⟨⟨s1, s2⟩, s3, s4, s5⟩, s6⟩, s7⟩ := s
      obtain ⟨q, k⟩ := EV_ok s1 f
      have o0 : w.getD o 0 = 0 := z.2 o (by
        cases m : mark df [o]; · rw [m] at s7; cases l <;> cases s7
        rw [Array.getD_eq_getD_getElem?, (Option.ite_none_right_eq_some.1 m).1]; rfl)
      have c : ∀ v, Ext df w v → val R v (R.P.sc.getD p 0) = v o + (EV R w fv e).getD (R.P.sc.getD p 0) 0 := fun v x => by
        rw [EV, (evN_ok _ _ _).2 _ (by omega), if_neg (by omega), val, val, fsum_split v o, fsum_split (w.getD · 0) o, s5, fsum_ext x _ s6]; simp [fsum, vw, o0]
      have := rowv_ok s2 (q ▸ k v x); rw [c v x, show rowv R (val R v) p n = 0 from d, zero_add] at this
      refine nx (by rw [Array.size_modify, q]; exact s7) (List.forall_mem_singleton.2 (add_right_cancel this).symm) (fun v x a g b => ?_) r
      rw [Array.size_modify] at b; rw [gmod (q.symm ▸ s4)]; by_cases u : g = R.P.sc.getD p 0
      · rw [if_pos u, u, c v x, a _ (.head _), add_comm]
      · rw [if_neg u]; exact k v x g b u
    · obtain ⟨q, k⟩ := EV_ok s.1.1 f
      exact nx (q.symm ▸ s.2) (List.forall_mem_singleton.2 (by rw [k v x _ (q.symm ▸ s.1.2.1) s.1.2.1.ne, k v x _ (q.symm ▸ s.1.2.2) s.1.2.2.ne]; exact d)) (fun v x _ g a => k v x g a (q ▸ a).ne) r
    · obtain ⟨q, k⟩ := EV_ok s.1.1 f
      rw [k v x _ (q.symm ▸ s.1.2.1) s.1.2.1.ne, k v x _ (q.symm ▸ s.1.2.2.1) s.1.2.2.1.ne, k v x _ (q.symm ▸ s.1.2.2.2) s.1.2.2.2.ne, show [_, _] = _ from d]
      rw [List.flatMap_cons, rds] at r
      split_ifs at r ⊢ <;> rw [r.1, r.2.1] <;> exact nx (q.symm ▸ s.2) (by simp) (fun v x _ g a => k v x g a (q ▸ a).ne) r.2.2
    · obtain ⟨y, b, a⟩ := d
      exact .ask (by rwa [cin, List.map_congr_left fun y u => x y (List.all_eq_true.1 s.1 y u)] at b) (nx s.2 a (fun v x _ g a => f v x g a a.ne) r)
    all_goals cases d
/-! the test: each op is forced by rows of the table τ; find and ad are advice -/
variable (R) (μ : Nat → Nat) (τ : Tb) (find : Row → Nat)
def has (r : Row) : Bool := let r := nrm r.ps r.c; τ.R[find r]? = some r
def one (e : Nat → Fm) (c : Nat) (i : Ins Fm) : Bool := let r := symI τ e c i; r.2.2 && r.2.1.all (has τ find)
def frc (a : List Fm × Nat) : Op → Bool
  | .rd x n k => n = 16 || let c := ((a.1.headD []).headD (0, 0)).2; let g := fun y => c * vw τ.VT a.2 y
      (a.2 < 4096 ∧ n ≤ 16) && has τ find ⟨[], [(0, g k), (4096 * lc R x + a.2 + 1, c)]⟩ && (List.range 128).all fun i => g (Q.of (2 ^ i)) = if i < 8 * n then 0 else Q.of (2 ^ i)
  | .row p n _ _ => has τ find ⟨(List.range' p n).map fun i => (fm R μ (R.P.sa.getD i 0), fm R μ (R.P.sb.getD i 0)), fm R μ (R.P.sc.getD p 0)⟩
  | .dv x b d _ => one τ find ((pl (lc R x) :: a.1).getD · []) a.2 (.div (nf (fm R μ b)) (fm R μ d))
  | .mx x b c d _ => one τ find (fun i => pl (lc R (x + i))) 0 (.mux (nf (fm R μ b)) (fm R μ c) (fm R μ d))
  | .cl p [a, b, d, e, f, g] o => let c := lc R o / 4096 * 2 + lc R o % 2
      [a, b, d, e, f, g, o, o + 1, o + 2, o + 3].map (lc R) = (List.range 10).map (c / 2 * 4096 + 2 * · + c % 2) ∧ τ.ct[ctq τ.inb c]? = some (cin R (fun _ => 0) p []).ct
  | _ => false
def okBack (ad : Nat → List Fm × Nat) : Bool := (lc R 0 % 4096 = 52 ∧ len (R.op.toList.flatMap (rds R fun _ => 0)) = R.hd.getD 16 0) && R.op.toList.zipIdx.all fun o => frc R μ τ find (ad o.2) o.1
variable {R μ τ find} {x w : Nat → Q} (O : Ok B τ tv x w)
theorem low_bits {g : Q → Q} (ha : ∀ x y, g (x + y) = g x + g y) {t} (l : t ≤ 128) (h : ∀ i < 128, g (Q.of (2 ^ i)) = if i < t then 0 else Q.of (2 ^ i)) {a : Q} (z : g a = 0) : BitVec.toNat a < 2 ^ t := by
  have : ∀ n, Q.apl (fun i => Q.of (2 ^ i)) a n = Q.apl (fun i => Q.of (2 ^ i)) a (min n t) + Q.apl (fun i => if i < t then 0 else Q.of (2 ^ i)) a n := fun n => by
    induction n with
    | zero => exact (add_zero _).symm
    | succ n ih =>
      by_cases u : n < t
      · rw [min_eq_left u.le] at ih; rw [min_eq_left u]; simp only [Q.apl, if_pos u, ite_self, left_eq_add.1 ih, add_zero]
      · rw [min_eq_right (by omega)] at ih ⊢; simp only [Q.apl, if_neg u, ih]; split <;> ring
  have := this 128; rw [Q.apl_id, ← Q.apl_congr a _ h, ← Q.apl_of_add g ha, z, add_zero, min_eq_right l] at this
  exact Nat.lt_pow_two_of_testBit _ fun i u => by have q := Q.apl_bit a i t l; rw [← this, decide_eq_false (by omega)] at q; exact q
include O
theorem has_ok {r} (h : has τ find r = true) : r.v (atom τ.VT w) = 0 := (nrm_val rfl _ _).symm.trans (O.R _ (Array.mem_of_getElem? (of_decide_eq_true h)))
theorem one_ok {e c i} (h : one τ find e c i = true) : Rn B ⟨τ.VT, tv, x⟩ (.op (i.map (ev (atom τ.VT w))) .ret) (rdW (atom τ.VT w) e i ++ []) ((symI τ e c i).1.map (ev (atom τ.VT w))) :=
  have h := Bool.and_eq_true_iff.1 h; symI_ok O i h.1 (fun r m => has_ok O (List.all_eq_true.1 h.2 r m)) .ret
theorem frc_ok (f : ∀ g, ev (atom τ.VT w) (fm R μ g) = val R (fun y => w (lc R y)) g) {a o} (h : frc R μ τ find a o = true) : Det R B (fun y => w (lc R y)) o := by
  unfold frc at h; split at h
  · next y n k =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
    obtain rfl | ⟨⟨u, r⟩, s⟩ := h; exact BitVec.isLt _
    have ha : ∀ c x y : Q, c * vw τ.VT a.2 (x + y) = c * vw τ.VT a.2 x + c * vw τ.VT a.2 y := fun c x y => by unfold vw; split; exact mul_add ..; rw [ap, Q.apl_add, mul_add]; rfl
    have := has_ok O r
    simp only [Row.v, List.map_nil, dotV, ev, atom, if_true, mul_one, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.add_sub_cancel, Nat.mul_add_mod, Nat.mod_eq_of_lt u.1, show (4096 * lc R y + a.2) / 4096 = lc R y by omega] at this
    exact (low_bits (g := fun y => _ * vw τ.VT a.2 y) (ha _) (show 8 * n ≤ 128 by omega) s ((ha ..).trans ((add_comm ..).trans this))).trans_eq (pow_mul ..)
  · have := has_ok O h; simpa only [Row.v, Det, rowv, List.map_map, Function.comp_def, Prod.map, f] using this
  · have := one_ok O h
    simp only [Rn, Ins.map, symI, nat, arith, rdW, ev_nf, f, List.map_cons, List.map_nil, List.getD_cons_zero, ev_pl] at this
    split at this; swap; cases this
    next e => split at e <;> cases e; generalize u : some _ = z at this; cases this; exact (List.cons.inj (Option.some.inj u)).1.symm
  · have := one_ok O h
    simp only [Rn, Ins.map, symI, rdW, ev_nf, f, List.map_cons, List.map_nil, ev_pl] at this
    unfold Det; split_ifs at this ⊢ with b <;> simp only [List.cons_append, List.nil_append, nat, b, if_true, if_false] at this <;> generalize u : some _ = z at this <;> cases this <;> simp_all
  · simp only [List.range_succ, List.range_zero, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.cons.injEq, decide_eq_true_eq] at h
    obtain ⟨⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, -⟩, t⟩ := h
    obtain ⟨y, b, q⟩ := O.L _ _ t
    simp only [← u0, ← u1, ← u2, ← u3, ← u4, ← u5, ← u6, ← u7, ← u8, ← u9, out4, d2, q2_eta, List.cons.injEq, add_left_inj] at b q
    obtain ⟨q0, q1, q2, q3, -⟩ := q; rw [q2, add_left_inj] at q0; rw [q3, add_left_inj] at q1
    exact ⟨y, b, by simp only [cout, List.forall_mem_cons]; exact ⟨q0.symm, q1.symm, q2.symm, q3.symm, nofun⟩⟩
  · cases h
omit O
theorem heads_rds {VT} : ∀ n l X, heads R l n = some X → X.length = n ∧ l.flatMap (rds R fun y => w (lc R y)) = (X.map (ev (atom VT w))).map (·, 16) ++ (l.drop n).flatMap (rds R fun y => w (lc R y))
  | 0, l, _, e => by cases l <;> cases e <;> exact ⟨rfl, rfl⟩
  | n + 1, l, X, e => by
    unfold heads at e; split at e <;> first | cases e | skip
    · contradiction
    next u =>
    cases u
    obtain ⟨⟨rfl, c⟩, e'⟩ := Option.ite_none_right_eq_some.1 e
    obtain ⟨Y, y, rfl⟩ := Option.map_eq_some_iff.1 e'
    have := heads_rds (VT := VT) n _ Y y
    exact ⟨congrArg (· + 1) this.1, by rw [List.flatMap_cons, this.2, rds, add_zero, List.map_cons, ev_pl]; rfl⟩
theorem len_rds (u v) : ∀ l : List Op, len (l.flatMap (rds R u)) = len (l.flatMap (rds R v))
  | [] => rfl
  | o :: l => by
    have := len_rds u v l; simp only [len, List.flatMap_cons, List.map_append, List.sum_append] at this ⊢; rw [this]; congr 1
    cases o <;> first | rfl | (simp only [rds]; split_ifs <;> rfl)
/-- rows and calls hold on w: the words at the first n places, and bytes cut from w, pass the check -/
theorem node_back (O : Ok B τ tv x w) (w1 : ∀ n, n % 4096 = 52 → w n = 1) {inv ad n X tv'} (o : opOk R τ.VT μ inv = true) (k : okBack R μ τ find ad = true) (e : heads R R.op.toList n = some X) :
    X.length = n ∧ (nodeCheck R tv' (X.map (ev (atom τ.VT w))) (ser ((R.op.toList.drop n).flatMap (rds R fun y => w (lc R y))))).Runs B true := by
  simp only [okBack, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at k
  have D : ∀ o' ∈ R.op.toList, Det R B (fun y => w (lc R y)) o' := fun o' m => have ⟨i, u⟩ := List.getElem?_of_mem m
    frc_ok O (fm_ok o w1 fun _ _ => rfl) (k.2 (o', i) (List.mem_zipIdx_iff_getElem?.2 u))
  have h := heads_rds (w := w) (VT := τ.VT) _ _ _ e
  simp only [opOk, Bool.and_eq_true, decide_eq_true_eq] at o
  refine ⟨h.1, ?_⟩
  rw [nodeCheck, if_pos (by rw [← k.1.2, len_rds _ fun y => w (lc R y), h.2]; simp [len, ser, ByteArray.size, Function.comp_def, Nat.mul_comm])]
  cases m : mark (.replicate R.loc.size false) [0] <;> rw [m] at o; · have := o.2.2; generalize R.op.toList = l at this; cases l <;> cases this
  have z : Z (.replicate R.loc.size false) (.replicate R.loc.size 0) := ⟨by simp, fun x _ => by simp only [Array.getD_eq_getD_getElem?]; grind⟩
  refine run_back (v := fun y => w (lc R y)) _ (fv := #[0]) o.2.2 (put_ok [(0, 1)] m z).1 (fun v _ f l _ => by rw [show f = 0 from Nat.lt_one_iff.1 l, val, o.2.1.2.2]; rfl)
    (put_ext [(0, 1)] m z.1 (fun x d => by simp only [Array.getD_eq_getD_getElem?] at d; grind) (List.forall_mem_singleton.2 (w1 _ k.1.1))) D (h.2 ▸ rdr_ok (byt_ok _ _ (fun e m => ?_) (by simp [ser, ByteArray.size]) fun j l => by simp [ser, ByteArray.get!, l]))
  obtain ⟨o', m, u⟩ := List.mem_flatMap.1 m
  have d := D o' (List.mem_of_mem_drop m)
  cases o' <;> simp only [rds, List.not_mem_nil] at u
  · exact List.mem_singleton.1 u ▸ d
  · split at u <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at u <;> obtain rfl | rfl := u <;> exact BitVec.isLt _
#print axioms node_back
end TowerProofs.ByteImages
