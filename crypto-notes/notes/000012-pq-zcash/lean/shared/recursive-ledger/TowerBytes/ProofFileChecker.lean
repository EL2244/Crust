import TowerProofs.TreeProgramWords
import TowerBytes.ByteBlake3
/-! A program file read from bytes; its run as an oracle program on its op list; the test seq on the op list; what an accepting run gives. -/
namespace TowerProofs.ByteImages
open SlotProgramsModel
open Rows (D In Out)
def r32 (b : ByteArray) (o : Nat) : Nat := (u8 b o b.size ||| u8 b (o + 1) b.size <<< 8 ||| u8 b (o + 2) b.size <<< 16 ||| u8 b (o + 3) b.size <<< 24).toNat
/-- n ≤ 16 bytes at o, zero-extended -/
def rq (b : ByteArray) (o n : Nat) : Q := let l := min (o + n) b.size; q2 (w64 b l o) (w64 b l (o + 8))
inductive Op
  | rd (w n : Nat) (k : Q)
  | row (p n : Nat) (o : Option Nat) (e : Nat)
  | dv (w a b e : Nat)
  | mx (w b x y e : Nat)
  | cl (p : Nat) (a : List Nat) (o : Nat)
  | tb (c w e : Nat)
  | bad
def ops (co : Array Q) (u : Nat → Nat) : Nat → Nat → Array Op → Array Op
  | 0, _, a => a.push .bad
  | n + 1, i, a => match u i with
    | 0 => a
    | 1 => ops co u n (i + 4) (a.push (.rd (u (i + 1)) (u (i + 2)) (if u (i + 3) = 2 ^ 32 - 1 then 0 else co.getD (u (i + 3)) 0)))
    | 2 => ops co u n (i + 5) (a.push (.row (u (i + 1)) (u (i + 2)) (if u (i + 3) = 2 ^ 32 - 1 then none else some (u (i + 3))) (u (i + 4))))
    | 4 => ops co u n (i + 5) (a.push (.dv (u (i + 1)) (u (i + 2)) (u (i + 3)) (u (i + 4))))
    | 5 => ops co u n (i + 6) (a.push (.mx (u (i + 1)) (u (i + 2)) (u (i + 3)) (u (i + 4)) (u (i + 5))))
    | 6 => ops co u n (i + 9) (a.push (.cl (u (i + 1)) ((List.range' (i + 2) 6).map u) (u (i + 8))))
    | 7 => ops co u n (i + 4) (a.push (.tb (u (i + 1)) (u (i + 2)) (u (i + 3))))
    | _ => a.push .bad
/-- P = the relation (forms by place, own views); fw = forms by word, as the run reads them; len = end of the last section -/
structure Raw where
  hd : Array Nat
  P : Prog
  fw : Array (List (Nat × Nat × Q))
  loc : Array Nat
  op : Array Op
  len : Nat
def szs (b : ByteArray) : List Nat := let h := fun i => r32 b (4 * i); [2048 * h 7, 16 * h 12, 8 * h 8, 12 * h 9, 4 * h 10 + 4, 8 * h 11, 4 * h 5, 4 * h 5, 4 * h 5, 4 * h 6, 4 * h 15, 4 * h 14, 4096 * h 0, 40 * h 18, 12 * h 19]
def pg0 (b : ByteArray) : Array Nat := ((szs b).scanl (fun o z => o + (z + 63) / 64 * 64) 256).toArray
/-- the loader; coefficient number 0 is no product; counts are cut at the size of the file -/
def pg (b : ByteArray) : Raw := let hd := (Array.range 64).map fun i => min (r32 b (4 * i)) (if i < 16 then b.size else 2 ^ 32); let h := (hd.getD · 0)
  let sz := (szs b).toArray; let off := pg0 b; let u := fun s i => r32 b (off.getD s 0 + 4 * i); let a := fun s => (Array.range (min (sz.getD s 0) b.size / 4)).map (u s)
  let co := (Array.range (h 12)).map fun i => rq b (off.getD 1 0 + 16 * i) 16
  let fm := fun (g : Nat → Nat) => (Array.range (h 10)).map fun f => (List.range' (u 4 f) (min (u 4 (f + 1)) (h 11) - u 4 f)).map fun e => let t := u 5 (2 * e); let k := u 5 (2 * e + 1)
    (g t, u 2 (2 * u 3 (3 * t + 1) + 1), if k = 0 then 1 else co.getD k 0)
  ⟨hd, ⟨h 2, h 5, (Array.range 14).map fun i => h (22 + i), (Array.range (min (h 7) 4096)).map fun v => (Array.range 128).map fun i => rq b (256 + 2048 * v + 16 * i) 16, fm fun t => u 3 (3 * t) * 4096 + u 2 (2 * u 3 (3 * t + 1)), a 6, a 7, a 8, a 9,
    (Array.range (128 * min (h 0) 64)).map fun i => d32 b b.size (off.getD 12 0 + 32 * i),
    (List.range (min (h 18) 64)).map fun i => (u 13 (10 * i), u 13 (10 * i + 1), (List.range 8).map fun g => let k := u 13 (10 * i + 2 + g); if k = 2 ^ 32 - 1 then none else some (List.range' (u 14 (3 * k + 1)) (min (u 14 (3 * k + 2)) 512)))⟩,
    fm fun t => u 3 (3 * t + 2), a 11, ops co (fun i => if i < h 15 then u 10 i else 3) (h 15) 0 #[], off.getD 15 0⟩
variable (R : Raw) (tv : Nat → List (List Q) → Q) (inp : Nat → Nat → Q)
def fsum (w : Nat → Q) : List (Nat × Nat × Q) → Q
  | [] => 0
  | t :: l => t.2.2 * vw R.P.view t.2.1 (w t.1) + fsum w l
def val (w : Nat → Q) (f : Nat) : Q := fsum R w (R.fw.getD f [])
def evN (g : Nat → Q) : Nat → Array Q → Array Q
  | 0, a => a
  | k + 1, a => evN g k (a.push (g a.size))
def EV (w fv : Array Q) (e : Nat) : Array Q := evN (val R (w.getD · 0)) (e - fv.size) fv
def put (w : Array Q) (l : List (Nat × Q)) : Array Q := l.foldl (fun w e => w.setIfInBounds e.1 e.2) w
def rowv (v : Nat → Q) (p n : Nat) : Q := dotV (v (R.P.sc.getD p 0)) ((List.range' p n).map fun i => (v (R.P.sa.getD i 0), v (R.P.sb.getD i 0)))
def clv (v : Nat → Q) (c : Nat) : Q := let q := R.P.clm.getD c (0, 0, []); tv q.1 (q.2.2.map fun f => (f.map (List.map fun p => v (R.P.sx.getD p 0))).getD [1])
def cin (w : Nat → Q) (p : Nat) (a : List Nat) : In := let t := R.P.ct.getD (p / 8) default; mkIn t.c t.d (a.map w)
def cout (o : Nat) (y : Out) : List (Nat × Q) := [(o, q2 y.lo.a y.lo.b), (o + 1, q2 y.lo.c y.lo.d), (o + 2, q2 y.hi.a y.hi.b), (o + 3, q2 y.hi.c y.hi.d)]
/-- w = words, fv = forms evaluated so far, i = input bytes read; inp o n = n bytes at o. A false row ends the run. -/
def run : List Op → Array Q → Array Q → Nat → OP In Out Bool
  | [], _, _, _ => .ret true
  | .rd x n k :: l, w, fv, i => run l (put w [(x, inp i n + k)]) fv (i + n)
  | .row p n none e :: l, w, fv, i => let fv := EV R w fv e; if rowv R (fv.getD · 0) p n = 0 then run l w fv i else .ret false
  | .row p n (some o) e :: l, w, fv, i => let fv := EV R w fv e; let y := rowv R (fv.getD · 0) p n; run l (put w [(o, y)]) (fv.modify (R.P.sc.getD p 0) (· + y)) i
  | .dv x a b e :: l, w, fv, i => let fv := EV R w fv e; run l (put w [(x, fv.getD a 0 * (fv.getD b 0)⁻¹)]) fv i
  | .mx x b c d e :: l, w, fv, i => let fv := EV R w fv e; let u := [fv.getD c 0, fv.getD d 0]; let v := [inp i 16, inp (i + 16) 16]
      run l (put w ([x, x + 1, x + 2, x + 3].zip (if fv.getD b 0 = 0 then u ++ v else v ++ u))) fv (i + 32)
  | .cl p a o :: l, w, fv, i => .ask (cin R (w.getD · 0) p a) fun y => run l (put w (cout o y)) fv i
  | .tb c x e :: l, w, fv, i => let fv := EV R w fv e; run l (put w [(x, clv R tv (fv.getD · 0) c)]) fv i
  | .bad :: _, _, _, _ => .ret false
def gk : OP In Out Bool := run R tv inp R.op.toList (put (.replicate R.loc.size 0) [(0, 1)]) #[0] 0
/-! every word is set once; a form is evaluated after its words (but the word that its row defines) -/
def mark (df : Array Bool) : List Nat → Option (Array Bool)
  | [] => some df
  | x :: l => if df[x]? = some false then mark (df.setIfInBounds x true) l else none
def fOk (df : Array Bool) (l : List (Nat × Nat × Q)) : Bool := l.all fun t => df.getD t.1 false
def evOk (df : Array Bool) (fi e c : Nat) : Bool := fi ≤ e && (List.range' fi (e - fi)).all fun f => f = c || fOk df (R.fw.getD f [])
def ab (p n e c : Nat) : Bool := (List.range' p n).all fun i => R.P.sa.getD i 0 < e ∧ R.P.sb.getD i 0 < e ∧ R.P.sa.getD i 0 ≠ c ∧ R.P.sb.getD i 0 ≠ c
def seq : List Op → Option (Array Bool) → Nat → Bool
  | _, none, _ => false
  | [], _, _ => true
  | .rd x n _ :: l, some df, fi => n ≤ 16 && seq l (mark df [x]) fi
  | .row p n none e :: l, some df, fi => (evOk R df fi e e && ab R p n e e && R.P.sc.getD p 0 < e) && seq l (some df) e
  | .row p n (some o) e :: l, some df, fi => let c := R.P.sc.getD p 0; let f := R.fw.getD c []
      (evOk R df fi e c && ab R p n e c && (fi ≤ c ∧ c < e ∧ f.filter (·.1 = o) = [(o, 0, 1)]) && fOk df (f.filter (·.1 ≠ o))) && seq l (mark df [o]) e
  | .dv x a b e :: l, some df, fi => (evOk R df fi e e && (a < e ∧ b < e)) && seq l (mark df [x]) e
  | .mx x b c d e :: l, some df, fi => (evOk R df fi e e && (b < e ∧ c < e ∧ d < e)) && seq l (mark df [x, x + 1, x + 2, x + 3]) e
  | .cl _ a o :: l, some df, fi => a.all (df.getD · false) && seq l (mark df [o, o + 1, o + 2, o + 3]) fi
  | .tb c x e :: l, some df, fi => (evOk R df fi e e && (R.P.clm.getD c (0, 0, [])).2.2.all fun f => f.all fun f => f.all (R.P.sx.getD · 0 < e)) && seq l (mark df [x]) e
  | .bad :: _, _, _ => false
variable (B : In × Out → Prop)
def Hold (w : Nat → Q) : List Op → Nat → Prop
  | [], _ => True
  | .rd x n k :: l, i => w x = inp i n + k ∧ Hold w l (i + n)
  | .row p n _ _ :: l, i => rowv R (val R w) p n = 0 ∧ Hold w l i
  | .mx .. :: l, i => Hold w l (i + 32)
  | .cl p a o :: l, i => (∃ y, B (cin R w p a, y) ∧ ∀ e ∈ cout o y, w e.1 = e.2) ∧ Hold w l i
  | .tb c x _ :: l, i => w x = clv R tv (val R w) c ∧ Hold w l i
  | _ :: l, i => Hold w l i
def Ext (df : Array Bool) (w : Array Q) (v : Nat → Q) : Prop := ∀ x, df.getD x false = true → v x = w.getD x 0
def Z (df : Array Bool) (w : Array Q) : Prop := df.size = w.size ∧ ∀ x, df.getD x false = false → w.getD x 0 = 0
def Fv (df : Array Bool) (w fv : Array Q) (c : Nat) : Prop := ∀ v, Ext df w v → ∀ f < fv.size, f ≠ c → fv.getD f 0 = val R v f
variable {R tv inp B}
theorem gset {α} {a : Array α} {i} (h : i < a.size) (v x d) : (a.setIfInBounds i v).getD x d = if x = i then v else a.getD x d := by simp only [Array.getD_eq_getD_getElem?]; grind
theorem gpush {α} (a : Array α) (v x d) : (a.push v).getD x d = if x = a.size then v else a.getD x d := by simp only [Array.getD_eq_getD_getElem?]; grind
theorem gmod {α} {a : Array α} {i} (h : i < a.size) (f x d) : (a.modify i f).getD x d = if x = i then f (a.getD x d) else a.getD x d := by simp only [Array.getD_eq_getD_getElem?]; grind
theorem put_ok : ∀ (l : List (Nat × Q)) {df df' w}, mark df (l.map (·.1)) = some df' → Z df w → Z df' (put w l) ∧ ∀ v, Ext df' (put w l) v → Ext df w v ∧ ∀ e ∈ l, v e.1 = e.2
  | [], _, _, _, m, z => by cases m; exact ⟨z, fun _ h => ⟨h, nofun⟩⟩
  | e :: l, df, _, w, m, z => by
    obtain ⟨f, m⟩ := Option.ite_none_right_eq_some.1 m
    have s := (Array.getElem?_eq_some_iff.1 f).1
    have := put_ok l (w := w.setIfInBounds e.1 e.2) m ⟨by simp [z.1], fun x h => by rw [gset s] at h; rw [gset (z.1 ▸ s)]; split at h; cases h; rw [if_neg ‹_›, z.2 x h]⟩
    refine ⟨this.1, fun v h => ?_⟩
    have h := this.2 v h; have k := h.1; simp only [Ext, gset s, gset (z.1 ▸ s)] at k
    refine ⟨fun x d => ?_, List.forall_mem_cons.2 ⟨by simpa using k e.1, h.2⟩⟩
    have n : x ≠ e.1 := by rintro rfl; rw [Array.getD_eq_getD_getElem?, f] at d; cases d
    simpa only [if_neg n, d, true_implies] using k x
theorem evN_ok (g) : ∀ k a, (evN g k a).size = a.size + k ∧ ∀ f < a.size + k, (evN g k a).getD f 0 = if f < a.size then a.getD f 0 else g f
  | 0, _ => ⟨rfl, fun _ h => (if_pos h).symm⟩
  | k + 1, a => by have := evN_ok g k (a.push (g a.size)); rw [evN]; rw [Array.size_push] at this; exact ⟨by omega, fun f h => by rw [this.2 f (by omega), gpush]; split_ifs <;> first | rfl | omega | (congr 1; omega)⟩
theorem fsum_ext {df w v} (x : Ext df w v) : ∀ l, fOk df l = true → fsum R (w.getD · 0) l = fsum R v l
  | [], _ => rfl
  | t :: l, h => by rw [fOk, List.all_cons, Bool.and_eq_true] at h; rw [fsum, fsum, fsum_ext x l h.2, x _ h.1]
theorem fsum_split (v o) : ∀ l, fsum R v l = fsum R v (l.filter (·.1 = o)) + fsum R v (l.filter (·.1 ≠ o))
  | [] => (add_zero _).symm
  | t :: l => by rw [fsum, fsum_split v o l]; by_cases h : t.1 = o <;> simp [h, fsum] <;> ring
theorem EV_ok {df w fv e c} (h : evOk R df fv.size e c = true) (f : Fv R df w fv fv.size) : (EV R w fv e).size = e ∧ Fv R df w (EV R w fv e) c := by
  simp only [evOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1, Bool.or_eq_true] at h
  have := evN_ok (val R (w.getD · 0)) (e - fv.size) fv
  refine ⟨by rw [EV, this.1]; omega, fun v x g l n => ?_⟩
  rw [EV] at l ⊢; rw [this.2 g (this.1 ▸ l)]; by_cases u : g < fv.size
  · rw [if_pos u]; exact f v x g u (by omega)
  · rw [if_neg u]; exact fsum_ext x _ ((h.2 g (by omega)).resolve_left n)
theorem rowv_ok {u v : Nat → Q} {p n e c} (h : ab R p n e c = true) (k : ∀ f < e, f ≠ c → u f = v f) : rowv R u p n + u (R.P.sc.getD p 0) = rowv R v p n + v (R.P.sc.getD p 0) := by
  simp only [ab, List.all_eq_true, decide_eq_true_eq] at h
  rw [rowv, rowv, List.map_congr_left fun i m => by rw [k _ (h i m).1 (h i m).2.2.1, k _ (h i m).2.1 (h i m).2.2.2], add_comm _ (u _), add_comm _ (v _), ← dotV_add, ← dotV_add, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero]
theorem run_ok : ∀ l {df w fv i}, seq R l df fv.size = true → (run R tv inp l w fv i).Runs B true → ∃ d, df = some d ∧ (Z d w → Fv R d w fv fv.size → ∃ v, Ext d w v ∧ Hold R tv inp B v l i)
  | l, none, _, _, _, s, _ => by cases l <;> cases s
  | [], some _, _, _, _, _, _ => ⟨_, rfl, fun _ _ => ⟨_, fun _ _ => rfl, trivial⟩⟩
  | o :: l, some df, w, fv, i, s, r => by
    refine ⟨_, rfl, fun z f => ?_⟩
    have nx : ∀ {u : List (Nat × Q)} {fv' j}, (run R tv inp l (put w u) fv' j).Runs B true → seq R l (mark df (u.map (·.1))) fv'.size = true → (∀ v, Ext df w v → (∀ e ∈ u, v e.1 = e.2) → ∀ g < fv'.size, fv'.getD g 0 = val R v g) →
        ∃ v, Ext df w v ∧ (∀ e ∈ u, v e.1 = e.2) ∧ Hold R tv inp B v l j := fun r s f => by
      obtain ⟨d, m, h⟩ := run_ok l s r
      have p := put_ok _ m z
      obtain ⟨v, x, h⟩ := h p.1 fun v x g a _ => f v (p.2 v x).1 (p.2 v x).2 g a
      exact ⟨v, (p.2 v x).1, (p.2 v x).2, h⟩
    rcases o with _ | ⟨p, n, _ | o, e⟩ | _ | _ | _ | _ | _ <;> simp only [seq, Bool.and_eq_true, decide_eq_true_eq] at s <;> rw [run] at r
    · obtain ⟨v, x, a, h⟩ := nx r s.2 fun v x _ g a => f v x g a a.ne
      exact ⟨v, x, a _ (.head _), h⟩
    · obtain ⟨q, k⟩ := EV_ok s.1.1.1 f
      split at r; swap; cases r
      obtain ⟨v, x, -, h⟩ := nx (u := []) r (q.symm ▸ s.2) fun v x _ g a => k v x g a (q ▸ a).ne
      have := rowv_ok s.1.1.2 (q ▸ k v x); rw [k v x _ (q.symm ▸ s.1.2) s.1.2.ne] at this
      exact ⟨v, x, by rwa [← add_right_cancel this], h⟩
    · obtain ⟨⟨⟨⟨s1, s2⟩, s3, s4, s5⟩, s6⟩, s7⟩ := s
      obtain ⟨q, k⟩ := EV_ok s1 f
      have o0 : w.getD o 0 = 0 := z.2 o (by
        cases m : mark df [o]; · rw [m] at s7; cases l <;> cases s7
        rw [Array.getD_eq_getD_getElem?, (Option.ite_none_right_eq_some.1 m).1]; rfl)
      have c : ∀ v, Ext df w v → val R v (R.P.sc.getD p 0) = v o + (EV R w fv e).getD (R.P.sc.getD p 0) 0 := fun v x => by
        rw [EV, (evN_ok _ _ _).2 _ (by omega), if_neg (by omega), val, val, fsum_split v o, fsum_split (w.getD · 0) o, s5, fsum_ext x _ s6]; simp [fsum, vw, o0]
      obtain ⟨v, x, a, h⟩ := nx r (by rw [Array.size_modify, q]; exact s7) fun v x a g b => by
        rw [Array.size_modify] at b; rw [gmod (q.symm ▸ s4)]; by_cases u : g = R.P.sc.getD p 0
        · rw [if_pos u, u, c v x, a _ (.head _), add_comm]
        · rw [if_neg u]; exact k v x g b u
      have := rowv_ok s2 (q ▸ k v x); rw [c v x, a _ (.head _)] at this
      exact ⟨v, x, (add_eq_right.1 this.symm :), h⟩
    · obtain ⟨q, k⟩ := EV_ok s.1.1 f
      obtain ⟨v, x, -, h⟩ := nx r (q.symm ▸ s.2) fun v x _ g a => k v x g a (q ▸ a).ne
      exact ⟨v, x, h⟩
    · obtain ⟨q, k⟩ := EV_ok s.1.1 f
      obtain ⟨v, x, -, h⟩ := nx r (by rw [q]; split <;> exact s.2) fun v x _ g a => k v x g a (q ▸ a).ne
      exact ⟨v, x, h⟩
    · cases r with | ask m r =>
      obtain ⟨v, x, a, h⟩ := nx r s.2 fun v x _ g a => f v x g a a.ne
      exact ⟨v, x, ⟨_, by rwa [cin, List.map_congr_left fun y u => x y (List.all_eq_true.1 s.1 y u)], a⟩, h⟩
    · obtain ⟨q, k⟩ := EV_ok s.1.1 f
      obtain ⟨v, x, a, h⟩ := nx r (q.symm ▸ s.2) fun v x _ g a => k v x g a (q ▸ a).ne
      refine ⟨v, x, (a _ (.head _)).trans (congrArg _ (List.map_congr_left fun g m => ?_)), h⟩
      have := List.all_eq_true.1 s.1.2 g m
      cases g; rfl
      exact List.map_congr_left fun y u => have := of_decide_eq_true (List.all_eq_true.1 this y u); k v x _ (q.symm ▸ this) this.ne
    · cases r
#print axioms run_ok
end TowerProofs.ByteImages
