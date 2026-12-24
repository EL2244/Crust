import Acceptance.AcceptanceProofs.Goes
import Acceptance.AcceptanceProofs.Made
import Authority.AuthorityProofs.Fair
import Authority.AuthorityProofs.DeviceRows
/-! A press of the device gives an approval that meets its rows, whatever G answers. -/
open Finset
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator.SealProver
open ApprovalWords Q.Goes
attribute [local irreducible] H lk zero le gb Ans.out perm sponge ubs wbs ApprovalWords.core ApTab.words apPlaces ApTab.wires
theorem tn_congr {f f' : ℕ → Str} : ∀ d s, (∀ p < 2 ^ d * (s + 1), f p = f' p) → tn 29 f d s = tn 29 f' d s
  | 0, s, h => h s (by omega)
  | d + 1, s, h => by
    rw [pow_succ, mul_assoc] at h
    rw [tn, tn, tn_congr d _ fun p l => h p (l.trans_le (Nat.mul_le_mul_left _ (by omega))), tn_congr d (2 * s + 1) h]
theorem rt_congr (pc) {f f' : ℕ → Str} (h : ∀ p < 1024, f p = f' p) : rtS pc f 4 = rtS pc f' 4 := by
  rw [rtS, rtS, List.flatMap_congr fun s m => tn_congr 4 s fun p l => h p (by have := List.mem_range.1 m; omega)]
theorem map_get (f : ℕ → Str) (t) {n p} (l : p < n) : ((List.range n).map f ++ t)[p]! = f p := by simp [List.getElem?_append_left, l]
attribute [local irreducible] List.range rtS two
theorem as_reply (e : AS) (pc x o) : asOf pc x (e.reply o) = (H (e.c pc x 0)).take 60 ++ ((H (e.c pc x 1)).take 60 ++ (H (e.c pc x 2)).take 60) := by
  rw [asOf, rt_congr pc (f' := H ∘ e.cs) fun p l => by rw [Nat.add_comm]; exact map_get _ _ l]; rfl
theorem region_len (tk i) {n} (h : n ≤ 408) : (region tk n i).length = n := xof_len ..
theorem alg_congr {w p rt m2 m3} {c c' : ℕ → Str} (h : ∀ q < 37, c q = c' q) (a : ApAlg w p rt m2 m3 c) : ApAlg w p rt m2 m3 c' :=
  ⟨a.e, a.f, a.v, a.h, a.t, fun q l e m => by rw [← h q l, sum_congr rfl fun q' u => by rw [← h q' (mem_range.1 u)]]; exact a.c q l e m⟩
theorem sl3 {a b c : Str} (x : a.length = 60) (y : b.length = 60) (z : c.length = 60) : let s := a ++ (b ++ c); sl s 0 60 = a ∧ sl s 60 60 = b ∧ sl s 120 60 = c := by
  simp [sl, List.drop_append, List.take_append, x, y, z, List.drop_eq_nil_of_le, List.take_of_length_le]
attribute [local irreducible] region
theorem press_goes {α : Type} {T : ApTab} {hm : Str} (ts : T.test hm) (z tn : Wd 32) (L) (q : Req 1) {x : Stmt} (hx : q.m = x.m ∧ q.g = x.g) {k : List Str → α} {Φ g ms}
    (t : ∀ h ms ac (e : AS), g.Le h → let pc := lk hm q.k (vk z); let y := e.reply (apPlaces (ac.drop 1232)); let as := asOf pc x y; let W := T.words as x.m x.g ac
      (as.length = 180 ∧ ac.length = 1454) → (∀ u : Stmt, u.as = as → u.m = x.m → u.g = x.g → acOf h q.ty u = some ac ∧ e.Ok pc u) →
      ApAlg (W.a2[·]!) W.p5 (e.rt pc) (e.ms x 1) (e.ms x 2) (fun q => e.cs (apPlaces (ac.drop 1232))[q]!) → Φ (k y) h ms) :
    (press T.dev 0 hm z tn (vk z) L q fun y => .done (k y)).Goes (·[0]! < 32) Φ 20 g ms 0 := by
  have s : ∀ a, a < 32 → ∀ p, Let a p → p[0]! < 32 := fun a l p e => e ▸ (Nat.mod_le _ _).trans_lt l
  have l1 := q.ty.2; have l2 := q.m.2; have l3 := q.k.2; have l4 := q.aux.2; have l5 := z.2; have l6 := tn.2
  rw [press_eq]
  refine (Q.Goes.whole (n := 15) (s 1 (by omega)) fun h0 _ a0 g0 _ _ => ?_).le (by simp [zf, l1, l2, l3, l4, l5, l6]) le_rfl
  generalize a0.out 32 0 = tk
  refine (Q.Goes.whole (n := 10) (s 4 (by omega)) fun h1 z1 a g1 e1 f1 => (Q.Goes.whole (n := 5) (s 4 (by omega)) fun h2 z2 b g2 e2 f2 => (Q.Goes.whole (n := 0) (s 4 (by omega))
    fun h z3 c g3 e3 f3 => here ?_).le ?_ le_rfl).le ?_ le_rfl).le ?_ le_rfl
  iterate 3 rotate_left; simp [inq, nxOf, CallFormat.lnk_len, l1, l2]; rotate_right
  let D := core T (T.wires z q.k).toList ((List.range 69).flatMap (region tk 354))
  let salt := fun p => (region tk (32 * (p % 4 + 1)) (4096 + p / 4)).drop (32 * (p % 4))
  have ls : ∀ p, (salt p).length = 32 := fun p => by rw [List.length_drop, region_len _ _ (by omega)]; omega
  let e : AS := ⟨region tk 32 8192, fun i => if i = 1 then D.m2 (rdc 0 a) else D.m3 (rdc 0 a) (rdc 1 b), fun p => salt p ++ D.col p⟩
  have lc : (rdc 0 a).length = 416 ∧ (rdc 1 b).length = 816 ∧ (rdc 2 c).length = 222 := ⟨out_len .., out_len .., out_len ..⟩
  have dr : (rdc 0 a ++ rdc 1 b ++ rdc 2 c).drop 1232 = rdc 2 c := List.drop_left' (by simp [lc])
  have ld : ∀ s, ((H s).take 60).length = 60 := by simp
  have lv : ∀ p, (e.col p).length = 386 := fun p => by simp [e, ls, Core.col, ubs_len]
  have rt : rtOf (lk hm q.k (vk z)) (dat T.dev 0 z (lk hm q.k (vk z)) tk L q).x = e.rt (lk hm q.k (vk z)) :=
    Eq.trans (by unfold rtS; rfl) (rt_congr _ fun p l => (congrArg (·[p]!) (List.append_nil _).symm).trans (map_get (H ∘ e.cs) [] l))
  have := fun ms => t h ms (rdc 0 a ++ rdc 1 b ++ rdc 2 c) e (g0.1.trans (g1.1.trans (g2.1.trans g3.1)))
  simp only [dr, as_reply] at this
  have cx : ∀ u : Stmt, u.m = x.m → u.g = x.g → ∀ pc i, e.c pc u i = e.c pc x i := fun u m n pc i => by induction i <;> simp only [AS.c, AS.ms, *]
  refine this _ ⟨by simp, by simp [lc]⟩ (fun u r m n => ?_) ?_
  · have w := r ▸ sl3 (ld _) (ld _) (ld _)
    refine ⟨?_, ⟨by simp [e, region_len, Core.m2, Core.m3, msg2, ubs_len, wbs_len], lv, ?_⟩, fun i l => by rw [cx u m n]; interval_cases i; exacts [w.1, w.2.1, w.2.2]⟩
    · replace e1 := (Sq.gb' ..).mono (g2.1.trans g3.1) e1
      replace e2 := (Sq.gb' ..).mono g3.1 e2
      simp only [rt, inq, c1Of, nxOf, hx, List.append_assoc] at e1 e2 e3
      simp only [acOf, List.zipIdx, List.foldlM, w, m, n, List.nil_append, List.append_assoc, Nat.mul_zero, Nat.reduceMul, Nat.reduceAdd, Option.bind_eq_bind, Option.pure_def]
      erw [e1]
      simp only [Option.bind_some, g3.1 _ _ (g2.1 _ _ f1), List.append_assoc]
      erw [e2]
      simp only [Option.bind_some, g3.1 _ _ f2, List.append_assoc]
      erw [e3]
      simp only [Option.bind_some, f3, List.append_assoc]; rfl
    · show sl (msg2 _ _) _ _ = _
      simp only [msg2, List.append_assoc]
      rw [sl, List.drop_left' (i := 3588) (ubs_len 1794 _), List.take_left' (zero_len _)]
  · have f : ∀ a b (s d : Str), ∃ t, frame a b (s ++ d) = s ++ (d ++ t) := fun a b s d => ⟨_, (List.append_assoc ..).trans (List.append_assoc ..)⟩
    obtain ⟨t0, u0⟩ : ∃ t, e.rt (lk hm q.k (vk z)) = lk hm q.k (vk z) ++ t := by unfold AS.rt rtS; exact (f ..).elim fun _ h => ⟨_, h⟩
    obtain ⟨t1, u1⟩ : ∃ t, e.ms x 1 = x.m ++ (D.m2 (rdc 0 a) ++ t) := f ..
    obtain ⟨t2, u2⟩ : ∃ t, e.ms x 2 = x.m ++ (D.m3 (rdc 0 a) (rdc 1 b) ++ t) := f ..
    rw [u0, u1, u2]
    refine alg_congr (fun p l => ?_) (core_alg ts x.g ⟨_, ApprovalWords.flat_len (fun _ => region_len tk _ (by omega : 354 ≤ 408)) 69⟩ (salt := fun p => salt (apPlaces (rdc 2 c))[p]!)
      ([t0, t1, t2, zero 14 ++ le 7 (0 + 2 ^ 51 * 28)][·]!) (by simp [← hx.1, l2, l3, l5, lc]) fun _ => ls _)
    rw [AS.cs, frame, lv, List.append_assoc, getElem!_pos (List.map _ _) p (by rw [List.length_map, (places_ok _).1]; exact l), List.getElem_map, ← getElem!_pos (apPlaces _), ← List.append_assoc]; rfl
end ByteValidator.SealProver
