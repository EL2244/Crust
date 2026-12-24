import NextBlock.Proofs.PressItems
import NextBlock.Proofs.HostInterface
import Hiding.Proofs.FastCore
import Hiding.Proofs.SameTree
/-! Host and devices, after the deal. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option exponentiation.threshold 20000
namespace ByteValidator
open Q.Sure
theorem f2_get {α β : Type} {R : α → β → Prop} {l r} (h : List.Forall₂ R l r) {i} (u : i < l.length) (d) : R l[i] (r.getD i d) := by
  rw [List.getD_eq_getElem _ _ (h.length_eq ▸ u)]; exact h.get u (h.length_eq ▸ u)
open Mk in
theorem grOk_of {T : Tables} {c hm x po w s z} (f : T.full hm) (b : T.blind) (ft : (x.fill (zero 420) []).Fits) (p : x.pid = c.pid) (e : x.K = T.K) (r : RelFull c hm x po w s z)
    (t : Tie (fun _ => True) x (portsOf po)) (l : po < 2 ^ 14464) (u : ℕ → Wd 32) : let y := shownF T x (xr (xr (bitsS T (fill2 T.K c x po w s z)) (on (spare T) (tape u 1)))
      (xr (on (free T) (tape u 0)) (put 4 (close T (tape u 0))))); Gr.Ok T ⟨x, po, u 4, fun p => u (16 + p) ++ y.1 p, fun s i => if i = 0 then [] else y.2 s i⟩ := by
  simp only [shownF_eq, bitsS_eq]
  exact ⟨(u 4).2, ⟨real T _ (tape u 0, tape u 1), fun p => ⟨_, (u _).2, rfl⟩, fun _ i => (if_neg (t := []) i.succ_ne_zero).trans rfl, fun k _ => fit_real k (T.blind_ok k b) (bits_off _ _)
    ((congrArg _ (rows_eq _)).mp (rowsK _ k c _ _ _ _ _ _ 0 f ft p e r)) _ _⟩, ⟨l, r.y1⟩, t⟩
theorem FormDone.mono {T n ys u} {h k : Log} (l : h.Le k) (f : FormDone T n ys u h) : FormDone T n ys u k :=
  fun g u => (f g u).imp_right fun t as => (t as).imp_right fun t k o => t k (l.trans o)
attribute [local irreducible] formQ press fill2 Mk.shownF Mk.close Tables.blind Tables.full ApTab.test ApTab.can ApTab.dev Dry Q.Sure asOf lk vk Apd octets itemsOf apx acOf Tables.census Tables.ok SealFront.Prog.wf PFile.linked in
theorem pay_sure : PayS := by
  intro c nf b d ks L g ms fl s R A lb f2 ⟨k1, F, fu, bl⟩ a hs
  obtain ⟨ly, ts⟩ := Bool.and_eq_true_iff.1 f2
  replace ly := (of_decide_eq_true ly).1
  let Ap := fun (h : Log) (q : Req 1 × Wd 32 × Wd 32) y => ∀ x : Stmt, q.1.m = x.m → q.1.g = x.g → ∃ ac a, Apd A q.1.ty (lk A.hm q.1.k (vk q.2.1)) x y h ac a
  have r : ∀ g < d.O.C, (d.x g).R = R := fun g l => (hs g l).fit.2.2.2.1
  have x1 := F.1.1
  have x2 := F.2.1.1
  simp only [Files.fixed, PFile.fixedOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at x1 x2
  have o : FormOk (fl.at s).tb d.O.C (d.gr c fl) := ⟨⟨x1.1.1.1.1.1, x1.1.1.1.2, x2.1.1.1.1.1.1⟩, fun g l => by
    obtain ⟨f1, f2, f3, -, f4, -, -, -, f5, -⟩ := (hs g l).fit
    obtain ⟨e1, e2, e3, e4, -, e5⟩ := (hs g l).same
    rw [e5] at f5
    exact ⟨grOk_of fu bl f1 f4 f5 (hs g l).rel (hs g l).tie.1 (hs g l).tie.2 _, f1, f2, f3, e1, e2, e3, e4⟩⟩
  have r0 := r 0 (by omega)
  refine (Q.Sure.bind (Φ := fun x h _ => ∃ u fs, x = (⟨fl, d, u, fs⟩, (List.range ks.length).map (d.req fl)) ∧ FormDone (fl.at s).tb d.O.C (d.gr c fl) u h ∧
    List.Forall₂ (Ap h) ((List.range' ks.length ((d.x 0).R - ks.length)).map fun i => (d.req fl i, d.O.fr i 5, d.O.fr i 6)) fs) (n := (d.O.C + 7) / 8 * 2 ^ 38 + 320) (n' := 320) ?_ ?_).le (by omega)
  · refine (form_sure _ _ _ g ms o).bind fun u h ms _ _ f => Q.Sure.le (presses_sure Dry _ A A.hm luck0 _ 0 ts _ [] h ms fun r k _ l _ t => ?_) ?_
    exacts [here ⟨u, r, rfl, f.mono l, t⟩, by simp; omega]
  rintro _ h ms - - ⟨u, fs, rfl, f, t⟩
  refine Q.Sure.le (presses_sure Dry _ A A.hm L _ 0 ts _ [] h ms fun y k _ l _ t' => ?_) (by simp; omega)
  refine here ⟨rfl, rfl, ?_⟩
  dsimp only [List.nil_append] at t' ⊢
  have rl : y.length = ks.length := by simpa using t'.length_eq.symm
  obtain ⟨ac, e, i1, i2⟩ := form_items c fl s b _ _ u k (fun g => (y ++ fs).getD g []) o (f.mono l) ⟨(hs 0 (by omega)).fit.2.2.2.2.2.2.1, lb⟩ fun g v => by
    obtain ⟨f1, f2, -, f3, f4, f5, -, -, f6, -⟩ := (hs g v).fit
    have e5 := (hs g v).same.2.2.2.2.2
    rw [e5] at f6
    refine ⟨⟨e5, f4, f6, f5⟩, fun (z : g < (d.x g).R) => ?_⟩
    have q : ∀ zz tn y, zz.1 = (ks.map (·.1.1)).getD g (d.O.fr g 5).1 → Ap k (d.req fl g, zz, tn) y → ∃ ac a, Apd A fl.aty (u g).2.2.pc (d.x g) y k ac a := fun zz tn y e t => by
      have := t (d.x g) (List.take_left' (congrArg (·[1]!) f1.2.1)) ((Nat.mod_eq_of_lt (by omega)).trans f2.symm)
      rwa [show (d.req fl g).ty.1 = fl.aty from List.take_left' ly, show lk A.hm (d.req fl g).k.1 (vk zz.1) = (u g).2.2.pc from
        ((f g v).1.2.2.trans ((hs g v).rel.pc.trans (by rw [(hs g v).key.1, (hs g v).key.2, e]; rfl))).symm] at this
    by_cases j : g < ks.length
    · have := f2_get t' (i := g) (by simp; omega) []
      simp only [List.getElem_zip, List.getElem_map, List.getElem_range] at this
      rw [List.getD_append _ _ _ _ (by omega)]
      exact q _ _ _ (by simp [j]) this
    · have := f2_get t (i := g - ks.length) (by simp; omega) []
      simp only [List.getElem_map, List.getElem_range', Nat.one_mul, Nat.add_sub_cancel' (not_lt.1 j)] at this
      rw [List.getD_append_right _ _ _ _ (by omega), rl]
      exact q _ _ _ (by rw [List.getD_eq_default _ _ (by simp; omega)]) fun x a b => (this x a b).imp fun _ => .imp fun _ => .mono l
  have xg : ∀ g < d.O.C, (HX.it (⟨fl, d, u, fs⟩, y) ac g).pair = decide (g < (d.x g).R) := fun g v => congrArg (fun j => decide (j < _)) (hs g v).fit.2.1
  refine ⟨fun g v => ⟨(f g v).1.1, (f g v).1.2.1, ?_⟩, ac, fun j v => ⟨?_, ?_⟩, fun k' l' => (i2 k' l').imp_right (·.1)⟩
  · exact (i1 g v).1.1.2.1.2.2.2.1.trans (by erw [xg g v]; simp [r g v])
  · have w : (HX.it (⟨fl, d, u, fs⟩, y) ac j).st.step = s := (hs j v).same.2.2.2.2.2
    unfold HeldAs
    rw [w]
    exact ⟨⟨k1, F⟩, ⟨rfl, rfl⟩, e j, (i1 j v).1, fun p => (i1 j v).2 (of_decide_eq_true ((xg j v).symm.trans p))⟩
  · rw [← r j v]
    split_ifs with p
    exacts [fun k' l' => (if_pos p).symm.trans ((i2 k' l').2.2 j v), (Option.some.inj ((if_neg p).symm.trans ((i2 k (.refl k)).2.2 j v))).symm]
end ByteValidator
#print axioms ByteValidator.pay_sure
