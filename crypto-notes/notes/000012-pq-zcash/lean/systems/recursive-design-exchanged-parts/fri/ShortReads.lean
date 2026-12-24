import LedgerRules.QuadSlotDuties
/-! Short reads (inner2) as a history slot, for any Ops whose quad-node hash has two levels; soundness, liveness and the history-slot law (h2_law) for the one-word window. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits
open Safe PrunedWindows
section
variable {W N B : Type} (A : Alg W N B) (P : Par) (two cv : Bool) (d : Nat)
/-- ws = prev, four leaf words, ka; ns = lo, f, fmt; bs = live, two gap bits, go, pass 1..d, export bits; path = 2 (d + 1) steps -/
def Row.st (r : Row W N B) (i : Nat) : B × W := r.path.getD i (A.cB false, A.z)
def Row.up (r : Row W N B) (l : Nat) (y : W) : W := A.nd 70 (r.st A (2*l+1)).1 (A.nd 69 (r.st A (2*l)).1 y (r.st A (2*l)).2) (r.st A (2*l+1)).2
def Row.y (r : Row W N B) : Nat → W
  | 0 => A.H DomainTagNumber.leaf (r.q A 0)
  | l+1 => if l = 0 then r.up A l (r.y l) else A.sel (r.b A (3+l)) (r.y l) (r.up A l (r.y l))
def Row.rec2 (r : Row W N B) : List W := [r.w A 0, A.pk (r.n A 1) (r.n A 0) (r.n A 2) (A.cN 0), r.y A (d+1)]
def runsBlind (hr : W) : B → W → W → List (Row W N B) → Cks W N B
  | _, _, _, [] => []
  | lv, pv, k, r :: rs => let g := finOf A P cv (r.w A 5) (r.n A 1)
    [(.slot 11, .isT (r.b A 3) lv), (.gapMk, .eqW (r.b A 3) (r.w A 5) k), (.gapAt, .eqW (r.b A 0) (A.sel (r.b A 3) pv hr) (A.H 71 (r.rec2 A d))),
     (.gapLo, .isT (r.b A 0) (A.ltW (r.gap A 0) g)), (.gapHi, .isT (r.b A 0) (A.ltW g (r.gap A 1)))] ++ runsBlind hr (r.b A 0) (r.w A 0) (r.w A 5) rs
def inner2 (hr : W) (ports rs : List (Row W N B)) : Cks W N B :=
  rs.flatMap (widQuad A) ++ runsBlind A P cv d hr (A.cB false) A.z A.z rs ++ ports.zipIdx.flatMap fun y =>
    (.slot 12, .isT (y.1.b A 0) (anyB A (rs.map (·.b A (d+4+y.2))))) :: rs.flatMap fun r =>
      [(.slot 13, .isT (r.b A (d+4+y.2)) (r.b A 0)), (.slot 14, .eqW (r.b A (d+4+y.2)) (r.w A 5) (y.1.w A 0)),
       (.slot 15, .eqN (r.b A (d+4+y.2)) (r.n A 0) (y.1.n A 0))]
def chkFair (m : Nat) (hr : W) (x : N) (ps : List (B × W × N)) (rs : List (Row W N B)) : Cks W N B :=
  outerQuad A two cv x (rs.take m) (ps.zip (rs.drop m)) ++ inner2 A P cv d hr (rs.take m) (rs.drop (m + P.C))
end
variable {W : Type} [DecidableEq W] (o : Ops W) {P : Par} (two cv : Bool) (d m : Nat)
/-- the short form of a row of hQuad -/
def short (r : Row W U Bool) : Row W U Bool := let A := val o
  ⟨r.w A 0 :: r.q A 0 ++ [r.ka A d], r.ns, (List.range (d+4+m)).map fun j => if j < 3 then r.b A j else if j = 3 then r.go A d else if j < d+4 then r.pass A d (j-3) else r.ex A d (j-(d+4)),
   (List.range (2*d+2)).map fun i => let l := i / 2; let hi := r.b A (2*l+4); let lo := r.b A (2*l+3)
     if i % 2 = 0 then (lo, if hi then (if lo then r.w A (4*l+7) else r.w A (4*l+8)) else if lo then r.w A (4*l+5) else r.w A (4*l+6))
     else (hi, if hi then o.H 69 [r.w A (4*l+5), r.w A (4*l+6)] else o.H 69 [r.w A (4*l+7), r.w A (4*l+8)])⟩
variable (P) in
/-- state, files, records and window are those of hQuad; only the evidence is short -/
def h2 (R : Nat) : Hist := { hQuad P two cv d m R with
  shape := .replicate m (1, 1, 1, 0) ++ (.replicate P.C (0, 0, m, 0) ++ .replicate R (6, 3, d+4+m, 2*d+2))
  chk := fun A => chkFair A P two cv d m
  build := fun o vs ps => ((hQuad P two cv d m R).build o vs ps).map fun rs => rs.take (m + P.C) ++ (rs.drop (m + P.C)).map (short o d m) }
structure Two : Prop where
  quad : ∀ a b c e, o.H DomainTagNumber.quad [a, b, c, e] = o.H 70 [o.H 69 [a, b], o.H 69 [c, e]]
  link : ∀ c n a b e f, o.H DomainTagNumber.record [c, n, a, b, e, f] = o.H 71 [c, n, o.H DomainTagNumber.quad [a, b, e, f]]
def pr (s : Bool × W) (y : W) : List W := if s.1 then [s.2, y] else [y, s.2]
def rowC2 (r : Row W U Bool) : List (Safe.Call W) := let A := val o
  (71, r.rec2 A d) :: (DomainTagNumber.leaf, r.q A 0) :: (List.range (d+1)).flatMap fun l => [(69, pr (r.st A (2*l)) (r.y A l)), (70, pr (r.st A (2*l+1)) (o.H 69 (pr (r.st A (2*l)) (r.y A l))))]
def nodeC2 (ks : List W) : Nat → Nat → List (Safe.Call W)
  | 0, p => [(DomainTagNumber.leaf, blkQuad o ks 0 p)]
  | l+1, p => let f := nodeQuad o ks l; [(69, [f (4*p), f (4*p+1)]), (69, [f (4*p+2), f (4*p+3)]), (70, [o.H 69 [f (4*p), f (4*p+1)], o.H 69 [f (4*p+2), f (4*p+3)]])]
def treeC2 (ks : List W) : List (Safe.Call W) := (List.range (depQuad ks + 2)).flatMap fun l =>
  ((List.range (ks.length / 3 + 1)).filter fun p => p * 4^l ≤ ks.length / 3).flatMap (nodeC2 o ks l)
def filesC2 (files : Nat → List W) (n : Nat) : List (Safe.Call W) := (List.range n).flatMap fun w =>
  (71, [chQuad o two files (nxt two w), (val o).pk (.ofNat w) (.ofNat (nxt two w)) 0 0, o.H DomainTagNumber.quad (topQuad o (sortW o (files w)))]) :: treeC2 o (sortW o (files w))
theorem up2_eq (r : Row W U Bool) (l y) : r.up (val o) l y = o.H 70 (pr (r.st (val o) (2*l+1)) (o.H 69 (pr (r.st (val o) (2*l)) y))) := rfl
theorem y_succ (r : Row W U Bool) (l) : r.y (val o) (l+1) = r.y (val o) l ∨ r.y (val o) (l+1) = r.up (val o) l (r.y (val o) l) := by
  rw [Row.y]; split; exact .inr rfl
  cases r.b (val o) (3+l); exact .inr rfl; exact .inl rfl
theorem pr_mem {s : Bool × W} {y a b} (h : pr s y = [a, b]) : y = a ∨ y = b := by unfold pr at h; split at h <;> simp_all
/-- the descent from a true node ends at a true leaf, whatever the pass bits -/
theorem downInj (tw : Two o) {D ks} {r : Row W U Bool} (nc : NC o.H (zero o) D) (c2 : treeC2 o ks ⊆ D) (c1 : rowC2 o d r ⊆ D) :
    ∀ l, l ≤ d + 1 → ∀ e p, e ≤ depQuad ks + 1 → r.y (val o) l = nodeQuad o ks e p → ∃ p, r.q (val o) 0 = blkQuad o ks 0 p := by
  have bk : ∀ e p, e ≤ depQuad ks + 1 → p * 4^e ≤ ks.length / 3 → nodeC2 o ks e p ⊆ D := fun e p a u y my =>
    have : p ≤ p * 4^e := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
    c2 (List.mem_flatMap.2 ⟨e, List.mem_range.2 (by omega), List.mem_flatMap.2 ⟨p, by simp [u]; omega, my⟩⟩)
  have nd : ∀ {t xs e p}, (t, xs) ∈ D → e ≤ depQuad ks + 1 → o.H t xs = nodeQuad o ks e p → (t = DomainTagNumber.leaf ∧ xs = blkQuad o ks 0 p) ∨ t = 70 ∧ ∃ k, e = k + 1 ∧ nodeC2 o ks e p ⊆ D ∧
      xs = [o.H 69 [nodeQuad o ks k (4*p), nodeQuad o ks k (4*p+1)], o.H 69 [nodeQuad o ks k (4*p+2), nodeQuad o ks k (4*p+3)]] := by
    intro t xs e p a ee q
    rw [nodeQuad_eq] at q; split at q
    · next u =>
      cases e with
      | zero => exact .inl (nc.args a (bk 0 p ee u (.head _)) q)
      | succ k =>
        have := nc.args a (bk _ p ee u (.tail _ (.tail _ (.head _)))) (q.trans (tw.quad ..))
        exact .inr ⟨this.1, k, rfl, bk _ p ee u, this.2⟩
    · exact (nc.ne a q).elim
  intro l
  induction l with
  | zero => intro _ e p ee h; rcases nd (c1 (.tail _ (.head _))) ee h with a | a; exact ⟨p, a.2⟩; exact absurd a.1 (by decide)
  | succ l ih =>
    intro le e p ee h
    rcases y_succ o r l with s | s
    · exact ih (by omega) e p ee (s ▸ h)
    · have m := fun y my => c1 (.tail _ (.tail _ (List.mem_flatMap.2 ⟨l, List.mem_range.2 (by omega), (my : y ∈ _)⟩)))
      rcases nd (m _ (.tail _ (.head _))) ee ((up2_eq ..).symm.trans (s.symm.trans h)) with a | ⟨_, k, rfl, b, a⟩; exact absurd a.1 (by decide)
      rcases pr_mem a with a | a
      · rcases pr_mem (nc.args (m _ (.head _)) (b (.head _)) a).2 with a | a <;> exact ih (by omega) k _ (by omega) a
      · rcases pr_mem (nc.args (m _ (.head _)) (b (.tail _ (.head _))) a).2 with a | a <;> exact ih (by omega) k _ (by omega) a
theorem runsBlind_cons (hP : P.Ok) (hr lv pv k) (r : Row W U Bool) (rs) : let A := val o; let g := finOf A P cv (r.w A 5) (r.n A 1)
    P.ok (runsBlind A P cv d hr lv pv k (r :: rs)) = true ↔ ((r.b A 3 = true → lv = true ∧ r.w A 5 = k) ∧
      (r.b A 0 = true → (if r.b A 3 then pv else hr) = o.H 71 (r.rec2 A d) ∧ o.lt (r.gap A 0) g = true ∧ o.lt g (r.gap A 1) = true)) ∧
      P.ok (runsBlind A P cv d hr (r.b A 0) (r.w A 0) (r.w A 5) rs) = true := by
  intro A g
  rw [runsBlind, ok_appQ, Bool.and_eq_true]
  refine and_congr_left' ?_
  have s : ∀ b x y, A.sel b x y = if b then x else y := fun _ _ _ => rfl
  have h : A.H = o.H := rfl
  have l : A.ltW = o.lt := rfl
  cases r.b A 3 <;> cases r.b A 0 <;> simp [Par.ok, hP.on, Chk.ok, s, h, l, g, and_assoc]
theorem inner2_iff (hP : P.Ok) (hr) (ports rs : Rows W) : P.ok (inner2 (val o) P cv d hr ports rs) = true ↔
    ((∀ r ∈ rs, r.Wid o) ∧ P.ok (runsBlind (val o) P cv d hr false (zero o) (zero o) rs) = true) ∧ ∀ y ∈ ports.zipIdx,
      (y.1.b (val o) 0 = true → ∃ r ∈ rs, r.b (val o) (d+4+y.2) = true) ∧ ∀ r ∈ rs, r.b (val o) (d+4+y.2) = true →
        r.b (val o) 0 = true ∧ r.w (val o) 5 = y.1.w (val o) 0 ∧ r.n (val o) 0 = y.1.n (val o) 0 := by
  rw [inner2, ok_appQ, ok_appQ, Bool.and_eq_true, Bool.and_eq_true]
  refine and_congr (and_congr_left' ?_) ?_
  · have b : ∀ u v : U, ((val o).lt u ((val o).cN v) = true) = (u.toNat < v.toNat) := fun u v => by simp [val, UInt64.lt_iff_toNat_lt]
    have t : (val o).tt = true := rfl
    simp [Par.ok, hP.on, widQuad, Chk.ok, Row.Wid, b, t]
  simp only [Par.ok, hP.on, Bool.false_or, List.all_flatMap, List.all_cons, List.all_nil, Chk.ok, Bool.and_true, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, List.all_eq_true, imp_or, anyB_eq, List.mem_map, imp_and]
theorem readTable (tw : Two o) (ho : Gap.Ord o.lt) (hn : NumInj o) {D files n0 n} {r : Row W U Bool} (nc : NC o.H (zero o) D)
    (c2 : filesC2 o two files n0 ⊆ D) (c1 : rowC2 o d r ⊆ D) (g : Good o two cv P files n0 (r.w (val o) 5) n) (l : chQuad o two files n = o.H 71 (r.rec2 (val o) d))
    (lo : o.lt (r.gap (val o) 0) (finOf (val o) P cv (r.w (val o) 5) (r.n (val o) 1)) = true) (hi : o.lt (finOf (val o) P cv (r.w (val o) 5) (r.n (val o) 1)) (r.gap (val o) 1) = true) :
    ∃ n', r.w (val o) 0 = chQuad o two files n' ∧ r.n (val o) 0 = .ofNat n' ∧ Good o two cv P files n0 (r.w (val o) 5) n' := by
  cases n with
  | zero => rw [chQuad] at l; exact (nc.ne (c1 (.head _)) l.symm).elim
  | succ n =>
    have c3 := fun y m' => c2 (List.mem_flatMap.2 ⟨n, List.mem_range.2 g.1, (m' : y ∈ _)⟩)
    rw [chQuad] at l
    have l := (nc.args (c3 _ (.head _)) (c1 (.head _)) ((tw.link ..).symm.trans l)).2
    simp only [Row.rec2, List.cons.injEq] at l
    have e := Safe.NumInj.pk hn l.2.1
    have g1 := g.1
    refine ⟨_, l.1.symm, e.2.1.symm, by unfold nxt; split <;> omega, fun w a b c => ?_⟩
    by_cases z : w = n
    · subst z
      obtain ⟨p, h⟩ := downInj o d tw nc (fun y m' => c3 y (.tail _ m')) c1 _ (Nat.le_refl _) _ 0 (Nat.le_refl _) (l.2.2.1.symm.trans (by simp [nodeQuad, topQuad]))
      obtain ⟨j, g0, g1⟩ := gap_four o h
      exact fun m' => seqQuad_excl o ho (sortW_sorted o ho _) (g0 ▸ lo) (g1 ▸ hi) ((sortW_perm o _).mem_iff.2 (e.1 ▸ m'))
    · exact g.2 w (by cases two <;> simp [nxt] at a c <;> omega) b c
theorem runsBlind_sound (tw : Two o) (hP : P.Ok) (ho : Gap.Ord o.lt) (hn : NumInj o) {D files n0} (nc : NC o.H (zero o) D)
    (c2 : filesC2 o two files n0 ⊆ D) : ∀ (rs : Rows W) lv pv k, rs.flatMap (rowC2 o d) ⊆ D →
    (lv = true → ∃ n, pv = chQuad o two files n ∧ Good o two cv P files n0 k n) →
    P.ok (runsBlind (val o) P cv d (chQuad o two files n0) lv pv k rs) = true →
    ∀ r ∈ rs, r.b (val o) 0 = true → ∃ n, r.n (val o) 0 = .ofNat n ∧ Good o two cv P files n0 (r.w (val o) 5) n
  | [], _, _, _, _, _, _ => nofun
  | r :: rs, lv, pv, k, c1, i, ok => by
    obtain ⟨⟨a, b1⟩, c⟩ := (runsBlind_cons o cv d hP ..).1 ok
    simp only [List.flatMap_cons, List.append_subset] at c1
    have me : r.b (val o) 0 = true → ∃ n', r.w (val o) 0 = chQuad o two files n' ∧ r.n (val o) 0 = .ofNat n' ∧
        Good o two cv P files n0 (r.w (val o) 5) n' := fun t => by
      have b1 := b1 t
      cases g : r.b (val o) 3 <;> rw [g] at b1
      · exact readTable o two cv d tw ho hn nc c2 c1.1 ⟨Nat.le_refl _, fun w p q => by omega⟩ b1.1 b1.2.1 b1.2.2
      · obtain ⟨n, rfl, u⟩ := i (a g).1
        exact readTable o two cv d tw ho hn nc c2 c1.1 ((a g).2 ▸ u) b1.1 b1.2.1 b1.2.2
    exact List.forall_mem_cons.2 ⟨fun t => (me t).imp fun _ h => h.2,
      runsBlind_sound tw hP ho hn nc c2 rs _ _ _ c1.2 (fun t => (me t).imp fun _ h => ⟨h.1, h.2.2⟩) c⟩
/-- what the history leaf attests: the same as innerQuad_sound -/
theorem inner2_sound (tw : Two o) (hP : P.Ok) (ho : Gap.Ord o.lt) (hn : NumInj o) {D files n0} (nc : NC o.H (zero o) D)
    (c2 : filesC2 o two files n0 ⊆ D) {ports rs : Rows W} (c1 : rs.flatMap (rowC2 o d) ⊆ D)
    (ok : P.ok (inner2 (val o) P cv d (chQuad o two files n0) ports rs) = true) :
    ∀ y ∈ ports.zipIdx, y.1.b (val o) 0 = true → ∃ n, y.1.n (val o) 0 = .ofNat n ∧ Good o two cv P files n0 (y.1.w (val o) 0) n := by
  obtain ⟨a, b⟩ := (inner2_iff o cv d hP ..).1 ok
  intro y m t
  obtain ⟨r, mr, e⟩ := (b y m).1 t
  obtain ⟨u, v, w⟩ := (b y m).2 r mr e
  exact v ▸ w ▸ runsBlind_sound o two cv d tw hP ho hn nc c2 rs false _ _ c1 nofun a.2 r mr u
theorem chkFair_sound (tw : Two o) (hP : P.Ok) (ho : Gap.Ord o.lt) (hn : NumInj o) (sp : Split o P cv) {D files mk x} {b : U}
    (nc : NC o.H (zero o) D) (c2 : filesC2 o two files (x - two.toNat) ⊆ D) (hx : x < 2^62) {ps : Ps W} {rs : Rows W}
    (mem : (true, mk, b) ∈ ps) (len : m + ps.length ≤ rs.length) (c1 : (rs.drop (m + P.C)).flatMap (rowC2 o d) ⊆ D)
    (ok : P.ok (chkFair (val o) P two cv d m (chQuad o two files (x - two.toNat)) (.ofNat x) ps rs) = true) :
    ∀ w, w < x - two.toNat → b.toNat ≤ w → (two = false ∨ w % 2 = 1 ∨ w + 1 = x - two.toNat) → nfAt o P mk w ∉ files w := by
  intro w a e c
  rw [chkFair, ok_appQ, Bool.and_eq_true, outerQuad_iff o two cv hP hx] at ok
  obtain ⟨i, hi⟩ := List.getElem?_of_mem mem
  have il := (List.getElem?_eq_some_iff.1 hi).1
  have := ok.1 _ (List.mem_of_getElem? (List.getElem?_zip_eq_some (z := (_, _)).2
    ⟨hi, List.getElem?_eq_getElem (by simp; omega)⟩))
  obtain ⟨y, my, t⟩ := this.1 (by simp [owesQuad]; omega)
  obtain ⟨u1, u2, u3⟩ := this.2 y my t
  obtain ⟨n, v1, v2, v3⟩ := inner2_sound o two cv d tw hP ho hn nc c2 c1 ok.2 y my u1
  rw [v1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at u3
  have := v3 w (Nat.le_trans u3 e) a c
  rwa [u2, sp] at this
variable {two cv d m}
theorem run_quad {K vs s} (r : Run o P (h2 P two cv d m K) vs s) : Run o P (hQuad P two cv d m K) vs s := by
  induction r with
  | nil => exact .nil
  | snoc _ f e ih => exact .snoc ih f e
/-- one-word window -/
theorem h2_once (tw : Two o) (hP : P.Ok) (ho : Gap.Ord o.lt) (hn : NumInj o) (sp : Split o P cv) {K D vs s} (r : Run o P (hQuad P false cv d m K) vs s)
    (nc : NC o.H (zero o) D) (fc : filesC2 o false (setOf P false vs) (P.x vs.length) ⊆ D) :
    (actsT vs).Pairwise fun g g' => ∀ mk (b : U) n sn ps rows, Shows o (hQuad P false cv d m K) mk g.2 →
      Shows o (hQuad P false cv d m K) mk g'.2 → (∃ n1 ≤ g.1, P.x n1 = g.2.1 ∧ b.toNat ≤ (n1 - 1) / P.E) → n ≤ vs.length →
      P.x n = g'.2.1 → Run o P (hQuad P false cv d m K) (vs.take n) sn → (true, mk, b) ∈ ps → ps.length = P.C →
      (rows.drop (m + P.C)).flatMap (rowC2 o d) ⊆ D → ¬ HistOk o P (h2 P false cv d m K) sn g'.2.1 ps rows := by
  obtain ⟨w, r, _, _⟩ := runQuad_hist (two := false) o hP nofun r
  have i := run_inv o false hP r
  refine i.apart.imp_of_mem fun {a a'} ma ma' ⟨le, ap⟩ mk b n sn ps rows sh sh' ⟨n1, l1, x1, hb⟩ hn' hx rn hm pl c ⟨hs, ok⟩ => ?_
  have b1 : (n1 - 1) / P.E ≤ a.1 / P.E := Nat.div_le_div_right (by omega)
  have xm : P.x n ≤ P.x vs.length := Nat.div_le_div_right (by omega)
  have xl := x62 o hP i
  obtain ⟨_, _, _, j⟩ := runQuad_hist (two := false) o hP nofun rn
  have rt : (h2 P false cv d m K).root o sn = chQuad o false (setOf P false vs) (a'.2.1 - false.toNat) := by
    refine j.cur.trans ?_
    rw [List.length_take, Nat.min_eq_left hn', hx]
    exact chQuad_congr o _ fun y l => set_stable false hP i.fit hn' (Nat.lt_of_lt_of_le (hx ▸ l) (x_shut false n))
  rw [rt] at ok
  have snd := chkFair_sound o false cv d m tw hP ho hn sp nc (fun _ y => fc (have ⟨w, p, q⟩ := List.mem_flatMap.1 y
      List.mem_flatMap.2 ⟨w, List.mem_range.2 (Nat.lt_of_lt_of_le (List.mem_range.1 p) (by omega)), q⟩)) (by omega) hm
    (by have := congrArg List.length hs; simp [h2] at this; omega) c ok
  have i1 := fit_idx false hP (i.fit a ma); have i2 := fit_idx false hP (i.fit a' ma')
  have tm : a.1 / P.E ≤ a'.1 / P.E := Nat.div_le_div_right le
  have pk := fun w p q => pick_shows (K := 0) (t := a.1) (w := w) o false sh p q
  have inS := fun w p q => (mem_setOf P false).2 ⟨a, ma, pk w p q⟩
  have far : ∀ w, (false = true ∨ a.1 / P.E = w) → (a.2.1 = w ∨ a.2.1 + 1 = w) → w ≠ a'.2.1 ∧ w ≠ a'.2.1 + 1 := fun w p q =>
    ⟨fun e => ap (w, nfAt o P mk w) (by rw [shows_dated (K := 0) o false sh', e]; simp) (pk w p q),
     fun e => ap (w, nfAt o P mk w) (by rw [shows_dated (K := 0) o false sh', e]; simp) (pk w p q)⟩
  generalize a.1 / P.E = T1 at *
  generalize a'.1 / P.E = T2 at *
  have := far T1 (.inr rfl) i1
  exact snd T1 (by simp; omega) (by omega) (.inl rfl) (inS T1 (.inr rfl) i1)
def h2_sound (tw : Two o) (hP : P.Ok) (d m K : Nat) (ho : Gap.Ord o.lt) (hn : NumInj o) (sp : Split o P cv) : Sound o P (h2 P false cv d m K) :=
  let N := hQuad_sound (two := false) o hP nofun d m K ho hn sp
  ⟨N.cut, N.nfC, fun _ _ _ rows => (rows.drop (m + P.C)).flatMap (rowC2 o d), fun vs => filesC2 o false (setOf P false vs) (P.x vs.length), N.exp, N.nf_tag, N.nf_inj,
    fun r nc f _ => (h2_once o tw hP ho hn sp (run_quad o r) nc f).imp fun R mk b n sn ps rows a1 a2 a3 a4 a5 a6 => R mk b n sn ps rows a1 a2 a3 a4 a5 (run_quad o a6)⟩
theorem h2_family (f : Nat → List W) (n) (rs : Rows W) : ∀ c ∈ filesC2 o two f n ++ rs.flatMap (rowC2 o d), c.1 = 64 ∨ 69 ≤ c.1 ∧ c.1 ≤ 71 := by
  intro c h
  simp only [filesC2, treeC2, rowC2, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with ⟨_, _, rfl | ⟨l, _, _, _, h⟩⟩ | ⟨_, _, rfl | rfl | ⟨_, _, rfl | rfl⟩⟩
  any_goals simp [DomainTagNumber.leaf]
  cases l <;> simp only [nodeC2, List.mem_cons, List.not_mem_nil, or_false] at h
  · subst h; simp [DomainTagNumber.leaf]
  · rcases h with rfl | rfl | rfl <;> simp
/-! Liveness: a true row of hQuad has a true short form. -/
theorem short_b (r : Row W U Bool) {j} (h : j < d+4+m) : (short o d m r).b (val o) j =
    if j < 3 then r.b (val o) j else if j = 3 then r.go (val o) d else if j < d+4 then r.pass (val o) d (j-3) else r.ex (val o) d (j-(d+4)) := getD_range _ _ h
theorem short_up (tw : Two o) (r : Row W U Bool) {l} (h : l ≤ d) : (short o d m r).up (val o) l (r.pick (val o) l) = o.H DomainTagNumber.quad (r.q (val o) (l+1)) := by
  have a : (short o d m r).st (val o) (2*l) = _ := getD_range _ _ (by omega)
  have b : (short o d m r).st (val o) (2*l+1) = _ := getD_range _ _ (by omega)
  have e1 : 2*l/2 = l := by omega
  have e2 : (2*l+1)/2 = l := by omega
  have e3 : 2*l%2 = 0 := by omega
  have e4 : ¬ (2*l+1)%2 = 0 := by omega
  have s : ∀ b x y, (val o).sel b x y = if b then x else y := fun _ _ _ => rfl
  rw [up2_eq, a, b, Row.q, tw.quad]
  simp only [e1, e2, e3, e4, ite_true, ite_false, Row.pick, s, pr, Nat.mul_add, Nat.add_assoc, Nat.reduceMul, Nat.reduceAdd]
  cases r.b (val o) (2*l+4) <;> cases r.b (val o) (2*l+3) <;> rfl
theorem short_y (tw : Two o) {r : Row W U Bool} (ps : r.Pass o d) (up : ∀ l, l < d + 1 → r.pass (val o) d l = false → o.H (tagQuad l) (r.q (val o) l) = r.pick (val o) l) :
    ∀ l, l ≤ d → (short o d m r).y (val o) (l+1) = o.H DomainTagNumber.quad (r.q (val o) (l+1))
  | 0, h => by rw [← short_up o (m := m) tw r h, ← up 0 (by omega) rfl]; rfl
  | l+1, h => by
    have s : ∀ b x y, (val o).sel b x y = if b then x else y := fun _ _ _ => rfl
    rw [Row.y, if_neg (by omega), short_y tw ps up l (by omega), short_b o r (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, s]
    cases e : r.pass (val o) d (l+1)
    · rw [← short_up o (m := m) tw r h, ← up _ (by omega) e]; rfl
    · rw [ps _ (by omega) e]; rfl
theorem short_runs (tw : Two o) (hP : P.Ok) (hr) : ∀ (rs : Rows W) lv pv k, P.ok (runsQuad (val o) P cv d hr lv pv k rs) = true → P.ok (runsBlind (val o) P cv d hr lv pv k (rs.map (short o d m))) = true
  | [], _, _, _, _ => rfl
  | r :: rs, lv, pv, k, ok => by
    obtain ⟨a, b, c⟩ := (runsQuad_cons o cv d hP ..).1 ok
    obtain ⟨b1, b2⟩ := (rowQuad_ok o cv d hP ..).1 b
    have e0 : (short o d m r).b (val o) 0 = r.b (val o) 0 := short_b o r (by omega)
    have e1 : (short o d m r).b (val o) 1 = r.b (val o) 1 := short_b o r (by omega)
    have e2 : (short o d m r).b (val o) 2 = r.b (val o) 2 := short_b o r (by omega)
    have e3 : (short o d m r).b (val o) 3 = r.go (val o) d := short_b o r (by omega)
    have g0 : (short o d m r).gap (val o) 0 = r.gap (val o) 0 := by rw [Row.gap, e1, e2]; rfl
    have g1 : (short o d m r).gap (val o) 1 = r.gap (val o) 1 := by rw [Row.gap, e1, e2]; rfl
    refine (runsBlind_cons o cv d hP ..).2 ⟨⟨e3 ▸ a, fun t => ?_⟩, e0 ▸ short_runs tw hP hr rs _ _ _ c⟩
    have k := b1 (e0 ▸ t)
    rw [e3, g0, g1, Row.rec2, short_y o tw b2 k.up d (Nat.le_refl _)]
    exact ⟨k.link.trans (tw.link ..), k.lo, k.hi⟩
theorem short_inner (tw : Two o) (hP : P.Ok) {hr} {ports rs : Rows W} (l : ports.length ≤ m) (ok : P.ok (innerQuad (val o) P cv d hr ports rs) = true) :
    P.ok (inner2 (val o) P cv d hr ports (rs.map (short o d m))) = true := by
  obtain ⟨⟨a, b⟩, c⟩ := (innerQuad_iff o cv d hP ..).1 ok
  refine (inner2_iff o cv d hP ..).2 ⟨⟨List.forall_mem_map.2 a, short_runs o tw hP _ _ _ _ _ b⟩, fun y my => ?_⟩
  have : y.2 < m := by have := (List.mem_zipIdx' (x := y.1) (i := y.2) my).1; omega
  have e : ∀ r, (short o d m r).b (val o) (d+4+y.2) = r.ex (val o) d y.2 := fun r => by
    rw [short_b o r (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
  refine ⟨fun t => let ⟨r, p, q⟩ := (c y my).1 t; ⟨_, List.mem_map_of_mem p, (e r).trans q⟩, List.forall_mem_map.2 fun r p q => ?_⟩
  have := (c y my).2 r p ((e r).symm.trans q)
  exact ⟨(short_b o r (by omega)).trans this.1, this.2⟩
theorem short_ok (tw : Two o) (hP : P.Ok) {K s x} {ps : Ps W} {rs} (l : ps.length = P.C) (h : HistOk o P (hQuad P two cv d m K) s x ps rs) :
    HistOk o P (h2 P two cv d m K) s x ps (rs.take (m + P.C) ++ (rs.drop (m + P.C)).map (short o d m)) := by
  obtain ⟨hs, ok⟩ := h
  have n : rs.length = m + P.C + K := by have := congrArg List.length hs; simp [hQuad] at this; omega
  have tl : (rs.take (m + P.C)).length = m + P.C := by simp; omega
  simp only [hQuad, ← List.append_assoc] at hs
  constructor
  · simp only [h2, ← List.append_assoc, List.map_append, List.map_take, hs, List.map_map]
    rw [List.take_left' (by simp)]; congr 1
    refine List.eq_replicate_iff.2 ⟨by simp; omega, List.forall_mem_map.2 fun r p => ?_⟩
    have : r.shape ∈ (rs.map Row.shape).drop (m + P.C) := List.map_drop ▸ List.mem_map_of_mem p
    rw [hs, List.drop_left' (by simp)] at this
    have := List.eq_of_mem_replicate this
    simp only [Row.shape, Prod.mk.injEq] at this
    simp [short, Row.shape, Row.q, this.2.1]
  · simp only [hQuad, chkQuad, ok_appQ, Bool.and_eq_true] at ok
    simp only [h2, hQuad, chkFair, ok_appQ, Bool.and_eq_true]
    have t : (rs.take (m + P.C) ++ (rs.drop (m + P.C)).map (short o d m)).take m = rs.take m := by
      rw [List.take_append_of_le_length (by omega), List.take_take, Nat.min_eq_left (by omega)]
    have z : ps.zip ((rs.take (m + P.C) ++ (rs.drop (m + P.C)).map (short o d m)).drop m) = ps.zip (rs.drop m) := by
      refine List.ext_getElem (by simp; omega) fun i a b => ?_
      have : i < P.C := by simp at b; omega
      simp only [List.getElem_zip, List.getElem_drop]
      rw [List.getElem_append_left (by omega), List.getElem_take]
    rw [t, z, List.drop_left' tl]
    exact ⟨ok.1, short_inner o tw hP (by simp; omega) ok.2⟩
/-- h2 meets every duty of the history slot -/
def h2_law (tw : Two o) (hP : P.Ok) (d m K : Nat) (ho : Gap.Ord o.lt) (hn : NumInj o) (sp : Split o P cv) (hm : P.C ≤ m) (hw : P.dH - P.lgE ≤ 24) : Law o P (h2 P false cv d m K) :=
  let L := hQuad_law (two := false) o hP nofun d m K ho hn sp hm hw
  { toSound := h2_sound o tw hP d m K ho hn sp, back := L.back, size := L.size, cap := L.cap, wide := L.wide
    live := fun r => L.live (run_quad o r), undo := fun r => L.undo (run_quad o r), small := fun r => L.small (run_quad o r)
    build_ok := fun r l a e h => by
      obtain ⟨rs, e', rfl⟩ := Option.map_eq_some_iff.1 e
      exact short_ok o tw hP l (L.build_ok (run_quad o r) l a e' h)
    build_some := fun r c a h => Option.isSome_map.trans (L.build_some (run_quad o r) c a h) }
end LedgerRules.ChainCircuits
#print axioms LedgerRules.ChainCircuits.h2_law
#print axioms LedgerRules.ChainCircuits.h2_sound
#print axioms LedgerRules.ChainCircuits.inner2_sound
