import NextBlock.Proofs.LedgerInterface
import Acceptance.AcceptanceProofs.PaymentTaken
import Validator.ValidatorProofs.Glue
/-! Bytes of a form with no clear part are read back. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator.LedgerBytes
open ExecLedger CallFormat
attribute [local irreducible] H hc block name fmd
variable {c : Cfg}
theorem parts_any {α : Type} (t : ℕ → Str → α) (a0 a1 a2 a3 a4 : Str) (cs) : ∀ ps : List Str, ((ps.map List.length).mapM fun x => do
    let u ← get 5 (min 20 x); let r ← get 6 (x - 20); pure (t x (r ++ u)) : Rd _) (a0 :: a1 :: a2 :: a3 :: a4 :: ps.flatMap ptl :: ps.flatMap phd :: cs) =
    some (ps.map fun p => t p.length p, a0 :: a1 :: a2 :: a3 :: a4 :: [] :: [] :: cs)
  | [] => rfl
  | p :: ps => by
    simp only [List.map_cons, List.mapM_cons, bind_assoc, pure_bind]
    refine Get (ptl p) _ rfl (by simp [ptl]; omega) <| Get (phd p) _ rfl (by simp [phd]) <| (bind_eq (parts_any t a0 a1 a2 a3 a4 cs ps)).trans ?_
    rw [show phd p ++ ptl p = p from List.take_append_drop _ _]; rfl
theorem many_leb (a0 : Str) (cs) : ∀ l : List ℕ, (∀ x ∈ l, x < 2 ^ 19) → many (leb 1 5) l.length (a0 :: l.flatMap (lebE 5) :: cs) = some (l, a0 :: [] :: cs)
  | [], _ => rfl
  | x :: l, h => have := h x (.head _); Leb x _ rfl (by omega) (bind_eq (many_leb a0 cs l fun y m => h y (.tail _ m)))
theorem rlog_any {sl : Str} {C} (h : 0 < C ∧ C < 2048) (l : sl.length < 2 ^ 27) (a0 a1 a2 a3 a4 a5 a6 a7 a8 : Str) :
    rlog [a0, a1, a2, a3, a4, a5, a6, a7, a8, [1, 0, 0, 0, 0] ++ (lebE 5 C ++ lebE 5 C), lebE 5 sl.length ++ sl, []] =
    some ([(List.range C, sl)], [a0, a1, a2, a3, a4, a5, a6, a7, a8, [], [], []]) := by
  refine Leb 1 _ rfl (by decide) <| Get [0, 0] _ rfl rfl <| Leb 0 _ rfl (by decide) ?_
  simp only [many, bind_assoc, pure_bind]
  refine Get [0] _ rfl rfl <| Leb C _ rfl (by omega) <| Get (lebE 5 C) _ (nil _) (if_neg h.1.ne').symm <| Leb _ sl rfl l <| Get sl _ (nil _) rfl ?_
  rw [List.sum_singleton, min_eq_left (by omega), if_pos ⟨by decide, by simp; omega, .inl trivial, by omega, nil _, congrArg ([1, 0, 0, 0, 0] ++ ·) (nil _)⟩, if_pos trivial, cut,
    List.take_of_length_le (by simp)]; rfl
theorem flat_len {w} {l : List Str} (h : ∀ y ∈ l, y.length = w) : l.flatten.length = w * l.length := by
  rw [List.length_flatten, List.eq_replicate_iff.2 (⟨List.length_map _, by simpa using h⟩ : (l.map List.length).length = l.length ∧ ∀ b ∈ l.map List.length, b = w), List.sum_replicate_nat, mul_comm]
theorem chunks_flat {w} (r : Str) : ∀ l : List Str, (∀ y ∈ l, y.length = w) → chunks w l.length (l.flatten ++ r) = l
  | [], _ => rfl
  | x :: l, h => by
    rw [List.length_cons, chunks, List.flatten_cons, List.append_assoc, List.take_left' (h x (.head _)), List.drop_left' (h x (.head _)), chunks_flat r l fun y m => h y (.tail _ m)]
theorem once_all : ∀ (l : List ℕ) (S : Std.HashSet ℕ), l.Nodup → (∀ i ∈ l, ¬ S.contains i) → ∃ S', l.foldlM once S = some S' ∧ S'.size = S.size + l.length
  | [], S, _, _ => ⟨S, rfl, rfl⟩
  | a :: l, S, n, h => by
    have := h a (.head _)
    obtain ⟨S', e, u⟩ := once_all l (S.insert a) n.of_cons fun i m => by
      rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq]; exact fun x => x.elim (fun x => (List.nodup_cons.1 n).1 (x ▸ m)) (h i (.tail _ m))
    exact ⟨S', by rw [List.foldlM_cons, once, if_neg this]; exact e, by rw [u, Std.HashSet.size_insert, if_neg (show a ∉ S from this), List.length_cons]; omega⟩
theorem cover_all (xs : List Stmt) (sl : Str) : cover xs.toArray [(List.range xs.length, sl)] = some [(xs, sl)] := by
  obtain ⟨S, e, u⟩ := once_all (List.range xs.length) ∅ List.nodup_range (by simp)
  have : (List.range xs.length).map (xs.toArray[·]!) = xs := List.ext_getElem (by simp) fun i _ b => by simp [b]
  simp only [cover, List.flatMap_singleton, e, bind, Option.bind_some, List.map_singleton, this, test]
  rw [if_pos ⟨by simpa using u, fun i l => ((once_ok _ e).1 i).2 (.inr (List.mem_range.2 l))⟩]; rfl
theorem file1_all : ∀ (l : List Slot) (S : Std.HashSet (ℕ × Option Str)), (∀ b ∈ l, ¬ S.contains (b.e, b.nf0) ∧ ¬ S.contains (b.e + 1, b.nf1)) → l.Pairwise (Passes c) →
    ∃ S', l.foldlM (file1 c) S = some S'
  | [], S, _, _ => ⟨S, rfl⟩
  | a :: l, S, h, p => by
    rw [List.foldlM_cons, file1, if_neg (by simpa using h a (.head _))]
    refine file1_all l _ (fun b m => ?_) p.of_cons
    have := h b (.tail _ m); have := List.rel_of_pairwise_cons p m
    simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq, not_or, Passes] at *; tauto
/-- A form as the host writes it: R approvals, parts ps, no clear part. -/
structure Plain (c : Cfg) (f : Form) (R : ℕ) (ps : List Str) : Prop where
  ok : f.Ok c ∧ f.t < 2 ^ 25 ∧ f.t < f.l + 2 ^ 15 ∧ (c.br f.t).bd.length = 32 ∧ c.pid.length = 31
  zero : f.ex = 0 ∧ f.tl = 0 ∧ f.vbal = 0 ∧ f.pl = ps.map List.length ∧ ps.length = f.n ∧ ∀ p ∈ ps, p.length < 2 ^ 19
  len : (∀ y ∈ f.cms, y.length = 62) ∧ ∀ y ∈ f.nf, y.length = 32
  R : let lo := min ((f.n + 1) / 2) (c.br f.t).rs; (0 < R ∧ R ≤ 16 ∧ lo ≤ R ∧ R ≤ (f.n + 1) / 2) ∧
    f.w = f.l % 2 ^ 15 + 2 ^ 15 * f.fee + 2 ^ 66 * (if f.n < 5 ∧ R = lo then f.n - 2 else 3) ∧ f.x = if f.n < 5 ∧ R = lo then f.n else f.n + 4096 * (R - 1)
def sgf (c : Cfg) (f : Form) (R : ℕ) (ps : List Str) : Signed := ⟨f.n, R, 0, 0, c.pid ++ 0 :: (c.br f.t).bd, [], f.as, f.cms.tail, ps⟩
variable {f : Form} {R ps} (P : Plain c f R ps)
include P
theorem w_any : (f.w < 2 ^ 71 ∧ f.w / 2 ^ 70 % 2 = 0 ∧ f.w / 2 ^ 68 % 2 = 0 ∧ f.w / 2 ^ 69 % 2 = 0 ∧ f.t - (f.t + 2 ^ 15 - f.w % 2 ^ 15) % 2 ^ 15 = f.l ∧ f.w / 2 ^ 15 % 2 ^ 51 = f.fee ∧
    f.x % 4096 = f.n) ∧ (f.x < 256 ^ 2 ∧ (f.w / 2 ^ 66 % 4 ≠ 3 → f.w / 2 ^ 66 % 4 + 2 = f.x)) ∧ (if f.w / 2 ^ 66 % 4 = 3 then f.x / 4096 + 1 else min ((f.n + 1) / 2) (c.br f.t).rs) = R ∧
    ¬ (f.w / 2 ^ 66 % 4 = 3 ∧ f.n < 5 ∧ R = min ((f.n + 1) / 2) (c.br f.t).rs) ∧ f.l % 2 ^ 15 = f.w % 2 ^ 15 := by
  have := P.ok.1.nums; have := P.ok.1.time; have := P.ok.2.2.1; obtain ⟨a, b, d⟩ := P.R
  generalize min ((f.n + 1) / 2) (c.br f.t).rs = lo at *
  have : f.w / 2 ^ 66 % 4 = if f.n < 5 ∧ R = lo then f.n - 2 else 3 := by split at b <;> rename_i h <;> simp only [h, and_self, if_true, if_false] <;> omega
  rw [this]
  split_ifs at * <;> omega
theorem piece_eq : piece f = le 9 f.w ++ ((if f.w / 2 ^ 66 % 4 = 3 then le 2 f.x else []) ++ f.pl.flatMap (lebE 5)) ∧ (piece f).length ≤ 11 + 3 * f.n := by
  have e : piece f = le 9 f.w ++ ((if f.w / 2 ^ 66 % 4 = 3 then le 2 f.x else []) ++ f.pl.flatMap (lebE 5)) := by simp only [piece, P.zero, if_true, List.append_nil, List.append_assoc]
  have := List.sum_le_card_nsmul (f.pl.map fun x => (lebE 5 x).length) 3 (List.forall_mem_map.2 (P.zero.2.2.2.1 ▸ List.forall_mem_map.2 fun p m => leb_len 5 2 _ (by have := P.zero.2.2.2.2.2 p m; omega)))
  refine ⟨e, ?_⟩
  rw [List.length_map, ← List.length_flatMap, show f.pl.length = f.n by simp [P.zero], smul_eq_mul] at this
  rw [e]; split <;> simp only [List.length_append, ExecLedger.le_len, List.length_nil] <;> omega
theorem forms_any (c0 st sl) {n} (h : 0 < n) : forms c f.t n (f.cols ps c0 st sl) = some ([f], c0 :: [] :: [] :: [] :: [] :: (f.cols ps c0 st sl).drop 5) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  obtain ⟨w, x, -⟩ := w_any P
  have l := P.ok.1.len
  have pl : f.n = f.pl.length := by simp [P.zero]
  rw [forms, Form.cols, (piece_eq P).1]
  beta_reduce
  rw [if_neg (by simp [le]), form, bind_assoc]
  refine Num f.w rfl (by omega) ?_
  have k : ∀ cs : List Str, cs.length = 7 → (many (leb 1 5) f.n >>= fun a => many (get 2 32) ((f.n + 1) / 2) >>= fun b => many (get 3 62) f.n >>= fun d => many (get 4 32) (if c.pb f.l then 2 * f.n else f.n) >>= fun e =>
      forms c f.t n >>= fun r => pure (⟨f.t, f.l, f.n, f.fee, f.w, f.x, 0, 0, 0, a, b, d, e⟩ :: r)) (c0 :: f.pl.flatMap (lebE 5) :: f.as.flatten :: f.cms.flatten :: f.nf.flatten :: cs) =
      some ([f], c0 :: [] :: [] :: [] :: [] :: cs) := fun cs _ => by
    refine (bind_eq (pl ▸ many_leb _ _ f.pl (P.zero.2.2.2.1 ▸ List.forall_mem_map.2 P.zero.2.2.2.2.2))).trans <| Many f.as _ (by simp) (nil _) l.1 P.ok.1.as <|
      Many f.cms _ (by simp) (nil _) l.2.1 P.len.1 <| Many f.nf _ (by simp) (nil _) l.2.2 P.len.2 ((bind_eq (forms_nil _ _ _ rfl)).trans ?_)
    obtain ⟨a, b, d, -⟩ := P.zero
    cases f; cases a; cases b; cases d; rfl
  by_cases u : f.w / 2 ^ 66 % 4 = 3
  · simp only [if_pos u, bind_assoc]
    refine Num f.x rfl x.1 ?_
    simp only [w, Nat.reduceEqDiff, if_false, pure_bind, mul_zero, num0, bind_assoc]
    exact k _ rfl
  · simp only [if_neg u, x.2 u, w, Nat.reduceEqDiff, if_false, pure_bind, mul_zero, num0, bind_assoc]
    exact k _ rfl
theorem core_any {rt zd : Str} (h : rt.length = 64 ∧ zd.length = 32) : let k := f.kern c R ps rt zd; coreOf c k.enc = k ∧ k.enc.length ≤ 80 * 10000 := by
  have o := P.ok; have u := o.1.nums; have := o.1.time; have l := o.1.len; have r := P.R.1; have q := P.len
  have ll : ∀ y ∈ ps.map fun p => le 4 p.length ++ fmd p.length p, y.length = 36 := by simp [fmd_len]
  have ln : (ps.map fun p => le 4 p.length ++ fmd p.length p).length = f.n := by simp [P.zero]
  have a := o.1.as
  rw [Form.kern]
  generalize ps.map _ = lm, f.cms = cm, (c.br f.t).bd = bd at *
  rcases cm with _ | ⟨c0, cm⟩
  · simp at l; omega
  intro k
  rw [List.forall_mem_cons] at q; rw [List.length_cons] at l
  have e : k.enc = le 2 f.n ++ (le 2 R ++ (le 4 f.l ++ (le 4 0 ++ (bd ++ (le 8 0 ++ (le 8 f.fee ++ (le 2 0 ++ (f.as.flatten ++ (cm.flatten ++ (lm.flatten ++
      (c0 ++ (f.nf.flatten ++ (rt ++ zd))))))))))))) := by
    have : le 4 (f.n + 65536 * R) = le 2 f.n ++ le 2 R := by simp only [le, List.cons_append, List.nil_append, List.cons.injEq, Fin.ext_iff, Fin.val_ofNat, and_true]; omega
    simp only [k, Core.enc, Core.vb, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_assoc, List.append_nil, List.take_succ_cons, List.take_zero, Int.zero_emod, this]; rfl
  suffices Core.dec c [k.enc] = some (k, [[]]) from ⟨by rw [coreOf, StateT.run', this]; rfl, by
    simp only [e, List.length_append, ExecLedger.le_len, flat_len a, flat_len ll, flat_len q.1.2, flat_len q.2]; split at l <;> omega⟩
  rw [e]
  exact Num _ rfl (by omega) <| Num _ rfl (by omega) <| Num _ rfl (by omega) <| Num 0 rfl (by decide) <| Get _ _ rfl o.2.2.2.1 <| Num 0 rfl (by decide) <| Num _ rfl (by omega) <|
    Num 0 rfl (by decide) <| Get [] _ rfl rfl <| Many f.as _ Nat.one_pos rfl l.1 a <| Many cm _ Nat.one_pos rfl (by omega) q.1.2 <|
    Many lm _ Nat.one_pos rfl ln ll <| Get _ _ rfl q.1.1 <| Many f.nf _ Nat.one_pos rfl l.2.2 q.2 <| Get _ _ rfl h.1 <| Get zd _ (nil _) h.2 rfl
theorem sgf_ok (rt zd) : (sgf c f R ps).Fits ∧ (f.kern c R ps rt zd).m c = (sgf c f R ps).m := by
  have o := P.ok; have := o.1.nums; have l := o.1.len; have := P.R.1
  refine ⟨⟨by simp only [sgf, Int.natAbs_zero, List.length_nil]; omega, List.eq_replicate_iff.2 ⟨by simp [sgf, l], List.forall_mem_map.2 o.1.as⟩,
    List.eq_replicate_iff.2 ⟨by simp [sgf, l], List.forall_mem_map.2 fun y m => P.len.1 y (List.mem_of_mem_tail m)⟩, P.zero.2.2.2.2.1, by simp [sgf, o],
    fun p m => (P.zero.2.2.2.2.2 p m).trans (by decide)⟩, ?_⟩
  have : ∀ p : Str, (le 4 p.length ++ fmd p.length p).drop 4 = fmd p.length p := fun p => List.drop_left' (ExecLedger.le_len _ _)
  simp only [Core.m, Signed.m, Signed.txc, sgf, Form.kern, List.map_map, Function.comp_def, this, Core.vb, Signed.tpc, zf, o.2.2.2.2, List.cons_append, List.flatten_cons, List.append_assoc]
  unfold fmd; rfl
theorem st_fits {net rt zd y g} {F : FS} {st : Str} (as) (l : [rt, zd, y.1, F.nr.1, st].map List.length = [64, 32, 32, 32, 420]) (e : f.n = 2 * ((f.n + 1) / 2)) (hg : g < (f.n + 1) / 2)
    (r : F.recs.length = c.ix f.l ∧ ∀ r ∈ F.recs, r.length = 136 + 64 * ntops r) : let x := (f.kern c R ps rt zd).st c net F y g
    x.e ≤ x.K ∧ x.K < 1023 ∧ x.ty.length = 32 → (x.fill st as).Fits := by
  intro x k
  have o := P.ok; have := o.1.nums; have := o.1.time; have n := o.1.len; have := P.R.1
  simp only [List.map, List.cons.injEq] at l
  have a : ∀ i < (f.n + 1) / 2, (f.as.getD i []).length = 32 := fun i m => by rw [List.getD_eq_getElem _ _ (by omega)]; exact o.1.as _ (List.getElem_mem _)
  have b : ∀ d j, j < 2 → (if (c.pb f.l).toNat < d then zero 32 else if 2 * g + j < f.n then f.nf.getD (d * f.n + (2 * g + j)) [] else name (H (dmc c (zero 32) (c.ix f.l + d)))).length = 32 := fun d j m => by
    split_ifs with u v
    · rfl
    · rw [List.getD_eq_getElem _ _ (by cases p : c.pb f.l <;> simp only [p, Bool.toNat_true, Bool.toNat_false, if_true, Bool.false_eq_true, if_false] at u n <;> interval_cases d <;> omega)]
      exact P.len.2 _ (List.getElem_mem _)
    · exact name_len _
  have d : x.cm0.length = 62 ∧ x.cm1.length = 62 := by
    simp only [x, Core.st, Core.grp, Form.kern, List.getElem?_eq_getElem (by omega : 2 * g + 0 < f.cms.length), List.getElem?_eq_getElem (by omega : 2 * g + 1 < f.cms.length)]
    exact ⟨P.len.1 _ (List.getElem_mem _), P.len.1 _ (List.getElem_mem _)⟩
  refine ⟨⟨k.2.1, k.1, Bool.toNat_lt _, (by omega : f.l < _), (by omega : 2 ≤ f.n), (by omega : f.n < _), (by omega : 2 * g < f.n), (by split <;> omega : (if g = 0 then f.fee else 0) < _),
    (by simp : (if g = 0 then 0 else 0) < 2 ^ 51), (by simp : (if g = 0 then 0 else 0) < 2 ^ 51), (by omega : R ≤ 16), r.1⟩, ?_, r.2⟩
  simp only [List.map, List.cons.injEq]
  exact ⟨o.2.2.2.2, by simp [x, Stmt.fill, Core.st, Core.grp, Core.m], a g hg, rfl, by simp [x, Stmt.fill, Core.st, Core.grp], a (prev f.n g) (by unfold prev; split <;> omega), k.2.2, l.2.2.1, l.2.2.2.1,
    b 0 0 (by decide), b 0 1 (by decide), b 1 0 (by decide), b 1 1 (by decide), d.1, d.2, l.1, l.2.1, l.2.2.2.2.1, trivial⟩
end ByteValidator.LedgerBytes
