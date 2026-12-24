import TowerProofs.BatchMergeSound
import TowerProofs.ProgramRunValues
/-! Completeness of the batch program and the merge program for any function F in the place of BLAKE3's cipher: every cut of a batch, every sublist of the union of two ordered lists, every lift has a tape. -/
set_option linter.unusedSectionVars false
namespace TowerProofs.SlotProgramsModel.ChainGlue
open TowerProofs.BlakeCipher Rows LedgerRules.Chain
/-- n steps: pop the current or the other list (then they swap), keep or drop; o = output so far -/
inductive Mv {α} : ℕ → List α → List α → List α → List α → Prop
  | stop n C D o : Mv n C D o o
  | cur {n x C D o L} (t : Bool) : Mv n C D (if t then x :: o else o) L → Mv (n + 1) (x :: C) D o L
  | oth {n x C D o L} (t : Bool) : Mv n D C (if t then x :: o else o) L → Mv (n + 1) C (x :: D) o L
/-- falling keys -/
abbrev Fall {α β} [LT β] (κ : α → β) (l : List α) : Prop := l.Pairwise (κ · > κ ·)
open Classical in
theorem mv_sorted {α β} [LinearOrder β] (κ : α → β) : ∀ n (C D T o : List α), C.length + D.length ≤ n → Fall κ C → Fall κ D → Fall κ T → (∀ x ∈ T, x ∈ C ∨ x ∈ D) → Mv n C D o (T.reverse ++ o)
  | n, C, D, [], o, _, _, _, _, _ => .stop ..
  | 0, C, D, _ :: _, _, l, _, _, _, s => by cases C <;> cases D <;> simp at l; simpa using s _ (.head _)
  | n + 1, C, D, y :: T, o, l, a, b, c, s => by
    have key : ∀ x C D, C.length + D.length ≤ n → Fall κ (x :: C) → Fall κ D → (∀ z ∈ D, κ z ≤ κ x) → (∀ z ∈ y :: T, z ∈ x :: C ∨ z ∈ D) →
        Mv n C D (if decide (x = y) then x :: o else o) ((y :: T).reverse ++ o) := fun x C D l a b m s => by
      have ⟨c1, c2⟩ := List.pairwise_cons.1 c; have ⟨a1, a2⟩ := List.pairwise_cons.1 a
      have le : κ y ≤ κ x := (s y (.head _)).elim (fun h => (List.mem_cons.1 h).elim (· ▸ le_rfl) fun h => (a1 _ h).le) (m _)
      have tl : ∀ z ∈ T, z ∈ C ∨ z ∈ D := fun z h => (s z (.tail _ h)).imp_left fun g => (List.mem_cons.1 g).resolve_left (mt (congrArg κ) ((c1 z h).lt.trans_le le).ne)
      by_cases e : x = y
      · subst e; simpa using mv_sorted κ n C D T (x :: o) l a2 b c2 tl
      · rw [decide_eq_false e]; exact mv_sorted κ n C D _ o l a2 b c (List.forall_mem_cons.2 ⟨(s y (.head _)).imp_left fun g => (List.mem_cons.1 g).resolve_left (Ne.symm e), tl⟩)
    have mx : ∀ {z x : α} {D}, Fall κ (z :: D) → κ z ≤ κ x → ∀ w ∈ z :: D, κ w ≤ κ x := fun b e => List.forall_mem_cons.2 ⟨e, fun w m => ((List.pairwise_cons.1 b).1 w m).le.trans e⟩
    match C, D with
    | [], [] => simpa using s _ (.head _)
    | x :: C, [] => exact .cur _ (key x C [] (by simpa using l) a b nofun s)
    | [], x :: D => exact .oth _ (key x D [] (by simpa using l) b a nofun fun z m => (s z m).symm)
    | x :: C, z :: D =>
      simp only [List.length_cons] at l
      obtain e | e := le_total (κ z) (κ x)
      · exact .cur _ (key x C _ (by simp; omega) a b (mx b e) s)
      · exact .oth _ (key z D _ (by simp; omega) b a (mx a e) fun w m => (s w m).symm)
theorem Mv.map {α β} (w : α → β) {n C D o L} (m : Mv n C D o L) : Mv n (C.map w) (D.map w) (o.map w) (L.map w) := by
  induction m with
  | stop => exact .stop ..
  | cur t _ i => exact .cur t (by cases t <;> exact i)
  | oth t _ i => exact .oth t (by cases t <;> exact i)
variable (F : In → Out) (ϖ : Par) (u : UK) (r : List Q)
def hF (l : TowerField.K) (h a b : Q × Q) : Q × Q := let z := mkIn 0 l [h.1, h.2, a.1, a.2, b.1, b.2]; p2 (out4 z (F z))
abbrev hI := hF F LF2 u.hI
def ch (l : List (Q × Q)) : Q × Q := l.foldr (fun x c => hI F u c x) (0, 0)
def clm (l : List (Bool × Q × Q)) (a : Q × Q) : Q × Q := l.foldl (fun a x => if x.1 then hF F LF2 u.hS x.2 a else hF F LF2 u.hS a x.2) a
def anc (e : Q) (rt hr sp : Q × Q) : Q × Q := hF F LF2 (hF F LF0 u.hA (e, 0) rt) hr sp
def NearF (an sp a : Q × Q) : Prop := a = an ∨ ∃ l, l.length = u.spd ∧ clm F u l a = sp
/-- some tape makes the term return r -/
def Can (g : PG Q) : Prop := ∃ p, Rn (fun x => x.2 = F x.1) ϖ g p r
/-- a proof for the child on S is in hand -/
def Has (c : Kid) (fd : Q × Q) (S : List Q) : Prop := ∀ k, Can F ϖ r k → Can F ϖ r (child c (c2 fd) [] S fun _ => k)
variable {F ϖ u r}
theorem inp_can {k} (x) (h : Can F ϖ r (k [x])) : Can F ϖ r (.op .inp k) := have ⟨p, h⟩ := h; ⟨x :: p, h⟩
theorem in2_can {k} (x : Q × Q) (h : Can F ϖ r (k x)) : Can F ϖ r (in2 k) := inp_can x.1 (inp_can x.2 h)
theorem inps_can {k} : ∀ (w a : List Q), Can F ϖ r (k (a ++ w)) → Can F ϖ r (inps w.length a k)
  | [], _, h => by rwa [List.append_nil] at h
  | x :: w, a, h => inp_can x (inps_can w _ (by simpa using h))
theorem hsh_can {l x a b k} (h : Can F ϖ r (k (hF F l x a b))) : Can F ϖ r (hsh l x a b k) := h.imp fun _ h => .ask rfl h
theorem hit_can {a b k} (h : Can F ϖ r (k (hI F u a b))) : Can F ϖ r (hit u a b k) := hsh_can h
theorem enf_can {ps c k} (e : dotV c ps = 0) (h : Can F ϖ r (k [])) : Can F ϖ r (.op (.enf ps c) k) := h.imp fun _ h => by simpa only [Rn, nat, arith, if_pos e] using h
theorem form_can {ts c k} (h : Can F ϖ r (k [formV ϖ.VT c ts])) : Can F ϖ r (.op (.form ts c) k) := h
theorem sum2_can {a b c k} (h : Can F ϖ r (k (a + b + c))) : Can F ϖ r (sum2 a b c k) := by rw [show a + b + c = 1 * a + (1 * b + c) by ring] at h; exact h
theorem sum3_can {a b c k} (h : Can F ϖ r (k (a + b + c))) : Can F ϖ r (sum3 a b c k) := by rw [show a + b + c = 1 * a + (1 * b + (1 * c + 0)) by ring] at h; exact h
theorem nul_can {t a b c k} (e : t = 0 ∨ a + b = c) (h : Can F ϖ r k) : Can F ϖ r (nul t a b c k) :=
  sum2_can (enf_can ((add_zero _).trans (mul_eq_zero.2 (e.imp_right CharTwo.add_eq_zero.2))) h)
theorem nu1_can {t a k} (e : t = 0 ∨ a = 1) : Can F ϖ r k → Can F ϖ r (nul t a (cst 0) 1 k) := nul_can (e.imp_right (add_zero a).trans)
theorem tie_can {t a b k} (e : t = 0 ∨ a = b) (h : Can F ϖ r k) : Can F ϖ r (tie t a b k) :=
  nul_can (e.imp_right fun e : a = b => CharTwo.add_eq_zero.2 (congrArg _ e)) (nul_can (e.imp_right fun e : a = b => CharTwo.add_eq_zero.2 (congrArg _ e)) h)
theorem sel_can {t : Bool} {a o k} (h : Can F ϖ r (k (if t then a else o))) : Can F ϖ r (sel (if t then 1 else 0) a o k) :=
  sum2_can (by rw [show (if t then a else o) = h0 [dotV o [(if t then 1 else 0, a + o + 0)]] by cases t <;> simp [h0, dotV, add_assoc, CharTwo.add_self_eq_zero]] at h; exact h)
theorem push_can {t : Bool} {l x k} (h : Can F ϖ r (k (ch F u (if t then x :: l else l)))) : Can F ϖ r (push u (if t then 1 else 0) (ch F u l) x k) :=
  hit_can (sel_can (sel_can (by cases t <;> exact h)))
theorem mux_can {b c d k} (x y) (h : Can F ϖ r (k (if b = 0 then [c, d, x, y] else [x, y, c, d]))) : Can F ϖ r (.op (.mux b c d) k) := have ⟨p, h⟩ := h; ⟨x :: y :: p, h⟩
theorem out_can : Can F ϖ r (out2 1 [ϖ.x 1, ϖ.x 2] (.ret r)) :=
  enf_can (ps := [(1, ϖ.x 1)]) (c := ϖ.x 1) (by simp [dotV, CharTwo.add_self_eq_zero]) (enf_can (ps := [(1, ϖ.x 2)]) (c := ϖ.x 2) (by simp [dotV, CharTwo.add_self_eq_zero]) ⟨[], .ret⟩)
theorem fin_can {o an} (e : hI F u o an = (ϖ.x 1, ϖ.x 2)) : Can F ϖ r (fin u o an r) := hit_can (by rw [e]; exact out_can)
/-- the word that holds bits 128 j .. of g -/
def wrd (g : ℕ → Bool) (j : ℕ) : Q := Q.of (Nat.ofBits fun i : Fin 128 => g (128 * j + i))
theorem wrd_bit (g j i) (l : i < 128) : (wrd g j).bit i = g (128 * j + i) := by
  rw [wrd, Q.bit, Q.of, BitVec.getLsbD_ofNat, decide_eq_true l, Bool.true_and, Nat.testBit_ofBits_lt _ _ l]
theorem fresh_can {m i z g k} (e : i % m ≠ 0 → z = wrd g (i / m)) (h : Can F ϖ r (k (wrd g (i / m)))) : Can F ϖ r (fresh (i % m = 0) z k) := by
  by_cases c : i % m = 0
  · rw [decide_eq_true c]; exact inp_can _ h
  · rw [decide_eq_false c, e c]; exact h
/-! a proof that the native checker's text accepts is a proof in hand -/
inductive Rel (z : PG Q) : PG Q → PG Q → Prop
  | ret : Rel z (.ret []) z
  | op {i k k'} : (∀ j, i ≠ .pub j) → (∀ o, Rel z (k o) (k' o)) → Rel z (.op i k) (.op i k')
section rel
variable {z : PG Q}
theorem Rel.run {B VT tv x x' p q t'} (h : Rel z p q) (e : Rn B ⟨VT, tv, x'⟩ z t' r) : ∀ t a, Rn B ⟨VT, tv, x⟩ p t a → Rn B ⟨VT, tv, x'⟩ q (t ++ t') r := by
  induction h with
  | ret => intro t a (h : OP.Runs B (.ret (if t = [] then some [] else none)) (some a)); split at h <;> cases h; subst t; exact e
  | @op i k k' n _ ih =>
    intro t a h
    cases i with
    | pub => exact absurd rfl (n _)
    | call => cases h with | ask m h => exact .ask m (ih _ _ _ h)
    | inp => cases t; cases h; exact ih _ _ _ h
    | mux => match t with | [] | [_] => cases h | _ :: _ :: _ => exact ih _ _ _ h
    | enf | div => simp only [Rn, nat, arith] at h ⊢; split_ifs at h ⊢ <;> first | exact ih _ _ _ h | cases h
    | _ => exact ih _ _ _ h
theorem inps_rel {k k'} (h : ∀ x, Rel z (k x) (k' x)) : ∀ n a, Rel z (inps n a k) (inps n a k')
  | 0, _ => h _
  | n + 1, _ => .op nofun fun _ => inps_rel h n _
theorem chain_rel {t k k'} (h : ∀ x, Rel z (k x) (k' x)) : ∀ n i l c, Rel z (chain t n i l c k) (chain t n i l c k')
  | 0, _, _, _ => h _
  | n + 1, _, _, _ => .op nofun fun _ => chain_rel h n _ _ _
theorem squeeze_rel {t f s k k'} (h : ∀ x, Rel z (k x) (k' x)) : ∀ l a, Rel z (squeeze t f s l a k) (squeeze t f s l a k')
  | [], _ => h _
  | _ :: l, _ => .op nofun fun _ => .op nofun fun _ => squeeze_rel h l _
theorem climb_rel {t k k'} (h : ∀ x, Rel z (k x) (k' x)) : ∀ l a, Rel z (climb t l a k) (climb t l a k')
  | [], _ => h _
  | _ :: l, _ => .op nofun fun _ => .op nofun fun _ => climb_rel h l _
theorem cols_rel {n m k k'} (h : ∀ x y, Rel z (k x y) (k' x y)) : ∀ l a e, Rel z (cols n m l a e k) (cols n m l a e k')
  | [], _, _ => h ..
  | _ :: l, _, _ => inps_rel (fun _ => chain_rel (fun _ => climb_rel (fun _ => cols_rel h l _ _) _ _) _ _ _ _) _ _
theorem layer_rel {t f k k'} (h : ∀ x, Rel z (k x) (k' x)) : ∀ l v a, Rel z (layer t f l v a k) (layer t f l v a k')
  | [], _, _ => h _
  | _ :: l, _, _ => .op nofun fun _ => .op nofun fun _ => layer_rel h l _ _
theorem top_rel {t f k k'} (h : ∀ x, Rel z (k x) (k' x)) : ∀ l a, Rel z (top t f l a k) (top t f l a k')
  | [], _ => h _
  | _ :: l, _ => layer_rel (fun _ => top_rel h l _) _ _ _
theorem ties_rel {s k k'} (h : Rel z k k') : ∀ l e, Rel z (ties s l e k) (ties s l e k')
  | [], _ | _ :: _, [] => h
  | _ :: l, _ :: e => .op nofun fun _ => .op nofun fun _ => ties_rel h l e
theorem dig_rel {n w k k'} (h : ∀ x, Rel z (k x) (k' x)) : Rel z (dig n w k) (dig n w k') := .op nofun fun _ => chain_rel h _ _ _ _
theorem interp_rel : ∀ p, noPub p = true → ∀ e s, Rel z (interp (fun _ => .ret []) p e s) (interp (fun _ => z) p e s)
  | [], _, _, _ => .ret
  | i :: p, n, e, s => by
    rw [noPub, List.all_cons, Bool.and_eq_true] at n; have ih := interp_rel p n.2
    cases i <;> rw [interp, interp]
    exacts [.op (by cases ‹Ins ℕ› <;> simp_all [Ins.map]) fun _ => ih .., dig_rel fun _ => ih .., dig_rel fun _ => ih .., ih .., .op nofun fun _ => ih .., inps_rel (fun _ => ih ..) _ _, ih .., ih ..,
      chain_rel (fun _ => .op (fun _ h => by cases h) fun _ => squeeze_rel (fun _ => ih ..) _ _) _ _ _ _, cols_rel (fun _ _ => top_rel (fun _ => ties_rel (ih ..) _ _) _ _) _ _ _]
end rel
theorem has_of {c fd S x p a} (n : noPub c.body = true) (h : Rn (fun x => x.2 = F x.1) ⟨ϖ.VT, ϖ.tv, x⟩ (child c (c2 fd) [] S fun _ => .ret []) p a) : Has F ϖ r c fd S :=
  fun _ ⟨_, e⟩ => ⟨_, Rel.run (dig_rel fun _ => interp_rel _ n _ _) e _ _ h⟩
theorem chain_swap {B ϖ t k p a} : ∀ n i l c, Rn B ϖ (chain t n i l c k) p a → ∃ d, Rn B ϖ (k d) p a ∧ ∀ ϖ k p a, Rn B ϖ (k d) p a → Rn B ϖ (chain t n i l c k) p a
  | 0, _, _, c, h => ⟨c, h, fun _ _ _ _ => id⟩
  | n + 1, _, _, _, h => have ⟨_, m, h⟩ := call_inv h; have ⟨d, h, g⟩ := chain_swap n _ _ _ h; ⟨d, h, fun _ _ _ _ e => .ask m (g _ _ _ _ e)⟩
theorem txtW_can {c fd S x p a bv} (n : noPub c.body = true) (e : c.fds = [fd]) (l : S.length = c.ns) (h : Rn (fun x => x.2 = F x.1) ⟨ϖ.VT, ϖ.tv, x⟩ (child c (c2 fd) [] S fun _ => .ret []) p a)
    (z : ∀ d, Dig (fun g => g.2 = F g.1) c.rank S d → d = [ϖ.x 1, ϖ.x 2]) : Can F ϖ [] ((Top.m c).pg bv) := by
  obtain ⟨y, h⟩ := enfz h; obtain ⟨d, h, g⟩ := chain_swap _ _ _ _ h
  obtain ⟨q, v⟩ : Can F ϖ d (dig c.rank S .ret) := enf_can y ⟨[], g _ _ _ _ .ret⟩
  obtain ⟨d', w, v : OP.Runs _ (.ret (if q = [] then some d' else none)) (some d)⟩ := dig_run v
  split at v <;> cases v; cases z _ w
  obtain ⟨t, v⟩ : Can F ϖ [] (out2 1 [ϖ.x 1, ϖ.x 2] (.ret [])) := out_can
  simp only [Top.pg, fmt, e, ← l]; exact inps_can _ _ (enf_can y ⟨_, g _ _ _ _ (Rel.run (interp_rel _ n _ _) v _ _ h)⟩)
variable (ha : okA u ϖ.VT = true)
include ha
theorem bit_can {b i k t} (e : (List.getD b (i / 128) (0 : Q)).bit (i % 128) = t) (h : Can F ϖ r (k (if t then 1 else 0))) : Can F ϖ r (bitv u.bv b i k) := by
  have : OP.Runs (fun _ => True) (.ret (some [_])) (some [_]) := bitv_inv (b := b) (i := i) (k := fun t => .ret [t]) (p := []) (hb ha) .ret
  generalize q : formV ϖ.VT 0 _ = v at this; refine form_can (q ▸ ?_); rw [e] at this
  generalize (if t then (1 : Q) else 0) = w at this h; cases this; exact h
theorem bw_can {g j i k t} (l : i < 128) (e : g (128 * j + i) = t) : Can F ϖ r (k (if t then 1 else 0)) → Can F ϖ r (bitv u.bv [wrd g j] i k) :=
  bit_can ha (by rw [Nat.div_eq_of_lt l, Nat.mod_eq_of_lt l, ← e]; exact wrd_bit g j i l)
attribute [local irreducible] nat Can
theorem step_can {n i z g f c d l k} (a b t : Bool) (p x) (e : i % 32 ≠ 0 → z = wrd g (i / 32)) (ga : g (4 * i) = a) (gb : g (4 * i + 1) = b) (gt : g (4 * i + 2) = t)
    (e1 : a → hI F u p x = c) (e2 : b → hI F u p x = d) (e3 : a = b ∨ f = 1) (e4 : t → a ≠ b)
    (h : Can F ϖ r (steps u n (i + 1) (wrd g (i / 32)) ((if a then 1 else 0) + (if b then 1 else 0) + 0) p (c.1 + d.1 + (hI F u p x).1, c.2 + d.2 + (hI F u p x).2) (ch F u (if t then x :: l else l)) k)) :
    Can F ϖ r (steps u (n + 1) i z f c d (ch F u l) k) := by
  have s : ∀ {a : Bool} {q : Prop}, (a → q) → (if a then 1 else 0 : Q) = 0 ∨ q := fun {a _} h => by cases a; exacts [.inl rfl, .inr (h rfl)]
  rw [steps]
  exact fresh_can e <| bw_can ha (by omega) (ga ▸ congrArg g (by omega)) <| bw_can ha (by omega) (gb ▸ congrArg g (by omega)) <| bw_can ha (by omega) (gt ▸ congrArg g (by omega)) <| sum2_can <|
    in2_can p <| in2_can x <| hit_can <| tie_can (s e1) <| tie_can (s e2) <| nu1_can (e3.imp_left fun e => by rw [e, CharTwo.add_self_eq_zero, add_zero]) <|
    nu1_can (s fun q => by have := e4 q; cases a <;> cases b <;> simp_all) <| sum3_can <| sum3_can <| push_can h
theorem idle_can {g l k} (h : Can F ϖ r (k (ch F u l))) : ∀ n i z f c d, (∀ j ≥ 4 * i, g j = false) → (i % 32 ≠ 0 → z = wrd g (i / 32)) → Can F ϖ r (steps u n i z f c d (ch F u l) k)
  | 0, _, _, _, _, _, _, _ => h
  | n + 1, i, _, _, _, _, q, e => step_can ha false false false (0, 0) (0, 0) e (q _ (by omega)) (q _ (by omega)) (q _ (by omega)) nofun nofun (.inl rfl) nofun
    (idle_can h n _ _ _ _ _ (fun j m => q j (by omega)) fun _ => congrArg _ (by omega))
theorem steps_can {n C D o L k} (m : Mv n C D o L) (h : Can F ϖ r (k (ch F u L))) : ∀ i, ∃ g : ℕ → Bool, ∀ g', (∀ j ≥ 4 * i, g' j = g j) → ∀ z, (i % 32 ≠ 0 → z = wrd g' (i / 32)) →
    Can F ϖ r (steps u n i z 1 (ch F u C) (ch F u D) (ch F u o) k) := by
  induction m with
  | stop => exact fun i => ⟨fun _ => false, fun _ q _ e => idle_can ha h _ _ _ _ _ _ q e⟩
  | @cur n x C D o L t _ ih =>
    intro i; obtain ⟨g, w⟩ := ih h (i + 1)
    refine ⟨fun j => if j = 4 * i + 2 then t else if j < 4 * i + 2 then j = 4 * i else g j, fun g' q z e => step_can ha true false t (ch F u C) x e (by simp [q]) (by simp [q]) (by simp [q]) (fun _ => rfl) nofun (.inr rfl) (fun _ => nofun) ?_⟩
    have := w g' (fun j m => (q j (by omega)).trans ((if_neg (by omega)).trans (if_neg (by omega)))) (wrd g' (i / 32)) fun _ => congrArg _ (by omega)
    simpa only [if_true, if_false, Bool.false_eq_true, add_zero, show ch F u (x :: C) = hI F u (ch F u C) x from rfl, add_right_comm _ (ch F u D).1, add_right_comm _ (ch F u D).2, CharTwo.add_self_eq_zero, zero_add] using this
  | @oth n x C D o L t _ ih =>
    intro i; obtain ⟨g, w⟩ := ih h (i + 1)
    refine ⟨fun j => if j = 4 * i + 2 then t else if j < 4 * i + 2 then j = 4 * i + 1 else g j, fun g' q z e => step_can ha false true t (ch F u D) x e (by simp [q]) (by simp [q]) (by simp [q]) nofun (fun _ => rfl) (.inr rfl) (fun _ => nofun) ?_⟩
    have := w g' (fun j m => (q j (by omega)).trans ((if_neg (by omega)).trans (if_neg (by omega)))) (wrd g' (i / 32)) fun _ => congrArg _ (by omega)
    simpa only [if_true, if_false, Bool.false_eq_true, add_zero, show ch F u (x :: D) = hI F u (ch F u D) x from rfl, add_assoc, CharTwo.add_self_eq_zero, zero_add] using this
theorem up_can {g j k} : ∀ (l : List (Bool × Q × Q)) i a, i + l.length ≤ 128 → (∀ t (m : t < l.length), g (128 * j + (i + t)) = l[t].1) → Can F ϖ r (k (clm F u l a)) → Can F ϖ r (up u (wrd g j) l.length i a k)
  | [], _, _, _, _, h => h
  | (t, x) :: l, i, a, m, e, h => by
    rw [List.length_cons] at m; rw [List.length_cons, up]
    have := up_can (g := g) (j := j) l (i + 1) _ (by omega) (fun t m => by rw [Nat.add_assoc i, Nat.add_comm 1]; exact e (t + 1) (by simpa)) h
    exact bw_can ha (t := t) (by omega) (e 0 (by simp)) (mux_can x.1 x.2 (hsh_can (by cases t; exacts [by rw [if_pos (by decide)]; exact this, by rw [if_neg (by decide)]; exact this])))
theorem near_can {an sp a} (n : NearF F u an sp a) : ∃ β : ℕ → Bool, ∀ g j i k, i + u.spd < 128 → (∀ t ≤ u.spd, g (128 * j + (i + t)) = β t) → Can F ϖ r k → Can F ϖ r (near u an sp a (wrd g j) i k) := by
  obtain ⟨l, p, q, e, f⟩ : ∃ l, ∃ p : Bool, l.length = u.spd ∧ ((if p then 1 else 0 : Q) = 0 ∨ clm F u l a = sp) ∧ ((if p then 1 else 0 : Q) + cst 0 + 1 = 0 ∨ a = an) :=
    n.elim (fun e => ⟨.replicate u.spd default, false, by simp, .inl rfl, .inr e⟩) fun ⟨l, q, e⟩ => ⟨l, true, q, .inr e, .inl (by decide)⟩
  refine ⟨fun t => (l[t]?.map (·.1)).getD p, fun g j i k m b h => ?_⟩
  rw [near]; nth_rw 1 [← q]
  exact up_can ha l i a (by omega) (fun t m => (b t (by omega)).trans (by simp [m])) (bw_can ha (t := p) m ((b _ le_rfl).trans (by simp [← q])) (tie_can e (sum2_can (tie_can f h))))
theorem opn_can {e : Q} {rt hr sp k} (l : BitVec.toNat e < 2 ^ 64) (h : Can F ϖ r (k (anc F u e rt hr sp) sp)) : Can F ϖ r (opn u k) := by
  simp only [okA, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at ha
  refine in2_can (e, 0) <| in2_can rt <| hsh_can <| form_can <| enf_can (show Q.of _ * vw ϖ.VT u.vh e + 0 = 0 from ?_) <| enf_can rfl <| in2_can hr <| in2_can sp <| hsh_can h
  unfold vw; rw [if_neg ha.1.2, show ap _ _ e = _ from Q.apl_congr _ _ ha.2, apl_sum, Finset.sum_eq_zero, mul_zero, add_zero]
  intro i _; split_ifs with a b <;> try rfl
  exact absurd a (by rw [Q.bit, Bool.not_eq_true]; exact Nat.testBit_lt_two_pow (l.trans_le (Nat.pow_le_pow_right (by omega) (by omega))))
variable (sd : u.spd < 16)
include sd
theorem kid_can {c fd an sp k} (x a) (n : NearF F u an sp a) (v : Has F ϖ r c fd [(hI F u x a).1, (hI F u x a).2]) (h : Can F ϖ r (k x (hI F u x a))) : Can F ϖ r (kid u c fd an sp k) :=
  have ⟨β, w⟩ := near_can ha n; in2_can x <| in2_can a <| inp_can (wrd β 0) <| w β 0 0 _ (by omega) (by simp) <| hit_can (v _ h)
/-- Completeness of the merge program: two ordered lists of cells (head = last element of the chain), any ordered sublist of their union, both anchors at or under the new one -/
theorem txtM_can {α β} [LinearOrder β] {κ : α → β} (w : α → Q × Q) {e : Q} {n c fd rt hr sp a b} {C D T : List α} (l : C.length + D.length ≤ n) (sC : Fall κ C) (sD : Fall κ D) (sT : Fall κ T)
    (s : ∀ x ∈ T, x ∈ C ∨ x ∈ D) (le : BitVec.toNat e < 2 ^ 64) (na : NearF F u (anc F u e rt hr sp) sp a) (nb : NearF F u (anc F u e rt hr sp) sp b) :
    let y := hI F u (ch F u (C.map w)) a; let y' := hI F u (ch F u (D.map w)) b; let r := [y.1, y.2, y'.1, y'.2]
    Has F ϖ r c fd [y.1, y.2] → Has F ϖ r c fd [y'.1, y'.2] → hI F u (ch F u (T.reverse.map w)) (anc F u e rt hr sp) = (ϖ.x 1, ϖ.x 2) → Can F ϖ r (txtM u n c fd) := fun p q o => by
  obtain ⟨g, v⟩ := steps_can ha (k := fun o => fin u o (anc F u e rt hr sp) _) ((mv_sorted κ n C D T [] l sC sD sT s).map w) (by rw [List.append_nil]; exact fin_can o) 0
  exact opn_can ha le <| kid_can ha sd _ _ na p <| kid_can ha sd _ _ nb q <| v g (fun _ _ => rfl) _ nofun
theorem slots_can {an sp b k} {D a w : ℕ → Q × Q} {t : ℕ → Bool} (v : ∀ j, NearF F u an sp (a j)) : ∃ g, ∀ n i z s l, (i % 8 ≠ 0 → z = wrd g (i / 8)) →
    (∀ j < n, (List.getD b ((i + j) / 128) (0 : Q)).bit ((i + j) % 128) = t (i + j) ∧ (t (i + j) → hI F u (D (i + j)) (a (i + j)) = pr s (2 * j)) ∧ w (i + j) = hI F u (D (i + j)) (pr s (2 * j + 1))) →
    Can F ϖ r (k (ch F u ((((List.range' i n).filter t).map w).reverse ++ l))) → Can F ϖ r (slots u true an sp b n i z s (ch F u l) k) := by
  choose β hβ using fun j => near_can (r := r) ha (v j)
  refine ⟨fun q => β (q / 16) (q % 16), fun n => ?_⟩
  induction n with
  | zero => exact fun _ _ _ _ _ _ h => h
  | succ n ih =>
    intro i z s l e q h
    have d : ∀ a j, pr (s.drop (2 * a)) j = pr s (j + a) := fun a j => by simp only [pr, List.getD_eq_getElem?_getD, List.getElem?_drop]; congr 3 <;> omega
    have d0 : ∀ s, p2 s = pr s 0 := fun s => by simp [p2, pr, h0, cst]
    obtain ⟨q1, q2, q3⟩ := q 0 (by omega); rw [Nat.add_zero] at q1 q2 q3
    rw [slots, d0, d0, d 1]
    refine fresh_can e <| bit_can ha q1 <| in2_can (D i) <| in2_can (a i) <| hβ i _ _ _ _ (by omega) (fun _ _ => congrArg₂ β (by omega) (by omega)) <| hit_can <|
      tie_can (by revert q2; cases t i; exacts [fun _ => .inl rfl, fun q => .inr (q rfl)]) ?_
    rw [word, if_pos rfl]; refine hit_can <| push_can <| ih (i + 1) _ _ _ (fun _ => congrArg _ (by omega)) (fun j m => ?_) ?_
    · rw [show s.drop (if true then 4 else 2) = s.drop (2 * 2) from rfl, d, d, Nat.add_assoc, Nat.add_comm 1]; exact q (j + 1) (by omega)
    · rw [← q3]; rw [List.range'_succ, List.filter_cons] at h; revert h; cases t i <;> simp
/-- Completeness of the batch program: any set t of slots whose first item opens on (D, a) with a at or under the anchor; a dead slot takes a = the anchor -/
theorem txtB_can {e : Q} {c fd rt hr sp m} {D a : ℕ → Q × Q} {t : ℕ → Bool} (l : r.length = c.ns) (n : c.ns / 4 = 128 * m) (le : BitVec.toNat e < 2 ^ 64) (v : ∀ j, NearF F u (anc F u e rt hr sp) sp (a j))
    (q : ∀ j < 128 * m, t j → hI F u (D j) (a j) = pr r (2 * j)) (p : Has F ϖ r c fd r)
    (o : hI F u (ch F u (((List.range (128 * m)).filter t).map fun j => hI F u (D j) (pr r (2 * j + 1))).reverse) (anc F u e rt hr sp) = (ϖ.x 1, ϖ.x 2)) : Can F ϖ r (txtB u true c fd) := by
  obtain ⟨g, w⟩ := slots_can ha sd (r := r) (b := (List.range m).map (wrd t)) (k := fun o => fin u o (anc F u e rt hr sp) r) (D := D) (w := fun j => hI F u (D j) (pr r (2 * j + 1))) (t := t) v
  rw [txtB, if_pos rfl, n, ← l, show 128 * m / 128 = ((List.range m).map (wrd t)).length by simp]
  refine inps_can _ _ <| p _ <| opn_can ha le <| inps_can _ _ <| w _ 0 _ _ [] nofun (fun j y => ⟨?_, by simpa using q j y, by simp⟩) (by rw [List.append_nil, ← List.range_eq_range']; exact fin_can o)
  rw [Nat.zero_add, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range, wrd_bit _ _ _ (by omega), Nat.div_add_mod]
omit ha sd
/-- a tape over real BLAKE3 gives a client that meets the program's relation; u = any pads -/
theorem wit {σ tm l sf tv x v q} {P : Prog} {A : Adv σ} {s} (wf : P.wf = true) (k : Full.full P.tb tm A s v l sf = true) (S : ∀ f : Fm → Q, (∀ c, f (cst c) = cst c) → Sim f v q) (h : Can E ⟨P.view, tv, x⟩ r q) (u : ℕ → Q) :
    ∃ W, P.Rows tv x W ∧ P.rdS sf (wd W x) = r ∧ ∀ p, p % 4096 < 52 → tm p = 0 → wd W x p = u p := by
  unfold Can at h; obtain ⟨t, h⟩ := h; obtain ⟨w, a, b, c, d⟩ := Full.full_ok k S h u; obtain ⟨W, e, rfl⟩ := Full.client wf a c; exact ⟨W, e, b, d⟩
#print axioms wit
#print axioms has_of
#print axioms txtM_can
#print axioms txtB_can
end TowerProofs.SlotProgramsModel.ChainGlue
