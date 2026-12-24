import SignerRow.DeviceUnforgeability
/-! The native verifier accepts every released run on the calls of that run, and the decoder reads the signer's own witness off them. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq Leaf.instDecidableEqD TowerProofs.BlakeCipher.finK
set_option maxRecDepth 20000
namespace TowerProofs.SqueezeOracle
open PT SlotPrograms CompiledCircuits.BlakeRowVerifier TowerField
open CompiledCircuits (dg)
open LedgerRules.ChainCircuits (W4 encW decW tagCv hashT)
attribute [local irreducible] instFintypeQ fK fD
variable {α β S : Type} {c : Par} {net : UInt64} {chw : W4} {m : ℕ}
/-- n rounds of message, unread nonce, coin -/
inductive Rds : ℕ → IP (List K) Cell α → Prop
  | ret {a} : Rds 0 (.ret a)
  | rej {n} : Rds n .rej
  | msg {n l} {k : _ → _ → _} : (∀ m y, Rds n (k m y)) → Rds (n + 1) (.send l fun m => .send 0 fun _ => .coin 0 (k m))
theorem Rds.bind {n m} {p : IP (List K) Cell α} {g : α → IP _ _ β} (h : Rds n p) (k : ∀ a, Rds m (g a)) : Rds (m + n) (p.bind g) := by
  induction h with
  | ret => exact k _
  | rej => exact .rej
  | msg _ ih => exact .msg ih
theorem Rds.rnd {X n l} {π : Cell → Option X} {k : _ → X → IP (List K) Cell α} (h : ∀ m x, Rds n (k m x)) : Rds (n + 1) (.send l fun m => IP.chal π (k m)) := .msg fun m y => by cases π y; exacts [.rej, h ..]
theorem Rds.rds {π : Cell → Option Q} {l st} : ∀ n rs (s : Q), Rds n (IP.rounds π l st n rs s)
  | 0, _, _ => .ret
  | n + 1, _, _ => .rnd fun _ _ => rds n _ _
theorem rds_V {Qq} (F : Fr Q (List K) Cell) (C : PC Q Qq (List K) Cell S) : Rds (33 + F.LR) (.send 0 fun g => (F.front.bind C.tl).bind fun z => .ret (g, z)) := (show 0 + (0 + 1 + (0 + 1 + F.LR + 7 + 7 + 1 + 6 + 9)) + 1 = 33 + F.LR by omega) ▸ .msg fun g y => by
  beta_reduce; cases F.cta y; exact .rej
  exact .bind (m := 0) (.bind (m := 0 + 1) (.bind (.rds 9 ..) fun _ => .bind (.rds 6 ..) fun _ => .rnd fun _ _ => .bind (m := 0 + 1 + F.LR + 7) (.rds 7 ..) fun _ => .bind (m := 0 + 1 + F.LR) (.rds 7 ..) fun _ => .bind (m := 0 + 1) (.rds F.LR ..) fun _ => .rnd fun _ _ => .ret) fun _ => .rnd fun _ _ => .ret) fun _ => .ret
theorem acc_V {Qq e T} {F : IP (List K) Cell _} {C : PC Q Qq (List K) Cell S} {s v} {p q : PT Q Cell β} (w : p = .send v q) (h : SlotPrograms.Acc e T p (C.V F s)) :
    SlotPrograms.Acc e T p ((IP.send 0 fun g => (F.bind C.tl).bind fun z => .ret (g, z)).andThen fun a => if a.1 = e v then C.rd (s, cmb C.B (C.k + C.r) (C.dK a.1)) a.2 else .rej) := by
  subst w; obtain _ | _ | h := h
  exact .send (cast (congrArg _ (by generalize F.bind C.tl = p; induction p <;> simp only [IP.bind, IP.andThen, if_true, *])) h)
theorem acc_rd {e T b} {p : PT Q Cell β} (n : p ≠ .abort) : ∀ t x (k : (Fin t → S) → IOP (List K) Cell S α), (∀ u, k u = .rej ∨ k u = .ret b) → SlotPrograms.Acc e T p (readF 0 t x k) → Run (T · = some ·) (readF 0 t x k) [] b
  | 0, _, k, h, a => by
    rw [readF] at a ⊢; obtain u | u := h Fin.elim0 <;> rw [u] at a ⊢
    exacts [by cases a; exact (n rfl).elim, .ret]
  | t + 1, _, _, h, a => by
    rw [readF] at a ⊢; obtain _ | _ | _ | _ | ⟨o, a⟩ := a; exact (n rfl).elim
    exact .read o (acc_rd n t _ _ (fun _ => h _) a)
theorem gp_head {Qq} {F : Fr Q (List K) Cell} {C : PC Q Qq (List K) Cell S} {M : Ms C} {q} (e : F.gp M = .coin q) (y) : ∃ k, q y = .send (vec (C.k + C.r) (M.g (C.seed y))) k := by
  unfold Fr.gp at e; cases e; exact ⟨_, rfl⟩
theorem hon_ag {Qq} {F : Fr Q (List K) Cell} {C : PC Q Qq (List K) Cell S} {d} (h : F.HO C) (t : 0 < C.t) (s) {x : Fin C.n} {u}
    (e : C.key u ∧ ∀ i ≤ C.w, C.dU u i = (if i < C.w then cmb C.B C.k (F.tb d i) else cmb C.B (C.k + C.r) d.V).eval (C.pt x)) : C.Ag (s, cmb C.B (C.k + C.r) (SlotPrograms.gd (vec (C.k + C.r) ((F.hon C d).g s)))) x u := ⟨e.1, by
  rw [cmb_eq _ fun _ => gd_vec _, Fin.sum_univ_eq_sum_range (fun i => zv C.B id s i _ * C.dU u i), e.2 _ le_rfl, sum_congr rfl fun i m => congrArg _ (e.2 i (mem_range.1 m).le)]
  exact Fr.rowV h (c := ⟨[], [], [], [], [], [], 0, 0, 0, 0⟩) s 0 _ ⟨0, t⟩⟩
theorem wit_tb {Qq} {F : Fr Q (List K) Cell} {C : PC Q Qq (List K) Cell S} {d} (h : F.HO C) (v : F.Val d) {f : ℕ → ℕ → Q} (e : ∀ i < C.w, ∀ j < C.k, f i j = F.tb d i j) {i} (l : i / 2 < F.P.NW / 2) : F.wit f i = wds (fun j => bitT F.τ (d.W j)) i := by
  rw [Fr.wit, wds, wds]; generalize i / 2 = j at l ⊢
  obtain ⟨-, -, n, p, -⟩ := h.num; obtain ⟨a, b, -⟩ := h.fit; unfold Fr.L at n
  have m := Nat.mod_lt j (show 0 < F.m by omega); have w : j / F.m < F.w := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
  rw [Fr.sy, e _ (by omega) _ (by omega), Fr.tb, if_pos w.le, Fr.tU, if_neg (by omega), if_pos w, Nat.add_sub_cancel_left, Nat.div_add_mod', v.w j l]
open Polynomial in
/-- on a whole table of code words the extractor gives their coefficients -/
theorem ex_whole {Qq} {C : PC Q Qq (List K) Cell S} {T : Tab S} {w} {f : ℕ → ℕ → Q} (pt : C.pt.Injective) (mon : Mon C.B) (a : C.k + C.r ≤ C.As ∧ C.As ≤ C.n)
    (k : ∀ n : Fin C.n, ∃ u, T n = some u ∧ C.Ag w n u ∧ ∀ i < C.w, C.dU u i = (cmb C.B C.k (f i)).eval (C.pt n)) : ∀ i < C.w, ∀ j < C.k, C.ex [T] w i j = f i j := by
  have g : C.Fit T w (C.ex [T] w) := Classical.epsilon_spec ⟨f, by unfold PC.Fit; rw [@filter_true_of_mem _ _ (_) _ fun n _ => by exact k n, card_fin]; exact a.2.trans (Nat.le_add_right ..)⟩
  exact fun i u j v => sub_eq_zero.1 (cmb_inj mon _ (fun j => C.ex [T] w i j - f i j) (eq_zero_of_degree_lt_of_eval_index_eq_zero _ pt.injOn
    ((cmb_deg mon _ _).trans_le (Nat.cast_le.2 (Nat.le_of_add_le_add_right (a.1.trans g)))) fun n t => by
      obtain ⟨_, t1, -, t2⟩ := ((@mem_filter _ _ (_) _ _).1 t).2; obtain ⟨_, t3, -, t4⟩ := k n; cases t1.symm.trans t3; have := (t2 i u).symm.trans (t4 i u)
      simp only [cmb, eval_finsetSum, eval_mul, eval_C, sub_mul, sum_sub_distrib, sub_eq_zero] at this ⊢; exact this) j v)
variable (C : Log In Cell) (ω : ro.Ω)
/-- the calls of p are in C -/
def Cov (p : OP In Ent α) : Prop := ∀ e ∈ p.calls (ro.ans ω), C e.2
variable {C ω} {N : Ln}
theorem Cov.bind {p : OP In Ent α} {k : α → OP In Ent β} (h : Cov C ω (p.bind k)) : Cov C ω p ∧ Cov C ω (k (p.run (ro.ans ω))) := by
  induction p with
  | ret => exact ⟨nofun, h⟩
  | ask z _ ih => exact have h := List.forall_mem_cons.1 h; (ih _ h.2).imp_left fun x => List.forall_mem_cons.2 ⟨h.1, x⟩
theorem Cov.askL {ι} {p : ι → In} : ∀ l, Cov C ω (askL p l) → ∀ i ∈ l, C (p i, SQ.cell ω (p i))
  | [], _ => nofun
  | _ :: l, h => have h := List.forall_mem_cons.1 h; List.forall_mem_cons.2 ⟨h.1, askL l (Cov.bind h.2).1⟩
theorem Cov.srch {z b} : ∀ n i, Cov C ω (srch z b n i) → ∃ j, C (z j, (srch z b n i).run (ro.ans ω))
  | 0, i, h => ⟨i, h _ (.head _)⟩
  | n + 1, i, h => by
    have g := h.bind; rw [SqueezeOracle.srch, run_bnd]; split; exact ⟨i, g.1 _ (.head _)⟩
    exact srch n _ (if_neg ‹_› ▸ g.2 :)
theorem is_stp {z} (l : z < 256) (n d w) : Is (pnt 1 z n d w) (tg 1 z 0) := is_step (.inl rfl) l (by rw [(pnt_tag (by omega) ..).1]; unfold tg; omega)
theorem nx {L u y z} (t : N.Tx C L u) (m : C (u, y)) (a : N.sc L.length = tg 1 z 0) (b : N.sc (L.length + 1) = tg 1 (z + 1) 0) (l : z + 1 < 256) (n w) : N.Tx C ((u, y) :: L) (pnt 1 (z + 1) n y.1.1 w) :=
  .more t m (b ▸ is_stp l ..) (by rw [a, part, (is_stp l ..).1, kd_tg (by omega), kd_tg (by omega), if_pos (by omega)]; rfl)
def bw (l : List K) (i : ℕ) : Out := (dg l (8 * i), dg l (8 * i + 4))
theorem Cov.absorb {l b} (s : ∀ j < c.nr, N.sc j = tg 1 j 0) (nr : c.nr < 256) : ∀ r i u y L, Cov C ω (absorb l b r i (L.length + 1) y.1.1) → L.length + 1 + r < c.nr → N.Tx C L u → C (u, y) →
    ∃ v M, N.Tx C (M ++ (u, y) :: L) v ∧ C (v, (absorb l b r i (L.length + 1) y.1.1).run (ro.ans ω)) ∧ M.length = r ∧ ((v :: M.map (·.1)).reverse.map fun z => (kd (cl z), z.2.2)) = (List.range' i (r + 1)).map fun j => (1, bw l j)
  | 0, i, u, y, L, h, n, t, m => have ⟨j, x⟩ := h.srch; ⟨_, [], nx t m (s _ (by omega)) (s _ n) (by omega) .., x, rfl, congrArg (fun k => [(k, _)]) ((congrArg kd (is_stp (by omega) ..).1).trans (kd_tg (by omega)))⟩
  | r + 1, i, u, y, L, h, n, t, m => by
    obtain ⟨v, M, a, b, e, d⟩ := absorb s nr r (i + 1) _ _ ((u, y) :: L) h.bind.2 (by rw [List.length_cons]; omega) (nx t m (s _ (by omega)) (s _ (by omega)) (by omega) ..) (h.bind.1 _ (.head _))
    refine ⟨v, M ++ [_], (List.append_assoc M [_] _).symm ▸ a, run_bnd .. ▸ b, by simp [e], ?_⟩
    rw [List.map_append, ← List.cons_append, List.reverse_append, List.map_append, d, List.range'_succ (s := i)]
    exact congrArg (fun k => (k, _) :: _) ((congrArg kd (is_stp (by omega) ..).1).trans (kd_tg (by omega)))
theorem Cov.lev {D h} {s : ℕ → List K} (o : c.ok = true) (p : ∀ i < c.s.t * 2 ^ c.s.d, Pa C (rt i 0) (s i) (h i)) : ∀ k ≤ c.s.d, Cov C ω (lev c D h k) → ∀ i < c.s.t * 2 ^ c.s.d, Pa C (rt i k) (s i) ((lev c D h k).run (ro.ans ω) (i / 2 ^ k))
  | 0, _, _, i, l => by rw [pow_zero, Nat.div_one]; exact p i l
  | k + 1, u, v, i, l => by
    have ih := lev o p k (by omega) v.bind.1 i l; have n := Par.N o; have d := (Par.el o).1
    have j : i / 2 ^ (k + 1) ∈ List.range (c.s.t * 2 ^ (c.s.d - (k + 1))) := List.mem_range.2 ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (by rwa [mul_assoc, ← pow_add, Nat.sub_add_cancel u]))
    have x := (askN_eq .. ▸ v.bind.2.bind.1).askL _ _ j
    rw [SqueezeOracle.lev, run_bnd, run_bnd, OP.run, askN_eq, (askL_ok ω _ _).1 _ j]
    generalize (SqueezeOracle.lev c D h k).run (ro.ans ω) = g at ih x ⊢
    have e : i / 2 ^ (k + 1) = i / 2 ^ k / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
    have a := Nat.div_le_self i (2 ^ k)
    have y : ∀ w, Is (pnt 3 (k + 1) (i / 2 ^ (k + 1)) D w) (tg 3 (k + 1) (i / 2 ^ (k + 1))) := fun w => by
      have := pnt_tag (k := 3) (by omega) (k + 1) (i / 2 ^ (k + 1)) D w; rw [kind] at this; simp only [Is, cl, this.2]; rw [this.1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; simp
    obtain ⟨t, r, z, q⟩ : ∃ t r, rt i k = t :: r ∧ t.1 ≠ tg 3 (k + 1) (i / 2 ^ (k + 1)) ∧ t.1 % 2 = i / 2 ^ k % 2 := by cases k <;> exact ⟨_, _, rfl, by simp only [tg, pow_zero, Nat.div_one] at *; omega⟩
    rw [rt]; rw [z] at ih ⊢
    refine .next (t := (_, false)) (y _) q.1 x (cast (congrArg _ ?_) ih)
    rw [part, (y _).1, kd_tg (by omega), if_neg (by omega), q.2, e]; split <;> exact congrArg g (by omega)
/-- a message in whole blocks -/
noncomputable def pe (v : List Q) : List K := (List.range' 0 (nb (2 * v.length))).flatMap fun j => ol (bw (enc v) j)
theorem pe_at (v j) : (pe v).getD j 0 = (enc v).getD j 0 := by
  have e : j % 8 < 8 := Nat.mod_lt _ (by omega)
  rw [pe, ← Nat.div_add_mod j 8, List.getD_eq_getElem?_getD, CompiledCircuits.BlakeRowVerifier.flat e _ _ fun _ _ => rfl]
  by_cases l : j / 8 < nb (2 * v.length)
  · rw [List.getElem?_range' l, zero_add, one_mul]; generalize j % 8 = i at e; interval_cases i <;> rfl
  · rw [List.getElem?_eq_none (by simpa using l), List.getD_eq_default _ _ (by rw [enc_len]; unfold nb at l; omega)]; rfl
theorem walk {T : Tab (List K)} {x h r γ n} {f : α → IOP _ _ _ γ} (s : ∀ j < c.nr, N.sc j = tg 1 j 0) (nr : c.nr < 256) (nc : N.nc = c.nc) {P : IP (List K) Cell α} (a : Rds n P) : ∀ {p : PT Q Cell β} {l H u y L}, Trn p l → SlotPrograms.Acc pe T p (P.andThen f) →
    H.length % 2 = 0 → Cov C ω (plO (coB c x h) p H y) → (plO (coB c x h) p H y).run (ro.ans ω) ≠ none → N.Tx C L u → C (u, y) → L.length = c.nc + nbs (H.map enc) → Sc N (L.length + 1) (l.map (nb <| 2 * ·, true) ++ r) →
    L.length + (l.map (nb <| 2 * ·)).sum < c.nr → (∀ n ∈ l, 0 < n) →
    ∃ e U M q b p', e :: U = M ++ (u, y) :: L ∧ N.Tx C U e.1 ∧ C e ∧ N.past (e :: U) = N.past ((u, y) :: L) ++ fl q ∧ q.length = n ∧ SlotPrograms.run P q = some (b, []) ∧ p' ≠ (.abort : PT Q Cell β) ∧ SlotPrograms.Acc pe T p' (f b) := by
  induction a with
  | ret => exact fun _ g _ _ n t m _ _ _ _ => ⟨_, _, [], [], _, _, rfl, t, m, by simp [fl], rfl, rfl, by rintro rfl; exact n rfl, g⟩
  | rej => rintro _ _ _ _ _ _ _ ⟨⟩ _ _ n; exact (n rfl).elim
  | msg _ ih =>
    rintro _ _ H u y L (_ | _ | @⟨m, k, l, t⟩) g a v n; exact (n rfl).elim; · obtain _ | _ | ⟨⟨⟩⟩ := g
    obtain _ | _ | ⟨_ | _ | ⟨_ | _ | _ | g⟩⟩ := g
    intro a1 a2 a3 a4 a5 a6; have := a6 _ (.head _)
    rw [plO, (co_msg x h a ..).1, OP.bind, plO, (co_msg x h a ..).2, add_assoc, ← a3, add_comm 1] at v n; rw [run_bnd] at n; rw [List.map_cons, List.sum_cons] at a5
    have z : nb (2 * m.length) - 1 + 1 = nb (2 * m.length) := by unfold nb; omega
    obtain ⟨w, M, b1, b2, b3, b4⟩ := v.bind.1.absorb s nr _ _ u y L (by omega) a1 a2
    have ln : (M ++ (u, y) :: L).length = L.length + nb (2 * m.length) := by simp; omega
    obtain ⟨e, U, M', q, b, p', c1, c2, c3, c4, c5⟩ := ih _ _ (t _) (g _) (by simp; omega) v.bind.2 n b1 b2 (by simp [ln, a3, nbs, enc_len, show nb 0 = 0 from rfl, add_assoc]) (by rw [ln, add_right_comm]; exact a4.tl) (by omega) fun n m => a6 n (.tail _ m)
    refine ⟨e, U, M' ++ _ :: M, (_, _) :: q, b, p', c1.trans (List.append_assoc M' (_ :: M) _).symm, c2, c3, ?_, c5.imp_left (congrArg (· + 1))⟩
    rw [c4, ← List.cons_append, Sc.fin (L := (u, y) :: L) a4 (by omega) (by simp; omega), if_neg (by simp; omega), show List.flatMap w8 _ = pe m by have := congrArg (List.flatMap fun x : ℕ × Out => ol x.2) b4; rwa [z, List.flatMap_map, List.flatMap_map] at this, fl, fl, List.flatMap_cons, List.append_assoc, List.append_assoc]; rfl
theorem dg_flat : ∀ (l : List Leaf.Dg) j, dg (l.flatMap (·.l)) (4 * j) = l.getD j Leaf.Z
  | [], _ | _ :: _, 0 => rfl
  | _ :: l, j + 1 => dg_flat l j
attribute [local irreducible] Par.fr nb in
theorem front {T : Tab (List K)} {S : ℕ → List K} {x h γ n f g} {F : Cell → α → IOP _ _ _ γ} {P : IP (List K) Cell α} {q : Cell → PT Q Cell β} (o : c.ok = true) (d0 : 0 < c.s.d) (y : (c.at f).lay = true) (a : Rds n P) (sh : ∀ y, Trn (q y) (c.fr.map (·.1)))
    (A : ∀ y, SlotPrograms.Acc pe T (q y) (P.andThen (F y))) (p : ∀ i : Cl c, Pa C (rt i 0) (S i) (h i)) : let G := (coB c x h [] default).bind (plO (coB c x h) (.coin q) []); let N := (c.at f).ln g; Cov C ω G → G.run (ro.ans ω) ≠ none →
    ∃ e U y l b p', let r := N.rs (e.1 :: U.map (·.1)); (N.Tx C U e.1 ∧ C e ∧ N.past (e :: U) = .inr y :: fl l ∧ l.length = n ∧ SlotPrograms.run P l = some (b, []) ∧ p' ≠ (.abort : PT Q Cell β) ∧ SlotPrograms.Acc pe T p' (F y b)) ∧
      Ln.stm r = ol (bw x 0) ∧ ∀ i : Cl c, N.Opn C r i (S i) := by
  intro G N v n
  have sf : (c.at f).sf = c.sf := by unfold Par.sf Par.fr; rfl
  have y := (of_decide_eq_true y).1; rw [Par.nr, sf] at y; have el := (Par.el o).1; have nn := Par.N o
  have s : ∀ j < c.nr, N.sc j = tg 1 j 0 := fun j l => if_pos (by rwa [Par.nr, sf, Nat.mod_eq_of_lt y])
  have nr : c.nr = 1 + c.nc + ((c.fr.map (·.1)).map (nb <| 2 * ·)).sum := by rw [Par.nr, Par.sf, List.map_map, List.map_map]; rfl
  have nc : c.nc = (c.s.t + 1) / 2 ∧ N.nc = c.nc := ⟨rfl, rfl⟩
  obtain ⟨v3, v4⟩ := v.bind; have w0 := v3.bind; have w1 := w0.2.bind
  obtain ⟨w, M, b1, b2, b3, b4⟩ := w1.2.absorb s y _ _ _ _ [] (by simp; omega) (.start (s 0 (by omega) ▸ is_stp (by omega) ..) rfl) (w0.1 _ (.head _))
  have S : Sc N 1 ((c.nc, true) :: (c.sf ++ (f.1 - g, false) :: (c.at f).sj)) := sf ▸ Sc.tl (i := 0) (x := (1, false)) fun _ _ => rfl
  rw [run_bnd] at n; rw [plO, show coB c x h [] default = OP.bind _ _ from rfl, run_bnd, run_bnd] at v4 n
  obtain ⟨e, U, M', l, b, p', c1, c2, c3, c4, c5⟩ := walk (H := []) (r := (f.1 - g, false) :: (c.at f).sj) s y rfl a (sh _) (A _) rfl v4 n b1 b2
    (by simp [nbs]; omega) (by rw [List.map_map, List.length_append, List.length_singleton, show M.length + 1 + 1 = 1 + c.nc by omega]; exact S.tl) (by simp only [List.length_append, List.length_singleton]; omega) (List.forall_mem_map.2 fun n m => ((fr_le o).1 n m).1.1)
  refine ⟨e, U, _, l, b, p', ⟨c2, c3, by rw [c4, ← List.cons_append, Sc.fin (L := [_]) S (by omega) (by simp; omega), if_pos (by simp; omega), Ln.past0 _ (by simp; omega)]; rfl, c5⟩, ?_⟩
  rw [← List.map_cons (f := Prod.fst), c1, Ln.rs, List.map_append, List.reverse_append, List.take_left' (by simp; omega), ← List.cons_append, List.map_append, List.reverse_append]
  refine ⟨rfl, fun ⟨i, l⟩ => ?_⟩
  have P := w1.1.lev o (fun i l => by rw [dif_pos l]; exact p ⟨i, l⟩) _ le_rfl i l
  have j : i / 2 ^ c.s.d < c.s.t := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 l
  have g := congrArg (·[i / 2 ^ c.s.d / 2]?) b4
  simp only [List.getElem?_map, List.getElem?_range' (show i / 2 ^ c.s.d / 2 < c.nc - 1 + 1 by omega), Option.map_some, Option.map_eq_some_iff, Prod.mk.injEq] at g
  obtain ⟨u, g, g1, g2⟩ := g
  have k3 := kd_tg (k := 3) (n := c.s.d) (i := i / 2 ^ c.s.d) (by omega)
  refine ⟨u, (congrArg (_[·]?) (add_comm ..)).trans g, (tg 3 c.s.d (i / 2 ^ c.s.d), false), by show (rt i c.s.d).head? = _; cases h : c.s.d; omega; rfl, fun x => by rw [← x, k3] at g1; omega, cast (congrArg _ ?_) P⟩
  rw [part, g1, k3, if_neg (by omega), g2, bw, ← List.flatMap_map, show tg 3 _ _ % 2 = i / 2 ^ c.s.d % 2 by unfold tg; omega]
  refine .trans ?_ (show dg _ (4 * (i / 2 ^ c.s.d)) = _ by split <;> exact congrArg _ (by omega))
  rw [dg_flat]; simp [j]
theorem vn_run {Qq O y l a} {R : Row Q Qq (List K) Cell S} {b : R.C.O} (n : l.length = 33 + R.F.LR) (e : SlotPrograms.run (.send 0 fun g => (R.F.front.bind R.C.tl).bind fun z => .ret (g, z)) l = some (a, []))
    (h : Run O (R.C.rd (R.C.seed y, cmb R.C.B (R.C.k + R.C.r) (R.C.dK a.1)) a.2) [] b) (u) : Run O { R with dA := u }.VN (.inr y :: fl l) b := by
  refine .coin ?_; rw [← n, ← List.append_nil (fl l)]; refine Run_seq _ _ ?_; rw [e]; exact h
theorem row_at (f g x) : eQ.row (c.at f) g x = { eQ.row c 0 x with dA := eQ.dA (c.at f) g } := rfl
theorem fm_V {f g} (l : f.1 ≤ g) (x) : (fmB c net chw m (f, g)).V x = { eQ.row c 0 x with dA := eQ.dA (c.at f) g }.VN := if_neg l.not_gt
attribute [local irreducible] Fr.gp Fr.colH Fr.hon Fr.mask Fr.front Fr.wit PC.ex wds blk coB plO SlotPrograms.run Ln.rs Ln.past seq in
theorem Dev.acc {Key Tk Rq M} {d : Dev c Key Tk Rq M} (K : d.OK) (co : d.co = coB c) {f g} (y : (c.at f).lay = true) (gl : f.1 ≤ g) (ω a r k) {w : Leaf.Dg} (hu : d.u (d.F a) r = w.l) : let p := d.sgn.run a r k; let R := fmB c net chw m (f, g)
    (p.run (ro.ans ω)).1 ≠ none → ∃ e z, R.Acc (ro.log ω p ∅) e z ∧ Ln.stm (R.rs e z) = (d.lab r).l ++ w.l ∧
      (c.s.As ≤ c.s.t * 2 ^ c.s.d → ∀ D, ro.log ω p ∅ ⊆ D → ¬ sig.Col (· ∈ D) → ∀ i < c.P.NW, R.dec D e z i = d.y a r i) := by
  intro p R n
  obtain ⟨o, z, -⟩ := K.num; have hz := of_decide_eq_true z; have N := Par.N o
  have v : Cov (· ∈ ro.log ω p ∅) ω p := ro.calls_log ω p ∅
  generalize ro.log ω p ∅ = D at v ⊢
  have e : ∀ {ι : Type} [Fintype ι] (p : ι → In), (askL p univ.toList).run (ro.ans ω) = fun i => ω (p i) := fun p => funext fun i => (askL_ok ω p _).1 i (by simp)
  replace v := v.bind.2; rw [show p = _ from Sgn.run.eq_1 .., run_bnd] at n; generalize OP.run _ (askL (d.sgn.mp r k) _) = G at v n
  have v1 := v.bind; have v2 := v1.2.bind; have v3 := v2.2.bind.1
  rw [run_bnd, run_bnd] at n; rw [show d.sgn.pub _ _ _ _ = OP.bind _ _ from rfl, run_bnd, OP.run] at n; rw [co, e, e, Dev.tree] at n v3; rw [e] at v2
  let S := fun n => let l := d.col a r (d.dec G) n; (d.lab r).l ++ ol (blk l 0) ++ ol (blk l 4)
  have dk : ∀ m, eQ.dK (pe m) = SlotPrograms.gd m := fun m => funext fun i => (congr (congrArg (fun a b => eQ.k (a, b)) (pe_at m _)) (pe_at m _)).trans (dK_enc m i)
  let C := CC c (d.x (d.F a) r); let F := FF c (d.x (d.F a) r); let H := d.hd a r (d.dec G)
  have cl : ∀ j : Fin C.n, C.key (S j) ∧ ∀ i ≤ C.w, C.dU (S j) i = (if i < C.w then cmb C.B C.k (F.tb H i) else cmb C.B (C.k + C.r) H.V).eval (C.pt j) := fun j =>
    ⟨fun i l => by interval_cases i <;> rfl, fun i (l : i ≤ c.s.w + 2) => (dU_col _ _ i (by omega)).trans (by unfold Dev.col Fr.colH; exact gd_vec _ (Nat.lt_succ_of_le l))⟩
  have A := Fr.complete (ho o z _) (Fr.val (ho o z _) (holds o z _ (Dev.rel' K a r)) (d.dec G)) (enc := pe) (fun m => ⟨dk m, dk m⟩)
    (u := fun n => if n < c.s.t * 2 ^ c.s.d then some (S n) else none) fun j => ⟨_, if_pos j.2, cl j⟩
  obtain ⟨q, eq, sh⟩ := gp_trn (d.x (d.F a) r) ((FF c _).hon (CC c _) (d.hd a r (d.dec G)))
  choose q' hq using gp_head eq
  rw [eq] at n v3; rw [← Dev.hd, eq] at A; obtain _ | _ | _ | A := A
  obtain ⟨e, U, u, l, b', p', ⟨c2, c3, c4, c6, c7, c8, c9⟩, st, op⟩ := front (S := S) (g := g) o (by omega) y (rds_V ..) sh (fun y => acc_V (hq y) (A y)) (fun i => by
    have a : ∀ b < 2, ∀ v w, Is (colP b i v w) (tg 2 b i) := fun b u v w => by simpa only [Nat.mod_eq_of_lt (show i.1 < 2 ^ 32 by omega)] using (colP_is u i v w).2
    refine .next (t := (_, true)) (a 1 one_lt_two ..) (by simp only [tg]; omega) (v2.1.askL _ i (by simp)) (cast (congrArg _ ?_) (Pa.first (t := (_, true)) (a 0 two_pos ..) (v1.1.askL _ i (by simp))))
    rw [part, (a 1 one_lt_two ..).1, kd_tg (by omega), kd_tg (by omega), if_pos (by omega)]; rfl) v3 n
  have hb : b'.1 = pe (vec (C.k + C.r) ((F.hon C H).g (C.seed u))) := by_contra fun x => by rw [if_neg x] at c9; cases c9; exact c8 rfl
  rw [if_pos hb] at c9
  generalize eb : (C.seed u, cmb C.B (C.k + C.r) (C.dK b'.1)) = b
  have c5 := acc_rd (b := b) c8 _ _ _ (fun _ => by split; exacts [.inr (congrArg _ eb), .inl rfl]) c9
  replace st : Ln.stm (R.rs e (U, b)) = d.x (d.F a) r := st.trans (by rw [Dev.x, hu]; rfl)
  refine ⟨e, (U, b), ⟨c2, c3, ?_⟩, hu ▸ st, fun an D' sb nc i l => ?_⟩
  swap
  · obtain ⟨⟨pk, el⟩, As, -⟩ := Par.el o; have h := ho o z (d.x (d.F a) r)
    have ev : c.P.NW % 2 = 0 := by simp only [Prog.ok, Bool.and_eq_true, decide_eq_true_eq] at pk; exact pk.1.1
    have x := ex_whole (C := C) (T := R.N.fmt.tab (· ∈ D') (d.x (d.F a) r) 0 (R.rs e (U, b))) (w := b) (f := F.tb H) h.pt h.mon ⟨show c.s.K0 + c.s.r ≤ c.s.As by omega, an⟩ fun n =>
      ⟨S n, (R.N.fmt.tab_iff nc).2 (R.N.fmt.opens_mono (fun _ m => sb m) (op n)), by rw [← eb, hb, show C.dK _ = _ from dk _]; exact hon_ag h (show 0 < c.s.t by omega) _ (cl n), fun i l => ((cl n).2 i l.le).trans (by rw [if_pos l])⟩
    rw [Fm.dec, st]; generalize R.N.fmt.tab _ _ _ _ = T at x ⊢
    have w := wit_tb h (Fr.val h (holds o z _ (Dev.rel' K a r)) (d.dec G)) x (show i / 2 < c.P.NW / 2 by omega)
    exact w.trans (by unfold Fr.mask; exact congrFun (wds_sym (d.y a r)) i)
  rw [st, fm_V gl, show R.N.past _ = _ from c4]
  subst eb
  exact vn_run c6 c7 (c5.imp fun i u x => by obtain ⟨l, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 x; exact op ⟨i, l⟩) _
attribute [local irreducible] hashT in
/-- RELEASED => ACCEPTED: on the calls of the run there is a record of the riding form (Ver's format in any file f) on (f, u) -/
theorem released (t : okD c net chw m = true) {f g} (y : (c.at f).lay = true) (gl : f.1 ≤ g) (ω a r k) : let p := (signerB c net chw m).sgn.run a r k; let R := fmB c net chw m (f, g)
    (p.run (ro.ans ω)).1 ≠ none → ∃ e z, R.Acc (ro.log ω p ∅) e z ∧ Ln.stm (R.rs e z) = (encW r.f).l ++ (encW (hashT net chw 202 [r.al, hashT net chw 201 [decW a.1, decW a.2]])).l :=
  fun n => (Dev.acc (signerB_ok t) rfl y gl ω a r k rfl n).imp fun _ => .imp fun _ x => ⟨x.1, x.2.1⟩
attribute [local irreducible] hashT in
/-- The decoder returns the signer's own secret and blinder, from any log without a collision that holds the run. -/
theorem released_own (t : okD c net chw m = true) (an : c.s.As ≤ c.s.t * 2 ^ c.s.d) {f g} (y : (c.at f).lay = true) (gl : f.1 ≤ g) (ω a r k) : let p := (signerB c net chw m).sgn.run a r k; let R := fmB c net chw m (f, g)
    (p.run (ro.ans ω)).1 ≠ none → ∃ e z, R.Acc (ro.log ω p ∅) e z ∧ Ln.stm (R.rs e z) = (encW r.f).l ++ (encW (hashT net chw 202 [r.al, hashT net chw 201 [decW a.1, decW a.2]])).l ∧
      ∀ D, ro.log ω p ∅ ⊆ D → ¬ sig.Col (· ∈ D) → let w := R.dec D e z; lane w 0 m = decW a.1 ∧ lane w 0 (m + 8) = decW a.2 ∧ lane w 32 m = r.al := by
  intro p R n; obtain ⟨e, z, x, s, d⟩ := Dev.acc (signerB_ok t) rfl y gl ω a r k rfl n
  refine ⟨e, z, x, s, fun D sb nc => ?_⟩; intro w
  have fl : c.P.fullB m (tagCv net chw 201) (tagCv net chw 202) = true := by unfold okD at t; simp only [Bool.and_eq_true] at t; exact t.2.2
  have nw : m + 16 ≤ c.P.NW := by simp only [Prog.fullB, Bool.and_eq_true, decide_eq_true_eq] at fl; exact fl.1.1.1.2.2.1
  have tr := Prog.traceB_in fl (decW a.1) (decW a.2) r.al
  have ln : ∀ j, ∀ o ≤ m + 8, lane w j o = lane ((signerB c net chw m).y a r) j o := fun j o s => by
    have : ∀ i < 8, w (o + i) = (signerB c net chw m).y a r (o + i) := fun i s => d an D sb nc _ (by omega)
    simp (disch := omega) only [lane, this]
  exact ⟨(ln _ _ (by omega)).trans tr.1.1, (ln _ _ le_rfl).trans tr.1.2, (ln _ _ (by omega)).trans tr.2.1⟩
#print axioms released
#print axioms released_own
end TowerProofs.SqueezeOracle
