import RowVerifier.RowChallengeLemmas
import RowVerifier.IopAcceptance
/-! Round-by-round knowledge soundness of one row under R. -/
open Finset Classical
namespace TowerProofs.SlotPrograms
open IP
variable {K Qq Msg Cell S α β C : Type}
/-- all messages before a coin are read from one (message, cell) pair; the coin reads its cell and drops the pair -/
def run : IP Msg Cell α → List (Msg × Cell) → Option (α × List (Msg × Cell))
  | .ret a, l => some (a, l)
  | .send _ k, x :: l => run (k x.1) (x :: l)
  | .coin _ k, x :: l => run (k x.2) l
  | _, _ => none
theorem run_bind (p : IP Msg Cell α) (f : α → IP Msg Cell β) (l) : run (p.bind f) l = (run p l).bind fun a => run (f a.1) a.2 := by
  induction p generalizing l <;> cases l <;> simp [IP.bind, run, *]
variable {l : List (Msg × Cell)} {i : ℕ} {x : Msg × Cell}
theorem bind_ok {p : IP Msg Cell α} {f : α → IP Msg Cell β} {a o} (h : run p l = some (a, o)) : run (p.bind f) l = run (f a) o := by rw [run_bind, h]; rfl
theorem run_ret (a : α) (l : List (Msg × Cell)) : run (.ret a) l = some (a, l) := by rw [run]
theorem run_chk {p : Prop} [Decidable p] {k : IP Msg Cell α} (h : p) : run (check p k) l = run k l := by rw [check, if_pos h]
theorem dropc (h : l[i]? = some x) : l.drop i = x :: l.drop (i + 1) := by obtain ⟨u, rfl⟩ := List.getElem?_eq_some_iff.1 h; exact List.drop_eq_getElem_cons u
theorem run_send (h : l[i]? = some x) (n) (k : Msg → IP Msg Cell α) : run (.send n k) (l.drop i) = run (k x.1) (l.drop i) := by rw [dropc h]; rfl
theorem run_chal (h : l[i]? = some x) {π : Cell → Option C} {c} (e : π x.2 = some c) (k : C → IP Msg Cell α) : run (chal π k) (l.drop i) = run (k c) (l.drop (i + 1)) := by rw [dropc h]; simp only [chal, run, e]
theorem run_rounds {π : Cell → Option K} {co : Cell → K} (d : Msg → ℕ → K) (st : List K → K → (ℕ → K) → K → K) (len) : ∀ n i rs s, i + n ≤ l.length → (∀ j x, i ≤ j → j < i + n → l[j]? = some x → π x.2 = some (co x.2)) →
    let o := ((l.map fun x => (d x.1, co x.2)).drop i).take n; run (rounds π len (fun a b m => st a b (d m)) n rs s) (l.drop i) = some ((rs ++ o.map (·.2), runR st rs s o), l.drop (i + n))
  | 0, _, _, _, _, _ => by simp [rounds, run, runR]
  | n + 1, i, rs, s, u, h => by
    have e : l[i]? = some l[i] := List.getElem?_eq_getElem (by omega)
    dsimp only; rw [rounds, run_send e, run_chal e (h i _ le_rfl (by omega) e), run_rounds d st len n _ _ _ (by omega) fun j x a b => h j x (by omega) (by omega), ← List.map_drop, ← List.map_drop, dropc e]
    simp only [List.map_cons, List.take_succ_cons, runR, List.append_assoc, List.singleton_append, add_assoc, add_comm 1]
theorem run_rnd {π : Cell → Option K} {co : Cell → K} (d : Msg → ℕ → K) {st' st} (e : st' = fun a b m => st a b (d m)) (len n i s) (u : i + n ≤ l.length) (h : ∀ j x, i ≤ j → j < i + n → l[j]? = some x → π x.2 = some (co x.2)) :
    run (rounds π len st' n [] s) (l.drop i) = some (((((l.map fun x => (d x.1, co x.2)).drop i).take n).map (·.2), runR st [] s (((l.map fun x => (d x.1, co x.2)).drop i).take n)), l.drop (i + n)) := e ▸ run_rounds d st len n i [] s u h
theorem runR_app (st : List K → K → (ℕ → K) → K → K) (y) : ∀ (o : List (Rv K)) rs s, runR st rs s (o ++ [y]) = st (rs ++ o.map (·.2)) (runR st rs s o) y.1 y.2
  | [], _, _ => by simp [runR]
  | _ :: o, _, _ => by simp [runR, runR_app st y o]
theorem seq_add : ∀ a b (k : _ → IOP Msg Cell S α), seq (a + b) k = seq a fun l => seq b fun o => k (l ++ o)
  | 0, _, _ => by simp [seq]
  | a + 1, b, k => by simp only [Nat.add_right_comm a 1 b, seq, seq_add a, List.cons_append]
theorem Run_seq {O a r} : ∀ (l : List (Msg × Cell)) (k : _ → IOP Msg Cell S α), SqueezeOracle.Run O (k l) r a → SqueezeOracle.Run O (seq l.length k) (l.flatMap (fun x => [.inl x.1, .inr x.2]) ++ r) a
  | [], _, h => h
  | x :: l, k, h => .send (.coin (Run_seq l (fun l => k (x :: l)) h))
theorem Run_readF {O a r} : ∀ t x (k : (Fin t → S) → IOP Msg Cell S α) u, (∀ j, O (x j) (u j)) → SqueezeOracle.Run O (k u) r a → SqueezeOracle.Run O (readF 0 t x k) r a
  | 0, _, k, u, _, h => by rwa [Subsingleton.elim u Fin.elim0] at h
  | t + 1, x, k, u, o, h => .read (o 0) (Run_readF t _ _ (Fin.tail u) (fun j => o j.succ) (by rwa [Fin.cons_self_tail]))
variable [Fintype Cell] {ε : ℝ} {Φ : List (Tab S) → β → Prop} {T}
theorem coin_mono {P Q : Cell → Prop} (h : ∀ c, P c → Q c) (s : (#{c | ¬ P c} : ℝ) ≤ ε * Fintype.card Cell) : (#{c | ¬ Q c} : ℝ) ≤ ε * Fintype.card Cell :=
  le_trans (Nat.cast_le.mpr (card_le_card fun c m => mem_filter.2 ⟨mem_univ _, mt (h c) (mem_filter.1 m).2⟩)) s
theorem readF_inv {j} : ∀ t x (k : (Fin t → S) → IOP Msg Cell S β), IOP.Safe ε Φ (readF j t x k) T → ∀ c, (∀ i, (T[j]?.bind fun u => u (x i)) = some (c i)) → IOP.Safe ε Φ (k c) T
  | 0, _, _, h, c, _ => by rwa [Subsingleton.elim c Fin.elim0]
  | t + 1, _, _, h, c, a => by have := readF_inv t _ _ (h _ (a 0)) (Fin.tail c) fun i => a i.succ; rwa [Fin.cons_self_tail] at this
variable (e0 : 0 ≤ ε)
include e0
theorem seq_all : ∀ n (k : _ → IOP Msg Cell S β), (∀ l, l.length = n → (k l).Safe ε Φ T) → (seq n k).Safe ε Φ T
  | 0, _, h => h _ rfl
  | n + 1, k, h => fun m => coin_mono (P := fun _ => True) (fun c _ => seq_all n _ fun l e => h _ (congrArg (· + 1) e)) (by simp; positivity)
theorem seq_safe {φ : α → Prop} {p : IP Msg Cell α} (s : Safe ε φ p) : ∀ n (k : _ → IOP Msg Cell S β), (∀ l, l.length = n → (∀ a ∈ run p l, φ a.1) → (k l).Safe ε Φ T) → (seq n k).Safe ε Φ T := by
  induction p with
  | ret a => exact fun n k h => seq_all e0 n k fun l e => h l e (by cases l <;> rintro _ ⟨⟩ <;> exact s)
  | rej => exact fun n k h => seq_all e0 n k fun l e => h l e (by cases l <;> rintro _ ⟨⟩)
  | send _ p ih =>
    rintro (_ | n) k h; exact h _ rfl (by rintro _ ⟨⟩)
    intro m
    have := ih m (s m) (n + 1) (fun l => if l.head?.map (·.1) = some m then k l else .rej) (fun l e a => by
      split; swap; trivial
      next z => cases l; cases z; cases z; exact h _ e a) m
    simpa using this
  | coin _ p ih =>
    rintro (_ | n) k h; exact h _ rfl (by rintro _ ⟨⟩)
    exact fun m => coin_mono (fun c x => ih c x n _ fun l e a => h _ (congrArg (· + 1) e) a) s
omit e0 [Fintype Cell]
variable [Field K]
namespace Row
variable {R : Row K Qq Msg Cell S}
/-- acceptance -/
theorem run_V {O c w u} (n : l.length = R.N) (q : l[32 + R.F.LR]?.bind (R.C.qch ·.2) = some w) (o : ∀ j, O (R.C.ps w j) (u j)) (t : R.Test l (R.C.seed c) w u) :
    SqueezeOracle.Run O R.V (.inr c :: l.flatMap fun x => [.inl x.1, .inr x.2]) (R.C.seed c, cmb R.C.B (R.C.k + R.C.r) ((R.q l).getD 0 (0, 0)).1) := by
  refine .coin ?_; rw [← n, ← List.append_nil (List.flatMap _ _)]; refine Run_seq _ _ ?_
  rw [fin, q]; exact Run_readF _ _ _ u o (by rw [if_pos t]; exact .ret)
theorem gd {d : Msg → ℕ → K} {co : Cell → K} (h : l[i]? = some x) : (l.map fun x => (d x.1, co x.2)).getD i (0, 0) = (d x.1, co x.2) := by simp [h]
theorem runEnds {t w} (n : l.length = 33 + R.F.LR) (a : l[0]?.bind (R.F.cta ·.2) = some t) (b : l[32 + R.F.LR]?.bind (R.C.qch ·.2) = some w) (h : ∀ j x, 0 < j → j < 32 + R.F.LR → l[j]? = some x → R.F.ch (R.gb j) x.2 = some (R.co x.2)) :
    let q := l.map fun x => (R.F.dK x.1, R.co x.2); ∃ g y, (q.getD 0 (0, 0)).1 = R.F.dK g ∧ (q.getD (32 + R.F.LR) (0, 0)).1 = R.F.dK y ∧
    run (.send 0 fun g => (R.F.front.bind R.C.tl).bind fun z => .ret (g, z)) l = some ((g, R.F.out (R.F.coOf (R.F.ta t) q) (R.F.SOf (R.F.ta t) q) (q.getD (31 + R.F.LR) (0, 0)).1, y, w), []) := by
  intro q
  obtain ⟨x0, e0, a⟩ := Option.bind_eq_some_iff.1 a; obtain ⟨x3, e3, b⟩ := Option.bind_eq_some_iff.1 b
  have e1 : l[16]? = some l[16] := List.getElem?_eq_getElem (by omega)
  have e2 : l[31 + R.F.LR]? = some l[31 + R.F.LR] := List.getElem?_eq_getElem (by omega)
  have r := fun g st' st z len i k s (u : i + k ≤ 32 + R.F.LR) (v : ∀ j, i ≤ j → j < i + k → 0 < j ∧ R.gb j = g) => run_rnd (π := R.F.ch g) (st' := st') (st := st) R.F.dK z len k i s (by omega) fun j x a b e => (v j a b).2 ▸ h j x (v j a b).1 (by omega) e
  have r1 := r 1 (stE R.F.dK (R.F.ta t)) (stE id (R.F.ta t)) rfl 2 1 9 0 (by omega) fun j a b => ⟨a, by unfold gb; split_ifs <;> omega⟩
  have r2 := fun i k u (v : 0 < i ∧ i + k ≤ 24 ∨ i = 31 ∧ k = R.F.LR) s => r 1 (stP R.F.dK) (stP id) rfl 2 i k s u fun j a b => ⟨by omega, by unfold gb; split_ifs <;> omega⟩
  have r3 := fun s => r 0 (stS R.F.dK) (stS id) rfl 1 24 7 s (by omega) fun j a b => ⟨by omega, by unfold gb; split_ifs <;> omega⟩
  have h1 := h 16 _ (by omega) (by omega) e1; have h2 := h _ _ (by omega) (by omega) e2
  rw [show R.gb 16 = 1 by unfold gb; split_ifs <;> omega] at h1; rw [show R.gb (31 + R.F.LR) = 2 by unfold gb; split_ifs <;> omega] at h2
  have e4 : l[31 + R.F.LR + 1]? = some x3 := by rwa [show 31 + R.F.LR + 1 = 32 + R.F.LR by omega]
  refine ⟨x0.1, x3.1, by rw [gd e0], by rw [gd e3], ?_⟩
  have hf : run R.F.front (l.drop 0) = some (R.F.out (R.F.coOf (R.F.ta t) q) (R.F.SOf (R.F.ta t) q) (q.getD (31 + R.F.LR) (0, 0)).1, l.drop (31 + R.F.LR + 1)) := by
    rw [Fr.front, run_chal e0 a, bind_ok r1, bind_ok (r2 10 6 (by omega) (by omega) _), run_send e1, run_chal e1 h1, bind_ok (r2 17 7 (by omega) (by omega) _), bind_ok (r3 _), bind_ok (r2 31 R.F.LR (by omega) (by omega) _),
      run_send e2, run_chal e2 h2, run_ret]
    simp only [q, Fr.SOf, Fr.coOf, gd e1, gd e2]
  refine (run_send e0 _ _).trans ?_
  rw [run_bind, bind_ok hf, PC.tl, run_send e4, run_chal e4 b, run_ret, Option.bind_some, run_ret, List.drop_of_length_le (by omega)]
theorem run2 {c T Y mm} (n : l.length = 19 + R.F.LR) (e2 : l[13 + (5 + R.F.LR)]? = some x) (b : R.cl x.2 = some (R.co x.2, mm)) (h : ∀ j x, j < 18 + R.F.LR → l[j]? = some x → R.F.ch (R.gb (33 + R.F.LR + j)) x.2 = some (R.co x.2))
    (t : R.F.App c T Y (l.map fun x => (R.dA x.1, R.co x.2))) : ∃ o, run (R.F.app c R.dA R.cl T Y) l = some (mm, o) := by
  have e1 : l[6]? = some l[6] := List.getElem?_eq_getElem (by omega)
  have r := fun g st' st z len i k s (u : i + k ≤ 18 + R.F.LR) (v : ∀ j, i ≤ j → j < i + k → R.gb (33 + R.F.LR + j) = g) => run_rnd (π := R.F.ch g) (st' := st') (st := st) R.dA z len k i s (by omega) fun j x a b e => v j a b ▸ h j x (by omega) e
  have r2 := fun i k u v s => r 1 (stP R.dA) (stP id) rfl 2 i k s u fun j a b => by have : i + k ≤ 6 ∨ i = 13 := v; unfold gb; split_ifs <;> omega
  have r3 := fun s => r 0 (stI R.dA) (stI id) rfl 1 6 7 s (by omega) fun j a b => by unfold gb; split_ifs <;> omega
  obtain ⟨t1, t2⟩ := t
  have v : ((((l.map fun x => (R.dA x.1, R.co x.2)).drop 6).take 7).headD (0, 0)).1 = R.dA l[6].1 := by rw [← List.map_drop, dropc e1]; rfl
  have z : (l.map fun x => (R.dA x.1, R.co x.2)).drop 13 = ((l.map fun x => (R.dA x.1, R.co x.2)).drop 13).take (5 + R.F.LR) ++ [(R.dA x.1, R.co x.2)] := by
    conv_lhs => rw [← List.take_append_drop (5 + R.F.LR) (List.drop 13 _), List.drop_drop, ← List.map_drop (i := 13 + _), dropc e2, List.drop_of_length_le (l := l) (by omega)]
    rfl
  rw [v] at t1 t2; rw [z, runR_app, List.map_append] at t2
  refine ⟨l.drop (13 + (5 + R.F.LR) + 1), (?_ : run _ (l.drop 0) = _)⟩
  rw [Fr.app, bind_ok (r2 0 6 (by omega) (by omega) _), run_send e1, run_chk (by exact t1), bind_ok (r3 _), bind_ok (r2 13 (5 + R.F.LR) (by omega) (by omega) _), run_send e2, run_chal e2 b, run_chk (by exact t2), run_ret]
variable [Fintype K] [Fintype Qq] [Fintype Cell] [CharP K 2]
omit [Fintype K] [Fintype Qq] [CharP K 2] in
theorem V_safe {C : PC K Qq Msg Cell S} {f sd Φ T} (s : (C.V f sd).Safe ε Φ T) : Safe ε (fun a => (C.rd (sd, cmb C.B (C.k + C.r) (C.dK a.1)) a.2).Safe ε Φ T) (.send 0 fun g => (f.bind C.tl).bind fun z => .ret (g, z)) := fun g => by
  rw [PC.V, IOP.Safe] at s; have := s g; rw [safe_andThen] at this; rw [safe_bind]; simpa only [Safe] using this
attribute [local irreducible] seq Fr.front Fr.app in
/-- The row: each coin errs at most ε; an accepted run decodes to a witness of the program -/
theorem sound (h : R.OK ε) (u) : IOP.Safe ε (fun T z => R.F.P.Holds (R.F.wit (R.C.ex T z)) R.F.u) R.V [u] := by
  have e0 := h.F.e0
  refine coin_mono (fun c s => ?_) (Fr.sound h.F h.C h.e u)
  dsimp only at s ⊢
  generalize R.C.seed c = sd at s ⊢
  generalize (fun T z => R.F.P.Holds (R.F.wit (R.C.ex T z)) R.F.u) = Φ at s ⊢
  rw [show R.N = 33 + R.F.LR + (19 + R.F.LR) by unfold N; omega, seq_add]
  replace s := V_safe s
  refine seq_safe e0 s _ _ fun l n s => ?_
  have q : ∀ o, R.q (l ++ o) = l.map fun x => (R.F.dK x.1, R.co x.2) := fun o => by rw [Row.q, List.take_left' n]
  have la : ∀ o j, j < 33 + R.F.LR → (l ++ o)[j]? = l[j]? := fun o j b => List.getElem?_append_left (n ▸ b)
  cases w : l[32 + R.F.LR]?.bind (R.C.qch ·.2) with
  | none => exact seq_all e0 _ _ fun o _ => by rw [fin, la _ _ (by omega), w]; trivial
  | some w' =>
  simp only [fin, la _ (32 + R.F.LR) (by omega), w, Option.elim, q]
  by_cases H : ∃ t, l[0]?.bind (R.F.cta ·.2) = some t ∧ ∀ j x, 0 < j → j < 32 + R.F.LR → l[j]? = some x → R.F.ch (R.gb j) x.2 = some (R.co x.2)
  swap
  · refine seq_all e0 _ _ fun o _ => readF_safe _ _ _ fun v _ => ?_
    rw [if_neg fun ⟨t, _, a, _, b, _⟩ => H ⟨t, by rwa [la o 0 (by omega)] at a, fun j x c d e => b j x c (by omega) (by unfold N; omega) ((la o j (by omega)).trans e)⟩]; trivial
  obtain ⟨t, a, b⟩ := H
  obtain ⟨g, y, eg, ey, r⟩ := runEnds n a w b
  replace s := readF_inv _ _ _ (s _ r)
  rw [eg]; clear r; dsimp only at s
  generalize hq : (l.map fun x => (R.F.dK x.1, R.co x.2)) = Q at s q eg ey
  have L : (R.F.coOf (R.F.ta t) Q).r.length = 7 ∧ (R.F.coOf (R.F.ta t) Q).sg.length = 7 ∧ (R.F.coOf (R.F.ta t) Q).u.length = R.F.LR := by simp [Fr.coOf, ← hq, n]; omega
  generalize hc : R.F.coOf (R.F.ta t) Q = c at s L
  generalize hS : R.F.SOf (R.F.ta t) Q = S' at s
  generalize hn : (Q.getD (31 + R.F.LR) (0, 0)).1 = n' at s
  have key : ∀ φ : K → Prop, Safe ε φ (R.F.app c R.dA R.cl (R.F.T0 c S' n' (R.F.dK y)) (R.F.dK y)) →
      (∀ mm (v : Fin R.C.t → S), φ mm → (∀ i, u (R.C.ps w' i) = some (v i)) → (∀ j, R.C.Jn sd (R.F.dK g) (R.F.dK y) (R.F.co c) mm (R.C.ps w' j) (v j)) → Φ [u] (sd, cmb R.C.B (R.C.k + R.C.r) (R.F.dK g))) →
      IOP.Safe ε Φ (seq (19 + R.F.LR) fun o => readF 0 R.C.t (fun j => R.C.ps w' j) fun v => if R.Test (l ++ o) sd w' v then .ret (sd, cmb R.C.B (R.C.k + R.C.r) (R.F.dK g)) else .rej) [u] :=
    fun φ p k => seq_safe e0 p _ _ fun o m z => readF_safe _ _ _ fun v rd => by
      split; swap; trivial
      next T =>
      obtain ⟨t', mm, a', ⟨x, c', d⟩, e, f, J⟩ := T
      rw [la o 0 (by omega), a] at a'; cases a'
      have lb : ∀ j, (l ++ o)[33 + R.F.LR + j]? = o[j]? := fun j => by rw [List.getElem?_append_right (by omega), n, Nat.add_sub_cancel_left]
      rw [show R.N - 1 = 33 + R.F.LR + (13 + (5 + R.F.LR)) by unfold N; omega, lb] at c'
      rw [q, Row.a, List.drop_left' n, Fr.Ari, ey, hc, hS, hn] at f; rw [q, eg, ey, hc] at J
      obtain ⟨_, r⟩ := run2 m c' d (fun j x a b => e _ x (by omega) (by omega) (by unfold N; omega) ((lb j).trans b)) f
      exact k mm v (z _ r) rd J
  by_cases A : (R.F.out c S' n').2.2 = dot (R.F.H + R.F.m) (R.F.out c S' n').2.1 (R.F.dK y)
  swap; exact key _ (Fr.app_false h.m h.F h.τ h.c1 L (Fr.T0_ne A)) fun _ _ f => f.elim
  by_cases B : ∀ j v, u (R.C.ps w' j) = some v → (cmb R.C.B R.C.k (R.F.dK y)).eval (R.C.pt (R.C.ps w' j)) + ∑ i : Fin R.C.w, R.F.co c i * R.C.dU v i = 0 ∧
      (cmb R.C.B (R.C.k + R.C.r) (R.F.dK g)).eval (R.C.pt (R.C.ps w' j)) + R.C.dU v R.C.w + ∑ i : Fin R.C.w, zv R.C.B id sd i (R.C.pt (R.C.ps w' j)) * R.C.dU v i = 0
  · refine key _ (safe_true e0 _ fun _ => trivial) fun mm v _ rd J => ?_
    have := s v rd
    rw [h.dK] at this
    rwa [if_pos ⟨A.trans (by rw [h.e.2]), fun j => ⟨⟨(J j).1, CharTwo.add_eq_zero.1 ((add_assoc ..).symm.trans (B j _ (rd j)).2)⟩, CharTwo.add_eq_zero.1 (B j _ (rd j)).1⟩⟩] at this
  · push Not at B
    obtain ⟨j, v, a, B⟩ := B
    exact key _ (Fr.app_mm e0 h.c2 (fun x => B x.1 x.2) _ _) fun mm v' f rd J => (f (by cases a.symm.trans (rd j); exact (J j).2)).elim
#print axioms sound
#print axioms run_V
end Row
end TowerProofs.SlotPrograms
