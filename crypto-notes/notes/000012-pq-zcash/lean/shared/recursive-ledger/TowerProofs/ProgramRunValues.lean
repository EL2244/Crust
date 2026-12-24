import TowerProofs.ProgramOracleProof
import TowerProofs.ProgramConverse
import TowerProofs.Blake3GateCompleteness
/-! full = true: a run of the text on a tape gives values of all places that meet every row, claim and call, for any values of the unread places. -/
set_option linter.unusedSectionVars false
set_option maxRecDepth 20000
namespace TowerProofs.SlotProgramsModel.Full
open TowerProofs.Rows
variable {τ : Tb} {tm : ℕ → ℕ} {F : In → Out} {tv : ℕ → List (List Q) → Q} {x : ℕ → Q} {n : ℕ} {w0 w : ℕ → Q}
variable (tm n w0 w) in
def Ag : Prop := ∀ p, T tm p < n → w p = w0 p
def zin (g : ℕ → Q) (d : D) : In := ⟨d2 (g 0) (g 1), d, d2 (g 2) (g 3), d2 (g 4) (g 5)⟩
def yw (y : Out) (g : ℕ) : Q := if g = 6 then q2 y.lo.a y.lo.b else if g = 7 then q2 y.lo.c y.lo.d else if g = 8 then q2 y.hi.a y.hi.b else q2 y.hi.c y.hi.d
variable (τ F w) in
def Lf (c : ℕ) : Prop := ∀ d, τ.ct[ctq τ.inb c]? = some d → ∀ g, 6 ≤ g → g < 10 → w (cp c g) = yw (F (zin (fun j => w (cp c j)) d)) g
variable (τ F tv w) in
def Hold (j : ℕ) : Prop := (j % 3 = 0 → ∀ r, τ.R[j / 3]? = some r → r.v (atom τ.VT w) = 0) ∧
  (j % 3 = 1 → ∀ c, τ.C[j / 3]? = some c → ev (atom τ.VT w) c.2.2 = tv c.1 (c.2.1.map (List.map (ev (atom τ.VT w))))) ∧ (j % 3 = 2 → Lf τ F w (j / 3))
theorem out_yw (g d y) : out4 (zin g d) y = [yw y 6 + yw y 8, yw y 7 + yw y 9, yw y 8 + g 0, yw y 9 + g 1] := by simp [out4, yw, zin, d2, q2_eta]
theorem old_ev (a : Ag tm n w0 w) : ∀ f, old tm n f = true → ev (atom τ.VT w) f = ev (atom τ.VT w0) f
  | [], _ => rfl
  | e :: f, h => by
    rw [old, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h; rw [ev, ev, old_ev a f h.2, atom, atom]
    split; rfl; rw [a _ (h.1.resolve_left ‹_›)]
theorem triv_ok {ps c} (h : triv ps c = true) : Row.v (atom τ.VT w) ⟨ps, c⟩ = 0 := by rw [← nrm_val rfl, of_decide_eq_true h]; rfl
theorem new_ev {f g} {v : ℕ → Q} (h : new tm (n + g) f = true) (l : g < 10) (a : ∀ q g, g < 10 → T tm q = n + g → w q = v g) : ev (atom τ.VT w) f = v g := by
  simp only [new, Bool.and_eq_true, decide_eq_true_eq] at h; rw [h.1, ev_pl, a _ g l h.2]
variable (τ F tv w) in
def Fact (c : ℕ) : Ins Fm → Prop | .tab .. => Hold τ F tv w (3 * c + 1) | .call .. => Hold τ F tv w (3 * c + 2) | _ => True
theorem step {e c i k p a} (n0 : 0 < n) (X : ∀ c i, 0 < i → i < 4000 → w0 (c * 4096 + 52 + i) = x i) (s : (symI τ e c i).2.2 = true) (f : fresh τ tm n e c i = true)
    (h : Rn (fun g => g.2 = F g.1) ⟨τ.VT, tv, x⟩ (.op (i.map (ev (atom τ.VT w0))) k) p a) : ∃ (v : ℕ → Q) (o p : _), Rn (fun g => g.2 = F g.1) ⟨τ.VT, tv, x⟩ (k o) p a ∧
    ∀ w, Ag tm n w0 w → i.map (ev (atom τ.VT w)) = i.map (ev (atom τ.VT w0)) → (∀ q g, g < 10 → T tm q = n + g → w q = v g) →
      (symI τ e c i).1.map (ev (atom τ.VT w)) = o ∧ (∀ r ∈ rows τ e c i, r.v (atom τ.VT w) = 0) ∧ Fact τ F tv w c i := by
  cases i <;> simp only [symI, rows, fresh, Fact, Ins.map, List.forall_mem_cons, Row.v, ev_append, dotV, dotV_add, Prod.map, List.map_cons, List.map_nil, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.not_mem_nil, false_imp_iff, implies_true, and_true, true_and, List.take_succ_cons, List.take_zero, List.mem_range] at s f h ⊢
  · exact ⟨w0, _, p, h, fun w _ q _ => by rw [ev_nf, form_ok _ _ s, (Ins.form.inj q).1]⟩
  · next ps y =>
    refine ⟨fun _ => dotV (ev (atom τ.VT w0) y) (ps.map (Prod.map (ev (atom τ.VT w0)) (ev (atom τ.VT w0)))), _, p, h, fun w _ q u => ?_⟩
    rw [← (Ins.dot.inj q).1, ← (Ins.dot.inj q).2, List.cons.injEq, and_iff_left rfl, CharTwo.add_eq_zero, and_self]
    obtain f | f := f
    · rw [(Ins.dot.inj q).1, (Ins.dot.inj q).2]; exact new_ev (g := 0) f (by omega) u
    · have := triv_ok (τ := τ) (w := w) f; rwa [Row.v, ev_append, dotV_add, CharTwo.add_eq_zero] at this
  · simp only [Rn, nat, arith] at h; split_ifs at h with z; swap; cases h
    exact ⟨w0, _, p, h, fun w _ q _ => ⟨rfl, by rwa [(Ins.enf.inj q).1, (Ins.enf.inj q).2]⟩⟩
  · next y b =>
    simp only [Rn, nat, arith] at h; split_ifs at h with z; cases h
    refine ⟨fun _ => ev (atom τ.VT w0) y * (ev (atom τ.VT w0) b)⁻¹, _, p, h, fun w _ q u => ?_⟩
    rw [new_ev (g := 0) f (by omega) u, (Ins.div.inj q).1, (Ins.div.inj q).2]; exact ⟨rfl, by rw [inv_mul_cancel_right₀ z, CharTwo.add_self_eq_zero]⟩
  · next t y =>
    refine ⟨fun _ => tv t (y.map (List.map (ev (atom τ.VT w0)))), _, p, h, fun w _ q u => ?_⟩
    have := new_ev (τ := τ) (g := 0) f (by omega) u
    refine ⟨congrArg (· :: []) this, fun _ => by omega, fun _ y m => ?_, fun _ => by omega⟩
    rw [show (3 * c + 1) / 3 = c by omega] at m; rw [m] at s; simp only [Bool.and_eq_true, decide_eq_true_eq] at s
    rw [s.1.1, s.1.2, s.2, this, (Ins.tab.inj q).2]
  · exact ⟨w0, _, p, h, fun w g _ _ => by rw [ev_pl, g _ (by rw [T, if_pos (by omega)]; exact n0), X _ _ s.1 s.2]⟩
  · obtain ⟨y, p, h⟩ := inp_inv h; exact ⟨fun _ => y, _, p, h, fun w _ _ u => by rw [new_ev (g := 0) f (by omega) u]⟩
  · next b y z =>
    match p with
    | [] | [_] => cases h
    | r :: t :: p =>
      refine ⟨(List.getD (if ev (atom τ.VT w0) b = 0 then [ev (atom τ.VT w0) y, ev (atom τ.VT w0) z, r, t] else [r, t, ev (atom τ.VT w0) y, ev (atom τ.VT w0) z]) · 0), _, p, h, fun w _ q u => ?_⟩
      have g := fun g l => new_ev (τ := τ) (f.2 g l) (by omega) u; obtain ⟨q1, q2, q3⟩ := Ins.mux.inj q
      rw [g 0 (by omega), g 1 (by omega), g 2 (by omega), g 3 (by omega), q1, q2, q3, if_pos f.1]
      obtain b | b := bit_ok (w := w0) f.1 <;> simp [b, CharTwo.add_self_eq_zero]; grind
  · next t lf y =>
    obtain ⟨_, m, h⟩ := call_inv h; dsimp only at m; subst m
    refine ⟨fun g => if g < 6 then (y.map (ev (atom τ.VT w0))).getD g 0 else yw (F (mkIn t lf (y.map (ev (atom τ.VT w0))))) g, _, p, h, fun w _ q u => ?_⟩
    have d : ∀ j, (y.map (ev (atom τ.VT w))).getD j 0 = ev (atom τ.VT w) (y.getD j []) := fun j => by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases y[j]? <;> rfl
    have i : ∀ g < 6, w (cp c g) = (y.map (ev (atom τ.VT w0))).getD g 0 := fun g l => (f g (by omega)).elim (fun z => (u _ g (by omega) z).trans (if_pos l)) fun z => by
      have := triv_ok (τ := τ) (w := w) z.2; rw [Row.v, List.map_nil, dotV, ev_append, CharTwo.add_eq_zero, cw, ev_pl] at this; rw [← (Ins.call.inj q).2.2, d, this]; rfl
    have o : ∀ g, 6 ≤ g → g < 10 → w (cp c g) = _ := fun g l m => (u _ g m ((f g m).resolve_right fun z => by omega)).trans (if_neg (by omega))
    have z : mkIn t lf (y.map (ev (atom τ.VT w0))) = zin (fun j => w (cp c j)) ⟨0xBB67AE856A09E667#64, 0xA54FF53A3C6EF372#64, t, lf⟩ := by simp only [mkIn, zin, i, Nat.reduceLT]
    have e : ∀ g, ev (atom τ.VT w) (cw c g) = w (cp c g) := fun g => ev_pl _
    refine ⟨?_, ?_, fun _ => by omega, fun _ => by omega, fun _ d m => ?_⟩
    · rw [z, out_yw, ← z]; simp only [e, o, Nat.reduceLT, Nat.reduceLeDiff]
    · simp only [e, ← d, (Ins.call.inj q).2.2, i, Nat.reduceLT, CharTwo.add_self_eq_zero, and_self]
    · rw [show (3 * c + 2) / 3 = c by omega] at m ⊢; cases s.symm.trans m; rw [← z]; exact o
theorem marks_ok {fd e c i m} (r : ∀ r ∈ rows τ e c i, r.v (atom τ.VT w) = 0) (f : Fact τ F tv w c i) (h : ∀ j ∈ m, Hold τ F tv w j) : ∀ j ∈ marks τ fd e c i m, Hold τ F tv w j := by
  refine List.forall_mem_append.2 ⟨fun j q => ?_, by cases i <;> first | exact h | exact List.forall_mem_cons.2 ⟨f, h⟩⟩
  obtain ⟨y, a, b⟩ := List.mem_filterMap.1 q; dsimp only at b; split at b <;> cases b
  next b => exact ⟨fun _ z g => by rw [Nat.mul_div_cancel_left _ (by omega), b] at g; cases g; exact (nrm_val rfl _ _).trans (r y a), fun _ => by omega, fun _ => by omega⟩
variable (tm n w0) in
def upd (v : ℕ → Q) (p : ℕ) : Q := if T tm p < n then w0 p else v (T tm p - n)
theorem upd_ag {v} : Ag tm n w0 (upd tm n w0 v) := fun _ l => if_pos l
theorem Ag.upd {v} (a : Ag tm (n + 10) (upd tm n w0 v) w) : Ag tm n w0 w ∧ ∀ q g, g < 10 → T tm q = n + g → w q = v g :=
  ⟨fun p l => (a p (by omega)).trans (if_pos l), fun q g l e => (a q (by omega)).trans ((if_neg (by omega)).trans (by rw [e, Nat.add_sub_cancel_left]))⟩
theorem Ag.X (n0 : 0 < n) (a : Ag tm n w0 w) (X : ∀ c i, 0 < i → i < 4000 → w0 (c * 4096 + 52 + i) = x i) (c i) (l : 0 < i) (m : i < 4000) : w (c * 4096 + 52 + i) = x i :=
  (a _ (by rw [T, if_pos (by omega)]; exact n0)).trans (X c i l m)
variable {σ : Type} {A : Adv σ}
theorem go_ok {a r n' m'} : ∀ p q s n m w0 t, 0 < n → (∀ c i, 0 < i → i < 4000 → w0 (c * 4096 + 52 + i) = x i) → (∀ w, Ag tm n w0 w → Sim (ev (atom τ.VT w)) p q ∧ ∀ j ∈ m, Hold τ F tv w j) →
    Rn (fun g => g.2 = F g.1) ⟨τ.VT, tv, x⟩ q t a → go τ tm A p s n m = some (r, n', m') → ∃ w1, n ≤ n' ∧ Ag tm n w0 w1 ∧ ∀ w, Ag tm n' w1 w → r.map (ev (atom τ.VT w)) = a ∧ ∀ j ∈ m', Hold τ F tv w j
  | .ret b, q, _, _, _, w0, t, _, _, I, h, g => by
    cases g; refine ⟨w0, le_rfl, fun _ _ => rfl, fun w z => ⟨?_, (I w z).2⟩⟩
    cases (I w z).1; replace h : OP.Runs _ (.ret (if t = [] then some _ else none)) (some a) := h
    split at h <;> cases h; rfl
  | .op i k, q, s, n, m, w0, t, n0, X, I, h, g => by
    have v : ∀ {f : Fm → Q} {q}, Sim f (.op i k) q → ∃ k', q = .op (i.map f) k' ∧ ∀ o, Sim f (k o) (k' (o.map f)) := fun h => by cases h with | op _ _ k' h => exact ⟨k', rfl, h⟩
    obtain ⟨k', rfl, -⟩ := v (I w0 fun _ _ => rfl).1
    rw [go] at g; split at g; swap; cases g
    next c =>
    rw [Bool.and_eq_true] at c; obtain ⟨y, o, t, h, u⟩ := step n0 X c.1 c.2 h
    obtain ⟨w1, l, b, z⟩ := go_ok _ _ _ _ _ (upd tm n w0 y) _ (by omega) (upd_ag.X n0 X) (fun w b => by
      obtain ⟨b, d⟩ := b.upd; obtain ⟨_, e, j⟩ := v (I w b).1; obtain ⟨e', rfl⟩ := PG.op.inj e; have u := u w b e'.symm d
      exact ⟨u.1 ▸ j _, marks_ok u.2.1 u.2.2 (I w b).2⟩) h g
    exact ⟨w1, by omega, b.upd.1, z⟩
theorem tail_ok {n' m'} {G : (ℕ → Q) → Prop} : ∀ l n m w0, 0 < n → (∀ c i, 0 < i → i < 4000 → w0 (c * 4096 + 52 + i) = x i) → (∀ w, Ag tm n w0 w → G w ∧ ∀ j ∈ m, Hold τ F tv w j) →
    tail τ tm A l n m = some (n', m') → ∃ w1, ∀ w, Ag tm n' w1 w → G w ∧ ∀ j ∈ m', Hold τ F tv w j
  | [], _, _, w0, _, _, I, g => by cases g; exact ⟨w0, I⟩
  | (i, f, c) :: l, n, m, w0, n0, X, I, g => by
    rw [tail] at g; split at g; swap; cases g
    next b =>
    simp only [Bool.and_eq_true] at b
    have : fresh τ tm n (fun _ => f) c i = true ∧ Rn (fun g => g.2 = F g.1) ⟨τ.VT, tv, x⟩ (.op (i.map (ev (atom τ.VT w0))) fun _ => .ret []) [] [] ∧ ∀ w, Ag tm n w0 w → i.map (ev (atom τ.VT w)) = i.map (ev (atom τ.VT w0)) := by
      have d := b.2; unfold priors at d; split at d
      · rw [Bool.and_eq_true] at d; exact ⟨by simp [fresh, b.1.2], .ret, fun w a => by simp only [Ins.map, List.map, Prod.map, old_ev a _ d.1, old_ev a _ d.2, ev]⟩
      · simp only [List.all_eq_true] at d; exact ⟨b.1.2, .ret, fun w a => congrArg _ (List.map_congr_left fun y p => List.map_congr_left fun z q => old_ev a _ (d y p z q))⟩
      · cases d
    obtain ⟨y, _, _, -, u⟩ := step n0 X b.1.1 this.1 this.2.1
    exact tail_ok l _ _ (upd tm n w0 y) (by omega) (upd_ag.X n0 X) (fun w a => have ⟨a, d⟩ := a.upd; have u := (u w a (this.2.2 w a) d).2; ⟨(I w a).1, marks_ok u.1 u.2 (I w a).2⟩) g
theorem set_mem {j} : ∀ (m : List ℕ) (M : Array Bool), (m.foldl (·.setIfInBounds · true) M)[j]? = some true → M[j]? = some true ∨ j ∈ m
  | [], _, h => .inl h
  | i :: m, M, h => (set_mem m _ h).elim (fun h => by by_cases e : i = j; exacts [.inr (e ▸ .head _), .inl (by rwa [Array.getElem?_setIfInBounds_ne e] at h)]) fun h => .inr (.tail _ h)
/-- COMPLETE: u = values for the places of time 0 (pads, inputs of idle calls) -/
theorem full_ok {s v l sf q t a} (k : full τ tm A s v l sf = true) (S : ∀ f : Fm → Q, (∀ c, f (cst c) = cst c) → Sim f v q) (h : Rn (fun g => g.2 = F g.1) ⟨τ.VT, tv, x⟩ q t a) (u : ℕ → Q) :
    ∃ w, Ok (fun g => g.2 = F g.1) τ tv x w ∧ sf.map (ev (atom τ.VT w)) = a ∧ (∀ p, 52 ≤ p % 4096 → w p = if p % 4096 = 52 then 1 else x (p % 4096 - 52)) ∧ ∀ p, p % 4096 < 52 → tm p = 0 → w p = u p := by
  unfold full at k; split at k; swap; cases k
  next r n m g =>
  rw [Bool.and_eq_true, decide_eq_true_eq] at k; obtain ⟨rfl, k⟩ := k; split at k; swap; cases k
  next n' m' g' =>
  let w0 : ℕ → Q := fun p => if p % 4096 < 52 then u p else if p % 4096 = 52 then 1 else x (p % 4096 - 52)
  have X : ∀ c i, 0 < i → i < 4000 → w0 (c * 4096 + 52 + i) = x i := fun c i _ _ => (if_neg (by omega)).trans ((if_neg (by omega)).trans (congrArg x (by omega)))
  obtain ⟨w1, l1, a1, b1⟩ := go_ok (F := F) (tv := tv) _ _ _ _ _ w0 _ one_pos X (fun w _ => ⟨S _ fun c => by simp [cst, ev, atom], by simp⟩) h g
  obtain ⟨w2, b2⟩ := tail_ok (G := fun w => Ag tm 1 w0 w ∧ r.map (ev (atom τ.VT w)) = a) _ _ _ w1 l1 (a1.X one_pos X) (fun w z => ⟨⟨fun p y => (z p (by omega)).trans (a1 p y), (b1 w z).1⟩, (b1 w z).2⟩) g'
  let w : ℕ → Q := fun p => if T tm p < n' then w2 p else let c := p / 4096 * 2 + p % 2; yw (F (zin (fun j => w2 (cp c j)) (τ.ct[ctq τ.inb c]?.getD default))) (p % 4096 / 2)
  obtain ⟨⟨a2, e⟩, H⟩ := b2 w fun _ l => if_pos l
  replace H : ∀ j : ℕ, (set (3 * (τ.R.size + τ.C.size + nL τ)) m')[j]? = some true → Hold τ F tv w j := fun j z => H j ((set_mem _ _ z).resolve_left (by simp [Array.getElem?_replicate]))
  simp only [cover, Bool.and_eq_true, Bool.or_eq_true, Array.all_eq_true_iff_forall_mem, List.all_eq_true, List.mem_range, decide_eq_true_eq, decide_eq_decide] at k
  refine ⟨w, ⟨fun y z => (H _ (k.1.1 y z).2).1 (by omega) _ (by rw [Nat.mul_div_cancel_left _ (by omega)]; exact (k.1.1 y z).1), fun c z => ?_, a2.X one_pos X, fun c d z => ⟨F _, rfl, ?_⟩⟩, e,
    fun p z => (a2 p (by rw [T, if_pos (by omega)]; omega)).trans (if_neg (by omega)), fun p y z => (a2 p (by rw [T, if_neg (by omega)]; omega)).trans (if_pos y)⟩
  · obtain ⟨j, y, rfl⟩ := Array.getElem_of_mem z
    exact (H _ (k.1.2 j y)).2.1 (by omega) _ (by rw [show (3 * j + 1) / 3 = j by omega]; exact Array.getElem?_eq_getElem y)
  · have y : c < nL τ := by
      have := (Array.getElem?_eq_some_iff.1 z).1; rw [ctq] at this
      have := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos τ.inb)).1 (show c / 2 / 2 ^ τ.inb < τ.ct.size / 128 + 1 by omega); rw [nL]; omega
    have L : Lf τ F w c := (k.2 c y).elim (fun z => by have := (H _ z).2.2 (by omega); rwa [show (3 * c + 2) / 3 = c by omega] at this) fun b d z g p q => by
      have i : ∀ j < 6, w (cp c j) = w2 (cp c j) := fun j l => if_pos ((b j (by omega)).2 l)
      refine (if_neg (mt (b g q).1 (by omega))).trans ?_
      simp only [show cp c g / 4096 * 2 + cp c g % 2 = c by rw [cp]; omega, show cp c g % 4096 / 2 = g by rw [cp]; omega, z, Option.getD_some, zin, i, Nat.reduceLT]
    refine (out_yw (fun j => w (cp c j)) d (F (zin (fun j => w (cp c j)) d))).trans ?_
    rw [← L d z 6, ← L d z 7, ← L d z 8, ← L d z 9] <;> first | rfl | omega
/-- back to the program's own relation -/
theorem sat_of {P : Prog} {B} (h : P.wf = true) (O : Ok B P.tb tv x w) (w1 : ∀ p, p % 4096 = 52 → w p = 1) : P.Sat w ∧ P.Tru tv w := by
  have f := fl_ok (w := w) h w1
  refine ⟨fun r m => ?_, fun c m => ?_⟩
  · rw [← O.R _ (List.mem_toArray.2 (.tail _ (List.mem_map_of_mem m))), nrm_val rfl]; clear m
    induction r with
    | nil => rfl
    | cons p l ih => rw [Prog.rowv, ih]; simp only [Row.v, List.map_cons, List.flatMap_cons, ev_append, dotV, dotV_add, Prod.map, Prog.tb, f]; ring
  · have := O.C _ (List.mem_toArray.2 (List.mem_map_of_mem m))
    simp only [Prog.tb, f, List.map_map] at this; rw [this]; congr 2; funext o
    cases o <;> simp [ev_nf, f, ev, atom]
attribute [local irreducible] E word NPlaneb
def half (g : ℕ → Q) (j : ℕ) : TowerField.K := BitVec.extractLsb' (64 * (j % 2)) 64 (g (j / 2))
theorem half_q (g j) : q2 (half g (j * 2)) (half g (j * 2 + 1)) = g j := by
  simp only [half, show j * 2 % 2 = 0 by omega, show (j * 2 + 1) % 2 = 1 by omega, show j * 2 / 2 = j by omega, show (j * 2 + 1) / 2 = j by omega]; exact q2_eta _
theorem call_tab {g d y} (e : y = E (zin g d)) (o : out4 (zin g d) y = [g 6 + g 8, g 7 + g 9, g 8 + g 0, g 9 + g 1]) : ∃ t, NPlaneb t d ∧ ∀ j < 10, q2 (word t (j * 2)) (word t (j * 2 + 1)) = g j := by
  obtain ⟨t, n, a⟩ := GateComplete.n4_full (half g) d
  have z : (gate t d).1 = zin g d := by simp only [gate, D.of, a, Nat.reduceAdd, Nat.reduceLT]; rfl
  rw [out_yw, e, ← z, ← n4_sound t d n] at o
  simp only [List.cons.injEq, and_true] at o; have o8 := add_right_cancel o.2.2.1; have o9 := add_right_cancel o.2.2.2; rw [o8, o9] at o
  refine ⟨t, n, fun j l => ?_⟩
  by_cases b : j < 6; rw [a _ (by omega), a _ (by omega), half_q]
  obtain rfl | rfl | rfl | rfl : j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
  exacts [add_right_cancel o.1, add_right_cancel o.2.1, o8, o9]
theorem hint_q (a : BitVec 128) : q2 (mk 64 a.getLsbD) (mk 64 fun i => a.getLsbD (64 + i)) = a :=
  (congrArg₂ q2 (BitVec.eq_of_getLsbD_eq fun i l => by rw [mk_get, BitVec.getLsbD_extractLsb', Nat.zero_add]) (BitVec.eq_of_getLsbD_eq fun i l => by rw [mk_get, BitVec.getLsbD_extractLsb'])).trans (q2_eta a)
/-- with BLAKE3's own cipher the values are those of a client that meets the program's relation, gates included -/
theorem client {P : Prog} (h : P.wf = true) (O : Ok (fun g => g.2 = E g.1) P.tb tv x w) (w1 : ∀ p, 52 ≤ p % 4096 → w p = if p % 4096 = 52 then 1 else x (p % 4096 - 52)) : ∃ W, P.Rows tv x W ∧ wd W x = w := by
  have : ∀ c, ∃ t, (∀ d, P.ct[ctq P.inb c]? = some d → NPlaneb t d) ∧ ∀ j < 10, q2 (word t (j * 2)) (word t (j * 2 + 1)) = w (cp c j) := fun c => by
    cases e : P.ct[ctq P.inb c]? with
    | none => obtain ⟨t, a⟩ := GateComplete.any_words (half fun j => w (cp c j)); exact ⟨t, nofun, fun j l => by rw [a _ (by omega), a _ (by omega), half_q]⟩
    | some d => obtain ⟨y, a, o⟩ := O.L c d e; obtain ⟨t, n, b⟩ := call_tab (g := fun j => w (cp c j)) a o; exact ⟨t, fun _ e => by cases e; exact n, b⟩
  choose t a b using this
  have e : wd ⟨t, fun n => (w n).bit⟩ x = w := funext fun n => by
    simp only [wd]; split; · rw [b _ _ (by omega), cp]; congr 1; omega
    split; exacts [hint_q _, (w1 n (by omega)).symm]
  exact ⟨_, ⟨a, by rw [e]; exact sat_of h O fun p z => (w1 p (by omega)).trans (if_pos z)⟩, e⟩
#print axioms client
#print axioms full_ok
#print axioms sat_of
end TowerProofs.SlotProgramsModel.Full
