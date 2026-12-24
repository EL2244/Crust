import TowerProofs.LaneVerifierSpec
import TowerProofs.UniformCellCoins
import TowerProofs.FixedNode
import TowerProofs.SuccinctWeights
/-! Structure: a run of the reference instructions is a run of the verifier tree. Rules, values of terms. -/
open Finset
set_option linter.unusedSectionVars false
namespace TowerProofs.ReferenceVerifier
open IP
attribute [local irreducible] instFintypeQ
/-- the data of one run: coin reader, encoding of words, table values, values of all variables, the statement's words -/
structure Cx (Msg Cell : Type) [Fintype Cell] where
  c : Coin Cell
  enc : List Q → Msg
  dK : Msg → ℕ → Q
  dec : ∀ l i, dK (enc l) i = l.getD i 0
  tv : ℕ → List (List Q) → Q
  ρ : ℕ → Q
  x : Msg
namespace Cx
variable {Msg Cell α β γ δ σ τ ζ : Type} [Fintype Cell] (C : Cx Msg Cell)
abbrev D (t : Tm) : Q := den C.tv C.ρ t
def dl (l : LV) : List Q := l.map C.D
def vals (v n : ℕ) : List Q := (List.range' v n).map C.ρ
def pos (q : ℕ × LV) : ℕ := Nat.ofBits (fun i : Fin q.2.length => decide (C.D (g q.2 i) = 1)) + 2 ^ q.2.length * q.1
/-- the tree p follows the instructions and returns a -/
inductive Run : IOP Msg Cell Msg γ → List Ins → γ → Prop
  | ret {a} : Run (.ret a) [] a
  | snd {v n k l a} : Run (k (C.enc (C.vals v n))) l a → Run (.send (2 * n) k) (.snd v n :: l) a
  | snd2 {v n m p l a} : Run p (.snd v (n + m) :: l) a → Run p (.snd v n :: .snd (v + n) m :: l) a
  | nonce {k l a} : Run (k (C.enc [])) l a → Run (.send 0 k) l a
  | coin {G v n lab k l a} : (∀ y, (∀ i < G, (C.c.tw y).bit i = false) → (∀ i < n, C.c.wd (C.c.cw y) i = C.ρ (v + i)) → Run (k y) l a) → Run (.coin lab k) (.coin G v n :: l) a
  | com {lab k l a} : Run k l a → Run (.commit lab k) (.com :: l) a
  | stm {nr v n lab k l a} : ((∀ i < n, C.dK C.x i = C.ρ (v + i)) → Run (k C.x) l a) → Run (.commit lab (.read nr 0 k)) (.stm nr v n :: l) a
  | lag {n k l a} : (∀ m, Run (k m) l a) → Run (.send (2 * n) k) (.lag n :: l) a
  | opn0 {t nw v p l a} : Run p l a → Run p (.opn t nw [] v :: l) a
  | opn {t nw q qs v k l a} : Run (k (C.enc (C.vals v nw))) (.opn t nw qs (v + nw) :: l) a → Run (.read t (C.pos q) k) (.opn t nw (q :: qs) v :: l) a
  | chk {t p l a} : (C.D t = 0 → Run p l a) → Run p (.chk t :: l) a
  | nz {t p l a} : (C.D t ≠ 0 → Run p l a) → Run p (.nz t :: l) a
variable (γ)
def TK (m : G α) (P : (β → IOP Msg Cell Msg γ) → IOP Msg Cell Msg γ) (R : α → β → Prop) : Prop :=
  ∀ n k l a, (∀ b, R (m n).1 b → C.Run (k b) l a) → C.Run (P k) ((m n).2.2 ++ l) a
def Tr (m : G α) (p : IP Msg Cell β) (R : α → β → Prop) : Prop := C.TK γ m p.andThen R
variable {C γ} {R : α → β → Prop}
theorem TK.bind {R' : σ → τ → Prop} {m P} {f : α → G σ} {Q : β → (τ → _) → _} (h : C.TK γ m P R) (g : ∀ a b, R a b → C.TK γ (f a) (Q b) R') : C.TK γ (m >>= f) (fun k => P fun b => Q b k) R' :=
  fun n k l a x => List.append_assoc .. ▸ h n _ _ a fun b r => g _ b r _ k l a x
theorem TK.mono {R' : α → β → Prop} {m P} (h : C.TK γ m P R) (i : ∀ a b, R a b → R' a b) : C.TK γ m P R' := fun n k l a x => h n k l a fun b r => x b (i _ _ r)
theorem bind_andThen (p : IP Msg Cell α) (q : α → IP Msg Cell β) (k : β → IOP Msg Cell Msg γ) : (p.bind q).andThen k = p.andThen fun a => (q a).andThen k := by
  induction p <;> simp only [IP.bind, IP.andThen, *]
theorem Tr.bind {R' : σ → τ → Prop} {m p} {f : α → G σ} {q : β → IP Msg Cell τ} (h : C.Tr γ m p R) (g : ∀ a b, R a b → C.Tr γ (f a) (q b) R') : C.Tr γ (m >>= f) (p.bind q) R' :=
  fun n k l a x => bind_andThen p q k ▸ TK.bind h g n k l a x
theorem tr_ret {a b} (h : R a b) : C.Tr γ (pure a) (.ret b) R := fun _ _ _ _ x => x b h
theorem dl_vars (v n) : C.dl (vars v n) = C.vals v n := by simp [dl, vars, vals, den, ev2]
theorem dl_len (l : LV) : (C.dl l).length = l.length := List.length_map _
theorem D_g (l : LV) (i) : C.D (g l i) = (C.dl l).getD i 0 := by simp only [g, dl, List.getD_eq_getElem?_getD, List.getElem?_map]; cases l[i]? <;> rfl
theorem dK_enc (l : LV) (i) : C.dK (C.enc (C.dl l)) i = C.D (g l i) := by rw [C.dec, D_g]
theorem tk_snd {n} {f : LV → G α} {P : Msg → (β → _) → _} (h : ∀ m : LV, m.length = n → C.TK γ (f m) (P (C.enc (C.dl m))) R) : C.TK γ (rcv n >>= f) (fun k => .send (2 * n) fun m => P m k) R :=
  fun v k l a x => .snd (dl_vars (C := C) v n ▸ h (vars v n) (by simp [vars]) _ k l a x)
theorem tr_snd {n} {f : LV → G α} {k} (h : ∀ m : LV, m.length = n → C.Tr γ (f m) (k (C.enc (C.dl m))) R) : C.Tr γ (rcv n >>= f) (.send (2 * n) k) R := tk_snd h
theorem tr_snd2 {n n'} {f : LV → LV → G α} {k} (h : ∀ m d : LV, m.length = n → d.length = n' → C.Tr γ (f m d) (k (C.enc (C.dl (m ++ d)))) R) :
    C.Tr γ (rcv n >>= fun m => rcv n' >>= f m) (.send (2 * (n + n')) k) R := fun v k l a x => .snd2 (.snd (by
  have := h (vars v n) (vars (v + n) n') (by simp [vars]) (by simp [vars]) _ k l a x
  rwa [show vars v n ++ vars (v + n) n' = vars v (n + n') by simp [vars, ← List.map_append], dl_vars] at this))
theorem tr_raw {b n lab} {f : LV → G α} {π : (ℕ → Q) → ζ} {k} (h : ∀ o : LV, o.length = n → ∀ w, (∀ i < n, w i = C.D (g o i)) → C.Tr γ (f o) (k (π w)) R) :
    C.Tr γ (raw b n >>= f) (chalL lab (C.c.rd b π) k) R := fun v k' l a x => .nonce (.coin fun y t w => by
  simp only [Coin.rd, if_pos t]
  exact h (vars v n) (by simp [vars]) _ (fun i u => by rw [w i u, D_g, dl_vars]; simp [vals, u]) _ k' l a x)
theorem tr_ch {f : Fmt} {b lab} {F : Tm → G α} {k} (h : ∀ r, C.Tr γ (F r) (k (C.D r)) R) : C.Tr γ (f.ch b >>= F) (chalL lab (C.c.rd (b + f.X) (· 0)) k) R :=
  tr_raw (n := 1) (f := fun o => F (g o 0)) fun _ _ _ w => w 0 one_pos ▸ h _
theorem tk_say {t} {F : Unit → G α} {P} (h : C.D t = 0 → C.TK γ (F ()) P R) : C.TK γ (say (.chk t) >>= F) P R := fun _ k l a x => .chk fun e => h e _ k l a x
theorem tr_ck {p t} {F : Unit → G α} {P : Prop} {_ : Decidable P} {q} (e : C.D (prs p t) = 0 → P) (h : C.Tr γ (F ()) q R) : C.Tr γ (ck p t >>= F) (check P q) R :=
  tk_say fun z => by rwa [check, if_pos (e z)]
theorem tr_nz {t} {F : Unit → G α} {q} (h : C.D t ≠ 0 → C.Tr γ (F ()) q R) : C.Tr γ (say (.nz t) >>= F) q R := fun _ k l a x => .nz fun e => h e _ k l a x
theorem tr_rep {lab len} {π : Cell → Option ζ} {st : List ζ → τ → Msg → ζ → τ} {F : ℕ → σ → G σ} {I : ℕ → σ → List ζ × τ → Prop}
    (h : ∀ i s b, I i s b → C.Tr γ (F i s) (.send (len b.1.length) fun m => chalL lab π fun r => .ret (b.1 ++ [r], st b.1 b.2 m r)) (I (i + 1))) :
    ∀ n i s rs t, I i s (rs, t) → C.Tr γ (rep F n i s) (roundsL lab π len st n rs t) (I (i + n))
  | 0, _, _, _, _, x => tr_ret x
  | n + 1, i, s, rs, t, x => by
    have := (h i s _ x).bind fun s' b y => tr_rep h n (i + 1) s' b.1 b.2 y
    rw [add_assoc, add_comm 1] at this
    refine (congrArg (C.Tr γ (rep F (n + 1) i s) · _) ?_).mp this
    simp only [roundsL, IP.bind, chalL]; congr; funext m; congr; funext _; congr; funext y; cases π y <;> rfl
/-! values of terms -/
@[simp] theorem D_add (a b) : C.D (a + b) = C.D a + C.D b := rfl
@[simp] theorem D_0 : C.D 0 = 0 := rfl
@[simp] theorem D_1 : C.D 1 = 1 := rfl
@[simp] theorem D_con (a) : C.D (.con a) = a := rfl
@[simp] theorem D_sc (a b) : C.D (.sc a b) = a * C.D b := rfl
@[simp] theorem D_div (a b) : C.D (.div a b) = C.D a * (C.D b)⁻¹ := rfl
@[simp] theorem D_prs (p c) : C.D (prs p c) = (p.map fun x => C.D x.1 * C.D x.2).sum + C.D c := by
  induction p with
  | nil => simp [prs]
  | cons x p ih => rw [List.map_cons, List.sum_cons, add_assoc, ← ih]; rfl
@[simp] theorem D_dot (p c) : C.D (dot p c) = (p.map fun x => C.D x.1 * C.D x.2).sum + C.D c := D_prs p c
@[simp] theorem D_mul (a b) : C.D (a * b) = C.D a * C.D b := (D_dot _ _).trans (by simp)
theorem sq_eq : ∀ j (x : Q), sq j x = x ^ 2 ^ j
  | 0, x => by simp [sq]
  | j + 1, x => by rw [sq, sq_eq j, ← pow_two, ← pow_mul, pow_succ']
@[simp] theorem D_fr (a j) : C.D (fr a j) = C.D a ^ 2 ^ j := by unfold fr; split; · simp [*]
                                                                · exact sq_eq _ _
@[simp] theorem D_sum (l : LV) : C.D (sum l) = (l.map C.D).sum := by induction l <;> simp_all [sum]
@[simp] theorem D_prod (l : LV) : ∀ x, C.D (prod x l) = C.D x * (l.map C.D).prod := by
  induction l with
  | nil => simp [prod]
  | cons y l ih => intro x; rw [prod, List.foldl_cons, ← prod, ih]; simp [mul_assoc]
theorem D_tab (t F) : C.D (tabT t F) = C.tv t (F.map C.dl) := by
  refine congrArg (C.tv t) ?_
  induction F with
  | nil => rfl
  | cons l F ih => rw [List.foldr_cons, List.map_cons, ← ih]; induction l <;> simp_all [ev2, dl, den]
theorem sum_zip (F : Q → Q → Q) (h0 : ∀ x, F x 0 = 0) (h1 : ∀ x, F 0 x = 0) : ∀ (a b : LV) n, min a.length b.length ≤ n →
    ((a.zip b).map fun x => F (C.D x.1) (C.D x.2)).sum = ∑ i ∈ range n, F (C.D (g a i)) (C.D (g b i))
  | [], _, _, _ => by simp [g, h1]
  | _ :: _, [], _, _ => by simp [g, h0]
  | x :: a, y :: b, 0, h => by simp at h
  | x :: a, y :: b, n + 1, h => by rw [sum_range_succ', List.zip_cons_cons, List.map_cons, List.sum_cons, sum_zip F h0 h1 a b n (by simp at h ⊢; omega), add_comm]; rfl
theorem D_ip (a b : LV) (c j n) (h : min a.length b.length ≤ n) : C.D (ip a b c j) = ∑ i ∈ range n, C.D (g a i) ^ 2 ^ j * C.D (g b i) + C.D c := by
  rw [ip, D_dot, ← sum_zip (fun x y => x ^ 2 ^ j * y) (by simp) (by simp) a b n h, List.zip_map_left, List.map_map]; simp [Function.comp_def]
theorem sum_R (n) (F : ℕ → Q) : ((ReferenceVerifier.R n).map F).sum = ∑ i ∈ range n, F i := rfl
theorem sum_g (l : LV) : (l.map C.D).sum = ∑ i ∈ range l.length, C.D (g l i) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.length_cons, sum_range_succ', List.map_cons, List.sum_cons, ih, add_comm]; rfl
theorem g_map {n i} (F : ℕ → Tm) (h : i < n) : g ((List.range n).map F) i = F i := by simp [g, List.getD, h]
theorem pwF_spec (x n) (hn : 0 < n) : ∀ k, (pwF x n k).length = min n (2 ^ k) ∧ ∀ i < min n (2 ^ k), C.D (g (pwF x n k) i) = C.D x ^ i
  | 0 => ⟨by simp [pwF]; omega, fun i h => by obtain rfl : i = 0 := by omega
                                              simp [pwF, g]⟩
  | k + 1 => by
    obtain ⟨a, b⟩ := pwF_spec x n hn k
    refine ⟨by simp only [pwF, List.length_append, List.length_map, List.length_take, a]; omega, fun i h => ?_⟩
    by_cases c : i < min n (2 ^ k)
    · rw [← b i c]; simp [pwF, g, List.getD, List.getElem?_append_left (a ▸ c)]
    · have := b (i - 2 ^ k) (by omega)
      have l : i - 2 ^ k < (pwF x n k).length := by omega
      simp only [g, List.getD, List.getElem?_eq_getElem l, Option.getD_some] at this
      simp only [pwF, g, List.getD]
      rw [List.getElem?_append_right (by omega), show i - (pwF x n k).length = i - 2 ^ k by omega, List.getElem?_map, List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem l]
      simp only [Option.map_some, Option.getD_some, D_mul, D_fr, this]; rw [← pow_add]; congr; omega
theorem pw_spec (x) {n} (hn : 0 < n) : (pw x n).length = n ∧ ∀ i < n, C.D (g (pw x n) i) = C.D x ^ i := by
  have := pwF_spec (C := C) x n hn (n.log2 + 1); rwa [min_eq_left Nat.lt_log2_self.le] at this
theorem eqtF_spec : ∀ f (r : LV) c, r.length ≤ f → 0 < c → (eqtF f r c).length = min c (2 ^ r.length) ∧ ∀ i < min c (2 ^ r.length), C.D (g (eqtF f r c) i) = et (C.dl r) i
  | 0, [], c, _, h | _ + 1, [], c, _, h => ⟨by simp [eqtF]; omega, fun i l => by obtain rfl : i = 0 := by simp at l; omega
                                                                                 simp [eqtF, g, et, dl, eqT]⟩
  | _ + 1, [x], c, _, h => ⟨by simp [eqtF]; omega, fun i l => by
      have : i < c ∧ i < 2 := by simpa using l
      simp only [eqtF, g, List.getD, List.getElem?_take_of_lt (show i < max c 1 by omega)]
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      all_goals simp [et, dl, eqT, CharTwo.sub_eq_add, add_comm]⟩
  | f + 1, x :: y :: r, c, l, h => by
    generalize e : x :: y :: r = u at l
    have u2 : 2 ≤ u.length := by simp [← e]
    have q : eqtF (f + 1) u c = (List.range (min c (2 ^ u.length))).map fun i => (eqtF f (u.take (u.length - u.length / 2)) ((min c (2 ^ u.length) + 2 ^ (u.length / 2) - 1) / 2 ^ (u.length / 2))).toArray.getD (i / 2 ^ (u.length / 2)) 0 *
      (eqtF f (u.drop (u.length - u.length / 2)) (min c (2 ^ u.length))).toArray.getD (i % 2 ^ (u.length / 2)) 0 := by subst e; rfl
    have p := Nat.two_pow_pos (u.length / 2); have p' := Nat.two_pow_pos u.length
    refine ⟨by rw [q]; simp, fun i t => ?_⟩
    have s : 2 ^ u.length = 2 ^ (u.length / 2) * 2 ^ (u.length - u.length / 2) := by rw [← pow_add]; congr; omega
    have k : i / 2 ^ (u.length / 2) < (min c (2 ^ u.length) + 2 ^ (u.length / 2) - 1) / 2 ^ (u.length / 2) :=
      lt_of_lt_of_le (by rw [Nat.add_div_right _ p]; omega) (Nat.div_le_div_right (show i + 2 ^ (u.length / 2) ≤ _ by omega))
    have a := (eqtF_spec f (u.take (u.length - u.length / 2)) _ (by simp; omega) ((Nat.zero_le _).trans_lt k)).2 (i / 2 ^ (u.length / 2))
      (lt_min k (by rw [List.length_take, min_eq_left (by omega)]; exact Nat.div_lt_of_lt_mul (by omega)))
    have b := (eqtF_spec f (u.drop (u.length - u.length / 2)) (min c (2 ^ u.length)) (by simp; omega) (by omega)).2 (i % 2 ^ (u.length / 2))
      (lt_min ((Nat.mod_le _ _).trans_lt t) (by rw [List.length_drop, show u.length - (u.length - u.length / 2) = u.length / 2 by omega]; exact Nat.mod_lt _ p))
    rw [q, g_map _ t, D_mul]
    conv_rhs => rw [← Nat.mod_add_div i (2 ^ (u.length / 2)), et_blk (by rw [dl_len]; omega) _ _ (Nat.mod_lt _ p), dl_len, mul_comm]
    simp only [g, dl, List.map_take, List.map_drop] at a b
    simp only [dl, ← a, ← b]; simp [List.getD]
theorem eqt_spec (r : LV) {c} (h : 0 < c) : (eqt r c).length = min c (2 ^ r.length) ∧ ∀ i < min c (2 ^ r.length), C.D (g (eqt r c) i) = et (C.dl r) i := eqtF_spec _ r c le_rfl h
theorem eqt_full (r : LV) : (eqt r).length = 2 ^ r.length ∧ ∀ i < 2 ^ r.length, C.D (g (eqt r) i) = et (C.dl r) i := by simpa using eqt_spec (C := C) r (Nat.two_pow_pos r.length)
theorem eql_spec (r : LV) {c} (h : 0 < c) : (eql r c).length = min c (2 ^ r.length) ∧ ∀ i < min c (2 ^ r.length), C.D (g (eql r c) i) = eqT (C.dl r) i := by
  simpa [et, dl, eql] using eqt_spec (C := C) r.reverse h
/-- rounds -/
def RR (C : Cx Msg Cell) (n : ℕ) (a : LV × Tm) (b : List Q × Q) : Prop := b = (C.dl a.1, C.D a.2) ∧ a.1.length = n
theorem rr_step {i} {s : LV × Tm} {r v} {u : Q} (l : s.1.length = i) (e : u = C.D v) : C.RR (i + 1) (s.1 ++ [r], v) (C.dl s.1 ++ [C.D r], u) := ⟨by simp [dl, e], by simp [l]⟩
theorem tw : (2 : Q) = 0 := two0
theorem D_quad (v m r) : quad (C.D v) (C.D (g m 0)) (C.D (g m 1)) (C.D r) = C.D (Fmt.quad v m r) := by simp [quad, Fmt.quad, tw, CharTwo.sub_eq_add]; ring
variable {f : Fmt}
theorem rounds_from (n) (s : LV × Tm) : C.Tr γ (rep (fun _ s => do let m ← rcv 2; let r ← f.ch 1; pure (s.1 ++ [r], Fmt.quad s.2 m r)) n 0 ([], s.2))
    (roundsL (1 + f.X + 64) ((C.c.src f.X).ch 1) (fun _ => 4) (fun _ v m r => quad v (C.dK m 0) (C.dK m 1) r) n (C.dl s.1) (C.D s.2)) fun a b => b = (C.dl (s.1 ++ a.1), C.D a.2) ∧ a.1.length = n := by
  have := tr_rep (C := C) (γ := γ) (I := fun i (a : LV × Tm) b => b = (C.dl (s.1 ++ a.1), C.D a.2) ∧ a.1.length = i) (lab := 1 + f.X + 64) (len := fun _ => 4) (π := (C.c.src f.X).ch 1)
    (st := fun _ v m r => quad v (C.dK m 0) (C.dK m 1) r) (F := fun _ s => do let m ← rcv 2; let r ← f.ch 1; pure (s.1 ++ [r], Fmt.quad s.2 m r))
    (by rintro i a _ ⟨rfl, l⟩; exact tr_snd (n := 2) fun m _ => tr_ch fun r => tr_ret ⟨by simp [dl, dK_enc, ← D_quad, C.dec, D_g], by simp [l]⟩) n 0 ([], s.2) (C.dl s.1) (C.D s.2) ⟨by simp, rfl⟩
  rwa [zero_add] at this
theorem rounds_tr (n v) {u} (e : u = C.D v) : C.Tr γ (f.rounds n v) (qr C.dK (C.c.src f.X) f.X n u) (C.RR n) := e ▸ rounds_from n ([], v)
theorem cubs_tr (n v) {u} (e : u = C.D v) : C.Tr γ (f.cubs n v) (roundsL (2 + f.X + 64) ((C.c.src f.X).ch 2) (fun _ => 6) (fun _ v m r => cub v (C.dK m) r) n [] u) (C.RR n) := by
  have := tr_rep (C := C) (γ := γ) (I := C.RR) (lab := 2 + f.X + 64) (len := fun _ => 6) (π := (C.c.src f.X).ch 2) (st := fun _ v m r => cub v (C.dK m) r)
    (F := fun _ s => do let m ← rcv 3; let r ← f.ch 2; pure (s.1 ++ [r], Fmt.cub s.2 m r))
    (by rintro i a _ ⟨rfl, l⟩; exact tr_snd (n := 3) fun m _ => tr_ch fun r => tr_ret (rr_step l (by simp [cub, Fmt.cub, dK_enc]; ring))) n 0 ([], v) [] u ⟨e ▸ rfl, rfl⟩
  rwa [zero_add] at this
end Cx
end TowerProofs.ReferenceVerifier
