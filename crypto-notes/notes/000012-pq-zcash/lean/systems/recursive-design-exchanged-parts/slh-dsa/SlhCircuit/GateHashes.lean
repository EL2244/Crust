import SlhCircuit.SeedState
namespace SlhRows
open Fast
open TowerField
variable {E : Env} {w : Nat → K}
theorem ev_app (a b) : ev w (a ++ b) = ev w a ^^^ ev w b := by induction a <;> simp_all [ev, BitVec.xor_assoc]
theorem xor_kmul (a b c) : kmul (a ^^^ b) c = kmul a c ^^^ kmul b c := by rw [kmul_comm, kmul_xor, kmul_comm c, kmul_comm c]
theorem ev_ins (e l) : ev w (insK e l) = ev w (e :: l) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    unfold insK; split; rfl; split
    · next h => simp only [ev, xor_kmul, h, BitVec.xor_assoc]
    · simp only [ev] at *; rw [ih]; ac_rfl
theorem nilK_ok {l} (h : nilK l = true) : ev w l = 0#64 := by
  have a : ∀ l, ev w (l.foldr insK []) = ev w l := by intro l; induction l <;> simp_all [ev_ins, ev]
  have b : ∀ l : Lk, l.all (·.2 == 0#64) = true → ev w l = 0#64 := by
    intro l; induction l with
    | nil => intro; rfl
    | cons e l ih => intro h; simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h; rw [ev, h.1, ih h.2]; simp
  rw [← a]; exact b _ h
theorem lcv_cmp (l) : lcv w l = ⟨ev w (cmp 0 l), ev w (cmp 1 l), ev w (cmp 2 l)⟩ := by
  induction l with
  | nil => rfl
  | cons e l ih => rw [lcv, ih]; simp [fadd, fmul, cmp, ev]
theorem nil2 {a b} (h : nilK (a ++ b) = true) : ev w a = ev w b := by have := nilK_ok (w := w) h; rwa [ev_app, BitVec.xor_eq_zero_iff] at this
theorem is3_ok {r a} (h : is3 r a = true) : lcv w r = ev3 w a := by
  simp only [is3, Bool.and_eq_true] at h; rw [lcv_cmp, nil2 h.1.1, nil2 h.1.2, nil2 h.2]; rfl
@[simp] theorem ev_var (c) : ev w (var c) = w c := by simp [var, ev]
abbrev OK {α} (m : G α) (P : α → Prop) := Ok (fun _ => True) m P
theorem Ok.and {σ α} {I : σ → Prop} {m : StateT σ Option α} {P Q} (h : Ok I m P) (g : Ok I m Q) : Ok I m fun a => P a ∧ Q a := fun s a t hs e => ⟨⟨(h s a t hs e).1, (g s a t hs e).1⟩, (h s a t hs e).2⟩
theorem fail_ok {α} {P : α → Prop} : OK (fun _ => none) P := fun _ _ _ _ e => by cases e
structure S0' (E : Env) (w : Nat → K) : Prop where
  mul : ∀ r ∈ E.mul, fmul (lcv w r.1) (lcv w r.2.1) = lcv w r.2.2
  lin : ∀ r ∈ E.lin, lcv w r = T.zero
  one : w E.one = 1#64
structure SS (E : Env) (w : Nat → K) : Prop extends S0' E w where
  rf : ∀ q < E.nc, RF E.lay.runs fun i => w (col E q i)
theorem getD_mem {α} (a : Array α) (i d) : a.getD i d ∈ a ∨ a.getD i d = d := by
  unfold Array.getD; split
  · exact .inl (Array.getElem_mem _)
  · exact .inr rfl
def Bit (w : Nat → K) : Bt → Prop | .c n => w n = 0#64 ∨ w n = 1#64 | .k _ => True
def Bits (w : Nat → K) (l : List Bt) : Prop := ∀ b ∈ l, Bit w b
abbrev vb (w : Nat → K) (l : List Bt) : B := l.map (bv w)
abbrev evs (w : Nat → K) (l : List Lk) : List K := l.map (ev w)
theorem Bits.app {a b} (h : Bits w a) (g : Bits w b) : Bits w (a ++ b) := fun x m => (List.mem_append.1 m).elim (h x) (g x)
theorem Bits.take {a} (h : Bits w a) (n) : Bits w (a.take n) := fun x m => h x (List.mem_of_mem_take m)
theorem Bits.drop {a} (h : Bits w a) (n) : Bits w (a.drop n) := fun x m => h x (List.mem_of_mem_drop m)
theorem Bits.rev {a} (h : Bits w a) : Bits w a.reverse := fun x m => h x (List.mem_reverse.1 m)
theorem Bits.kb (l) : Bits w (kb l) := fun x m => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 m; trivial
theorem Bits.nil : Bits w [] := fun _ m => by cases m
theorem Bits.pd {a} (h : Bits w a) (n) : Bits w (pd n a) := (Bits.kb _).app h
@[simp] theorem vb_kb (l) : (kb l).map (bv w) = l := by simp [kb, Function.comp_def, bv]
@[simp] theorem kb_len (l) : (kb l).length = l.length := by simp [kb]
theorem vb_pd {n l} (h : l.length ≤ n) : vb w (pd n l) = nb n (toN (vb w l)) := by
  rw [← nb_pd (by simpa using h)]; simp [pd]
theorem pd_len {n} {l : List Bt} (h : l.length ≤ n) : (pd n l).length = n := by simp [pd]; omega
theorem xor_add (n a b : Nat) (h : a < 2 ^ n) : BitVec.ofNat 64 (2 ^ n * b) ^^^ BitVec.ofNat 64 a = BitVec.ofNat 64 (2 ^ n * b + a) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, Nat.testBit_two_pow_mul_add _ h, Nat.testBit_two_pow_mul]
  split
  · simp [show ¬ n ≤ i by omega]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega)))]; simp; omega
theorem two_eq (n) : BitVec.twoPow 64 n = BitVec.ofNat 64 (2 ^ n * 1) := by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_twoPow]
def Tie (w : Nat → K) (r : List Lk) (v : List In) : Prop := List.Forall₂ (fun a (i : In) => ∀ x, i = some x → ev w a = ev w x) r v
theorem Tie.some {r v} (h : Tie w r (v.map some)) : evs w r = evs w v := by
  induction v generalizing r with
  | nil => cases h; rfl
  | cons a v ih => cases h with | cons p q => simp only [List.map_cons, p a rfl]; congr 1; exact ih q
theorem msgW_congr {u v : Nat → K} (h : ∀ j ≤ 8, u j = v j) (i) (hi : i < 16) : msgW u i = msgW v i := by
  unfold msgW; rw [h (i / 2) (by omega), h (i / 2 + 1) (by omega)]
theorem stW_congr {u v : Nat → K} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) (h3 : u 3 = v 3) : stW u = stW v := by simp only [stW, h0, h1, h2, h3]
abbrev stE (w : Nat → K) (s : Nat → Lk) : St W := stW fun i => ev w (s i)
section
variable (S : S0' E w)
include S
theorem ev_ck (c) : ev w (ck E c) = c := by simp [ck, ev, S.one]
theorem eqk_ok {a b} : OK (eqk E a b) fun _ => ev w a = ev w b := by
  refine need_ok.imp fun _ h => ?_
  have z : lcv w (E.lin.getD (E.find (a ++ b) / 3) []) = T.zero := (getD_mem _ _ _).elim (S.lin _) fun e => by rw [e]; rfl
  have e := nil2 (w := w) h
  generalize E.lin.getD _ _ = r at *
  rw [lcv_cmp] at z; simp only [T.zero, T.mk.injEq] at z
  rw [ev_app] at e; rw [← BitVec.xor_eq_zero_iff, e]
  have : E.find (a ++ b) % 3 < 3 := Nat.mod_lt _ (by omega)
  generalize E.find (a ++ b) % 3 = j at *; interval_cases j
  exacts [z.1, z.2.1, z.2.2]
theorem mulR_ok {a b c} : OK (mulR E a b c) fun _ => fmul (ev3 w a) (ev3 w b) = ev3 w c := by
  intro s x t _ e; refine ⟨?_, trivial⟩; unfold mulR at e; dsimp only at e; split at e
  · next h =>
    simp only [Bool.and_eq_true] at h; rw [← is3_ok h.1.1, ← is3_ok h.1.2, ← is3_ok h.2]
    exact (getD_mem _ _ _).elim (S.mul _) fun e => by rw [e]; simp [lcv, fmul, T.zero]
  · cases e
theorem bit3_ok {a b c} : OK (bit3 E a b c) fun _ => ∀ x ∈ [a, b, c], ev w x = 0#64 ∨ ev w x = 1#64 := by
  refine (mulR_ok S).imp fun _ h => ?_
  simp only [ev3, fmul, T.mk.injEq, ev_app, kmul_comm (ev w c) (ev w b), kmul_comm (ev w b) (ev w a), kmul_comm (ev w c) (ev w a), BitVec.xor_self, BitVec.xor_zero, BitVec.zero_xor] at h
  obtain ⟨p, q, r⟩ := h
  rw [q, BitVec.xor_comm (kmul (ev w a) _), BitVec.xor_assoc (kmul (ev w b) _), BitVec.xor_self, BitVec.xor_zero, BitVec.xor_left_inj] at r
  simp only [List.mem_cons, forall_eq_or_imp, ← kmul_idem]; exact ⟨p, r, q, fun _ m => by cases m⟩
theorem bitR_ok : ∀ l, OK (bitR E l) fun _ => Bits w (l.map .c)
  | a :: b :: c :: t => .bind (bit3_ok S) fun _ h => (bitR_ok t).imp fun _ g => by
      simp only [List.mem_cons, forall_eq_or_imp, ev_var, Bits, List.map_cons] at *; exact ⟨h.1, h.2.1, h.2.2.1, g⟩
  | [a, b] => (bit3_ok S).imp fun _ h => by
      simp only [List.mem_cons, forall_eq_or_imp, ev_var, Bits, List.map_cons] at *; exact ⟨h.1, h.2.1, fun _ m => by cases m⟩
  | [a] => (bit3_ok S).imp fun _ h => by
      simp only [List.mem_cons, forall_eq_or_imp, ev_var, Bits, List.map_cons] at *; exact ⟨h.1, fun _ m => by cases m⟩
  | [] => .pure Bits.nil
theorem bits_ok (o n) : OK (bits E o n) fun l => Bits w l ∧ l.length = n := .bind (bitR_ok S _) fun _ h => .pure ⟨h, by simp⟩
theorem tm_ev (c) {b} (h : Bit w b) : ev w (tm E c b) = if bv w b then c else 0#64 := by
  cases b with
  | c n => rcases h with h | h <;> simp [tm, ev, bv, h]
  | k b => cases b <;> simp [tm, ev, bv, S.one]
theorem msb_ev {l} (h : Bits w l) : ev w (msb E l) = BitVec.ofNat 64 (toN (vb w l)) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [msb, ev_app, tm_ev S _ (h b (by simp)), ih fun x m => h x (by simp [m]), vb, vb, List.map_cons, toN_cons, ← xor_add _ _ _ (toN_lt _), two_eq, List.length_map]
    cases bv w b <;> rfl
theorem msb64 {l} (h : Bits w l) (n : l.length = 64) : b64 (ev w (msb E l)) = vb w l := by rw [msb_ev S h, b64_toN (by simpa using n)]
theorem words_ev (n) : ∀ {l}, Bits w l → l.length = 64 * n → bitsL (evs w (wordsOf E n l)) = vb w l := by
  induction n with
  | zero => intro l _ e; rw [List.length_eq_zero_iff.1 e]; rfl
  | succ n ih =>
    intro l h e; rw [wordsOf, evs, List.map_cons, bitsL_cons, msb64 S (h.take _) (by simp; omega), ih (h.drop _) (by simp; omega), ← List.map_append, List.take_append_drop]
theorem tie_ok {c a} : OK (tie E c a) fun _ => ∀ x, a = some x → ev w (var c) = ev w x := by
  cases a with
  | none => exact .pure fun _ e => by cases e
  | some a => exact (eqk_ok S).imp fun _ h x e => by cases e; exact h
theorem eqs_ok : ∀ a b, OK (eqs E a b) fun _ => evs w a = evs w b
  | a :: s, b :: t => .bind (eqk_ok S) fun _ h => (eqs_ok s t).imp fun _ g => by simp only [evs, List.map_cons, h] at *; rw [g]
  | [], [] => .pure rfl
  | [], _ :: _ => fail_ok
  | _ :: _, [] => fail_ok
theorem split_ok (o v) : OK (split E o v) fun b => Bits w b ∧ vb w b = bitsL (evs w v) :=
  .bind (bits_ok S _ _) fun _ h => .bind (eqs_ok S _ _) fun _ e => .pure ⟨h.1, by rw [e, words_ev S _ h.1 h.2]⟩
theorem w2_ev (z) {i} (h : Bits w i) (n : i.length ≤ 32) : b64 (ev w (w2 E z i)) = nb 32 z ++ nb 32 (toN (vb w i)) := by
  rw [w2, msb64 S ((Bits.kb _).app (h.pd _)) (by simp [pd_len n]), ← vb_pd n]; simp
def AD (w : Nat → K) (L T ty a : Nat) (v0 v1 : Lk) : Prop := b64 (ev w v0) ++ b64 (ev w v1) = zs 16 ++ (nb 8 L ++ nb 64 T ++ nb 8 ty ++ nb 32 a)
theorem addr_ok (j ty) {tb lb} (ht : Bits w tb) (hl : Bits w lb) : OK (addr E j ty tb lb) fun e =>
    AD w j (toN (vb w tb)) ty (if ty = 2 then 0 else toN (vb w lb)) (var (ad E j 0)) e ∧ w (ad E j 2) = BitVec.ofNat 64 (toN (vb w lb)) ∧ lb.length ≤ 3 := by
  refine .bind need_ok fun _ n => .bind (eqk_ok S) fun _ a => .bind (eqk_ok S) fun _ b => .bind (eqk_ok S) fun _ c => .bind (eqk_ok S) fun _ d => .pure ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq] at n
  refine ⟨?_, by rw [← msb_ev S hl, ← c, ev_var], n.2⟩
  have p := pd_len n.1
  have q : Bits w (if ty = 2 then [] else lb) ∧ (if ty = 2 then [] else lb).length ≤ 32 ∧ toN (vb w (if ty = 2 then [] else lb)) = if ty = 2 then 0 else toN (vb w lb) := by
    split
    · exact ⟨Bits.nil, by simp, rfl⟩
    · exact ⟨hl, by omega, rfl⟩
  have e : ev w (var (ad E j 1) ++ (ck E (BitVec.ofNat 64 ty <<< 32) ++ if ty = 2 then [] else var (ad E j 2))) = _ := Eq.trans (by rw [ev_app, ev_app, ev_app, ev_app, b]; split; rfl; rw [c]) d
  rw [AD, e, a, msb64 S ((Bits.kb _).app ((Bits.kb _).app ((ht.pd _).take _))) (by simp [p]), msb64 S (((ht.pd _).drop _).app ((Bits.kb _).app (q.1.pd _))) (by simp [p, pd_len q.2.1]), ← q.2.2, ← vb_pd n.1, ← vb_pd q.2.1]
  simp only [vb, List.map_append, vb_kb, List.append_assoc]; rw [← List.append_assoc (List.map _ (List.take _ _)), ← List.map_append, List.take_append_drop]
end
variable (S : SS E w)
include S
theorem nextG_ok : OK (nextG E) fun p => GF fun i => w (p i) := by
  intro s x t _ e; refine ⟨?_, trivial⟩; unfold nextG at e; split at e <;> cases e
  exact (S.rf _ (by omega)).g _ (Nat.mod_lt _ (by omega))
theorem hash_ok (n) : ∀ s v, OK (hash E n s v) fun r => stE w r.2 = hw n (stE w s) (evs w r.1) ∧ Tie w r.1 v := by
  have Z := S.toS0'
  induction n with
  | zero =>
    intro s v; unfold hash; split
    · exact .pure ⟨rfl, .cons (fun _ e => by cases e; rfl) .nil⟩
    · omega
    · exact fail_ok
  | succ n ih =>
    intro s v; unfold hash; split
    · omega
    · next e =>
      cases e
      refine .bind (nextG_ok S) fun p g => .bind (eqk_ok Z) fun _ s0 => .bind (eqk_ok Z) fun _ s1 => .bind (eqk_ok Z) fun _ s2 => .bind (eqk_ok Z) fun _ s3 => ?_
      refine .bind (tie_ok Z) fun _ t0 => .bind (tie_ok Z) fun _ t1 => .bind (tie_ok Z) fun _ t2 => .bind (tie_ok Z) fun _ t3 => .bind (tie_ok Z) fun _ t4 => .bind (tie_ok Z) fun _ t5 => .bind (tie_ok Z) fun _ t6 => .bind (tie_ok Z) fun _ t7 => .bind (tie_ok Z) fun _ t8 => .bind (ih _ _) fun r h => .pure ?_
      obtain ⟨r, o⟩ := r; obtain ⟨h, k⟩ := h; cases k with | cons k1 k2 =>
      have k1 := k1 _ rfl
      refine ⟨?_, .cons t0 (.cons t1 (.cons t2 (.cons t3 (.cons t4 (.cons t5 (.cons t6 (.cons t7 (.cons (fun x e => k1.trans (t8 x e)) k2))))))))⟩
      simp only [ev_var] at s0 s1 s2 s3 k1
      rw [h, hw_succ]; simp only [stE, ev_var]; rw [GF] at g; rw [g]
      refine congrArg₂ _ (Eq.trans (comp_congr _ (msgW_congr fun j hj => ?_)) (congrArg (comp · _) (stW_congr s0 s1 s2 s3))) rfl
      interval_cases j <;> simp only [evs, List.map_cons, List.getD_cons_zero, List.getD_cons_succ, ev_var, k1]
    · exact fail_ok
theorem sha_ok (n s) {b} (h : Bits w b) : OK (sha E n s b) fun o => b.length = 512 * n ∧ ∃ V, Str V (vb w b) ∧ stE w o = hw n (stE w s) V := by
  refine .bind need_ok fun _ l => .bind (hash_ok S _ _ _) fun r g => .pure ?_
  have l := of_decide_eq_true l
  refine ⟨l, _, ⟨zs 48, ?_⟩, g.1⟩
  rw [g.2.some, words_ev S.toS0' _ ((Bits.kb _).app (h.app (Bits.kb _))) (by simp [l]; omega)]; simp
theorem thG_ok {seed h} (M : Mid seed (stE w h)) {v0 v1 v2 L T ty a b c} (A : AD w L T ty a v0 v1) (A2 : b64 (ev w v2) = nb 32 b ++ nb 32 c) (x) :
    OK (thG E h v0 v1 v2 x) fun y => Tie w y.1 x ∧ b2 w y.2.1 y.2.2 = th seed (adr L T ty a b c) (bitsL (evs w y.1)) := by
  refine .bind need_ok fun _ n => .bind (hash_ok S _ _ _) fun r g => .pure ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq] at n
  obtain ⟨r, o⟩ := r; obtain ⟨g, k⟩ := g
  cases k with | cons k0 k => cases k with | cons k1 k => cases k with | cons k2 k =>
  rename_i a0 a1 a2 r
  have t1 : Tie w (r.take x.length) x := List.forall₂_take_append _ _ _ k
  have t2 := Tie.some (List.forall₂_drop_append _ _ _ k)
  have e : ∀ c : List K, evs w (c.map (ck E)) = c := fun c => by simp [evs, Function.comp_def, ev_ck S.toS0']
  rw [e] at t2
  have l : 512 + (adr L T ty a b c ++ bitsL (evs w (r.take x.length))).length = 688 + 64 * x.length := by
    rw [List.length_append, adr_len, bitsL_len, List.length_map, t1.length_eq]; omega
  refine ⟨t1, ?_⟩
  simp only [List.drop_succ_cons, List.drop_zero] at *
  rw [th_eq (V := evs w (a0 :: a1 :: a2 :: r)) (n := (x.length + 11) / 8) M ⟨zs 48, ?_⟩ (by rw [l]; omega), ← g, outB_st, List.take_left' (by simp)]; rfl
  rw [l]; conv => lhs; rw [← List.take_append_drop x.length r]
  simp only [evs, List.map_cons, List.map_append, bitsL_cons, bitsL_app, k0 _ rfl, k1 _ rfl, k2 _ rfl]
  rw [show List.map _ _ = _ from t2, n.1, ← List.append_assoc, A, A2, adr]; simp only [List.append_assoc]
end SlhRows
