import TowerProofs.LayeredGateArgument
/-! The layered gate argument, with the jagged layout, any depth. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open IP
variable {K Msg Cell : Type} [Field K] [Fintype K] [CharP K 2] (dK : Msg → ℕ → K) (s : Src K Cell)
abbrev T4 (K : Type) := ℕ → ℕ → ℕ → ℕ → K
/-- A layered system. Instances are (i < 4, d < 128, e < 2^ne); gates x < 2^13 in round order. Form k = 0, 1, 2 (A, B, C) of gate x
in layer l has coefficients w on the committed bits (slot + 2^ns u), t on the gates below, c on the constants ct. -/
structure Sys (K : Type) where
  ne : ℕ
  ns : ℕ → ℕ
  (w t c : ℕ → T3 K)
  ct : ℕ → T4 K
  pl : ℕ → ℕ → ℕ → ℕ → ℕ → Option ℕ
  out : ℕ → Bool
structure Claim (K : Type) where
  v : K
  (U w : ℕ → K)
def Claim.False (nJ : ℕ) (W : ℕ → ℕ → K) (c : Claim K) : Prop := c.v ≠ ip 11 c.U (Sf nJ W c.w)
theorem folds_flat (a b : List K) (X : ℕ → ℕ → K) (j) : folds (a ++ b) (fun y => X (y % 2 ^ a.length) (y / 2 ^ a.length)) j
    = folds b (fun x => ∑ e ∈ range (2 ^ a.length), eqT a e * X e x) j := by
  rw [folds_append]; congr; funext x; rw [folds_eq]
  refine sum_congr rfl fun e he => ?_
  have := mem_range.mp he
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt this, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt this, zero_add]
theorem eq_nz {n} {f : ℕ → K} (h : ∃ i < 2 ^ n, f i ≠ 0) :
    (pr fun c : Fin n → K => ∑ i ∈ range (2 ^ n), eqT (List.ofFn c) i * f i = 0) ≤ n / Fintype.card K := by
  refine (pr_mono fun c e => ?_).trans (folds_nz n 1 (by simpa using h))
  simpa [folds_eq] using e
theorem ip_rounds [Fintype Cell] {ε} {ch : Cell → Option K} (hc : Draw ε (2 / Fintype.card K) ch) {n m v} {U S : ℕ → K} (h : v ≠ ip (n + m) U S) :
    Safe ε (fun a => a.2 ≠ ip m (folds a.1 U) (folds a.1 S) ∧ a.1.length = n) (qrounds dK ch n v) := by
  simpa using qrounds_safe dK hc (fun n rs => ip (n + m) (folds rs U) (folds rs S)) (fun n rs => by simpa using ip_deg _ _ _)
    (fun n rs => by rw [add_right_comm]; simpa using ip_succ _ _ _) h
namespace Sys
variable (Y : Sys K) (C : LC K) (nJ : ℕ) (W : ℕ → ℕ → K)
def wv (l : ℕ) : T4 K := fun i d e n => rd nJ W (Y.pl l i d e (n % 2 ^ Y.ns l)) (n / 2 ^ Y.ns l)
def form (l k : ℕ) (T : T4 K) : T4 K := fun i d e x =>
  ip (Y.ns l + 11) (Y.w l k x) (Y.wv nJ W l i d e) + ip 13 (Y.t l k x) (T i d e) + ip 7 (Y.c l k x) (Y.ct l i d e)
/-- low (l + 1) = the gate table of layer l -/
def low : ℕ → T4 K
  | 0 => 0
  | l + 1 => fun i d e x => Y.form nJ W l 0 (low l) i d e x * Y.form nJ W l 1 (low l) i d e x + Y.form nJ W l 2 (low l) i d e x
def Nz (T : T4 K) : Prop := ∃ i < 4, ∃ d < 128, ∃ e < 2 ^ Y.ne, ∃ x < 2 ^ 13, T i d e x ≠ 0
def outs (T : T4 K) : T4 K := fun i d e x => if Y.out x then T i d e x else 0
/-- the relation at depth n + 1: the top table vanishes, the lower ones on the output gates -/
def Rows (n : ℕ) : Prop := ¬ Y.Nz (Y.low nJ W (n + 1)) ∧ ∀ l ≤ n, ¬ Y.Nz (Y.outs (Y.low nJ W l))
structure Bits : Prop where
  w : ∀ l k x n, Bit (Y.w l k x n)
  t : ∀ l k x n, Bit (Y.t l k x n)
  c : ∀ l k x n, Bit (Y.c l k x n)
  ct : ∀ l i d e n, Bit (Y.ct l i d e n)
def flat (T : T4 K) : T3 K := fun i d y => T i d (y % 2 ^ Y.ne) (y / 2 ^ Y.ne)
/-- fold over the instances -/
def fl (z : K) (r : List K) (T : T4 K) (x : ℕ) : K := ∑ d ∈ range 128, C.lag 7 z d * ∑ i ∈ range 4, C.RV i * ∑ e ∈ range (2 ^ Y.ne), eqT r e * T i d e x
def Wt (r : List K) (kp : ℕ → K) (th : K) (y : ℕ) : K := eqT r (y % 2 ^ Y.ne) * (kp (y / 2 ^ Y.ne % 128) * th ^ rev6 (y / 2 ^ Y.ne / 128))
def tp (M : T3 K) (al : K) (p : List K) (n : ℕ) : K := ∑ x ∈ range (2 ^ 13), eqT p x * (M 2 x n + al * (M 0 x n + al * M 1 x n))
structure Mid (K : Type) where
  z : K
  r : List K
  (U UW : ℕ → K)
  v : K
noncomputable def front (l : ℕ) (τ o : ℕ → K) (Wt : ℕ → K) (v : K) : IP Msg Cell (Mid K) :=
  (C.core dK s (Y.ne + 13) τ o Wt v).bind fun a => chal (s.ch 2) fun al =>
    let r := a.2.1.take Y.ne; let p := a.2.1.drop Y.ne
    .ret ⟨a.1, r, tp (Y.w l) al p, fun x => tp (Y.t l) al p x + al ^ 3 * if Y.out x then eqT p x else 0,
      a.2.2 2 + al * (a.2.2 0 + al * a.2.2 1) + ip 7 (tp (Y.c l) al p) (Y.fl C a.1 r (Y.ct l))⟩
noncomputable def slot (l : ℕ) (a : Mid K) (v : K) : IP Msg Cell (Claim K) :=
  (qrounds dK (s.ch 1) (Y.ns l) v).bind fun b => .ret ⟨b.2, folds b.1 a.U,
    push (range (2 ^ Y.ns l) ×ˢ range 128 ×ˢ range 4 ×ˢ range (2 ^ Y.ne)) (fun x => eqT b.1 x.1 * (C.lag 7 a.z x.2.1 * (C.RV x.2.2.1 * eqT a.r x.2.2.2)))
      fun x => Y.pl l x.2.2.1 x.2.1 x.2.2.2 x.1⟩
noncomputable def layers : ℕ → (τ o Wt : ℕ → K) → K → IP Msg Cell (ℕ → Claim K)
  | 0, τ, o, Wt, v => (Y.front dK s C 0 τ o Wt v).bind fun a => (Y.slot dK s C 0 a a.v).bind fun c => .ret fun _ => c
  | l + 1, τ, o, Wt, v => (Y.front dK s C (l + 1) τ o Wt v).bind fun a => send 16 fun m => (qrounds dK (s.ch 1) 7 (dK m 0)).bind fun q =>
      send 1024 fun b => check (q.2 = ∑ z ∈ range 64, folds q.1 a.UW (rev6 z) * dK b z) <| (Y.slot dK s C (l + 1) a (a.v + dK m 0)).bind fun c =>
      check (1 + q.1.getD 6 0 ≠ 0) <| chal (s.ch 6) fun th =>
      (layers l C.RV (C.lag 7 a.z) (Y.Wt a.r (fun p => eqT q.1 p / (1 + q.1.getD 6 0)) th) ((∑ z ∈ range 64, th ^ z * dK b z) / (1 + q.1.getD 6 0))).bind
        fun o => .ret fun j => if j = l + 1 then c else o j
abbrev Top (K : Type) (n : ℕ) := K × (Fin 6 → K) × (Fin n → K) × (Fin 2 → K) × (Fin 7 → K)
noncomputable def run (top : Cell → Option (Top K Y.ne)) (n : ℕ) : IP Msg Cell (ℕ → Claim K) :=
  chal top fun c => Y.layers dK s C n (eqT (List.ofFn c.2.2.2.1)) (eqT (List.ofFn c.2.2.2.2))
    (Y.Wt (List.ofFn c.2.2.1) (fun p => eqT (List.ofFn c.2.1) (p % 64) * c.1 ^ (64 * (p / 64))) c.1) 0
theorem ip_Wt (r kp th) (T : ℕ → ℕ → K) : ip (Y.ne + 13) (Y.Wt r kp th) (fun y => T (y % 2 ^ Y.ne) (y / 2 ^ Y.ne))
    = ∑ e ∈ range (2 ^ Y.ne), eqT r e * ∑ z ∈ range 64, th ^ z * ∑ p ∈ range 128, kp p * T e (p + 128 * rev6 z) := by
  rw [ip, pow_add, sum_split, sum_comm]
  refine sum_congr rfl fun e he => ?_
  have := mem_range.mp he
  rw [show 2 ^ 13 = 128 * 64 by norm_num, sum_split, ← sum_rev6, mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have hp := mem_range.mp hp
  rw [Wt, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt this, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt this, zero_add,
    show (p + 128 * rev6 z) % 128 = p by omega, show (p + 128 * rev6 z) / 128 = rev6 z by omega, (rev6_inv z (mem_range.mp hz)).2]; ring
theorem mle_flat (z) {ρ : List K} (h : ρ.length = Y.ne + 13) (T : T4 K) :
    mle ρ (C.skip z (Y.flat T)) = ∑ x ∈ range (2 ^ 13), eqT (ρ.drop Y.ne) x * Y.fl C z (ρ.take Y.ne) T x := by
  have l : (ρ.take Y.ne).length = Y.ne := by simp [h]
  have := folds_flat (ρ.take Y.ne) (ρ.drop Y.ne) (fun e x => ∑ d ∈ range 128, C.lag 7 z d * ∑ i ∈ range 4, C.RV i * T i d e x) 0
  rw [List.take_append_drop, l, folds_eq (ρ.drop _), List.length_drop, h, Nat.add_sub_cancel_left] at this
  refine this.trans (sum_congr rfl fun x _ => ?_)
  congr 1; simp only [fl, mul_sum, mul_zero, add_zero]
  rw [sum_comm]; refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
theorem fl_ip (z r n) (M : ℕ → ℕ → K) (T : T4 K) (x) : Y.fl C z r (fun i d e x => ip n (M x) (T i d e)) x = ip n (M x) (Y.fl C z r T) := by
  simp only [fl, ip, mul_sum]
  rw [sum_comm (s := range (2 ^ n))]; refine sum_congr rfl fun d _ => ?_
  rw [sum_comm (s := range (2 ^ n))]; refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := range (2 ^ n))]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
theorem fl_form (z r l k T x) : Y.fl C z r (Y.form nJ W l k T) x = ip (Y.ns l + 11) (Y.w l k x) (Y.fl C z r (Y.wv nJ W l))
    + ip 13 (Y.t l k x) (Y.fl C z r T) + ip 7 (Y.c l k x) (Y.fl C z r (Y.ct l)) := by
  rw [← fl_ip, ← fl_ip, ← fl_ip]; simp only [fl, form, mul_add, sum_add_distrib]
theorem ip_tp (n M al p) (S : ℕ → K) : ip n (tp M al p) S = ∑ x ∈ range (2 ^ 13), eqT p x * (ip n (M 2 x) S + al * (ip n (M 0 x) S + al * ip n (M 1 x) S)) := by
  simp only [ip, tp, sum_mul, mul_sum, ← sum_add_distrib]; rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
variable {Y C nJ W} (hY : Y.Bits) (hW : ∀ J u, Bit (W J u))
include hY hW
theorem form_bit {l k T} (h : ∀ i d e x, Bit (T i d e x)) (i d e x) : Bit (Y.form nJ W l k T i d e x) :=
  ((Bit.sum _ fun _ _ => (hY.w ..).mul (rd_bit hW _ _)).add (Bit.sum _ fun _ _ => (hY.t ..).mul (h ..))).add (Bit.sum _ fun _ _ => (hY.c ..).mul (hY.ct ..))
theorem low_bit : ∀ l i d e x, Bit (Y.low nJ W l i d e x)
  | 0, _, _, _, _ => .inl rfl
  | l + 1, _, _, _, _ => ((form_bit hY hW (low_bit l) ..).mul (form_bit hY hW (low_bit l) ..)).add (form_bit hY hW (low_bit l) ..)
variable [Fintype Cell] {ε : ℝ} {s} (hC : C.OK) (hs : s.OK ε)
include hC hs
theorem front_safe {l τ o Wt v} (h : v ≠ LC.CF (Y.ne + 13) τ o Wt (Y.flat (Y.low nJ W (l + 1))) ∨ Y.Nz (Y.outs (Y.low nJ W l))) :
    Safe ε (fun a => a.v ≠ ip (Y.ns l + 11) a.U (Y.fl C a.z a.r (Y.wv nJ W l)) + ip 13 a.UW (Y.fl C a.z a.r (Y.low nJ W l))) (Y.front dK s C l τ o Wt v) := by
  let F := fun k => Y.flat (Y.form nJ W l k (Y.low nJ W l))
  have b : ∀ k i d y, Bit (F k i d y) := fun k i d y => form_bit hY hW (low_bit hY hW l) ..
  refine Safe.bind (φ := fun a => a.2.1.length = Y.ne + 13 ∧ ∃ i < 4, [a.2.2 2, a.2.2 0, a.2.2 1, 0].getD i 0 ≠
    [mle a.2.1 (C.skip a.1 (F 2)), mle a.2.1 (C.skip a.1 (F 0)), mle a.2.1 (C.skip a.1 (F 1)), mle a.2.1 (C.skip a.1 (Y.flat (Y.outs (Y.low nJ W l))))].getD i 0) ?_
    fun a x => safe_chal (hs.d 2) _ (pow_ne x.2 (m := 3) (by norm_num)) fun al y e => y ?_
  · rcases h with h | ⟨i, hi, d, hd, e, he, x, hx, h⟩
    · refine (LC.core_safe dK hC hs (b 0) (b 1) (b 2) h).mono fun a x => ⟨x.1, ?_⟩
      by_contra n; push Not at n
      exact x.2 ⟨n 1 (by norm_num), n 2 (by norm_num), n 0 (by norm_num)⟩
    · refine (LC.core_nz dK hC hs (R := Y.flat (Y.outs (Y.low nJ W l))) (fun i d y => ?_) ⟨i, hi, d, hd, e + 2 ^ Y.ne * x, ?_, ?_⟩).mono
        fun a x => ⟨x.1, 3, by norm_num, x.2.symm⟩
      · simp only [flat, outs]; split_ifs; exacts [low_bit hY hW .., .inl rfl]
      · rw [pow_add]; nlinarith
      · rwa [flat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt he, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt he, zero_add]
  · have o : ∀ z r T x, Y.fl C z r (Y.outs T) x = (if Y.out x then 1 else 0) * Y.fl C z r T x := fun z r T x => by
      simp only [fl, outs]; split_ifs <;> simp
    have u : ∀ (A B S : ℕ → K), ip 13 (fun x => A x + al ^ 3 * if Y.out x then B x else 0) S
        = ip 13 A S + al ^ 3 * ∑ x ∈ range (2 ^ 13), B x * ((if Y.out x then 1 else 0) * S x) := fun A B S => by
      simp only [ip, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun x _ => by split_ifs <;> ring
    simp only [u, ip_tp, mul_add, sum_add_distrib, mul_left_comm _ al, ← mul_sum] at e
    simp only [sum_range_succ _ 3, sum_range_succ _ 2, sum_range_succ _ 1, sum_range_one, List.getD_cons_succ, List.getD_cons_zero, F, mle_flat Y C _ x.1, fl_form, o,
      mul_add, sum_add_distrib]
    generalize range (2 ^ 13) = R at *
    linear_combination e - (∑ x ∈ R, eqT (a.2.1.drop Y.ne) x * ip 7 (Y.c l 2 x) (Y.fl C a.1 (a.2.1.take Y.ne) (Y.ct l)) +
      al * ∑ x ∈ R, eqT (a.2.1.drop Y.ne) x * ip 7 (Y.c l 0 x) (Y.fl C a.1 (a.2.1.take Y.ne) (Y.ct l)) +
      al ^ 2 * ∑ x ∈ R, eqT (a.2.1.drop Y.ne) x * ip 7 (Y.c l 1 x) (Y.fl C a.1 (a.2.1.take Y.ne) (Y.ct l))) * two0 (K := K)
omit hY hW hC in
theorem slot_safe {l} {a : Mid K} {v} (h : v ≠ ip (Y.ns l + 11) a.U (Y.fl C a.z a.r (Y.wv nJ W l))) : Safe ε (Claim.False nJ W) (Y.slot dK s C l a v) := by
  refine (ip_rounds dK (hs.d 1) h).bind fun b x e => x.1 (e.trans ?_)
  congr 1; funext u
  simp only [Sf_push, sum_product, folds_eq, x.2, fl, mul_sum, wv]
  refine sum_congr rfl fun t ht => sum_congr rfl fun d _ => sum_congr rfl fun i _ => sum_congr rfl fun e _ => ?_
  have := mem_range.mp ht
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt this, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt this, zero_add]; ring
theorem layers_safe : ∀ l τ o Wt v, (v ≠ LC.CF (Y.ne + 13) τ o Wt (Y.flat (Y.low nJ W (l + 1))) ∨ ∃ j ≤ l, Y.Nz (Y.outs (Y.low nJ W j))) →
    Safe ε (fun c => ∃ j ≤ l, (c j).False nJ W) (Y.layers dK s C l τ o Wt v)
  | 0, τ, o, Wt, v, h => (front_safe dK hY hW hC hs (by simpa using h)).bind fun a x =>
      (slot_safe dK hs (by simpa [low, ip, fl] using x)).bind fun c y => ⟨0, le_rfl, y⟩
  | l + 1, τ, o, Wt, v, h => by
    have up : ∀ (c : Claim K) (o : ℕ → Claim K), (∃ j ≤ l, (o j).False nJ W) → ∃ j ≤ l + 1, (if j = l + 1 then c else o j).False nJ W :=
      fun c o ⟨j, hj, f⟩ => ⟨j, by omega, by rwa [if_neg (by omega)]⟩
    by_cases lo : ∃ j ≤ l, Y.Nz (Y.outs (Y.low nJ W j))
    · exact (safe_true hs.1 _ fun _ => trivial).bind fun a _ m => (safe_true hs.1 _ fun _ => trivial).bind fun q _ b => safe_check fun _ =>
        (safe_true hs.1 _ fun _ => trivial).bind fun c _ => safe_check fun _ => safe_chal0 hs.1 fun th => (layers_safe l _ _ _ _ (.inr lo)).bind (up c)
    refine (front_safe dK hY hW hC hs (h.imp_right (by
      rintro ⟨j, hj, n⟩
      obtain rfl : j = l + 1 := by by_contra y; exact lo ⟨j, by omega, n⟩
      exact n))).bind fun a x m => ?_
    by_cases e : dK m 0 = ip (7 + 6) a.UW (Y.fl C a.z a.r (Y.low nJ W (l + 1)))
    · refine (safe_true hs.1 _ fun _ => trivial).bind fun q _ b => safe_check fun _ => (slot_safe dK hs fun y => x ?_).bind fun c f => safe_check fun _ =>
        safe_chal0 hs.1 fun th => (safe_true hs.1 _ fun _ => trivial).bind fun o _ => ⟨l + 1, le_rfl, by simpa using f⟩
      rw [← y, ← e]; linear_combination -dK m 0 * two0 (K := K)
    refine (ip_rounds dK (hs.d 1) e).bind fun q y b => safe_check fun c1 => (safe_true hs.1 _ fun _ => trivial).bind fun c _ => safe_check fun c2 => ?_
    have : ∃ z < 64, dK b z ≠ folds q.1 (Y.fl C a.z a.r (Y.low nJ W (l + 1))) (rev6 z) := ex_ne (F := fun z x => folds q.1 a.UW (rev6 z) * x) (by
      rw [← c1, sum_rev6 fun z => folds q.1 a.UW z * folds q.1 (Y.fl C a.z a.r (Y.low nJ W (l + 1))) z]; exact y.1)
    refine safe_chal (hs.d 6) _ (pow_ne this (m := 63) (by norm_num)) fun th n => (layers_safe l _ _ _ _ (.inl fun e => n ?_)).bind (up c)
    rw [div_eq_iff c2] at e; rw [e]
    unfold flat
    simp only [LC.CF, ip_Wt, folds_eq, y.2, fl, mul_sum, sum_mul, show 2 ^ 7 = 128 by norm_num]
    symm
    rw [sum_congr rfl fun z _ => sum_comm, sum_comm]; refine sum_congr rfl fun d _ => ?_
    rw [sum_congr rfl fun z _ => sum_comm, sum_comm]; refine sum_congr rfl fun i _ => ?_
    rw [sum_congr rfl fun z _ => sum_comm, sum_comm]
    refine sum_congr rfl fun e _ => sum_congr rfl fun z _ => sum_congr rfl fun p _ => ?_
    field_simp
omit hY hW hC hs in
theorem top_eq (T : T4 K) (th : K) (q r t o : List K) : LC.CF (Y.ne + 13) (eqT t) (eqT o) (Y.Wt r (fun p => eqT q (p % 64) * th ^ (64 * (p / 64))) th) (Y.flat T)
    = ∑ d ∈ range (2 ^ 7), eqT o d * ∑ i ∈ range (2 ^ 2), eqT t i * ∑ e ∈ range (2 ^ Y.ne), eqT r e * ∑ p ∈ range (2 ^ 6), eqT q p *
      ∑ β ∈ range (127 + 1), th ^ β * T i d e (p + 64 * (β / 64) + 128 * rev6 (β % 64)) := by
  unfold flat
  simp only [LC.CF, ip_Wt]
  rw [show 2 ^ 7 = 128 by norm_num, show 2 ^ 2 = 4 by norm_num, show 2 ^ 6 = 64 by norm_num, show 127 + 1 = 64 * 2 by norm_num]
  refine sum_congr rfl fun d _ => congrArg _ (sum_congr rfl fun i _ => congrArg _ (sum_congr rfl fun e _ => congrArg _ ?_))
  simp only [mul_sum]
  rw [sum_comm, show range 128 = range (64 * 2) by norm_num, sum_split 64 2, sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_split 64 2]
  refine sum_congr rfl fun b _ => sum_congr rfl fun z hz => ?_
  have := mem_range.mp hp; have := mem_range.mp hz
  rw [show (p + 64 * b) % 64 = p by omega, show (p + 64 * b) / 64 = b by omega, show (z + 64 * b) % 64 = z by omega, show (z + 64 * b) / 64 = b by omega]; ring
omit hY hW hC hs in
theorem top_pr {n i d e p} (G : K → T4 K) (hi : i < 2 ^ 2) (hd : d < 2 ^ 7) (he : e < 2 ^ n) (hp : p < 2 ^ 6) (h : (pr fun th => G th i d e p = 0) ≤ (127 : ℕ) / Fintype.card K) :
    (pr fun c : Top K n => ∑ d ∈ range (2 ^ 7), eqT (List.ofFn c.2.2.2.2) d * ∑ i ∈ range (2 ^ 2), eqT (List.ofFn c.2.2.2.1) i *
      ∑ e ∈ range (2 ^ n), eqT (List.ofFn c.2.2.1) e * ∑ p ∈ range (2 ^ 6), eqT (List.ofFn c.2.1) p * G c.1 i d e p = 0) ≤ (142 + n) / Fintype.card K := by
  refine (pr_prod2 (b := fun th => G th i d e p = 0) (δ := (6 : ℕ) / Fintype.card K + (n / Fintype.card K + ((2 : ℕ) / Fintype.card K + (7 : ℕ) / Fintype.card K)))
    (by positivity) fun th n1 => ?_).trans ((add_le_add h le_rfl).trans (le_of_eq (by push_cast; ring)))
  refine (pr_prod2 (by positivity) fun q n2 => ?_).trans (add_le_add (eq_nz (f := G th i d e) ⟨p, hp, n1⟩) le_rfl)
  refine (pr_prod2 (by positivity) fun r n3 => ?_).trans (add_le_add (eq_nz (f := fun e => ∑ p ∈ range (2 ^ 6), eqT (List.ofFn q) p * G th i d e p) ⟨e, he, n2⟩) le_rfl)
  refine (pr_prod2 (by positivity) fun t n4 => ?_).trans (add_le_add (eq_nz (f := fun i => ∑ e ∈ range (2 ^ n), eqT (List.ofFn r) e *
    ∑ p ∈ range (2 ^ 6), eqT (List.ofFn q) p * G th i d e p) ⟨i, hi, n3⟩) le_rfl)
  exact eq_nz (f := fun d => ∑ i ∈ range (2 ^ 2), eqT (List.ofFn t) i * ∑ e ∈ range (2 ^ n), eqT (List.ofFn r) e *
    ∑ p ∈ range (2 ^ 6), eqT (List.ofFn q) p * G th i d e p) ⟨d, hd, n4⟩
/-- a false row leaves a false pending claim -/
theorem run_safe {top} (ht : Draw ε ((142 + Y.ne) / Fintype.card K) top) {n} (h : ¬ Y.Rows nJ W n) :
    Safe ε (fun c => ∃ j ≤ n, (c j).False nJ W) (Y.run dK s C top n) := by
  by_cases lo : ∃ j ≤ n, Y.Nz (Y.outs (Y.low nJ W j))
  · exact safe_chal0 hs.1 fun c => layers_safe dK hY hW hC hs _ _ _ _ _ (.inr lo)
  obtain ⟨i, hi, d, hd, e, he, x, hx, h⟩ : Y.Nz (Y.low nJ W (n + 1)) := by
    by_contra y; exact h ⟨y, fun l hl z => lo ⟨l, hl, z⟩⟩
  have r6 := rev6_inv (x / 128) (by omega)
  refine safe_chal ht _ (top_pr (fun th i d e p => ∑ β ∈ range (127 + 1), th ^ β * Y.low nJ W (n + 1) i d e (p + 64 * (β / 64) + 128 * rev6 (β % 64)))
    hi hd he (p := x % 64) (by omega) (pow_pr 127 _ ⟨rev6 (x / 128) + 64 * (x % 128 / 64), by omega, ?_⟩))
    fun c y => layers_safe dK hY hW hC hs _ _ _ _ _ (.inl (by rw [top_eq]; exact Ne.symm y))
  rw [show (rev6 (x / 128) + 64 * (x % 128 / 64)) % 64 = rev6 (x / 128) by omega, r6.2]
  convert h using 2; omega
end Sys
#print axioms Sys.run_safe
end TowerProofs
