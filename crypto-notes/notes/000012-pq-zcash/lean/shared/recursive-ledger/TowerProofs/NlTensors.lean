import TowerProofs.NlTerms
/-! NL: values of tensors, Lagrange tables and powers. -/
open Finset
set_option linter.unusedSectionVars false
namespace TowerProofs.ReferenceVerifier
open IP CellTableRel NL
attribute [local irreducible] instFintypeQ
theorem qs_eq (l : List Q) : qs l = l.sum := List.sum_eq_foldl.symm
theorem qp_eq (l : List Q) : qp l = l.prod := List.prod_eq_foldl.symm
theorem om_eq {s : NL} (cb : s.CB = cbQ) {a} (h : a < 2 ^ 16) : s.om a = TowerProofs.om cbQ a := by
  rw [NL.om, qs_eq, cb, TowerProofs.om, ← sum_subset (range_mono (show 16 ≤ 32 by omega)) fun i _ n => if_neg (by rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right two_pos (by simpa using n)))]; simp)]; rfl
theorem om_xor (a b) : TowerProofs.om cbQ (a ^^^ b) = TowerProofs.om cbQ a + TowerProofs.om cbQ b := by
  simp only [TowerProofs.om, ← sum_add_distrib, Nat.testBit_xor]; exact sum_congr rfl fun i _ => by cases a.testBit i <;> cases b.testBit i <;> simp [CharTwo.add_self_eq_zero]
def hor (x : Q) (c : List Q) : Q := c.foldr (fun a r => a + x * r) 0
theorem hor_step (x o u : Q) : ∀ c p, hor x (List.zipWith (fun a b => (a + b * o) * u) (p :: c) (c ++ [0])) = (p + (x + o) * hor x c) * u
  | [], p => by simp [hor]
  | a :: c, p => by have := hor_step x o u c a; simp only [hor, List.cons_append, List.zipWith_cons_cons, List.foldr_cons] at this ⊢; rw [this]; ring
theorem lag_eq {s : NL} (cb : s.CB = cbQ) {m d} (h : m ≤ 8) (k : d < m) (x) : (s.lag m d).length ≤ m + 1 ∧ hor x (s.lag m d) = rad.L m x d := by
  have : ∀ n ≤ 8, (s.lag n d).length ≤ n + 1 ∧ hor x (s.lag n d) = ∏ e ∈ range n, if e = d then 1 else (x - TowerProofs.om cbQ e) * (TowerProofs.om cbQ d - TowerProofs.om cbQ e)⁻¹ := fun n => by
    induction n with
    | zero => simp [lag, NL.R, hor]
    | succ n ih =>
      intro l; obtain ⟨a, b⟩ := ih (by omega)
      rw [lag, NL.R, List.range_succ, List.foldl_append, ← NL.R, ← lag, prod_range_succ, ← b, List.foldl_cons, List.foldl_nil]; split_ifs
      · exact ⟨by omega, (mul_one _).symm⟩
      · refine ⟨by simp; omega, ?_⟩
        rw [hor_step, om_eq cb (by omega), om_eq cb (Nat.xor_lt_two_pow (by omega) (by omega)), om_xor]; simp only [CharTwo.sub_eq_add]; ring
  refine ⟨(this m h).1, (this m h).2.trans ?_⟩
  rw [← prod_erase_mul _ _ (mem_range.mpr k), if_pos rfl, mul_one]; exact prod_congr rfl fun e y => if_neg (ne_of_mem_erase y)
namespace Cx
variable {Msg Cell : Type} [Fintype Cell] {C : Cx Msg Cell}
@[simp] theorem D_sm (l) : C.D (sm l) = (l.map C.D).sum := den_sm l
theorem D_ipk (a b : LV) (n) (h : min a.length b.length ≤ n) : C.D (ipk a b) = ∑ i ∈ range n, C.D (g a i) * C.D (g b i) := by
  rw [ipk, D_sm, ← sum_zip (· * ·) (by simp) (by simp) a b n h, List.zip, List.map_zipWith, List.map_zipWith]; simp
theorem tn_len (a b : LV) : (tn a b).length = a.length * b.length := by simp [tn]
theorem D_tn (a : LV) {b : LV} {m} (h : b.length = m) (p : 0 < m) (i) : C.D (g (tn a b) i) = C.D (g a (i / m)) * C.D (g b (i % m)) := d_flat' b h p a i
theorem sc_hor (x : Q) : ∀ (c : List Q) (y : LV) k, (∀ i < c.length, i < y.length ∧ C.D (g y i) = x ^ (k + i)) → ((List.zipWith .sc c y).map C.D).sum = x ^ k * hor x c
  | [], _, _, _ => by simp [hor]
  | _ :: _, [], _, h => by cases (h 0 (by simp)).1
  | a :: c, t :: y, k, h => by
    rw [List.zipWith_cons_cons, List.map_cons, List.sum_cons, sc_hor x c y (k + 1) fun i l => by simpa [g, add_assoc, add_comm 1] using h (i + 1) (by simpa using l), D_sc, show C.D t = _ from (h 0 (by simp)).2]
    simp only [hor, List.foldr_cons]; ring
def pows (t : Tm) (n : ℕ) : LV := (List.range' 2 n).foldl (fun x i => let t := 2 ^ i.log2; x ++ [if i = t then fr (g x 1) i.log2 else if i = 6 then fr (g x 3) 1 else g x t * g x (i - t)]) [1, t]
theorem pows_eq (t) : ∀ n ≤ 8, (pows t n).length = n + 2 ∧ ∀ i < n + 2, C.D (g (pows t n) i) = C.D t ^ i
  | 0, _ => ⟨rfl, fun i h => by interval_cases i <;> simp [pows, g]⟩
  | n + 1, h => by
    obtain ⟨a, b⟩ := pows_eq t n (by omega)
    have f := (by decide : ∀ n < 8, 2 ≤ 2 ^ (2 + 1 * n).log2 ∧ 2 ^ (2 + 1 * n).log2 ≤ 2 + n) n h
    rw [pows, List.range'_concat, List.foldl_append, ← pows, List.foldl_cons, List.foldl_nil]
    refine ⟨by simp [a], fun i l => ?_⟩
    by_cases c : i < n + 2
    · rw [← b i c]; simp [g, List.getD, List.getElem?_append_left (a ▸ c)]
    · rw [g, List.getD_append_right _ _ _ _ (by omega), show i - _ = 0 by omega, List.getD_cons_zero]; split_ifs with p q
      · rw [D_fr, b 1 (by omega), ← p, pow_one]; congr 1; omega
      · rw [D_fr, b 3 (by omega), ← pow_mul]; congr 1; omega
      · rw [D_mul, b _ (by omega), b _ (by omega), ← pow_add]; congr 1; omega
variable (C) in
def RL1 (r : Rd) (x : ℕ × Q) : Prop := r.L.length = x.1 ∧ r.P.length = x.1 ∧ ∀ d < x.1, C.D (g r.L d) = rad.L x.1 x.2 d ∧ C.D (g r.P d) = rad.P x.1 x.2 d
variable (C) in
def RRs (ms : List ℕ) (v : Q) (l : List Q) (L : List Rd) (o : List (ℕ × Q) × Q × List Q) : Prop :=
  o.1.map (·.1) = ms ∧ o.2.1 = v + (C.dl (L.map (·.v))).sum ∧ o.2.2 = l ++ C.dl (L.flatMap (·.w)) ∧ List.Forall₂ C.RL1 L o.1
theorem six {F : Rd → LV} {W} {ms v l L o} (h : C.RRs ms v l L o) (e : ms = [4, 4, 4, 4, 4, 4]) (f : ∀ r x, C.RL1 r x → (F r).length = x.1 ∧ ∀ d < x.1, C.D (g (F r) d) = W x.1 x.2 d) (z : Tm) :
    C.Two (t3 (L.map F)) (t3 ((L.drop 3).map F)) (wt W o.1) ∧ C.Two (t3 (L.map F)) (tn (tn ((L.map F).getD 3 []) ((L.map F).getD 4 [])) (tn ((L.map F).getD 5 []) [z])) fun x => C.D z * wt W o.1 x := by
  obtain ⟨o, _⟩ := o; obtain ⟨a, -, -, b⟩ := h; subst e
  replace b := b.imp f; dsimp only at a b; clear f
  iterate 6 (obtain _ | ⟨⟨_, _⟩, b⟩ := b; · simp at a)
  obtain _ | _ := b; swap; · simp at a
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at a; obtain ⟨_, _, _, _, _, _⟩ := a
  have d : ∀ p < 4096, s4 p % 4 = p / 64 / 4 / 4 ∧ s4 p / 4 % 4 = p / 64 / 4 % 4 ∧ s4 p / 4 / 4 % 4 = p / 64 % 4 ∧ s4 p / 4 / 4 / 4 % 4 = p % 64 / 4 / 4 ∧ s4 p / 4 / 4 / 4 / 4 % 4 = p % 64 / 4 % 4 ∧ s4 p / 4 / 4 / 4 / 4 / 4 % 4 = p % 64 % 4 :=
    fun p h => by
      have := (by decide +kernel : ∀ a < 64, ∀ b < 64, let x := s4 (b + 64 * a); x % 4 = a / 4 / 4 ∧ x / 4 % 4 = a / 4 % 4 ∧ x / 4 / 4 % 4 = a % 4 ∧ x / 4 / 4 / 4 % 4 = b / 4 / 4 ∧ x / 4 / 4 / 4 / 4 % 4 = b / 4 % 4 ∧ x / 4 / 4 / 4 / 4 / 4 % 4 = b % 4) (p / 64) (by omega) (p % 64) (by omega)
      rwa [Nat.mod_add_div] at this
  have d4 : ∀ a b : LV, b.length = 4 → ∀ i, C.D (g (tn a b) i) = C.D (g a (i / 4)) * C.D (g b (i % 4)) := fun a b h => D_tn a h (by omega)
  have d1 : ∀ (a : LV) i, C.D (g (tn a [z]) i) = C.D (g a i) * C.D z := fun a i => by rw [D_tn a rfl one_pos]; simp [g, Nat.mod_one]
  revert d d4 d1
  simp only [t3, List.map_cons, List.drop_succ_cons, List.drop_zero, List.getD_cons_succ, List.getD_cons_zero, Two, tn_len, wt, List.length_singleton, true_and, *] at *
  intro d d4 d1
  refine ⟨fun p h => ?_, fun p h => ?_⟩ <;> simp (disch := first | assumption | omega | simp [tn_len, *]) only [d1, d4, d p h, *] <;> ring
theorem bt_eq {f : List LV} {F : List (Q × Q)} (h : List.Forall₂ (fun x y => C.dl x = [y.1, y.2]) f F) : ∀ n a b, b - a ≤ 2 ^ n → b ≤ f.length →
    (btF (n + 1) f a b).length = 2 ^ (b - a) ∧ ∀ i < 2 ^ (b - a), C.D (g (btF (n + 1) f a b) i) = ten ((F.drop a).take (b - a)) i := fun n => by
  have ta : ∀ (x y : List (Q × Q)) i, ten (x ++ y) i = ten x (i % 2 ^ x.length) * ten y (i / 2 ^ x.length) := fun x y => by
    induction x with
    | nil => simp [ten]
    | cons p x ih => intro i; simp only [List.cons_append, ten, ih, List.length_cons, pow_succ', Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, mul_assoc]
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro a b u v; rw [btF]; split_ifs with p q
  · rw [show b - a = 0 by omega]; simp [g, ten]
  · subst q
    have := List.forall₂_iff_get.mp h; have e := this.2 a v (this.1 ▸ v)
    rw [Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ v, List.drop_eq_getElem_cons (this.1 ▸ v), List.take_succ_cons, List.take_zero]
    exact ⟨(dl_len _).symm.trans (congrArg _ e), fun i l => by rw [D_g, show C.dl f[a] = _ from e]; interval_cases i <;> simp [ten]⟩
  · obtain _ | n := n; omega
    have x := ih n (by omega) ((a + b) / 2) b (by omega) v; have y := ih n (by omega) a ((a + b) / 2) (by omega) (by omega)
    have e : b - a = (a + b) / 2 - a + (b - (a + b) / 2) := by omega
    have l : ((F.drop a).take ((a + b) / 2 - a)).length = (a + b) / 2 - a := by have := h.length_eq; simp; omega
    refine ⟨by rw [tn_len, x.1, y.1, e, pow_add, mul_comm], fun i k => ?_⟩
    rw [D_tn _ y.1 (by positivity), x.2 _ (Nat.div_lt_of_lt_mul (by rwa [← pow_add, ← e])), y.2 _ (Nat.mod_lt _ (by positivity)), e, List.take_add, ta, l, List.drop_drop, mul_comm]; congr 4; omega
end Cx
end TowerProofs.ReferenceVerifier
