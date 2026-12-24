import RecursiveVerifier.TextRunVanishing
import RecursiveVerifier.BuiltFieldVerifier
import RecursiveVerifier.ClosedTables
/-! The arithmetic of the text, in the field. -/
set_option linter.deprecated false
namespace RecursiveVerifier.NodeText
open CompiledCircuits TowerField Leaf Finset
open TowerProofs (mle folds trunc)
open TowerProofs.HiddenFolds (ek xw ptE σ ek_xor ek_mul ek_0 ek_1)
variable {ρ : Env} {B : ℕ → Cu → Prop}
theorem ev_def (x : E) : ev ρ x = ek (x.a.v ρ) + ek (x.b.v ρ) * yF + ek (x.c.v ρ) * yF ^ 2 := rfl
@[simp] theorem ev_add (x y : E) : ev ρ (x + y) = ev ρ x + ev ρ y := (congrArg iF (T.ext (v_x2 ..) (v_x2 ..) (v_x2 ..))).trans (iF_add ⟨_, _, _⟩ ⟨_, _, _⟩)
@[simp] theorem ev_Z : ev ρ Z = 0 := iF_zero
@[simp] theorem ev_O : ev ρ O = 1 := RowChecker.iF_one
@[simp] theorem ev_k (a) : ev ρ (k a) = ek (a.v ρ) := RowChecker.iF_kT _
@[simp] theorem ev_sc (c) (x : E) : ev ρ (x.sc c) = ek c * ev ρ x := by simp only [ev_def, E.sc, v_sc, ek_mul]; ring
@[simp] theorem ev_y (x : E) : ev ρ x.y = yF * ev ρ x := by simp only [ev_def, E.y, v_xr, ek_xor]; linear_combination ek (x.c.v ρ) * yF3 - ek (x.c.v ρ) * yF ^ 3 * f2
theorem ev_el (m i) : ev ρ (el m (3 * i)) = dE (vk ρ m) i := by simp only [ev, el, dE, v_gk]
theorem dE_take {n i} (m : List K) (h : 3 * i + 2 < n) : dE (m.take n) i = dE m i := by
  simp only [dE, List.getD, List.getElem?_take, h, show 3 * i < n by omega, show 3 * i + 1 < n by omega, if_true]
theorem fn_vs (l i) : fn ρ l i = (vs ρ l).getD i 0 := by simp only [fn, g, vs, List.getD, List.getElem?_map]; cases l[i]?; exacts [ev_Z, rfl]
theorem fn_R (n f) : fn ρ (R n f) = trunc n fun i => ev ρ (f i) := funext fun i => by simp only [fn, g, get_R, trunc]; split; exacts [rfl, ev_Z]
theorem fn_els (m n) : fn ρ (els m n) = trunc n (dE (vk ρ m)) := by simp only [els, fn_R, ev_el]
theorem fn_big {l : List E} {i} (h : l.length ≤ i) : fn ρ l i = 0 := by simp [fn, g, h]
theorem fn_app (a b : List E) (i) : fn ρ (a ++ b) i = if i < a.length then fn ρ a i else fn ρ b (i - a.length) := by simp only [fn, g, List.getD, List.getElem?_append]; split <;> rfl
theorem fn_mapk (l) : fn ρ (l.map k) = fk ρ l := funext fun i => by simp only [fn, fk, g, gk, List.getD, List.getElem?_map]; cases l[i]?; exacts [ev_Z.trans ek_0.symm, ev_k _]
theorem fn_tail (l : List E) (i) : fn ρ l.tail i = fn ρ l (i + 1) := by cases l <;> rfl
theorem fn_drop (l : List E) (n i) : fn ρ (l.drop n) i = fn ρ l (n + i) := by simp [fn, g]
theorem fn_take (l : List E) (n) : fn ρ (l.take n) = trunc n (fn ρ l) := funext fun i => by simp only [fn, g, List.getD, List.getElem?_take, trunc]; split; exacts [rfl, ev_Z]
@[simp] theorem fn_nil (i) : fn ρ [] i = 0 := ev_Z
@[simp] theorem fn_zero (x l) : fn ρ (x :: l) 0 = ev ρ x := rfl
@[simp] theorem fn_succ (x l i) : fn ρ (x :: l) (i + 1) = fn ρ l i := rfl
@[simp] theorem len_vs (l) : (vs ρ l).length = l.length := List.length_map _
@[simp] theorem vs_nil : vs ρ [] = [] := rfl
@[simp] theorem vs_cons (x l) : vs ρ (x :: l) = ev ρ x :: vs ρ l := rfl
@[simp] theorem vs_app (a b) : vs ρ (a ++ b) = vs ρ a ++ vs ρ b := List.map_append
theorem vs_take (l n) : vs ρ (l.take n) = (vs ρ l).take n := List.map_take
theorem vs_drop (l n) : vs ρ (l.drop n) = (vs ρ l).drop n := List.map_drop
theorem map_R {α β} (h : α → β) (n f) : (R n f).map h = R n fun i => h (f i) := List.map_map
theorem R_succ {α} (n) (f : ℕ → α) : R (n + 1) f = f 0 :: R n fun i => f (i + 1) := by rw [R, List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
theorem R_cg {α n} {f h : ℕ → α} (e : ∀ i < n, f i = h i) : R n f = R n h := List.map_congr_left fun i m => e i (List.mem_range.1 m)
theorem sum_R (n) (f : ℕ → FF) : (R n f).sum = ∑ i ∈ range n, f i := rfl
theorem prod_R (n) (f : ℕ → FF) : (R n f).prod = ∏ i ∈ range n, f i := rfl
theorem vs_eq : ∀ l : List E, vs ρ l = R l.length (fn ρ l)
  | [] => rfl
  | x :: l => by rw [List.length_cons, R_succ, vs_cons, vs_eq l]; rfl
theorem fn_of {l n f} (h : vs ρ l = R n f) : l.length = n ∧ fn ρ l = trunc n f := ⟨by simpa using congrArg List.length h, funext fun i => by rw [fn_vs, h, get_R]; rfl⟩
@[simp] theorem dv_nil : dv ρ [] = 0 := rfl
@[simp] theorem dv_cons (x p) : dv ρ (x :: p) = ev ρ x.1 * ev ρ x.2 + dv ρ p := List.sum_cons
@[simp] theorem dv_app (p q) : dv ρ (p ++ q) = dv ρ p + dv ρ q := by simp [dv]
theorem dv_zip (a b : List E) {n} (h : min a.length b.length ≤ n) : dv ρ (a.zip b) = ∑ i ∈ range n, fn ρ a i * fn ρ b i := by
  induction n generalizing a b with
  | zero => rw [List.eq_nil_of_length_eq_zero (l := a.zip b) (by simpa using h)]; rfl
  | succ n ih => rcases a with _ | ⟨x, a⟩; simp; rcases b with _ | ⟨y, b⟩; simp; rw [sum_range_succ', List.zip_cons_cons, dv_cons, ih a b (by simpa using h), add_comm]; rfl
theorem dv_R (n) (f : ℕ → E × E) : dv ρ (R n f) = ∑ i ∈ range n, ev ρ (f i).1 * ev ρ (f i).2 := by rw [dv, map_R]; rfl
theorem v_lin (c l) : (lin c l).v ρ = c ^^^ (l.map fun x => kmul (x.2.v ρ) x.1).foldr (· ^^^ ·) 0 := by simp only [lin, v_ap, sem, List.map_cons, List.map_map, List.foldr_cons]; rfl
theorem ek_lin (c n) (f : ℕ → K × Tm) : ek ((lin c (R n f)).v ρ) = ek c + ∑ i ∈ range n, ek (f i).1 * ek ((f i).2.v ρ) := by
  have : ∀ l : List K, ek (l.foldr (· ^^^ ·) 0) = (l.map ek).sum := fun l => by induction l with | nil => exact ek_0 | cons a l i => rw [List.foldr_cons, ek_xor, i]; rfl
  rw [v_lin, ek_xor, this, map_R, map_R, sum_R]; simp only [ek_mul, mul_comm]
theorem ev_fd (p : List (E × E)) (c) : ev ρ (el (fd p c) 0) = dv ρ p + ev ρ c := by
  have e : ∀ p : List (E × E), iF (dotF ((p.flatMap (fun x => x.1.l ++ x.2.l) ++ c.l).map (·.v ρ))) = dv ρ p + ev ρ c := fun p => by
    induction p with
    | nil => exact (zero_add _).symm
    | cons x p ih => rw [dv_cons, add_assoc, ← ih, ev, ev, ← iF_mul, ← iF_add]; rfl
  rw [← e p, ev]; simp only [fd, el, gk, v_out, sem, List.getD_cons_zero, List.getD_cons_succ, zero_add]
theorem wp_is (p c) : Wp ρ B (is p c) fun _ => dv ρ p = ev ρ c := (wp_zeros _).mono fun _ h => by
  have e : ∀ p : List (E × E), iF (dotF ((p.flatMap (fun x => x.1.l ++ x.2.l) ++ c.l).map (·.v ρ))) = dv ρ p + ev ρ c := fun p => by
    induction p with
    | nil => exact (zero_add _).symm
    | cons x p ih => rw [dv_cons, add_assoc, ← ih, ev, ev, ← iF_mul, ← iF_add]; rfl
  simp only [fd, List.forall_mem_cons, v_out, sem, List.getD_cons_zero, List.getD_cons_succ] at h
  exact CharTwo.add_eq_zero.1 ((e p).symm.trans ((congrArg iF (T.ext h.1 h.2.1 h.2.2.1)).trans iF_zero))
theorem wp_row8 (p c) : Wp ρ B (row8 p c) fun y => dv ρ p = ev ρ (c + y) := (wp_any _).bind fun _ _ => .ite (fun _ => (wp_any _).bind fun _ _ => (wp_is _ _).bind fun _ h => .pure h) fun _ => .pure (by rw [ev_add, ev_fd]; linear_combination (-ev ρ c) * f2)
theorem wp_dotN : ∀ n p c, p.length ≤ 8 * n → Wp ρ B (dotN n p c) fun y => ev ρ y = ev ρ c + dv ρ p
  | 0, p, c, l => .pure (by rw [List.eq_nil_of_length_eq_zero (l := p) (by omega), dv_nil, add_zero])
  | n + 1, p, c, l => (wp_row8 _ _).bind fun y h => (wp_dotN n _ y (by simp; omega)).mono fun z e => by
    have := dv_app (ρ := ρ) (p.take 8) (p.drop 8); rw [List.take_append_drop] at this; rw [ev_add] at h; rw [e, this, h]; linear_combination (-ev ρ c) * f2
theorem wp_dot (p c) : Wp ρ B (dot p c) fun y => ev ρ y = ev ρ c + dv ρ p := wp_dotN _ _ _ (by omega)
theorem wp_dot0 (p) : Wp ρ B (dot p) fun y => ev ρ y = dv ρ p := (wp_dot p Z).mono fun _ e => by simpa using e
theorem wp_mad (a b c) : Wp ρ B (mad a b c) fun y => ev ρ y = ev ρ a * ev ρ b + ev ρ c := (wp_dotN 1 _ c (by simp)).mono fun _ e => by rw [e]; simp [add_comm]
theorem wp_mul (a b) : Wp ρ B (mad a b) fun y => ev ρ y = ev ρ a * ev ρ b := (wp_mad a b Z).mono fun _ e => by simpa using e
theorem wp_gho {α z} {p : M α} {Φ} (h : Wp ρ B p Φ) : Wp ρ B (gho z p) Φ := .ite (fun _ => h) fun _ => (wp_any _).bind fun _ _ => h.bind fun _ x => (wp_any _).bind fun _ _ => .pure x
theorem isK_ev {u x} (h : isK u x = true) : x = ⟨cs u, cs 0, cs 0⟩ := by unfold isK at h; split at h; swap; cases h; obtain ⟨rfl, rfl, rfl⟩ := of_decide_eq_true h; rfl
theorem is0 {x} (h : isK 0 x = true) : ev ρ x = 0 := isK_ev h ▸ ev_Z
theorem is1 {x} (h : isK 1 x = true) : ev ρ x = 1 := isK_ev h ▸ ev_O
theorem wp_mz (a b c) : Wp ρ B (mz a b c) fun y => ev ρ y = ev ρ a * ev ρ b + ev ρ c := .ite (fun h => .pure (by rcases h with h | h <;> simp [is0 h])) fun _ => .ite (fun h => .pure (by simp [is1 h])) fun _ => .ite (fun h => .pure (by simp [is1 h])) fun _ => wp_mad _ _ _
theorem wp_mz0 (a b) : Wp ρ B (mz a b) fun y => ev ρ y = ev ρ a * ev ρ b := (wp_mz a b Z).mono fun _ e => by simpa using e
theorem wp_dz (p) : Wp ρ B (dz p) fun y => ev ρ y = dv ρ p := (wp_dot0 _).mono fun _ e => e.trans (by
  induction p with
  | nil => rfl
  | cons x p ih => clear ih e; exact (show ∀ p : List (E × E), dv ρ (p.filter (!isK 0 ·.2)) = dv ρ p from fun p => by
      induction p with
      | nil => rfl
      | cons x p ih => by_cases h : isK 0 x.2 = true; exacts [by rw [List.filter_cons_of_neg (by simpa using h), ih, dv_cons, is0 h, mul_zero, zero_add], by rw [List.filter_cons_of_pos (by simpa using h), dv_cons, dv_cons, ih]]) _)
theorem wp_mulk (a b) : Wp ρ B (mulk a b) fun y => ek (y.v ρ) = ek (a.v ρ) * ek (b.v ρ) := (wp_any _).bind fun _ _ => (wp_is _ _).bind fun _ h => .pure (by simpa using h.symm)
theorem wp_div (a b) : Wp ρ B (div a b) fun q => ev ρ q * ev ρ b = ev ρ a := (wp_any _).bind fun _ _ => (wp_is _ _).bind fun _ h => .pure (by simpa using h)
theorem bit_sum (β : ℕ → Bool) (lo j) : ∀ l : List ℕ, l.Nodup → (∀ i ∈ l, lo + i < 64) → ((l.map fun i => kmul (RowChecker.bitK (β i)) (.twoPow 64 (lo + i))).foldr (· ^^^ ·) 0).getLsbD j = (decide (lo ≤ j ∧ j - lo ∈ l) && β (j - lo))
  | [], _, _ => by simp
  | a :: l, n, h => by
    have n := List.nodup_cons.1 n; have u := h a (.head _)
    rw [List.map_cons, List.foldr_cons, BitVec.getLsbD_xor, bit_sum β lo j l n.2 fun i m => h i (.tail _ m)]
    by_cases e : lo + a = j
    · subst e; cases b : β a <;> simp [RowChecker.bitK, b, n.1, u]
    · have : ¬ (lo ≤ j ∧ j - lo = a) := by omega
      cases b : β a <;> simp [RowChecker.bitK, e, and_or_left, this]
theorem wp_bits (w) {lo} (l : lo ≤ 64) : Wp ρ B (bits w lo) fun b => vk ρ b = R (64 - lo) (fun i => RowChecker.bitK ((w.v ρ).getLsbD (lo + i))) ∧ ∀ i < lo, (w.v ρ).getLsbD i = false :=
  (wp_any _).bind fun v _ => (wp_zeros _).bind fun _ h => .pure <| by
    have h := h _ (.head _)
    rw [v_xr] at h; replace h := BitVec.xor_eq_zero_iff.1 h
    rw [v_lin, map_R, R_cg (h := fun i => kmul (RowChecker.bitK (ρ.v (v + i) = 1)) (.twoPow 64 (lo + i))) fun i u => by simp only [gk, get_R, u, if_true]; rfl] at h
    have q := fun j => bit_sum (fun i => ρ.v (v + i) = 1) lo j (List.range (64 - lo)) List.nodup_range fun i m => (by have := List.mem_range.1 m; omega : lo + i < 64)
    rw [h, vk, map_R]
    exact ⟨R_cg fun i u => by rw [BitVec.getLsbD_xor, R, q]; simp [u]; rfl, fun i u => by rw [BitVec.getLsbD_xor, R, q]; simp; omega⟩
theorem wp_iter {f} {F : FF → FF} (h : ∀ x, Wp ρ B (f x) fun y => ev ρ y = F (ev ρ x)) (n x) : Wp ρ B (iter f n x) fun l => vs ρ l = R (n + 1) (F^[·] (ev ρ x)) := by
  induction n generalizing x with
  | zero => exact .pure rfl
  | succ n ih => exact (h x).bind fun y e => (ih y).bind fun l u => .pure (by rw [vs_cons, u, e, R_succ (n + 1)]; rfl)
theorem kr_R : ∀ n (p : FF), TowerProofs.OracleLayers.kr p n = R n (p ^ 2 ^ ·)
  | 0, _ => rfl
  | n + 1, p => by rw [TowerProofs.OracleLayers.kr, kr_R n, R_succ]; simp only [← pow_mul, ← pow_succ', pow_zero, pow_one]
theorem take_R {α} (f : ℕ → α) {n m} (h : n ≤ m) : (R m f).take n = R n f := by simp only [R, ← List.map_take, List.take_range, Nat.min_eq_left h]
theorem wp_sqs (n x) : Wp ρ B (iter (fun p => mad p p) n x) fun l => vs ρ (l.take n) = TowerProofs.OracleLayers.kr (ev ρ x) n ∧ ∀ i ≤ n, fn ρ l i = ev ρ x ^ 2 ^ i :=
  (wp_iter (F := fun y => y * y) (fun p => wp_mul p p) n x).mono fun l e => by
    simp only [sq_it] at e; exact ⟨by rw [vs_take, e, take_R _ n.le_succ, kr_R], fun i u => by rw [(fn_of e).2]; exact if_pos (by omega)⟩
theorem wp_pows (x) {n} (h : 0 < n) : Wp ρ B (pows x n) fun l => l.length = n + 1 ∧ ∀ i ≤ n, fn ρ l i = ev ρ x ^ i :=
  (wp_iter (F := (· * ev ρ x)) (fun p => wp_mul p x) _ x).bind fun l e => .pure ⟨by rw [List.length_cons, (fn_of e).1]; omega, fun i u => by
    cases i with
    | zero => simp
    | succ i => rw [fn_succ, (fn_of e).2, trunc, if_pos (by omega), mul_right_iterate, pow_succ']⟩
theorem wp_prod (v) : Wp ρ B (prod v) fun y => ev ρ y = (vs ρ v).prod := by
  cases v with
  | nil => exact .pure ev_O
  | cons x l => exact (wp_fl (fun r b => ev ρ b * (vs ρ r).prod = (vs ρ (x :: l)).prod) (fun a r b i => (wp_mul b a).mono fun y e => by rw [e, ← i]; simp [mul_assoc]) l x (by simp)).mono fun y e => by simpa using e
theorem wp_mR {α β : Type} {f : α → M β} {Q : ℕ → β → Prop} (n) (c : ℕ → α) (h : ∀ i < n, Wp ρ B (f (c i)) (Q i)) : Wp ρ B (mp f (R n c)) fun l => l.length = n ∧ ∀ d, ∀ i < n, Q i (l.getD i d) := by
  have : ∀ l : List ℕ, mp f (l.map c) = mp (fun i => f (c i)) l := fun l => by induction l with | nil => rfl | cons a l i => simp only [List.map_cons, mp, i]
  rw [R, this]; exact wp_mr n h
/-- a map over chunks; G is the value as a function of the chunk -/
theorem wp_cut {f : List E → M E} {n} (p : 0 < n) (G : (ℕ → FF) → FF) (z : G (fun _ => 0) = 0) (h : ∀ c, c.length ≤ n → Wp ρ B (f c) fun y => ev ρ y = G (fn ρ c)) (v) :
    Wp ρ B (mp f (cut n v)) fun u => ∀ i, fn ρ u i = G (trunc n fun j => fn ρ v (j + n * i)) :=
  (wp_mR _ _ (Q := fun i y => ev ρ y = G (trunc n fun j => fn ρ v (j + n * i))) fun i _ => (h _ (List.length_take_le ..)).mono fun y e => by rw [e, fn_take]; simp only [funext (fn_drop v _), add_comm]).mono fun u e i => by
    by_cases c : i < (v.length + n - 1) / n
    · exact e.2 Z i c
    have : v.length ≤ n * i := by have := Nat.div_add_mod (v.length + n - 1) n; have := Nat.mod_lt (v.length + n - 1) p; have := Nat.mul_le_mul_left n (not_lt.1 c); omega
    rw [fn_big (by omega), ← z]; exact congrArg G (funext fun j => by rw [trunc, fn_big (by omega), ite_self])
theorem wp_fold (v r) : Wp ρ B (foM v r) fun y => ev ρ y = mle (vs ρ r) (fn ρ v) :=
  (wp_fl (fun l u => mle (vs ρ l) (fn ρ u) = mle (vs ρ r) (fn ρ v)) (fun x l u i => (wp_cut two_pos (fun c => ev ρ x * (c 0 + c 1) + c 0) (by simp) (fun c _ => (wp_mad _ _ _).mono fun y e => by rw [e, ev_add]; rfl) u).mono fun t e => by
    rw [← i, show fn ρ t = TowerProofs.fold (ev ρ x) (fn ρ u) from funext fun j => by rw [e]; simp only [trunc, TowerProofs.fold, CharTwo.sub_eq_add]; simp [add_comm], vs_cons, mle, mle, TowerProofs.folds_cons]) r v rfl).bind fun u e => .pure e
theorem zi_R {β : Type} (F : E × ℕ → β) (r : List E) : r.zipIdx.map F = R r.length fun i => F (g r i, i) := List.ext_getElem (by simp) fun i a b => by
  have : i < r.length := by simpa using a
  simp [R, g, this]
theorem wp_eqAt (r) {i} (h : i < 2 ^ r.length) : Wp ρ B (eqAt r i) fun y => ev ρ y = TowerProofs.eqT (vs ρ r) i := (wp_prod _).mono fun y e => by
  rw [e, eqT_prod _ _ (by simpa), zi_R, vs, map_R, prod_R, len_vs]; exact prod_congr rfl fun b _ => by rw [← fn_vs]; split; rfl; rw [ev_add, ev_O, add_comm]; rfl
/-- a is padded with zeros, or cut -/
theorem eqPad_eq (a r) : vs ρ (eqPad a r) = R r.length fun i => 1 + fn ρ a i + fn ρ r i := by rw [eqPad, zi_R, vs, map_R]; exact R_cg fun i _ => by simp only [ev_add, ev_O, fn]; ring
theorem eqPad_prod {a r : List E} (h : a.length ≤ r.length) : (vs ρ (eqPad a r)).prod = mle (vs ρ r) (TowerProofs.eqT (vs ρ a)) := by
  rw [eqPad_eq]
  induction r generalizing a with
  | nil => obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 h); rfl
  | cons x r ih =>
    have := ih (a := a.tail) (by simp at h ⊢; omega)
    simp only [fn_tail] at this
    rw [List.length_cons, R_succ, List.prod_cons]; simp only [fn_succ, fn_zero]; rw [this, ← mle_m]
    refine congrArg (mle _) (funext fun j => ?_)
    cases a with
    | nil => simp only [TowerProofs.fold, TowerProofs.eqT, vs_nil, List.tail_nil, fn_nil, CharTwo.sub_eq_add]; by_cases j = 0 <;> simp [*]
    | cons y a => simp only [TowerProofs.fold, vs_cons, eqT_two, List.tail_cons, fn_zero]; linear_combination (ev ρ x * TowerProofs.eqT (vs ρ a) j) * f2
theorem two_flat {t : List E} {u : List (List E)} {F G : FF → FF} (z : F 0 = 0 ∧ G 0 = 0) (h : List.Forall₂ (fun e l => ∃ a b, l = [a, b] ∧ ev ρ a = F (ev ρ e) ∧ ev ρ b = G (ev ρ e)) t u) :
    u.flatten.length = 2 * t.length ∧ ∀ i, fn ρ u.flatten (2 * i) = F (fn ρ t i) ∧ fn ρ u.flatten (2 * i + 1) = G (fn ρ t i) := by
  induction h with
  | nil => simp [z]
  | cons x _ ih => obtain ⟨a, b, rfl, p, q⟩ := x; exact ⟨by simp only [List.flatten_cons, List.length_append, List.length_cons, ih.1, List.length_nil]; omega, fun i => by cases i; exacts [⟨p, q⟩, ih.2 _]⟩
theorem wp_eqT (r) {n} (h : 0 < n) : Wp ρ B (eqM r n) fun t => t.length = min n (2 ^ r.length) ∧ fn ρ t = trunc n (TowerProofs.eqT (vs ρ r)) := by
  induction r generalizing n with
  | nil => exact .pure ⟨by simp; omega, funext fun i => by cases i <;> simp [trunc, TowerProofs.eqT, h]⟩
  | cons x r ih =>
    refine (ih (n := (n + 1) / 2) (by omega)).bind fun t e => (wp_mp (Q := fun e l => ∃ a b, l = [a, b] ∧ ev ρ a = ev ρ e + ev ρ e * ev ρ x ∧ ev ρ b = ev ρ e * ev ρ x) t fun y m =>
      Wp.bind (Ψ := fun p => ev ρ p = ev ρ y * ev ρ x) (.ite (fun c => .pure ?_) fun _ => wp_mul _ _) fun p q => .pure ⟨_, _, rfl, by rw [ev_add, q], q⟩).bind fun u q => .pure ?_
    · obtain rfl := List.isEmpty_iff.1 c
      obtain ⟨z, rfl⟩ := List.length_eq_one_iff.1 (e.1.trans (by simp; omega))
      cases List.mem_singleton.1 m
      have := congrFun e.2 0; rw [trunc, if_pos (by omega)] at this; rw [show ev ρ y = 1 from this, one_mul]
    have q := two_flat (F := fun e => e + e * ev ρ x) (G := (· * ev ρ x)) (by simp) q
    refine ⟨by rw [List.length_take, q.1, e.1, List.length_cons, pow_succ]; omega, ?_⟩
    rw [fn_take]; funext i; unfold trunc; split; swap; rfl
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
    · rw [(q.2 j).1, vs_cons, (eqT_two ..).1, e.2, trunc, if_pos (by omega)]
    · rw [(q.2 j).2, vs_cons, (eqT_two ..).2, e.2, trunc, if_pos (by omega)]
theorem cut_flat {α n} (p : 0 < n) (l : List α) : (cut n l).flatten = l := by
  have : ∀ m (l : List α), (R m fun i => (l.drop (n * i)).take n).flatten = l.take (n * m) := fun m => by
    induction m with
    | zero => simp [R]
    | succ m ih => intro l; rw [R_succ, List.flatten_cons, Nat.mul_succ, add_comm, List.take_add, ← ih]; simp only [List.drop_drop, Nat.mul_succ, add_comm]; rfl
  rw [cut, this, List.take_of_length_le]
  have := Nat.div_add_mod (l.length + n - 1) n; have := Nat.mod_lt (l.length + n - 1) p; omega
theorem wp_mle (v r) : Wp ρ B (mlM v r) fun y => ev ρ y = mle (vs ρ r) (fn ρ v) := by
  refine (wp_fl (fun l u => mle (vs ρ l.flatten) (fn ρ u) = mle (vs ρ r) (fn ρ v)) (fun x l u i => ?_) _ v (by rw [cut_flat (by decide)])).bind fun u e => .pure e
  rw [List.flatten_cons, vs_app, mle_grp, len_vs] at i
  refine .ite (fun _ => (wp_need _).bind fun _ n => (wp_fold _ _).bind fun y e => .pure ?_) fun _ => (wp_eqT _ (Nat.two_pow_pos _)).bind fun t e =>
    (wp_cut (Nat.two_pow_pos _) (fun c => ∑ j ∈ range (2 ^ x.length), c j * fn ρ t j) (by simp) (fun c n => (wp_dot0 _).mono fun y z => by rw [z, dv_zip _ _ (le_trans (min_le_left ..) n)]) u).mono fun y z => ?_
  · rw [← i]; refine congrArg (mle _) (funext fun j => ?_)
    have n := of_decide_eq_true n
    cases j with
    | zero => rw [fn_zero, e, TowerProofs.mle_eq, TowerProofs.ip, len_vs]; simp
    | succ j => rw [fn_succ, fn_nil, sum_eq_zero fun a _ => by rw [fn_big (by rw [Nat.mul_succ]; omega), mul_zero]]
  · rw [← i, funext z]; exact congrArg (mle _) (funext fun j => sum_congr rfl fun a m => by rw [e.2, trunc, trunc, if_pos (mem_range.1 m), if_pos (mem_range.1 m), mul_comm])
theorem wp_horner (x) : ∀ v, Wp ρ B (horner x v) fun y => ev ρ y = ∑ j ∈ range v.length, ev ρ x ^ j * fn ρ v j
  | [] => .pure ev_Z
  | [a] => .pure (by simp [g])
  | a :: b :: l => (wp_horner x (b :: l)).bind fun y e => (wp_mad _ _ _).mono fun z u => by
    rw [u, e, List.length_cons (a := a), sum_range_succ' _ (b :: l).length, sum_mul]; simp only [fn_succ _ (b :: l), fn_zero, pow_succ, pow_zero, one_mul, mul_right_comm]
variable (ρ) in
inductive Tb : FF → List (List E) → ℕ → Prop
  | nil {z} : Tb z [] 0
  | cons {z t tb m n} : t.length = 2 ^ m → (∀ i < 2 ^ m, fn ρ t i = xw z i) → Tb (σ^[m] z) tb n → Tb z (t :: tb) (m + n)
theorem wp_tfold {z tb n} (h : Tb ρ z tb n) (v) : Wp ρ B (tfold v tb) fun y => ev ρ y = ∑ i ∈ range (2 ^ n), xw z i * fn ρ v i := by
  refine Wp.bind (Ψ := fun u => fn ρ u 0 = ∑ i ∈ range (2 ^ n), xw z i * fn ρ v i) ?_ fun u e => .pure e
  induction h generalizing v with
  | nil => exact .pure (by simp [xw_zero])
  | @cons z t tb m n l e _ ih =>
    obtain ⟨q, hq⟩ : ∃ q, 2 ^ m = q + 1 := ⟨2 ^ m - 1, by have := Nat.two_pow_pos m; omega⟩
    refine (wp_cut (n := t.length) (by omega) (fun c => ∑ j ∈ range (2 ^ m), c j * xw z j) (by simp) (fun c u => (wp_dot _ _).mono fun y x => ?_) v).bind fun u x => (ih u).mono fun y w => ?_
    · rw [x, dv_zip _ _ (n := q) (by simp; omega), hq, sum_range_succ', xw_zero, mul_one, add_comm]
      exact congrArg₂ _ (sum_congr rfl fun j a => by rw [fn_tail, fn_tail, e _ (by have := mem_range.1 a; omega)]) rfl
    · rw [w, pow_add]; simp only [mul_comm (xw _ _), xw_sum, x, l]
      exact sum_congr rfl fun j _ => congrArg (· * _) (sum_congr rfl fun i a => by rw [trunc, if_pos (mem_range.1 a)])
theorem R_add {α} (m n) (f : ℕ → α) : R (m + n) f = R m f ++ R n fun i => f (m + i) := by simp [R, List.range_add]
/-- P is kept by mul (all elements, or words) -/
theorem wp_tens {mul} (P : E → Prop) (h : ∀ a b, P a → P b → Wp ρ B (mul a b) fun y => P y ∧ ev ρ y = ev ρ a * ev ρ b) {s : List E} (u : ∀ x ∈ s, P x) {n} {z : FF} (e : vs ρ s = R n (σ^[·] z)) :
    Wp ρ B (tens mul s) fun tb => ∀ v, Wp ρ B (tfold v tb) fun y => ev ρ y = ∑ i ∈ range (2 ^ n), xw z i * fn ρ v i := by
  refine Wp.mono (Ψ := fun tb => Tb ρ z tb n) ?_ fun _ => wp_tfold
  rw [← cut_flat (n := 3) (by decide) s] at u e; unfold tens; generalize cut 3 s = L at u e
  induction L generalizing n z with
  | nil => obtain rfl : 0 = n := (fn_of e).1; exact .pure .nil
  | cons c L ih =>
    obtain rfl := (fn_of e).1
    rw [List.flatten_cons, List.length_append] at e ⊢; rw [List.flatten_cons, List.forall_mem_append] at u
    rw [vs_app, R_add] at e; have e := List.append_inj e (by simp)
    refine (wp_fl (fun l t => ∃ m, m + l.length = c.length ∧ vs ρ l = R l.length (fun i => σ^[m + i] z) ∧ (∀ x ∈ l, P x) ∧ t.length = 2 ^ m ∧ (∀ i < 2 ^ m, fn ρ t i = xw z i) ∧ ∀ y ∈ t.tail, P y) ?_ c [O]
      ⟨0, by simp, by simpa using e.1, u.1, rfl, fun i l => by rw [Nat.lt_one_iff.1 l, xw_zero]; exact ev_O, nofun⟩).bind fun t ⟨m, a1, _, _, a2, a3, _⟩ =>
      (ih u.2 (z := σ^[m] z) (n := L.flatten.length) (by rw [e.2, ← a1]; exact R_cg fun i _ => by rw [← Function.iterate_add_apply, add_comm]; rfl)).bind fun tb x => .pure (a1 ▸ .cons a2 a3 x)
    rintro x l t ⟨m, a1, a2, a3, a4, a5, a6⟩
    have a0 : m + 1 + l.length = c.length := by rw [← a1, List.length_cons]; omega
    rw [List.length_cons, R_succ, vs_cons] at a2; have a2 := List.cons.inj a2; have px := a3 x (.head _)
    refine (wp_mp (Q := fun a y => P y ∧ ev ρ y = ev ρ a * ev ρ x) _ fun a i => h a x (a6 a i) px).bind fun w q => .pure ⟨m + 1, a0, a2.2.trans (R_cg fun i _ => by rw [add_right_comm]; rfl), fun y i => a3 y (.tail _ i), ?_, fun i j => ?_, fun y i => ?_⟩
    · have := q.length_eq; have := Nat.two_pow_pos m; rw [List.length_tail] at *; rw [List.length_append, List.length_cons, pow_succ]; omega
    · have f : ∀ j, fn ρ w j = fn ρ t.tail j * ev ρ x := by
        generalize t.tail = b at q; induction q with | nil => simp | cons a _ ih => intro j; cases j; exacts [a.2, ih _]
      rw [fn_app, a4]; split; exact a5 i ‹_›
      obtain ⟨i, rfl⟩ : ∃ y, i = y + 2 ^ m := ⟨i - 2 ^ m, by omega⟩
      rw [Nat.add_sub_cancel, xw_top _ (by omega), ← a5 i (by omega), ← show ev ρ x = σ^[m] z from a2.1]
      cases i with
      | zero => rw [a5 0 (by omega), xw_zero, one_mul]; rfl
      | succ i => rw [fn_succ, f, fn_tail]
    · have w' : ∀ y ∈ w, P y := by clear i; generalize t.tail = b at q; induction q with | nil => nofun | cons a _ ih => exact List.forall_mem_cons.2 ⟨a.1, ih⟩
      cases t with
      | nil => exact w' y i
      | cons _ t => exact (List.mem_append.1 i).elim (a6 y) (List.forall_mem_cons.2 ⟨px, w'⟩ y)
theorem wp_kap' (r) : Wp ρ B (kap r) fun q => Kap (vs ρ q) (vs ρ r) := (wp_mp (Q := fun x q => ev ρ q * ev ρ x = 1 + ev ρ x) r fun x _ => (wp_div _ _).mono fun q e => by rw [e, ev_add, ev_O, add_comm]).mono fun q e => by
  induction e with | nil => exact .nil | cons a _ ih => exact .cons a ih
theorem wp_kap (r) : Wp ρ B (kap r) fun q => q.length = r.length ∧ ∀ i < r.length, fn ρ q i * fn ρ r i = 1 + fn ρ r i := (wp_kap' r).mono fun q e => by
  have l : q.length = r.length := by simpa using e.length_eq
  exact ⟨l, fun i u => by have := e.get (i := i) (by simpa [l]) (by simpa); simpa [fn_vs, l, u] using this⟩
/-! constants -/
theorem ek_two {b} (h : b < 64) : ek (.twoPow 64 b) = be b := by rw [ek_sum]; simp [cd_ek, h]
theorem ek_kp : ∀ n a, ek (NodeText.kp a n) = ek a ^ 2 ^ n
  | 0, _ => (pow_one _).symm
  | n + 1, a => by rw [NodeText.kp, ek_kp n, ek_mul, ← _root_.sq, ← pow_mul, ← pow_succ']
theorem ek_fr (a) : ek a ^ 2 ^ 64 = ek a := by rw [show 64 = 32 + 32 from rfl, pow_add, pow_mul, TowerProofs.HiddenFolds.ek_64]
theorem ek_kinv {a} (h : ek a ≠ 0) : ek (kinv a) = (ek a)⁻¹ := by
  have : ∀ n, ek ((List.range n).foldl (fun s i => kmul s (NodeText.kp a (i + 1))) 1) * ek a ^ 2 = ek a ^ 2 ^ (n + 1) := fun n => by
    induction n with
    | zero => exact (congrArg (· * _) ek_1).trans (one_mul _)
    | succ n ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ek_mul, mul_right_comm, ih, ek_kp, ← pow_add, ← two_mul, ← pow_succ']
  have := (this 63).trans (ek_fr a)
  exact eq_inv_of_mul_eq_one_left (mul_right_cancel₀ h (by rw [one_mul, mul_assoc, ← _root_.sq]; exact this))
theorem fr_eq {b} (h : b < 6) : ek (frK b) = r6.getD b 0 := by
  have l : 2 ^ b < 64 := Nat.pow_lt_pow_right one_lt_two h
  have e : ek (BitVec.twoPow 64 (2 ^ b) ^^^ 1) = 1 + be (2 ^ b) := by rw [ek_xor, ek_two l, add_comm]; exact congrArg (· + _) ek_1
  rw [frK, ek_mul, ek_kinv (e ▸ (be_ne l (by positivity)).2), e, ek_two l]; simp [r6, h]
theorem r6_eq : vs ρ (R 6 fun b => k (cs (frK b))) = r6 := by rw [vs, map_R]; exact R_cg fun b h => (ev_k _).trans ((fr_eq h).trans (by simp [r6, h]))
theorem dw_eq {i} (h : i < 8) : ek (dwK i) = (TowerProofs.eqT (r6.drop 3) i)⁻¹ := by
  have e : ek ((List.range 3).foldl (fun s b => kmul s (frK (3 + b) ^^^ if i.testBit b then 0 else 1)) 1) = TowerProofs.eqT (r6.drop 3) i := by
    have t : ∀ b < 3, ek (frK (3 + b) ^^^ if i.testBit b then 0 else 1) = if i.testBit b then (r6.drop 3).getD b 0 else 1 + (r6.drop 3).getD b 0 := fun b l => by
      rw [ek_xor, fr_eq (by omega), show (r6.drop 3).getD b 0 = r6.getD (3 + b) 0 by simp]; split
      exacts [(congrArg _ ek_0).trans (add_zero _), (congrArg _ ek_1).trans (add_comm ..)]
    rw [eqT_prod _ _ h, show (r6.drop 3).length = 3 from rfl, show List.range 3 = [0, 1, 2] from rfl]
    simp only [List.foldl, ek_mul, t 0 (by omega), t 1 (by omega), t 2 (by omega), prod_range_succ, prod_range_zero, show ek 1 = 1 from ek_1]
  rw [dwK, ek_kinv (e ▸ r6_ok.2.1 i h), e]
theorem dual_eq {j b} (h : j < 64) (k : b < 64) : ek ((dual.getD j #[]).getD b 0) ^ 2 ^ j = be b := by
  rw [show (dual.getD j #[]).getD b 0 = NodeText.kp (.twoPow 64 b) ((64 - j) % 64) by simp [dual, h, k], ek_kp, ← pow_mul, ← pow_add, ← ek_two k]
  cases j with
  | zero => exact pow_one _
  | succ j => rw [show (64 - (j + 1)) % 64 + (j + 1) = 64 by omega, ek_fr]
theorem cb_eq : ∀ i < 24, cbK i = TowerProofs.HiddenFolds.cbK i := by decide +kernel
theorem hi_bit {x i} (h : x < 2 ^ 24) (l : 24 ≤ i) : x.testBit i = false := Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right two_pos l))
theorem om_eq {x} (h : x < 2 ^ 24) : ek (omK x) = ptE x := by
  have : ∀ l : List ℕ, ek (l.foldr (fun i s => if x.testBit i then cbK i ^^^ s else s) 0) = (l.map fun i => if x.testBit i then ek (cbK i) else 0).sum := fun l => by
    induction l with | nil => exact ek_0 | cons a l i => rw [List.foldr_cons, List.map_cons, List.sum_cons, ← i]; split; exacts [ek_xor .., (zero_add _).symm]
  rw [omK, this, ptE, TowerProofs.om, ← sum_subset (range_subset_range.2 (by decide : 24 ≤ 32)) fun i _ n => by rw [hi_bit h (by simpa using n)]; rfl]
  exact (sum_R _ _).trans (sum_congr rfl fun i m => by rw [cb_eq i (mem_range.1 m)])
theorem s6_eq (u : FF) : ∏ j ∈ range 64, (u + ptE j) = u ^ 2 ^ 6 + u ^ 2 ^ 4 + (u ^ 2 ^ 2 + u) := (om_prod TowerProofs.HiddenFolds.cantor 6 (by omega) u).trans ((σ6 u).trans (add_assoc ..))
theorem lag_eq {u l : FF} {i} (h : i < 64) (n : ∏ j ∈ range 64, (u + ptE j) ≠ 0) (e : l * (u + ptE i) = ∏ j ∈ range 64, (u + ptE j)) : l = ∏ j ∈ (range 64).erase i, (u + ptE j) * (ptE j + ptE i)⁻¹ :=
  lag_div TowerProofs.HiddenFolds.cantor (N := shZ.fr fun _ _ _ => false) (fun _ _ => rfl) h n e
/-- the points of a query: y = the bits of X below d -/
theorem pt_eq' {y : List Tm} {d j X s} (h : ∀ i < d, (gk y i).v ρ = RowChecker.bitK (X.testBit i)) (e : X / 2 ^ d = j) (l : X < 2 ^ 24) :
    ek ((lin (omK (j * 2 ^ d / 2 ^ s)) (R (d - s) fun i => (cbK i, gk y (s + i)))).v ρ) = σ^[s] (ptE X) := by
  subst e
  rw [ek_lin, om_eq ((Nat.div_le_self ..).trans_lt ((Nat.div_mul_le_self ..).trans_lt l)), ptE, σ_om TowerProofs.HiddenFolds.cantor _ _ (by omega), TowerProofs.om, TowerProofs.om,
    sum_congr (s₁ := range (d - s)) rfl (g := fun i => if i < d - s ∧ X.testBit (s + i) then ek (TowerProofs.HiddenFolds.cbK i) else 0) fun i m => ?_, sum_subset (s₂ := range (32 + d)) (range_subset_range.2 (by omega : d - s ≤ 32 + d)) fun i _ n => if_neg fun c => n (mem_range.2 c.1),
    ← sum_subset (s₂ := range (32 + d)) (range_subset_range.2 (by omega : 32 ≤ 32 + d)) fun i _ n => if_neg fun c => by have := c.2; rw [hi_bit l (by simp at n; omega)] at this; exact Bool.noConfusion this, ← sum_add_distrib]
  · refine sum_congr rfl fun i _ => ?_
    simp only [Nat.testBit_div_two_pow, Nat.testBit_mul_two_pow, add_comm i s]
    by_cases c : d ≤ s + i
    · simp [c, show ¬ i < d - s by omega]
    · simp [c, show i < d - s by omega]
  · have m := mem_range.1 m
    rw [h _ (by omega)]; cases c : X.testBit (s + i)
    · simp [RowChecker.bitK, ek_0]
    · rw [cb_eq i (by by_contra n; rw [hi_bit l (by omega)] at c; cases c)]; simp [RowChecker.bitK, ek_1, m]
#print axioms wp_tens
#print axioms wp_mle
#print axioms wp_bits
#print axioms pt_eq'
#print axioms dw_eq
end RecursiveVerifier.NodeText
