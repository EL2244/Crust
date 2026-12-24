import TowerProofs.DeferredProgramTable
import TowerProofs.BuiltConstants
import TowerProofs.LaneVerifierSpec
/-! Values of the weight terms of the reference verifier (exactness half). -/
open Finset
namespace TowerProofs.ReferenceVerifier.WeightExact
open IndexMaps
variable (tv : ℕ → List (List Q) → Q) (ρ : ℕ → Q)
local notation "D" => den tv ρ
theorem sq_eq : ∀ j (x : Q), sq j x = x ^ 2 ^ j
  | 0, x => by simp [sq]
  | j + 1, x => by rw [sq, sq_eq j, pow_succ' 2, pow_mul, pow_two]
@[simp] theorem d_add (a b) : D (a + b) = D a + D b := rfl
@[simp] theorem d_0 : D 0 = 0 := rfl
@[simp] theorem d_1 : D 1 = 1 := rfl
@[simp] theorem d_con (c) : D (.con c) = c := rfl
@[simp] theorem d_sc (c a) : D (.sc c a) = c * D a := rfl
@[simp] theorem d_mul (a b) : D (a * b) = D a * D b := add_zero _
@[simp] theorem d_fr (a j) : D (fr a j) = D a ^ 2 ^ j := by unfold fr; split_ifs with h; · simp [h]
                                                            exact sq_eq _ _
@[simp] theorem d_g (l : LV) (i) : D (g l i) = (l.map D).getD i 0 := by rw [g, ← d_0 tv ρ, List.getD_map]
theorem d_dot (p c) : D (dot p c) = (p.map fun x => D x.1 * D x.2).sum + D c := by
  show D (prs p c) = _; induction p with
  | nil => simp [prs]
  | cons x p ih => rw [List.map_cons, List.sum_cons, add_assoc, ← ih]; rfl
theorem d_sum (l) : D (sum l) = (l.map D).sum := by induction l with
  | nil => rfl
  | cons x l ih => rw [List.map_cons, List.sum_cons, ← ih]; rfl
theorem d_prod (l) : ∀ x, D (prod x l) = D x * (l.map D).prod := by induction l with
  | nil => simp [prod]
  | cons y l ih => intro x; rw [List.map_cons, List.prod_cons, ← mul_assoc, ← d_mul, ← ih]; rfl
theorem sR (n) (f : ℕ → Q) : ((R n).map f).sum = ∑ i ∈ range n, f i := rfl
theorem pR (n) (f : ℕ → Q) : ((R n).map f).prod = ∏ i ∈ range n, f i := rfl
theorem d_ip : ∀ (a b : LV) (c j), D (ip a b c j) = ∑ i ∈ range a.length, D (g a i) ^ 2 ^ j * D (g b i) + D c
  | [], _, _, _ => by simp [ip, d_dot]
  | _ :: _, [], _, _ => by simp [ip, d_dot]
  | x :: a, y :: b, c, j => by have := d_ip a b c j; simp only [ip, d_dot, d_g] at this ⊢; simp [sum_range_succ', add_left_inj _ |>.mp this, add_comm]
theorem d_R (n) (f : ℕ → Tm) {i} (h : i < n) : D (g ((R n).map f) i) = D (f i) := by simp [g, R, h]
theorem d_eqtF : ∀ (f : ℕ) (r : LV) (c), r.length ≤ f → (∀ i < c, D (g (eqtF f r c) i) = et (r.map D) i) ∧ (0 < c → (eqtF f r c).length = min c (2 ^ r.length))
  | 0, [], c, _ | _ + 1, [], c, _ => ⟨fun i _ => by cases i <;> simp [eqtF, et, eqT], fun _ => by simp [eqtF]; omega⟩
  | f + 1, [x], c, _ => ⟨fun i h => by
      rw [eqtF, g, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega)]
      rcases i with _ | _ | i <;> simp [et, eqT, CharTwo.sub_eq_add, add_comm], fun _ => by simp [eqtF]; omega⟩
  | f + 1, x :: y :: r, c, l => by
    generalize e : x :: y :: r = z at l
    have l2 : 2 ≤ z.length := by simp [← e]
    have u : eqtF (f + 1) z c = (R (min c (2 ^ z.length))).map fun i => g (eqtF f (z.take (z.length - z.length / 2)) ((min c (2 ^ z.length) + 2 ^ (z.length / 2) - 1) / 2 ^ (z.length / 2))) (i / 2 ^ (z.length / 2)) *
      g (eqtF f (z.drop (z.length - z.length / 2)) (min c (2 ^ z.length))) (i % 2 ^ (z.length / 2)) := by subst e; simp [eqtF, R, g]
    rw [u]; refine ⟨fun i h => ?_, fun _ => by simp [R]⟩
    have p : 0 < 2 ^ (z.length / 2) := by positivity
    by_cases k : i < 2 ^ z.length
    · have := et_blk (r := z.map D) (s := z.length / 2) (by simp; omega) _ (i / 2 ^ (z.length / 2)) (Nat.mod_lt i p)
      rw [Nat.mod_add_div] at this
      rw [d_R _ _ _ _ (by omega), d_mul, (d_eqtF f _ _ (by simp; omega)).1 _ (by
        rw [Nat.lt_div_iff_mul_lt p]; have := Nat.div_mul_le_self i (2 ^ (z.length / 2)); omega), (d_eqtF f _ _ (by simp; omega)).1 _ (by have := Nat.mod_le i (2 ^ (z.length / 2)); omega), this]
      simp [mul_comm]
    · rw [et, eqT_big _ _ (by simpa using k), g, List.getD_eq_default _ _ (by simp [R]; omega)]; rfl
theorem d_eqt (r : LV) {c i} (h : i < c) : D (g (eqt r c) i) = et (r.map D) i := (d_eqtF tv ρ _ _ _ le_rfl).1 i h
theorem l_eqt (r : LV) {c} (h : 0 < c) : (eqt r c).length = min c (2 ^ r.length) := (d_eqtF (fun _ _ => 0) 0 _ _ _ le_rfl).2 h
theorem d_eql (r : LV) {c i} (h : i < c) : D (g (eql r c) i) = eqT (r.map D) i := by rw [eql, d_eqt _ _ _ h, et, List.map_reverse, List.reverse_reverse]
theorem ee_zip (j) : ∀ a b : LV, ((a.zip b).map fun y => D (fr y.1 j + y.2 + 1)).prod = ee j (a.map D) (b.map D)
  | [], _ => by simp [ee, eqP, tenE]
  | _ :: _, [] => by simp [ee, eqP, tenE]
  | x :: a, y :: b => by
    rw [List.zip_cons_cons, List.map_cons, List.prod_cons, ee_zip j a b]
    refine congrArg (· * _) ?_
    simp only [d_add, d_fr, d_1, add_pow_char_pow, one_pow]; linear_combination -(D y * D x ^ 2 ^ j) * two0 (K := Q)
theorem ee_take (j) : ∀ (a b : List Q) {n}, a.length ≤ n → ee j a (b.take n) = ee j a b
  | [], _, _, _ => by simp [ee, eqP, tenE]
  | _ :: _, [], _, _ => by simp
  | _ :: a, _ :: b, _ + 1, h => congrArg (_ * ·) (ee_take j a b (by simpa using h))
theorem d_m (j x) (a b : LV) : D (prod x ((a.reverse.zip b).map fun y => fr y.1 j + y.2 + 1)) = D x * ee j (a.map D).reverse (b.map D) := by
  rw [d_prod, List.map_map, ← List.map_reverse, ← ee_zip]; rfl
/-- weight of a pin -/
theorem d_pin : ∀ (n r0) (V h : LV), V.length = r0 + n → h.length = r0 + n → D (prod 1 ((List.range' r0 n).map fun j => g V j + g h j + 1)) = tenE 0 (eqP ((h.map D).drop r0)) ((V.map D).drop r0)
  | 0, _, _, _, a, _ => by rw [List.drop_of_length_le (l := List.map _ _) (by simp; omega)]; simp [prod, eqP, tenE]
  | n + 1, r0, V, h, a, b => by
    have := d_pin n (r0 + 1) V h (by omega) (by omega)
    rw [TowerProofs.Lv.drop_cons (η := h.map D) (by simp; omega), TowerProofs.Lv.drop_cons (η := V.map D) (by simp; omega), eqP, List.map_cons, tenE, ← eqP, ← this]
    simp only [d_prod, List.range'_succ, List.map_cons, List.prod_cons, d_add, d_g, d_1, one_mul, pow_zero, pow_one]
    congr 1; linear_combination -((V.map D).getD r0 0 * (h.map D).getD r0 0) * two0 (K := Q)
theorem et_cons (x : Q) (r : List Q) {i} (h : i < 2 ^ r.length) (b) : et (x :: r) (i + 2 ^ r.length * b) = et r i * eqT [x] b := by
  rw [et, List.reverse_cons, eqT_add _ _ (by simp) h]; rfl
theorem pre_cons (x y : Q) {a b : List Q} (l : b.length = a.length) {m} (h : m ≤ 2 ^ a.length) : pre (x :: a) (y :: b) m = (1 + x) * (1 + y) * pre a b m ∧
    pre (x :: a) (y :: b) (2 ^ a.length + m) = (1 + x) * (1 + y) * pre a b (2 ^ a.length) + x * y * pre a b m := by
  have e : ∀ t i, i < 2 ^ a.length → et (x :: a) (i + 2 ^ a.length * t) * et (y :: b) (i + 2 ^ a.length * t) = eqT [x] t * eqT [y] t * (et a i * et b i) := fun t i k => by
    rw [et_cons _ _ k, ← l, et_cons _ _ (l ▸ k)]; ring
  have z : ∀ m ≤ 2 ^ a.length, pre (x :: a) (y :: b) m = (1 + x) * (1 + y) * pre a b m := fun m h => by
    rw [pre, pre, mul_sum]; exact sum_congr rfl fun i k => by simpa [eqT, CharTwo.sub_eq_add] using e 0 i ((mem_range.mp k).trans_le h)
  refine ⟨z m h, ?_⟩
  rw [pre, sum_range_add, ← pre, z _ le_rfl, pre.eq_1 a b m, mul_sum]
  exact congrArg _ (sum_congr rfl fun i k => by simpa [eqT, add_comm] using e 1 i ((mem_range.mp k).trans_le h))
theorem sum_fm {α} (F : α → List Q) (l : List α) : (l.flatMap F).sum = (l.map fun a => (F a).sum).sum := by induction l <;> simp [*]
theorem d_omega (f : Fmt) {L : KL} {P : SlotProgramsModel.Prog} (e : f.sp = L.n ∧ f.pns = P.ns ∧ ∀ s, f.cls s = P.cls.getD s 0) (hn : 12 ≤ L.n) (o : ∀ s < 13, P.cls.getD s 0 ≤ KL.up P s ∧ KL.up P s ≤ 2 ^ L.n)
    {nu rho : LV} (a : L.n ≤ nu.length) (b : L.n ≤ rho.length) : D (f.omega nu rho) = KL.omS L P (nu.map D) (rho.map D) := by
  simp only [Fmt.omega, e, d_sum, List.map_flatMap, sum_fm, KL.omS, ← KL.up.eq_1]
  refine (sR _ _).trans <| sum_congr rfl fun s m => ?_
  obtain ⟨o1, o2⟩ := o s (mem_range.mp m)
  have sn : s ≤ L.n := by have := mem_range.mp m; omega
  generalize KL.up P s = b1, P.cls.getD s 0 = b0, L.n = n at *
  rw [apply_ite (List.map _), apply_ite List.sum]
  refine ite_eq_iff.mpr (if h : b0 = b1 then .inl ⟨h, by simp [h]⟩ else .inr ⟨h, ?_⟩)
  generalize hF : (fun (x : Tm × Tm × Tm) (k : ℕ) => _) = F
  let A := fun (l : LV) m => ((l.map D).take (n - s)).drop (n - s - m)
  have inv : ∀ m ≤ n - s, let x := (List.range' s m).foldl F (1, 0, 0); (b1 / 2 ^ (s + m) ≠ 0 → D x.1 = pre (A rho m) (A nu m) (2 ^ m)) ∧
      D x.2.1 = pre (A rho m) (A nu m) (b0 / 2 ^ s % 2 ^ m) ∧ D x.2.2 = pre (A rho m) (A nu m) (b1 / 2 ^ s % 2 ^ m) := fun m => by
    induction m with
    | zero => simp [A, pre, Nat.mod_one, et, eqT, List.drop_of_length_le]
    | succ m ih =>
      intro l; obtain ⟨i1, i2, i3⟩ := ih (by omega)
      have c : ∀ l : LV, n ≤ l.length → A l (m + 1) = (l.map D).getD (n - 1 - (s + m)) 0 :: A l m ∧ (A l m).length = m := fun l k => ⟨by
        simp only [A]; rw [TowerProofs.Lv.drop_cons (by simp; omega), List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega), ← List.getD_eq_getElem?_getD]; congr 2 <;> omega, by simp [A]; omega⟩
      have p := fun t h => pre_cons ((rho.map D).getD (n - 1 - (s + m)) 0) ((nu.map D).getD (n - 1 - (s + m)) 0) ((c nu a).2.trans (c rho b).2.symm) (m := t) h
      rw [(c rho b).2, ← (c rho b).1, ← (c nu a).1] at p
      have u : ∀ t ≤ b1, ∀ q, D q = pre (A rho m) (A nu m) (t / 2 ^ s % 2 ^ m) → ∀ E T : Tm, D T = (nu.map D).getD (n - 1 - (s + m)) 0 * (rho.map D).getD (n - 1 - (s + m)) 0 →
          D E = (nu.map D).getD (n - 1 - (s + m)) 0 + (rho.map D).getD (n - 1 - (s + m)) 0 + 1 → D (if t.testBit (s + m) then dot [(E + T, ((List.range' s m).foldl F (1, 0, 0)).1), (T, q)] else (E + T) * q) =
          pre (A rho (m + 1)) (A nu (m + 1)) (t / 2 ^ s % 2 ^ (m + 1)) := fun t k q eq E T eT eE => by
        have := p _ (Nat.mod_lt (t / 2 ^ s) (by positivity)).le
        rw [Nat.mod_pow_succ, Nat.div_div_eq_div_mul, ← pow_add, Nat.testBit_eq_decide_div_mod_eq]
        rcases Nat.mod_two_eq_zero_or_one (t / 2 ^ (s + m)) with y | y <;> simp only [y, mul_zero, add_zero, mul_one, zero_ne_one, decide_false, decide_true, if_true, Bool.false_eq_true, if_false]
        · rw [this.1, d_mul, d_add, eq, eT, eE]; ring
        · rw [add_comm _ (2 ^ m), this.2, ← i1 (fun z => by have := Nat.div_le_div_right (c := 2 ^ (s + m)) k; rw [z, Nat.le_zero] at this; rw [this] at y; simp at y), d_dot]; simp [eq, eT, eE]; ring
      rw [List.range'_concat, List.foldl_concat, one_mul]; nth_rw 1 [← hF]
      have eT := (d_R tv ρ n (fun k => g nu (n - 1 - k) * g rho (n - 1 - k)) (show s + m < n by omega)).trans (by rw [d_mul, d_g, d_g])
      have eE := (d_R tv ρ n (fun k => g nu (n - 1 - k) + g rho (n - 1 - k) + 1) (show s + m < n by omega)).trans (by rw [d_add, d_add, d_g, d_g, d_1])
      refine ⟨fun z => ?_, u _ o1 _ i2 _ _ eT eE, u _ le_rfl _ i3 _ _ eT eE⟩
      simp only; rw [if_pos (by rwa [add_assoc]), d_mul, eE, i1 fun y => z (by rw [← add_assoc, pow_succ, ← Nat.div_div_eq_div_mul, y]), pow_succ, mul_two, (p _ le_rfl).2]
      linear_combination -((nu.map D).getD (n - 1 - (s + m)) 0 * (rho.map D).getD (n - 1 - (s + m)) 0 * pre (A rho m) (A nu m) (2 ^ m)) * two0 (K := Q)
  obtain ⟨i1, i2, i3⟩ := inv _ le_rfl
  have pw : 2 ^ n = 2 ^ s * 2 ^ (n - s) := by rw [← pow_add]; congr; omega
  simp only [A, Nat.sub_self, List.drop_zero, Nat.add_sub_cancel' sn] at i1 i2 i3
  rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by omega))] at i2
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, i2, CharTwo.sub_eq_add]
  rw [add_comm]; congr 1; split_ifs with z
  · rw [i1 z, show b1 = 2 ^ s * 2 ^ (n - s) by have := mt (Nat.div_eq_of_lt) z; omega, Nat.mul_div_cancel_left _ (by positivity)]
  · rw [i3, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (pw ▸ (Nat.div_eq_zero_iff_lt (by positivity)).mp (not_not.mp z)))]
end TowerProofs.ReferenceVerifier.WeightExact
