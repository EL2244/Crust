import TowerProofs.KeccakReference
import TowerProofs.SkipLayers
/-! The Laurent step and the Keccak layers of the Keccak verifier's generator follow RK.layers. -/
open Finset Polynomial
set_option linter.unusedSectionVars false
namespace TowerProofs.ReferenceVerifier
open IP IndexMaps Vk KeccakPerm
attribute [local irreducible] instFintypeQ
theorem rounds_eq {Msg Cell ζ τ} {π : Cell → Option ζ} {len} {st : List ζ → τ → Msg → ζ → τ} : ∀ n rs s, rounds π len st n rs s = roundsL 0 π (fun _ => len) st n rs s
  | 0, _, _ => rfl
  | n + 1, _, _ => by simp only [rounds, roundsL, rounds_eq n]; rfl
theorem scan0 {α} (f : Tm → α → Tm) (a l) : g (List.scanl f a l) 0 = a := by cases l <;> simp [g]
theorem scanS {α} (f : Tm → α → Tm) : ∀ (l : List α) a j (h : j < l.length), g (l.scanl f a) (j + 1) = f (g (l.scanl f a) j) l[j]
  | x :: l, a, 0, _ => by rw [List.scanl_cons]; exact scan0 ..
  | x :: l, a, j + 1, h => by rw [List.scanl_cons]; exact scanS f l _ j (by simpa using h)
abbrev σ (s : Q) : Q := s + s ^ 2
theorem XP_ev : ∀ n c (z : Q), c < 2 ^ n → (XP c).eval z = ∏ b ∈ range n, if c.testBit b then σ^[b] z else 1
  | 0, c, z, h => by obtain rfl : c = 0 := by omega
                     rw [XP]; simp
  | n + 1, c, z, h => by
    rw [XP_eq, eval_mul, eval_comp, XP_ev n _ _ (by omega), prod_range_succ', mul_comm]
    refine congrArg₂ _ (by simp [Nat.testBit_succ, add_comm]) ?_
    rcases Nat.mod_two_eq_zero_or_one c with e | e <;> simp [e]
theorem XP_16 (y) (z : Q) : (XP y).eval z = (XP (y / 16)).eval (σ^[4] z) * (XP (y % 16)).eval z := by
  have : ∀ n (z : Q), ((fun p : Q[X] => p.comp (X ^ 2 + X))^[n] X).eval z = σ^[n] z := fun n => by
    induction n with
    | zero => simp
    | succ n ih => intro z; rw [Function.iterate_succ_apply', eval_comp, ih]; simp [add_comm]
  rw [← this, ← eval_comp, ← eval_mul, ← XP_split 4 _ (y % 16) (Nat.mod_lt _ (by omega))]; congr; omega
def p6 : List Q → Q → Q
  | [], _ => 1
  | x :: r, s => (x * s + x + 1) * p6 r (s ^ 2)
theorem p6_eq : ∀ r s, ∑ y ∈ range (2 ^ r.length), eqT r y * s ^ y = p6 r s
  | [], _ => by simp [eqT, p6]
  | x :: r, s => by
    rw [List.length_cons, sum_pow, p6, ← p6_eq r, mul_sum]
    exact sum_congr rfl fun y _ => by simp [eqT, show (2 * y + 1) / 2 = y by omega, Nat.add_mod, CharTwo.sub_eq_add]; ring
theorem rot_sum (E c : ℕ → Q) {s} (h : s < 64) : ∑ z ∈ range 64, E z * c ((z + 64 - s) % 64) = ∑ z ∈ range 64, E ((z + s) % 64) * c z :=
  sum_nbij' (fun z => (z + 64 - s) % 64) (fun z => (z + s) % 64) (fun _ _ => by simp; omega) (fun _ _ => by simp; omega) (fun _ _ => by simp at *; omega) (fun _ _ => by simp at *; omega)
    fun z m => by simp at m; rw [show ((z + 64 - s) % 64 + s) % 64 = z by omega]
theorem lt_id (a A B : ℕ → Q) : ∀ i < 25, ∑ j ∈ range 25, a j * ((if i = src j then A (src j) else 0) + (if i % 5 = (src j + 4) % 5 then A (src j) else 0) + if i % 5 = (src j + 1) % 5 then B (src j) else 0) =
    let p := fun i => a (i / 5 + 5 * ((2 * (i % 5) + 3 * (i / 5)) % 5)); let x := (i + 4) % 5
    p i * A i + (∑ y ∈ range 5, p (x + 5 * y) * B (x + 5 * y) + ∑ y ∈ range 5, p ((x + 2) % 5 + 5 * y) * A ((x + 2) % 5 + 5 * y)) := fun i h => by
  interval_cases i <;> simp only [sum_range_succ, sum_range_zero, src, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff, if_true, if_false, reduceIte] <;> ring
theorem kap_id (t : Q) (q : ℕ → Q) : ∀ p < 15, (∑ j ∈ range 25, if 3 * (j / 5) + j % 5 / 2 = p then t ^ (64 * (j % 5 % 2)) * q j else 0) =
    if p % 3 < 2 then t ^ 2 ^ 6 * q (5 * (p / 3) + 2 * (p % 3) + 1) + q (5 * (p / 3) + 2 * (p % 3)) else q (5 * (p / 3) + 2 * (p % 3)) := fun p h => by
  interval_cases p <;> simp only [sum_range_succ, sum_range_zero, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff, Nat.reduceLT, reduceIte] <;> ring
namespace Cx
variable {Msg Cell α β γ : Type} [Fintype Cell] {C : Cx Msg Cell} {k : Vk}
theorem blocks (a b h : LV) (m j) {n} (F : ℕ → Q) (l : h.length = n) (t : n ≤ 16 * m) (e : ∀ y < 16 * m, C.D (g a (y / 16)) ^ 2 ^ j * C.D (g b (y % 16)) = F y) :
    C.D (ip a ((R m).map fun i => ip b (sl h (16 * i) 16)) 0 j) = ∑ y ∈ range n, F y * C.D (g h y) := by
  rw [D_ip _ _ _ _ m (by simp [R]), D_0, add_zero, sum_subset (range_mono t) fun y _ u => by rw [g, List.getD_eq_default _ _ (by simpa [l] using u), D_0, mul_zero], sum_split]
  refine sum_congr rfl fun i u => ?_
  have u := mem_range.mp u
  rw [R, g_map _ u, D_ip _ _ _ _ 16 (by simp [sl]), D_0, add_zero, mul_sum]
  refine sum_congr rfl fun y v => ?_
  have v := mem_range.mp v
  rw [← e _ (by omega), (dm v i).1, (dm v i).2, show g (sl h (16 * i) 16) y = g h (y + 16 * i) by simp [g, sl, List.getD, List.getElem?_take_of_lt v, add_comm]]; ring
theorem poly_eq {h : LV} (l : h.length = 127) (x) : C.D x * C.D (poly h x) = ∑ i ∈ range 127, C.D (g h i) * C.D x ^ (i + 1) := by
  have p := (pw_spec (C := C) x (show 0 < 16 by omega)).2
  rw [poly, blocks _ _ _ _ _ (C.D x ^ ·) l (by omega) fun y u => by rw [p _ (by omega), p _ (by omega), ← pow_mul, ← pow_add]; congr 1; omega, mul_sum]
  exact sum_congr rfl fun _ _ => by ring
def skT (z : Tm) : LV := (R 8).scanl (fun s _ => cm (s + fr s 1)) z
theorem sk_eq (z) : ∀ j ≤ 8, C.D (g (skT z) j) = σ^[j] (C.D z)
  | 0, _ => congrArg _ (scan0 ..)
  | j + 1, h => by rw [skT, scanS _ _ _ _ h, Function.iterate_succ_apply', ← sk_eq z j (by omega)]; simp [cm, skT]
def mono (z : Tm) (n o : ℕ) : LV := (R n).foldl (fun (x : LV) i => x ++ [g x ((i + 1) &&& i) * g (skT z) (o + ((i + 1) ^^^ i).log2)]) [1]
theorem mono_eq (z) {o} (ho : o ≤ 4) : ∀ n < 24, (mono z n o).length = n + 1 ∧ ∀ j ≤ n, C.D (g (mono z n o) j) = (XP j).eval (σ^[o] (C.D z))
  | 0, _ => ⟨rfl, fun j h => by obtain rfl : j = 0 := by omega
                                rw [XP]; simp [mono, R, g]⟩
  | n + 1, h => by
    obtain ⟨a, b⟩ := mono_eq z ho n (by omega)
    obtain ⟨c, d, e, f⟩ := (by decide : ∀ i < 24, (i + 1) &&& i ≤ i ∧ ((i + 1) ^^^ i).log2 < 5 ∧ ((i + 1) &&& i).testBit ((i + 1) ^^^ i).log2 = false ∧
      ∀ b < 5, (i + 1).testBit b = (((i + 1) &&& i).testBit b || b = ((i + 1) ^^^ i).log2)) n (by omega)
    rw [mono, R, List.range_succ, List.foldl_append, ← R, ← mono]
    refine ⟨by simp [a], fun j l => ?_⟩
    rcases l.lt_or_eq with l | rfl
    · rw [← b j (by omega)]; simp [g, List.getD, List.getElem?_append_left (a ▸ l)]
    · rw [show g _ (n + 1) = g (mono z n o) ((n + 1) &&& n) * g (skT z) (o + ((n + 1) ^^^ n).log2) by simp [g, List.getD, ← a], D_mul, b _ c, sk_eq _ _ (by omega), add_comm o, Function.iterate_add_apply,
        XP_ev 5 _ _ (by omega), XP_ev 5 _ _ (by omega), ← prod_erase_mul _ _ (mem_range.mpr d), ← prod_erase_mul _ _ (mem_range.mpr d), e, f _ d]
      simp only [Bool.false_eq_true, if_false, mul_one, decide_true, Bool.or_true, if_true]
      exact congrArg (· * _) (prod_congr rfl fun b m => by rw [f b (mem_range.mp (mem_of_mem_erase m)), decide_eq_false (ne_of_mem_erase m), Bool.or_false])
theorem p6_tm {p : LV} (l : p.length = 6) (t n j) : ((((p.zipIdx n).map fun x => x.1 * fr t (5 + n - x.2 + j) + x.1 + 1)).map C.D).prod = ∑ y ∈ range 64, et (C.dl p) y * (C.D t ^ 2 ^ j) ^ y := by
  have := p6_eq (C.dl p).reverse (C.D t ^ 2 ^ j); rw [List.length_reverse, dl_len, l] at this
  refine Eq.trans ?_ this.symm
  iterate 6 (obtain _ | ⟨_, p⟩ := p; · cases l)
  cases List.length_eq_zero_iff.mp (by simpa using l : p.length = 0)
  simp only [List.zipIdx, add_assoc, add_comm 5 n, Nat.add_sub_add_left, Nat.add_sub_cancel_left, Nat.reduceAdd, Nat.reduceSub, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, D_add, D_mul, D_fr, D_1, dl,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, p6, pow_add, mul_comm _ (2 ^ j), pow_mul]
  ring
theorem kap_eq {th ti : Tm} (t : C.D th * C.D ti = 1) {q : LV} {U : Ix → Q} (h : ∀ i < 25, C.D (g q i) = ∑ z ∈ range 64, U (i, brev 6 z) * C.D ti ^ z) {i} (l : i < 25) :
    C.D (if i % 5 % 2 = 1 then g (kaps ti q) (3 * (i / 5) + i % 5 / 2) * fr th 6 else g (kaps ti q) (3 * (i / 5) + i % 5 / 2)) = (k.rk C.c C.dK).xw U (C.D th) i := by
  have e : ∀ j ∈ range 25, (∑ y ∈ range 64, if 3 * (j / 5) + j % 5 / 2 = 3 * (i / 5) + i % 5 / 2 then U (j, y) * C.D ti ^ (64 * (j % 5 % 2) + brev 6 y) else 0) =
      if 3 * (j / 5) + j % 5 / 2 = 3 * (i / 5) + i % 5 / 2 then C.D ti ^ (64 * (j % 5 % 2)) * C.D (g q j) else 0 := fun j m => by
    split_ifs; swap; · simp
    rw [h j (mem_range.mp m), mul_sum]
    exact Eq.trans (sum_congr rfl fun y m => by rw [brev_brev (n := 6) (mem_range.mp m)]; ring) (sum_brev 6 fun z => C.D ti ^ (64 * (j % 5 % 2)) * (U (j, brev 6 z) * C.D ti ^ z))
  rw [RK.xw, IX, sum_product, inv_eq_of_mul_eq_one_right t]
  refine Eq.trans ?_ (congrArg (· * C.D th ^ (64 * (i % 5 % 2))) ((sum_congr rfl e).trans (kap_id _ (fun j => C.D (g q j)) _ (by omega)))).symm
  rw [kaps, R, g_map _ (by omega)]
  rcases Nat.mod_two_eq_zero_or_one (i % 5) with x | x <;> rw [x] <;> split_ifs <;> first | contradiction | simp [cm]
theorem lt_eq {apw cr : LV} {al : Q} {E : List Q} {c : ℕ → Q} (le : E.length = 6) (a : ∀ j < 25, C.D (g apw j) = al ^ j) (b : ∀ s < 64, C.D (g cr s) = ∑ z ∈ range 64, et E ((z + s) % 64) * c z) {i} (l : i < 25) :
    C.D (g (Vk.lt apw cr) i) = ∑ z ∈ range 64, (∑ x ∈ IX, al ^ x.1 * eqT E x.2 * (k.rk C.c C.dK).ML x (i, brev 6 z)) * c z := by
  have r : ∀ j, rho j < 64 := fun j => by by_cases h : j < 25; exact (by decide : ∀ j < 25, rho j < 64) j h; rw [rho, List.getD_eq_default _ _ (by simpa using h)]; omega
  have u : ∀ j y, ∑ z ∈ range 64, (if (i, brev 6 z) = (j, brev 6 (y % 64)) then 1 else 0) * c z = if i = j then c (y % 64) else 0 := fun j y => by
    rw [sum_eq_single (y % 64) (fun z m n => by rw [if_neg fun e => n (by rw [← brev_brev (n := 6) (mem_range.mp m), (Prod.mk.inj e).2, brev_brev (by omega)]), zero_mul]) (by simp; omega)]; simp
  have v : ∀ x < 5, ∀ y : Q, ((((if i = x then y else 0) + if i = x + 5 then y else 0) + if i = x + 10 then y else 0) + if i = x + 15 then y else 0) + (if i = x + 20 then y else 0) = if i % 5 = x then y else 0 :=
    fun x _ y => by split_ifs <;> first | omega | simp
  refine Eq.trans ?_ (Eq.trans (lt_id (al ^ ·) (fun j => C.D (g cr (rho j))) (fun j => C.D (g cr ((rho j + 1) % 64))) i l).symm ?_)
  · simp only [Vk.lt, R]
    rw [g_map _ l, D_add, g_map _ l, g_map _ (by omega), D_mul, D_dot, D_sum, List.map_map, List.map_map, a _ (by omega)]
    refine congrArg _ (congrArg₂ _ ((sum_R 5 _).trans (sum_congr rfl fun y m => ?_)) ((sum_R 5 _).trans (sum_congr rfl fun y m => ?_))) <;> have := mem_range.mp m
    exacts [by rw [Function.comp, a _ (by omega)], by rw [Function.comp, g_map _ (by omega), D_mul, a _ (by omega)]]
  · simp only [IX, sum_product, sum_mul, mul_assoc]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    simp only [← mul_sum, rk, linB, colB, add_mul, sum_add_distrib, u, v _ (Nat.mod_lt _ (show 5 > 0 by omega))]
    rw [b _ (r _), b _ (Nat.mod_lt _ (by omega)), ← rot_sum _ _ (r _), ← rot_sum _ _ (Nat.mod_lt _ (by omega))]
    refine congrArg _ (Eq.trans ?_ (sum_et E le fun e z => e * (((if i = src j then c ((z + 64 - rho (src j)) % 64) else 0) + if i % 5 = (src j + 4) % 5 then c ((z + 64 - rho (src j)) % 64) else 0) +
      if i % 5 = (src j + 1) % 5 then c (((z + 64 - rho (src j)) % 64 + 63) % 64) else 0)).symm)
    have := r (src j)
    simp only [mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_irrel, sum_const_zero, show ∀ z, ((z + 64 - rho (src j)) % 64 + 63) % 64 = (z + 64 - (rho (src j) + 1) % 64) % 64 by omega]; rfl
def crT (th ti : Tm) (p : LV) : LV := ((eqt p).take 63).scanl (fun c e => dot [(th, c), (e, th * (fr ti 6 + 1))]) (prod 1 (p.zipIdx.map fun (p, i) => p * fr ti (5 - i) + p + 1))
theorem cr_eq {th ti : Tm} (t : C.D th * C.D ti = 1) {p : LV} (l : p.length = 6) : ∀ s < 64, C.D (g (crT th ti p) s) = ∑ z ∈ range 64, et (C.dl p) ((z + s) % 64) * C.D ti ^ z
  | 0, _ => by
    rw [crT, scan0, D_prod, D_1, one_mul]
    exact (p6_tm l ti 0 0).trans (sum_congr rfl fun z m => by rw [add_zero, Nat.mod_eq_of_lt (mem_range.mp m), pow_zero, pow_one])
  | s + 1, h => by
    have e := (eqt_full (C := C) p).1; replace e := e.trans (congrArg (2 ^ ·) l)
    rw [crT, scanS _ _ _ _ (by rw [List.length_take]; omega), ← crT, List.getElem_take, ← List.getD_eq_getElem _ 0, ← g]
    simp only [D_dot, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, D_mul, D_add, D_fr, D_0, D_1, cr_eq t l s (by omega), eqt_k p l (show s < 2 ^ 6 by omega)]
    rw [sum_range_succ' _ 63, sum_range_succ _ 63, show (63 + (s + 1)) % 64 = s by omega, show (0 + s) % 64 = s by omega, mul_add, mul_sum,
      sum_congr rfl fun z _ => show C.D th * _ = et (C.dl p) ((z + (s + 1)) % 64) * C.D ti ^ z by rw [add_assoc, add_comm 1]; linear_combination et (C.dl p) ((z + (s + 1)) % 64) * C.D ti ^ z * t]
    linear_combination et (C.dl p) s * C.D ti ^ 63 * t + C.D th * et (C.dl p) s * tw
theorem rc_eq {l} (hl : l < 24) (th) : C.D (sum ((R 7).filterMap fun j => if (RC.getD l 0).testBit (2 ^ j - 1) then some (g ((R 6).scanl (fun x j => x * fr th j) 1) j) else none)) =
    ∑ z ∈ range 64, C.D th ^ z * toK ((RC.getD l 0).testBit z) := by
  have x : ∀ j ≤ 6, C.D (g ((R 6).scanl (fun x j => x * fr th j) 1) j) = C.D th ^ (2 ^ j - 1) := fun j => by
    induction j with
    | zero => exact fun _ => (pow_zero _).symm
    | succ j ih => intro h; have := Nat.two_pow_pos j; rw [scanS _ _ _ _ h, D_mul, ih (by omega), D_fr, ← pow_add]; simp only [R, List.getElem_range]; congr 1; omega
  have := (by decide : ∀ l < 24, ∀ z ∈ range 64, z ∉ (range 7).image (2 ^ · - 1) → (RC.getD l 0).testBit z = false) l hl
  rw [← sum_subset (s₁ := (range 7).image (2 ^ · - 1)) (by decide) fun z m n => by rw [this z m n]; exact mul_zero _, sum_image (by decide), D_sum, ← sum_R,
    List.map_congr_left fun j (m : j ∈ R 7) => by rw [← x j (by simp [R] at m; omega)]]
  induction R 7 with
  | nil => rfl
  | cons j o ih => rw [List.filterMap_cons, List.map_cons, List.sum_cons, ← ih]; cases Nat.testBit _ _ <;> simp [toK]
theorem fo_lv (n : k.f.neu ≤ 2 ^ k.LC) {τ o : ℕ → Q} (a : ∑ i ∈ range 4, τ i = 1) (b : ∑ d ∈ range 128, o d = 1) {r : List Q} (l : r.length = k.f.gg + k.LC) :
    (k.rk C.c C.dK).fo τ o r (k.rk C.c C.dK).lv = ∑ u ∈ range k.f.neu, et (r.drop k.f.gg) u := by
  have s := sum_app (r.take k.f.gg) (r.drop k.f.gg) (m := k.f.gg) (n := k.LC) (by simp [l]) fun v e => v * if brev k.LC (e / 2 ^ k.f.gg) < k.f.neu then 1 else 0
  have z := sum_eq1 (r.take k.f.gg); rw [List.length_take_of_le (by omega)] at z
  obtain ⟨F, hF⟩ : ∃ F : ℕ → Q, F = fun e => if brev k.LC (e / 2 ^ k.f.gg) < k.f.neu then 1 else 0 := ⟨_, rfl⟩
  rw [show (k.rk C.c C.dK).lv = fun _ _ => F from funext₃ fun _ _ e => by by_cases h : brev k.LC (e / 2 ^ k.f.gg) < k.f.neu <;> simp [RK.lv, rk, h, hF]]
  simp only [RK.fo, sum_product, mul_assoc, ← mul_sum, ← sum_mul, a, b, one_mul]
  rw [List.take_append_drop] at s; subst hF
  refine s.trans ((sum_congr rfl fun y _ => ?_).trans ((sum_et (r.drop k.f.gg) (by simp [l]) fun v u => if u < k.f.neu then v else 0).trans ?_))
  · rw [sum_congr rfl fun x m => by rw [(dm (mem_range.mp m) y).2, mul_assoc], ← sum_mul, z]; simp
  · rw [← sum_subset (range_mono n) fun u _ m => if_neg (mt mem_range.mpr m)]; exact sum_congr rfl fun u m => if_pos (mem_range.mp m)
theorem cubs0 {f : Fmt} (n v) {u} (e : C.D v = u) : C.Tr γ (f.cubs n v) (roundsL 0 ((C.c.src f.X).ch 2) (fun _ => 6) (fun _ v m r => cub v (C.dK m) r) n [] u) (C.RR n) := by
  have := tr_rep (C := C) (γ := γ) (I := C.RR) (lab := 0) (len := fun _ => 6) (π := (C.c.src f.X).ch 2) (st := fun _ v m r => cub v (C.dK m) r)
    (F := fun _ s => do let m ← rcv 3; let r ← f.ch 2; pure (s.1 ++ [r], Fmt.cub s.2 m r))
    (by rintro i a _ ⟨rfl, l⟩; exact tr_snd (n := 3) fun m _ => tr_ch fun r => tr_ret (rr_step l (by simp [cub, Fmt.cub, dK_enc]; ring))) n 0 ([], v) [] u ⟨e ▸ rfl, rfl⟩
  rwa [zero_add] at this
def LK (k : Vk) (z : Tm) : LV := (R 128).map fun d => Tm.div (g (skT z) 7) (z + .con (k.f.om d))
def kG (k : Vk) (l : ℕ) (v th : Tm) (kap tau om r tp : LV) (K : Tm → LV → Tm → LV → G α) : G α := do
    let f := k.f; let NE := f.gg + k.LC
    let v := dot [(g kap 0 * sum ((R 7).filterMap fun j => if (KeccakPerm.RC.getD l 0).testBit (2 ^ j - 1) then some (g ((R 6).scanl (fun x j => x * fr th j) 1) j) else none), sum tp)] v
    let y ← rcv 7; let gp := pw (← f.ch 3) 8; let h ← rcv 381; let h := h.take 127 ++ ip gp (y ++ [fr v 7 + sum ((R 7).map fun j => fr (g y j) (7 - j))]) :: h.drop 127; let z ← f.ch 9
    say (.nz (g (skT z) 7))
    let c ← f.cubs (NE + 6) (ip (mono z 23 4) ((R 24).map fun i => ip (mono z 15 0) (sl h (16 * i) 16))); let rho := c.1
    let gj := (R 8).map fun j => prod (ip om (LK k z) 0 j * (g gp j * sum ((R 4).map fun i => .sc (f.th i) (fr (g tau i) j)))) (rho.zipIdx.map fun (p, i) => if i < NE then fr (g r i) j + p + 1 else p * fr th (5 + NE - i + j) + p + 1)
    let b ← rcv 25; ck ((R 25).map fun i => let x := g kap (3 * (i / 5) + i % 5 / 2); let x := if i % 5 % 2 = 1 then x * fr th 6 else x
      (dot ((R 8).map fun j => (g gj j, fr x j)), dot [(g b (KeccakPerm.nx i 1) + 1, g b (KeccakPerm.nx i 2))] (g b i))) c.2
    let al ← f.ch 5; K z rho al b
theorem klay_eq (l v th kap tau om r tp) : k.klay (l + 1) v th kap tau om r tp = kG k l v th kap tau om r tp fun z rho al b => let NE := k.f.gg + k.LC; let tp := eqt ((rho.take NE).drop k.f.gg) k.f.neu
    if l = 0 then pure (ip (pw al 25) b, [pw al 25, eqt (rho.drop NE), LK k z, rho.take NE, tp]) else k.laur (ip (pw al 25) b) >>= fun x =>
      k.klay l x.1 x.2.1 (kaps x.2.2 (Vk.lt (pw al 25) (crT x.2.1 x.2.2 (rho.drop NE)))) ((R 4).map fun i => .con (k.f.v i)) (LK k z) (rho.take NE) tp := by
  simp only [klay, kG, LK, mono, skT, crT]
variable (cb : k.f.CB = cbQ) (con : ∀ i < 4, lcQ.TH i = k.f.th i ∧ lcQ.RV i = k.f.v i) (n : k.f.neu ≤ 2 ^ k.LC)
include cb in
theorem lk_eq {z} (nz : C.D (g (skT z) 7) ≠ 0) : (LK k z).length = 128 ∧ ∀ d < 128, lcQ.lag 7 (C.D z) d = C.D (g (LK k z) d) := ⟨by simp [LK, R], fun d h => by
  have := lag_div cantorQ lcQ.RV lcQ.TH (m := 7) (by omega) h (C.D z)
  rw [← sk_eq z 7 (by omega)] at this
  rw [LK, R, g_map _ h, D_div, D_add, D_con, f_om, cb, eq_mul_inv_iff_mul_eq₀ fun e => nz (by rw [← this, e, mul_zero])]; exact this⟩
attribute [local irreducible] mono skT LK crT klay
include cb con n
theorem kG_tr {l} (hl : l < 24) {v th ti : Tm} {q tau om r tp : LV} {τ o : ℕ → Q} {U : Ix → Q} {K : Tm → LV → Tm → LV → G α} {P} {S : α → β → Prop} (t : C.D th * C.D ti = 1)
    (a : ∀ i < 4, τ i = C.D (g tau i)) (b : om.length = 128 ∧ ∀ d < 128, o d = C.D (g om d)) (s1 : ∑ i ∈ range 4, τ i = 1) (s2 : ∑ d ∈ range 128, o d = 1) (lr : r.length = k.f.gg + k.LC)
    (c : C.D (sum tp) = ∑ u ∈ range k.f.neu, et ((C.dl r).drop k.f.gg) u) (d : ∀ i < 25, C.D (g q i) = ∑ z ∈ range 64, U (i, brev 6 z) * C.D ti ^ z)
    (e : ∀ z (rho : LV) al (b : LV), C.D (g (skT z) 7) ≠ 0 → rho.length = k.f.gg + k.LC + 6 → C.Tr γ (K z rho al b) (P (C.D z, C.dl rho, C.D al, C.D (ip (pw al 25) b))) S) : let R := k.rk C.c C.dK
    C.Tr γ (kG k l v th (kaps ti q) tau om r tp K) ((kcore C.dK (C.c.src k.f.X) R.c9 lcQ R.XB (R.ne + 6) R.n1 R.n2 τ o (fun y => eqT (C.dl r) (y % 2 ^ R.ne) * C.D th ^ R.zr (y / 2 ^ R.ne)) (R.xw U (C.D th))
      (C.D v + ∑ x ∈ IX, R.xw U (C.D th) x.1 * C.D th ^ R.zr x.2 * (R.RC l x * R.fo τ o (C.dl r) R.lv))).bind P) S := by
  intro R
  have kp := fun i => kap_eq (k := k) t d (i := i)
  have ch : ∀ {ζ δ} (π : Cell → Option ζ) (p : ζ → IP Msg Cell δ), chal π p = chalL 0 π p := fun _ _ => rfl
  unfold kG
  generalize hv : dot [(g (kaps ti q) 0 * _, sum tp)] v = v'
  rw [show C.D v + _ = C.D v' by
    rw [← hv, D_dot, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_comm, D_mul, rc_eq hl, c, fo_lv n s1 s2 ((dl_len _).trans lr), show C.D (g (kaps ti q) 0) = _ from kp 0 (by omega), IX, sum_product,
      sum_eq_single 0 (fun i _ m => sum_eq_zero fun _ _ => by simp [R, rk, m, toK]) (by simp), mul_sum (range 64), sum_mul]
    refine congrArg (· + _) (Eq.trans (sum_congr rfl fun y _ => ?_) (sum_brev 6 _))
    simp only [R, rk, true_and, Bool.decide_eq_true]; ring]
  generalize kaps ti q = kap, R.xw U (C.D th) = xw at kp
  simp only [kcore, ch, rounds_eq, PrePcsSections.assoc, IP.bind, check_bind, chal_bind]
  refine tr_snd (n := 7) fun y ly => tr_ch fun ga => tr_snd (n := 381) fun H lH => tr_ch fun z => tr_nz fun nz => Tr.bind (R := C.RR (k.f.gg + k.LC + 6)) (cubs0 _ _ ?_) ?_
  · have p := pw_spec (C := C) ga (show 0 < 8 by omega)
    refine (blocks _ _ _ _ _ (fun i => (XP i).eval (C.D z)) (n := 382) (by simp [lH]) (by omega) fun i u => by
      rw [pow_zero, pow_one, (mono_eq z le_rfl 23 (by omega)).2 _ (by omega), (mono_eq z (by omega) 15 (by omega)).2 _ (by omega), XP_16 i]; rfl).trans (sum_congr rfl fun i u => congrArg _ ?_)
    have l1 : (H.take 127).length = 127 := by simp [lH]
    split_ifs with u w
    · rw [dK_enc]; simp [g, List.getD, List.getElem?_append_left (l1 ▸ u), List.getElem?_take_of_lt u]
    · rw [w, g, List.getD_append_right _ _ _ _ l1.le, l1, Nat.sub_self, List.getD_cons_zero, D_ip _ _ _ _ 8 (by omega), D_0, add_zero]
      refine sum_congr rfl fun j t => ?_
      have t := mem_range.mp t
      rw [p.2 j t, pow_zero, pow_one]; congr 1; split
      · rw [dK_enc]; simp [g, List.getD, List.getElem?_append_left (ly ▸ ‹j < 7›)]
      · obtain rfl : j = y.length := by omega
        simp [g, List.getD, sum_R, Function.comp_def, dK_enc]
    · rw [dK_enc, g, List.getD_append_right _ _ _ _ (by omega), l1, show i - 127 = i - 128 + 1 by omega, List.getD_cons_succ]; simp [g, show 127 + (i - 128) = i - 1 by omega]
  rintro s _ ⟨rfl, ls⟩
  refine tr_snd (n := 25) fun m lm => tr_ck (fun w => c2 ?_) (tr_ch fun al => ?_)
  · rw [← w, D_prs, List.map_map, sum_R]
    refine congrArg (· + _) (sum_congr rfl fun i u => congrArg₂ _ ?_ (by simp [dK_enc, R, rk]))
    simp only [mul_pow (xw i)]; simp only [← mul_assoc _ (xw i ^ _), mle, folds_sum]
    rw [D_dot, D_0, add_zero, List.map_map, sum_R]
    refine sum_congr rfl fun j x => ?_
    have x := mem_range.mp x
    obtain ⟨r1, r2, e, l1, l2⟩ : ∃ r1 r2 : LV, s.1 = r1 ++ r2 ∧ r1.length = k.f.gg + k.LC ∧ r2.length = 6 := ⟨_, _, (List.take_append_drop (k.f.gg + k.LC) _).symm, by simp [ls], by simp [ls]⟩
    simp only [Function.comp]
    rw [D_fr, kp i (mem_range.mp u), show ReferenceVerifier.R 8 = List.range 8 from rfl, g_map _ x, D_prod, mul_right_comm, e, List.zipIdx_append, List.map_append, List.map_append, List.prod_append,
      idx_eq j _ r1 r 0 (by omega) fun u i t => by simp only [zero_add]; rw [if_pos (by omega)], zero_add, l1,
      List.map_congr_left (l := r2.zipIdx _) fun x m => if_neg (not_lt.mpr (List.le_snd_of_mem_zipIdx m)), p6_tm l2]
    refine congrArg₂ (fun a b : Q => a * b) (congrArg₂ (fun a b : Q => a * b) ?_ ?_) rfl
    · rw [D_mul, D_mul, D_ip _ _ _ _ 128 (by omega), D_0, add_zero, (pw_spec ga (by omega)).2 j x, D_sum, List.map_map, sum_R, sum_mul]
      refine sum_congr rfl fun d y => ?_
      rw [(lk_eq cb nz).2 d (mem_range.mp y), LC.cj, b.2 d (mem_range.mp y), sum_congr rfl fun i s => show τ i ^ 2 ^ j * lcQ.TH i = _ by rw [a i (mem_range.mp s), (con i (mem_range.mp s)).1, mul_comm, ← D_fr]]
      simp only [Function.comp_def, D_sc]; ring
    · rw [← mle, mle_eq, TowerProofs.ip, dl_len, List.length_append, l1, l2, show C.dl (r1 ++ r2) = C.dl r1 ++ C.dl r2 from List.map_append, ← eq_dot j (by simp [dl_len, l1, lr]), dl_len, lr, mul_sum]
      refine (sum_app _ _ ((dl_len _).trans l1) fun v y => v * (eqT (C.dl r) (y % 2 ^ (k.f.gg + k.LC)) * C.D th ^ brev 6 (y / 2 ^ (k.f.gg + k.LC))) ^ 2 ^ j).trans
        (Eq.trans (sum_congr rfl fun y _ => ?_) (sum_et (C.dl r2) ((dl_len _).trans l2) fun v y => (∑ i ∈ range (2 ^ (k.f.gg + k.LC)), eqT (C.dl r) i ^ 2 ^ j * eqT (C.dl r1) i) * (v * (C.D th ^ 2 ^ j) ^ y)))
      rw [sum_mul]; exact sum_congr rfl fun x m => by rw [(dm (mem_range.mp m) y).1, (dm (mem_range.mp m) y).2]; ring
  · convert e z s.1 al m nz ls using 5
    rw [D_ip _ _ _ _ 25 (by omega), D_0, add_zero]
    exact sum_congr rfl fun i u => by rw [dK_enc, (pw_spec al (by omega)).2 i (mem_range.mp u), pow_zero, pow_one]
attribute [local irreducible] kG kcore Finset.range
theorem klay_tr (n0 : 0 < k.f.neu) : k.KlayTr C γ := fun L0 Ls l hl v q tau om r tp τ o U a b s1 s2 lr c d => by
  replace d : ∀ th ti, C.D th * C.D ti = 1 → ∀ i < 25, C.D (g ((fun _ => q) th ti) i) = _ := fun _ ti t => d ti (right_ne_zero_of_mul_eq_one t)
  show C.Tr γ (k.laur v >>= fun x => k.klay (l + 1) x.1 x.2.1 (kaps x.2.2 ((fun _ => q) x.2.1 x.2.2)) tau om r tp) _ _
  generalize (fun _ : Tm => q) = q at d
  induction l using Nat.strong_induction_on generalizing v q tau om r tp τ o U with | _ l ih => ?_
  refine Tr.bind (R := fun x y => y = (C.D x.2.1, C.D x.1) ∧ C.D x.2.1 * C.D x.2.2 = 1) (tr_snd (n := 254) fun h lh => tr_ch fun th => ?_) ?_
  · refine fun _ K l x y => .nz fun z => ?_
    rw [check, if_pos z]
    refine y _ ⟨congrArg _ ?_, show C.D th * C.D (.div 1 th) = 1 by simp [z]⟩
    have i : C.D (.div 1 th) = (C.D th)⁻¹ := by simp
    show _ = C.D (dot [(th, poly (h.drop 127) th), (.div 1 th, poly (h.take 127).reverse (.div 1 th))] v)
    simp only [D_dot, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [poly_eq (by simp [lh]), poly_eq (by simp [lh]), i, add_zero, add_comm _ (C.D v), add_assoc]
    refine congrArg _ (congrArg₂ _ (sum_congr rfl fun i _ => congrArg (· * _) ((dK_enc ..).trans (by simp [g]))) (sum_congr rfl fun i m => congrArg (· * _) ((dK_enc ..).trans ?_)))
    have := mem_range.mp m
    simp [g, List.getD, List.getElem?_reverse (l := h.take 127) (i := i) (by simp [lh, this]), lh, List.getElem?_take_of_lt (show 126 - i < 127 by omega)]
  rintro x _ ⟨rfl, t⟩
  rw [klay_eq]
  refine kG_tr cb con n hl t a b s1 s2 lr c (d _ _ t) fun z rho al m nz ls => ?_
  have lk := lk_eq cb nz; have pa := (pw_spec (C := C) al (show 0 < 25 by omega)).2; have l6 : (rho.drop (k.f.gg + k.LC)).length = 6 := by simp [ls]
  have e1 : (C.dl rho).take (k.rk C.c C.dK).ne = C.dl (rho.take (k.f.gg + k.LC)) := List.map_take.symm
  have e2 : (C.dl rho).drop (k.rk C.c C.dK).ne = C.dl (rho.drop (k.f.gg + k.LC)) := List.map_drop.symm
  dsimp only; rw [e1, e2]
  cases l with
  | zero =>
    refine tr_ret ⟨rfl, rfl, _, _, _, _, rfl, lk.1, by simp [ls], ?_, fun xi lx => ?_⟩
    · funext J; unfold push; refine sum_congr rfl fun y u => ?_
      simp only [mem_product, mem_range] at u; beta_reduce; rw [← lk.2 _ u.1, ← (con _ u.2.1).2]; rfl
    · have p := push_ext IX (fun y => ∑ x ∈ IX, C.D al ^ x.1 * eqT (C.dl (rho.drop (k.f.gg + k.LC))) x.2 * (k.rk C.c C.dK).ML x y) (fun x => some ((k.rk C.c C.dK).ui x)) 11 0 (C.dl xi) ((dl_len _).trans lx)
      simp only [pow_zero, pow_one, rd1_eq ((dl_len (C := C) _).trans lx), Option.elim_some] at p
      rw [D_ip (eqt _ 25) _ _ _ 25 (by simp [Vk.lt, ReferenceVerifier.R]), D_0, add_zero]
      refine p.symm.trans ((sum_product ..).trans (sum_congr rfl fun i u => ?_))
      have u := mem_range.mp u; have le := (eqt_full (C := C) (rho.drop (k.f.gg + k.LC))).1.trans (congrArg (2 ^ ·) l6)
      rw [lt_eq (k := k) (c := et (C.dl (xi.drop 5))) ((dl_len (C := C) _).trans l6) pa (fun s w => ?_) u, mul_sum, pow_zero, pow_one, show C.D (g (eqt (xi.take 5) 25) i) = _ from WeightExact.d_eqt _ _ _ u]
      · refine (sum_brev 6 _).symm.trans (sum_congr rfl fun y w => ?_)
        have := eqT_add ((C.dl xi).take 5) ((C.dl xi).drop 5) (n := 5) (by simp [dl_len, lx]) (brev_lt 5 i) (brev 6 y)
        rw [List.take_append_drop, et_brev (by simp [dl_len, lx]) (by omega), et_brev (by simp [dl_len, lx]) (mem_range.mp w)] at this
        rw [show eqT (C.dl xi) ((k.rk C.c C.dK).ui (i, brev 6 y)) = _ from this]; simp only [dl, List.map_take, List.map_drop]; exact mul_left_comm ..
      · rw [ReferenceVerifier.R, g_map _ w, D_ip _ _ _ _ 64 ((min_le_right ..).trans (by rw [(eqt_full (C := C) _).1]; simp [lx])), D_0, add_zero]
        refine sum_congr rfl fun y w => ?_
        have w := mem_range.mp w
        rw [pow_zero, pow_one, eqt_k (xi.drop 5) (k := 6) (by simp [lx]) w, ← eqt_k _ l6 (i := (y + s) % 64) (Nat.mod_lt _ (by omega)), show ∀ E : LV, E.rotateLeft s = E.rotate s from fun E => by
          rw [List.rotate_eq_drop_append_take_mod, List.rotateLeft]; split; (obtain _ | ⟨_, _ | _⟩ := E <;> simp_all [Nat.mod_one]); rfl]
        simp only [g, List.getD_eq_getElem?_getD, List.getElem?_rotate (w.trans_eq le.symm), le]; rfl
  | succ l =>
    rw [if_neg l.succ_ne_zero]
    refine ih l (by omega) (by omega) _ _ _ _ _ _ _ _ (fun i s => by rw [ReferenceVerifier.R, g_map _ s]; exact (con i s).2) lk lcQ_ok.one (lag_one lcQ_ok _) (by simp [ls]) ?_
      (fun th ti => Vk.lt (pw al 25) (crT th ti (rho.drop (k.f.gg + k.LC)))) fun th ti t i u => lt_eq ((dl_len _).trans l6) pa (cr_eq t l6) u
    rw [D_sum, sum_g, WeightExact.l_eqt _ n0, min_eq_left (by simpa [ls] using n)]
    exact sum_congr rfl fun u m => (WeightExact.d_eqt _ _ _ (mem_range.mp m)).trans (by rw [List.map_drop]; rfl)
#print axioms klay_tr
end Cx
end TowerProofs.ReferenceVerifier
