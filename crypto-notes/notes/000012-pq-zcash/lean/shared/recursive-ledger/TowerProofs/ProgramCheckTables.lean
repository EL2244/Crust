import TowerProofs.KeccakLaneJoin
import TowerProofs.FixedNode
/-! The tables that the program check evaluates (DeferredTables) are the tables of the IOP theorem. -/
open Finset
set_option linter.unusedSectionVars false
namespace TowerProofs.ProgramTables
open IP IndexMaps Rows SlotProgramsModel
theorem sm_eq (f : ℕ → Q) : ∀ n, sm n f = ∑ i ∈ range n, f i
  | 0 => rfl
  | n + 1 => by rw [sum_range_succ, ← sm_eq f n, sm, sm, Nat.fold_succ]
theorem sum_mul' (a b) (f : ℕ → Q) : ∑ y ∈ range (a * b), f y = ∑ j ∈ range b, ∑ i ∈ range a, f (i + a * j) := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]; simp only [add_comm]
/-- a sum over the 13 position bits, in gate order -/
theorem sum13 (F : ℕ → ℕ → Q) : ∑ y ∈ range (2 ^ 13), F (brev 7 (y % 128)) (brev 6 (y / 128)) = ∑ z ∈ range 64, ∑ g ∈ range 128, F g z := by
  rw [show 2 ^ 13 = 128 * 64 from rfl, sum_mul']
  refine Eq.trans (sum_congr rfl fun j _ => Eq.trans (sum_congr rfl fun i m => ?_) (sum_brev 7 fun g => F g (brev 6 j))) (sum_brev 6 fun z => ∑ g ∈ range 128, F g z)
  have := mem_range.mp m; rw [show (i + 128 * j) % 128 = i by omega, show (i + 128 * j) / 128 = j by omega]
def ka (t : ℕ) : ℕ := if t < 4 then 0 else if t < 7 then 1 else 2
def ly (t : ℕ) : ℕ := if t < 4 then t else if t < 7 then t - 3 else t - 7
def wd (t : ℕ) : ℕ := if t < 4 then ns t + 11 else if t < 7 then 13 else 7
def i4 (t n : ℕ) : ℕ := if t < 4 then 32 * brev (ns t) (n % 2 ^ ns t) + brev 11 (n / 2 ^ ns t) / 64 else if t < 7 then brev 7 (n % 128) else n
def i3 (t n : ℕ) : ℕ := if t < 4 then brev 11 (n / 2 ^ ns t) % 64 else if t < 7 then brev 6 (n / 128) else 0
theorem look_range (f : ℕ → Q) : look ((Array.range 32).map f) = fun k c => f (4 * k.val + c.val) := by
  funext k c; have : 4 * k.val + c.val < 32 := by omega
  simp [look, this]
/-- normal form -/
theorem tabN_eq {t} (ht : t < 11) (x : ℕ → ℕ → Q) : let f := fun n => x 4 (i4 t n) * x 3 (i3 t n); let c := fun k y => ip (wd t) (coef (ka t) (ly t) k y) f
    tabN t x = x 1 0 * x 6 0 * x 7 0 * ∑ y ∈ range (2 ^ 13), x 2 (brev 7 (y % 128)) * (x 0 (brev 6 (y / 128)) *
      (x 5 0 * c 2 y + x 5 1 * c 0 y + x 5 2 * c 1 y + if brev 7 (y % 128) / 4 = 28 ∧ ka t = 1 then x 5 3 * (x 4 (brev 7 (y % 128)) * x 3 (brev 6 (y / 128))) else 0)) := by
  intro f c
  let φ : Sym → Q := fun v => ip (wd t) (fun n => toK (v (ka t, n))) f
  have ha : ∀ x y, φ (x + y) = φ x + φ y := fun x y => by simp only [φ, ip, Pi.add_apply, toK_add, add_mul, sum_add_distrib]
  have h0 : φ 0 = 0 := by have := ha 0 0; rw [add_zero] at this; linear_combination -this
  unfold tabN
  refine congrArg (x 1 0 * x 6 0 * x 7 0 * ·) (Eq.trans ?_ (Eq.trans (sum13 fun g z => let e := fun k => φ (gX k (symW (ly t) (z / 32)) (ly t) (fun k c => one 2 (zi (z / 32) k c)) (fun k c => one 2 (64 + zi (z / 32) k c)) (symU (ly t) (z / 32)) g (.ofNat 8 (z / 4)) (.ofNat 4 z))
    x 2 g * (x 0 z * (x 5 0 * e 2 + x 5 1 * e 0 + x 5 2 * e 1 + if g / 4 = 28 ∧ ka t = 1 then x 5 3 * (x 4 g * x 3 z) else 0))).symm (sum_congr rfl fun _ _ => rfl)))
  rw [sm_eq, show 64 = 32 * 2 from rfl, sum_mul']
  refine sum_congr rfl fun n m => ?_
  have hn := mem_range.mp m
  extract_lets a v l w u cf cc cd H s H'
  have ev : v = fun g k j => if g < 128 then x 4 g * x 3 (zi n k j) else 0 := funext fun g => by
    by_cases h : g < 128
    · simp only [v, a, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, h, if_true, Option.map_some, Option.getD_some, look_range, zi, add_assoc]
    · funext k j; simp [v, a, h, look]
  have eW : ∀ g, g < 32 * 2 ^ ns l ∨ 128 ≤ g → (symW l n g).map φ = w g := fun g hg => funext fun k => funext fun j => by
    have : 32 * 2 ^ ns l ≤ 128 := by unfold ns; split_ifs <;> norm_num
    have z := (zi_eq hn k j 0).2.2.2
    simp only [Pl.map, symW, w, ev, apply_ite φ, h0]; simp only [φ, ip_one]
    by_cases h : t < 4
    · have e : l = t := if_pos h
      rw [e] at hg this ⊢; rw [if_pos h]
      by_cases y : g < 32 * 2 ^ ns t
      · have a := brev_lt (ns t) (g / 32); have b := brev_lt 11 (g % 32 * 64 + zi n k j)
        rw [if_pos y, if_pos ⟨if_pos h, by rw [wd, if_pos h, pow_add]; nlinarith⟩, if_pos (by omega)]
        simp only [f, i4, i3, if_pos h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt a, zero_add,
          brev_brev (show g / 32 < 2 ^ ns t by omega), brev_brev (show g % 32 * 64 + zi n k j < 2 ^ 11 by omega)]
        congr 2 <;> omega
      · rw [if_neg y, if_neg (by omega)]
    · rw [if_neg h, if_neg (c := _ ∧ _) (by unfold ka; split_ifs <;> simp), ite_self]; rfl
  have eC : ∀ o < 2, Pl.map φ (fun k c => one 2 (64 * o + zi n k c)) = cf o := fun o ho => funext fun k => funext fun j => by
    have z := (zi_eq hn k j 0).2.2.2
    simp only [Pl.map, φ, ip_one, cf, look_range, f, ka, wd, i4, i3, zi, add_assoc] at z ⊢
    split_ifs <;> first | rfl | omega | exact absurd (‹_ ∧ _›.1) (by decide)
  have eU : ∀ g, (symU l n g).map φ = u g := fun g => by
    by_cases h : l = 0
    · rw [symU, if_pos h, ← wire0_map φ h0, show (fun g => (symW 0 n g).map φ) = w from funext fun g => h ▸ eW g (by rw [h]; simp [ns]; omega)]
      obtain rfl | rfl : t = 0 ∨ t = 7 := by simp only [l] at h; split_ifs at h <;> omega
      · rfl
      · funext k j; simp [u, w, wire0, b0, p0, ite_apply]
    · funext k j
      have a := brev_lt 7 g; have b := brev_lt 6 (zi n k j); have z := (zi_eq hn k j 0).2.2.2
      simp only [Pl.map, symU, if_neg h, u, ev, apply_ite φ, h0, if_neg (show t ≠ 0 by rintro rfl; exact h rfl)]; simp only [φ, ip_one]
      by_cases y : 4 ≤ t ∧ t < 7
      · rw [if_pos y]; refine if_ctx_congr Iff.rfl (fun q => ?_) fun _ => rfl
        simp only [f, ka, wd, i4, i3, if_neg (not_lt.mpr y.1), if_pos y.2, show (brev 7 g + 128 * brev 6 (zi n k j)) % 128 = brev 7 g by omega, show (brev 7 g + 128 * brev 6 (zi n k j)) / 128 = brev 6 (zi n k j) by omega,
          brev_brev (show g < 2 ^ 7 from q), brev_brev (show zi n k j < 2 ^ 6 from z)]
        exact if_pos ⟨trivial, by omega⟩
      · rw [if_neg y, if_neg (c := _ ∧ _) (by unfold ka; split_ifs <;> first | omega | simp), ite_self]; rfl
  have key : ∀ k g a b, φ (gX k (symW l n) l (fun k c => one 2 (zi n k c)) (fun k c => one 2 (64 + zi n k c)) (symU l n) g a b) = gX k w l cc cd u g a b := fun k g a b => by
    have c0 := eC 0 (by omega); have c1 := eC 1 (by omega)
    simp only [mul_zero, zero_add, mul_one] at c0 c1
    rw [gX_map φ ha h0, c0, c1, funext eU]
    by_cases y : l = 1 ∨ l = 2
    · rw [gX_congr (fun x hx => eW x (.inl (by have := Nat.one_le_two_pow (n := ns l); omega))) y]
    · rw [funext fun x => eW x (by rw [show ns l = 2 by unfold ns; rw [if_pos (by simp only [l] at y ⊢; split_ifs at y ⊢ <;> omega)]]; omega)]
  have eH : ∀ g < 112, H' (g / 8) = Rows.hf w l cc cd u (g / 8) := fun g h => by simp [H', H, show g / 8 < 14 by omega]
  rw [sm_eq, sum_comm]
  refine sum_congr rfl fun g mg => ?_
  rw [sm_eq, mul_sum]
  refine sum_congr rfl fun z mz => ?_
  have hz := mem_range.mp mz
  have e8 : Fin.ofNat 8 ((z + 32 * n) / 4) = Fin.ofNat 8 (z / 4) ∧ Fin.ofNat 4 (z + 32 * n) = Fin.ofNat 4 z ∧ zi n (Fin.ofNat 8 (z / 4)) (Fin.ofNat 4 z) = z + 32 * n := by
    simp only [zi, Fin.ext_iff, Fin.val_ofNat]; omega
  simp only [show (z + 32 * n) / 32 = n by omega, e8.1, e8.2.1, add_comm (32 * n) z, show ly t = l from rfl, key]
  refine congrArg (fun t => x 2 g * (x 0 (z + 32 * n) * t)) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg (x 5 0 * ·) ?_) (congrArg (x 5 1 * ·) ?_)) (congrArg (x 5 2 * ·) ?_)) ?_)
  · exact if_ctx_congr Iff.rfl (fun q => by rw [eH g q]) fun _ => rfl
  · exact if_ctx_congr Iff.rfl (fun q => by rw [eH g q.1]) fun _ => rfl
  · exact if_ctx_congr Iff.rfl (fun q => by rw [eH g q.1]) fun _ => rfl
  · simp only [u, ev, ka]; have := mem_range.mp mg
    split_ifs <;> first | omega | (simp only [e8.2.2, this, if_true]; done) | exact mul_zero _ | exact absurd (‹_ ∧ _›.2) (by decide) | with_reducible rfl
theorem brev_add : ∀ a b n, brev (a + b) n = 2 ^ b * brev a (n % 2 ^ a) + brev b (n / 2 ^ a)
  | 0, b, n => by simp [brev]
  | a + 1, b, n => by
    rw [Nat.add_right_comm, brev, brev, brev_add a, pow_succ', Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul]; ring
def et (r : List Q) (i : ℕ) : Q := eqT r.reverse i
theorem et_brev {r : List Q} {n i} (l : r.length = n) (h : i < 2 ^ n) : et r (brev n i) = eqT r i := by subst l; exact eqT_rev r i h
theorem et_split {r : List Q} {a b n} (l : r.length = a + b) (h : n < 2 ^ (a + b)) : et (r.take a) (brev a (n % 2 ^ a)) * et (r.drop a) (brev b (n / 2 ^ a)) = eqT r n := by
  rw [et_brev (by simp [l]) (Nat.mod_lt _ (Nat.two_pow_pos _)), et_brev (by simp [l]) (Nat.div_lt_of_lt_mul (by rwa [← pow_add])), ← List.take_append_drop a r, eqT_app]; simp [l]
/-- the factors of a layer claim at the point p -/
structure At (x : ℕ → ℕ → Q) (al : Q) (p : List Q) : Prop where
  len : p.length = 13
  x0 : ∀ i < 64, x 0 i = et (p.drop 7) i
  x2 : ∀ i < 128, x 2 i = et (p.take 7) i
  x5 : ∀ i < 4, x 5 i = al ^ i
  one : x 1 0 = 1 ∧ x 6 0 = 1 ∧ x 7 0 = 1
variable {x : ℕ → ℕ → Q} {al : Q} {p : List Q} (h : At x al p) {ne pl ct}
include h
theorem At.tab {t} (ht : t < 11) : tabN t x = ip (wd t) (fun n => Sys.tp (coef (ka t) (ly t)) al p n + al ^ 3 * if ka t = 1 ∧ brev 7 (n % 128) / 4 = 28 then eqT p n else 0) fun n => x 4 (i4 t n) * x 3 (i3 t n) := by
  rw [tabN_eq ht, h.one.1, h.one.2.1, h.one.2.2, h.x5 0 (by omega), h.x5 1 (by omega), h.x5 2 (by omega), h.x5 3 (by omega), one_mul, one_mul, one_mul]
  rw [sum_congr rfl fun y m => by rw [← mul_assoc, h.x2 _ (brev_lt 7 _), h.x0 _ (brev_lt 6 _), show et _ (brev 7 (y % 128)) * et _ (brev 6 (y / 128)) = eqT p y from et_split (a := 7) (b := 6) h.len (mem_range.mp m), mul_add], sum_add_distrib]
  simp only [ip, add_mul, sum_add_distrib, Sys.tp, sum_mul]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [sum_comm]; refine sum_congr rfl fun y _ => ?_
    simp only [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun n _ => by ring
  · by_cases k : ka t = 1
    · have : ¬ t < 4 ∧ t < 7 := by unfold ka at k; split_ifs at k <;> omega
      simp only [wd, i4, i3, this, k, if_true, if_false, and_true, true_and]; exact sum_congr rfl fun y _ => by split_ifs <;> ring
    · simp [k]
theorem tab_coeff_ip {l} (hl : l < 4) {cf} (a : ∀ i < 128, x 4 i = cf i) (b : x 3 0 = 1) : tabN (7 + l) x = ip 7 (Sys.tp ((n4 ne pl ct : Sys Q).c l) al p) cf := by
  rw [h.tab (by omega)]
  simp (disch := omega) only [wd, ka, ly, i4, i3, if_neg, b, Nat.add_sub_cancel_left, mul_zero, add_zero, mul_one]
  exact sum_congr rfl fun i m => congrArg _ (a i (mem_range.mp m))
theorem tab_sum {l} (h1 : 1 ≤ l) (hl : l < 4) : tabN (3 + l) x = ip 13 (fun n => Sys.tp ((n4 ne pl ct : Sys Q).t l) al p n + al ^ 3 * if (n4 ne pl ct : Sys Q).out n then eqT p n else 0)
    fun n => x 4 (brev 7 (n % 128)) * x 3 (brev 6 (n / 128)) := by
  rw [h.tab (by omega)]
  simp (disch := omega) only [wd, ka, ly, i4, i3, if_neg (show ¬ 3 + l < 4 by omega), if_pos (show 3 + l < 7 by omega), Nat.add_sub_cancel_left, true_and, n4, decide_eq_true_eq]
/-- SysE.Exact.W -/
theorem tab_sum_exact {l q} {b : ℕ → Q} (h1 : 1 ≤ l) (hl : l < 4) (hq : q.length = 7) (a : ∀ i < 128, x 4 i = et q i) (c : ∀ i < 64, x 3 i = b i) : tabN (3 + l) x =
    ∑ z ∈ range 64, folds q (fun n => Sys.tp ((n4 ne pl ct : Sys Q).t l) al p n + al ^ 3 * if (n4 ne pl ct : Sys Q).out n then eqT p n else 0) (rev6 z) * b z := by
  have r : ∀ z < 64, brev 6 (rev6 z) = z := by decide
  rw [tab_sum h (ne := ne) (pl := pl) (ct := ct) h1 hl, ip, show 2 ^ 13 = 128 * 64 from rfl, sum_mul', ← sum_rev6]
  refine sum_congr rfl fun z m => ?_
  rw [folds_eq, hq, sum_mul]
  refine sum_congr rfl fun i k => ?_
  have := mem_range.mp k
  rw [show (i + 128 * rev6 z) % 128 = i by omega, show (i + 128 * rev6 z) / 128 = rev6 z by omega, r z (mem_range.mp m), c z (mem_range.mp m), a _ (brev_lt 7 _), et_brev hq this, ← mul_assoc, mul_comm _ (eqT q i)]; rfl
/-- PlE.Exact.W -/
theorem tab_sum_mle {l q} (h1 : 1 ≤ l) (hl : l < 4) (hq : q.length = 13) (a : ∀ i < 128, x 4 i = et (q.take 7) i) (c : ∀ i < 64, x 3 i = et (q.drop 7) i) : tabN (3 + l) x =
    mle q fun n => Sys.tp ((n4 ne pl ct : Sys Q).t l) al p n + al ^ 3 * if (n4 ne pl ct : Sys Q).out n then eqT p n else 0 := by
  rw [tab_sum h (ne := ne) (pl := pl) (ct := ct) h1 hl, mle_eq, hq]
  exact sum_congr rfl fun n m => by beta_reduce; rw [a _ (brev_lt 7 _), c _ (brev_lt 6 _), mul_comm]; exact congrArg (· * _) (et_split (a := 7) (b := 6) hq (mem_range.mp m))
theorem tab_wide_mle {l r} (hl : l < 4) (hr : r.length = ns l + 11) (a : ∀ i < 32 * 2 ^ ns l, x 4 i = et (r.take (ns l + 5)) i) (c : ∀ i < 64, x 3 i = et (r.drop (ns l + 5)) i) :
    tabN l x = mle r (Sys.tp ((n4 ne pl ct : Sys Q).w l) al p) := by
  have e : ∀ s n, 32 * brev s (n % 2 ^ s) + brev 11 (n / 2 ^ s) / 64 = brev (s + 5) (n % 2 ^ (s + 5)) ∧ brev 11 (n / 2 ^ s) % 64 = brev 6 (n / 2 ^ (s + 5)) := fun s n => by
    have := brev_lt 6 (n / 2 ^ s / 2 ^ 5)
    rw [brev_add s, brev_add 5 6, pow_add, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, ← Nat.div_div_eq_div_mul]; omega
  rw [h.tab (by omega), mle_eq, hr]
  simp only [wd, ka, ly, i4, i3, if_pos hl, zero_ne_one, false_and, if_false, mul_zero, add_zero]
  refine sum_congr rfl fun n m => ?_
  have := e (ns l) n
  beta_reduce; rw [this.1, this.2, a _ ((brev_lt _ _).trans_eq (by ring)), c _ (brev_lt 6 _), mul_comm]
  exact congrArg (· * _) (et_split (a := ns l + 5) (b := 6) hr (mem_range.mp m))
omit h
/-- sums of monomials with one factor from each group in S -/
def ML (S : Finset ℕ) : Submodule Q ((ℕ → ℕ → Q) → Q) := .span Q {F | ∃ ix : ℕ → ℕ, F = fun x => ∏ i ∈ S, x i (ix i)}
theorem ML.var (i j) : (fun x => x i j) ∈ ML {i} := Submodule.subset_span ⟨fun _ => j, by simp⟩
theorem ML.mul {S T U F G} (a : F ∈ ML S) (b : G ∈ ML T) (d : Disjoint S T ∧ S ∪ T = U := by decide) : (fun x => F x * G x) ∈ ML U := by
  have := Submodule.mul_mem_mul a b
  rw [ML, ML, Submodule.span_mul_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
  refine ⟨fun k => if k ∈ S then i k else j k, funext fun x => ?_⟩
  rw [← d.2, prod_union d.1]
  refine congrArg₂ (fun a b : Q => a * b) (prod_congr rfl fun k m => ?_) (prod_congr rfl fun k m => ?_)
  exacts [by simp only [if_pos m], by simp only [if_neg (disjoint_right.mp d.1 m)]]
theorem ML.sum {S n} {F : ℕ → (ℕ → ℕ → Q) → Q} (a : ∀ i, F i ∈ ML S) : (fun x => ∑ i ∈ range n, F i x) ∈ ML S := by
  convert Submodule.sum_mem _ fun i (_ : i ∈ range n) => a i; simp
theorem ML.add {S F G} (a : F ∈ ML S) (b : G ∈ ML S) : (fun x => F x + G x) ∈ ML S := Submodule.add_mem _ a b
theorem ML.smul {S F} (c : Q) (a : F ∈ ML S) : (fun x => c * F x) ∈ ML S := Submodule.smul_mem _ c a
theorem ML.ite {S F G} (c : Prop) [Decidable c] (a : F ∈ ML S) (b : G ∈ ML S) : (fun x => if c then F x else G x) ∈ ML S := by split_ifs <;> assumption
theorem tabN_ml {t} (ht : t < 11) : tabN t ∈ ML (range 8) := by
  have v : ∀ a b, (fun x : ℕ → ℕ → Q => x 4 a * x 3 b) ∈ ML {3, 4} := fun a b => ML.mul (ML.var 4 a) (ML.var 3 b)
  have c : ∀ j k y, (fun x : ℕ → ℕ → Q => x 5 j * ip (wd t) (coef (ka t) (ly t) k y) fun n => x 4 (i4 t n) * x 3 (i3 t n)) ∈ ML {3, 4, 5} := fun j k y => ML.mul (ML.var 5 j) (ML.sum fun n => ML.smul _ (v _ _))
  rw [funext (tabN_eq ht)]
  exact ML.mul (ML.mul (U := {1, 6, 7}) (ML.mul (U := {1, 6}) (ML.var 1 0) (ML.var 6 0)) (ML.var 7 0)) (ML.sum fun y => ML.mul (U := {0, 2, 3, 4, 5}) (ML.var 2 _) (ML.mul (U := {0, 3, 4, 5}) (ML.var 0 _)
    (ML.add (ML.add (ML.add (c _ _ _) (c _ _ _)) (c _ _ _)) (ML.ite _ (ML.mul (U := {3, 4, 5}) (ML.var 5 3) (v _ _)) (Submodule.zero_mem _)))))
theorem tabP_ml (P : SlotProgramsModel.Prog) (VT) : (fun x => tabP P x (SlotProgramsModel.inner VT x)) ∈ ML (range 8) := by
  have v : ∀ a b, (fun x : ℕ → ℕ → Q => x 4 a * x 3 b) ∈ ML {3, 4} := fun a b => ML.mul (ML.var 4 a) (ML.var 3 b)
  have f : ∀ (l : List (ℕ × ℕ × Q)) (s : (ℕ → ℕ → Q) → Q), s ∈ ML {3, 4, 6, 7} → (fun x => l.foldl (fun s t => s + t.2.2 * (x 7 (t.1 / 4096 / 64) * x 6 (t.1 / 4096 % 64) * SlotProgramsModel.inner VT x (t.1 % 4096) t.2.1)) (s x)) ∈ ML {3, 4, 6, 7} := fun l => by
    induction l with
    | nil => exact fun _ => id
    | cons t l ih =>
      refine fun s a => ih _ (ML.add a (ML.smul _ (ML.mul (T := {3, 4}) (ML.mul (U := {6, 7}) (ML.var 7 _) (ML.var 6 _)) ?_)))
      simp only [SlotProgramsModel.inner, sm_eq]; exact ML.ite _ (v _ _) (ML.sum fun _ => ML.smul _ (v _ _))
  simp only [tabP, sm_eq, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  refine ML.sum fun k => ML.mul (ML.var 5 k) (ML.sum fun h => ML.mul (U := {0, 1, 2, 3, 4, 6, 7}) (ML.mul (U := {1, 2}) (ML.var 2 _) (ML.var 1 _)) (ML.sum fun i => ML.mul (U := {0, 3, 4, 6, 7}) (T := {3, 4, 6, 7}) (ML.var 0 i) ?_))
  generalize P.form[(_ : ℕ)]? = o
  cases o; exacts [Submodule.zero_mem _, f _ _ (Submodule.zero_mem _)]
theorem ip_tens (A : Clms Q) (a b : ℕ → ℕ → Q) : ∀ g, ip (A.off g) (A.tens a g) (A.tens b g) = ∏ i ∈ range g, ip (A.gb i) (a i) (b i)
  | 0 => by simp [ip, Clms.off, Clms.tens]
  | g + 1 => by
    rw [prod_range_succ, ← ip_tens A a b g, show A.off (g + 1) = A.off g + A.gb g from sum_range_succ _ _, ip, ip, ip, pow_add, sum_mul', sum_mul_sum, sum_comm]
    refine sum_congr rfl fun i m => sum_congr rfl fun j _ => ?_
    simp only [Clms.tens, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_range.mp m), Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (mem_range.mp m), zero_add]; ring
/-- a multilinear table function is the inner product with one table, on all factors that fit the groups -/
theorem multilinear_inner_prod (A : Clms Q) {F} (m : F ∈ ML (range 8)) : ∃ T, ∀ X : ℕ → ℕ → Q, (∀ i < 8, ∀ y, 2 ^ A.gb i ≤ y → X (go i) y = 0) → F X = ip (A.off 8) T (A.tens (fun i y => X (go i) (brev (A.gb i) y)) 8) := by
  induction m using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨ix, rfl⟩ := m
    refine ⟨A.tens (fun i y => if brev (A.gb i) y = ix (go i) then 1 else 0) 8, fun X z => ?_⟩
    rw [ip_tens]
    refine Eq.trans (show _ = ∏ i ∈ range 8, X (go i) (ix (go i)) by simp [prod_range_succ, go]; ring) (prod_congr rfl fun i k => ?_)
    rw [ip, sum_brev _ fun y => (if y = ix (go i) then 1 else 0) * X (go i) y]
    simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_range]
    split_ifs with c; exacts [rfl, z i (mem_range.mp k) _ (not_lt.mp c)]
  | zero => exact ⟨0, fun _ _ => by simp [ip]⟩
  | add _ _ _ _ a b => exact ⟨a.choose + b.choose, fun X z => by rw [Pi.add_apply, a.choose_spec X z, b.choose_spec X z]; simp only [ip, Pi.add_apply, add_mul, sum_add_distrib]⟩
  | smul c _ _ a => exact ⟨c • a.choose, fun X z => by rw [Pi.smul_apply, a.choose_spec X z]; simp only [ip, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]⟩
theorem exists_tv (A : Clms Q) {F : ℕ → (ℕ → ℕ → Q) → Q} (m : ∀ t, F t ∈ ML (range 8)) : ∃ TB, ∀ t (v : List (List Q)), (∀ i < 8, (v.getD (go i) []).length ≤ 2 ^ A.gb i) →
    F t (fun i y => (v.getD i []).getD y 0) = KL.tv A TB t v :=
  ⟨fun t => (multilinear_inner_prod A (m t)).choose, fun t v l => (multilinear_inner_prod A (m t)).choose_spec _ fun i a y b => by rw [List.getD_eq_default _ _ ((l i a).trans b)]⟩
#print axioms tab_coeff_ip
#print axioms tab_sum_exact
#print axioms tab_wide_mle
#print axioms exists_tv
#print axioms tabP_ml
end TowerProofs.ProgramTables
