import TowerProofs.SuccinctForms
import TowerProofs.Blake3GateRows
import TowerProofs.DeferredTables
/-! BLAKE3's four planes as a layered system (n4) at the built layout; for a bit-valued witness, its rows give the plane relation NPlaneb on every call (n4_join). -/
open Finset
set_option linter.unusedSectionVars false
namespace TowerProofs
open IP IndexMaps Rows
section NormsMore
variable {K : Type} [Field K] [DecidableEq K] [Fintype K] [CharP K 2]
def toK (b : Bool) : K := if b then 1 else 0
theorem toK_add (a b : Bool) : (toK (a + b) : K) = toK a + toK b := by cases a <;> cases b <;> simp [toK, CharTwo.add_self_eq_zero] <;> rfl
theorem toK_mul (a b : Bool) : (toK (a * b) : K) = toK a * toK b := by cases a <;> cases b <;> simp [toK] <;> rfl
theorem toK_bit (a : Bool) : Bit (toK a : K) := by cases a <;> simp [toK, Bit]
theorem toK_dec {a : K} (h : Bit a) : toK (decide (a = 1)) = a := by rcases h with rfl | rfl <;> simp [toK]
def gX {M : Type} [Add M] [Zero M] (k : ℕ) (w : ℕ → Pl M) (l : ℕ) (cc cd : Pl M) (u : ℕ → Pl M) : ℕ → Pl M := if k = 0 then gA w l cc cd u else if k = 1 then gB w l cc cd u else gC w l cc cd u
theorem gX_map {M N : Type} [Add M] [Zero M] [Add N] [Zero N] (φ : M → N) (ha : ∀ x y, φ (x + y) = φ x + φ y) (h0 : φ 0 = 0) (k w l cc cd u g a b) :
    φ (gX k w l cc cd u g a b) = gX k (fun x => (w x).map φ) l (cc.map φ) (cd.map φ) (fun g => (u g).map φ) g a b := by
  unfold gX; split_ifs
  exacts [by rw [gA_map φ ha h0]; rfl, by rw [gB_map φ ha h0]; rfl, by rw [gC_map φ ha h0]; rfl]
theorem gX_congr {M : Type} [Add M] [Zero M] {w w' : ℕ → Pl M} (h : ∀ x < 32, w x = w' x) {l} (hl : l = 1 ∨ l = 2) (k cc cd u) : gX k w l cc cd u = gX k w' l cc cd u := by
  have i : io l ≤ 10 := by rcases hl with rfl | rfl <;> decide
  have m : ∀ a y, y < 2 → msg w l a y = msg w' l a y := fun a y hy => funext fun _ => funext fun c => by
    have : mi a c y < 16 := sched_lt _ _ (by omega)
    rw [msg, msg, h _ (by omega)]
  have s : ∀ a, st w l cc cd u a = st w' l cc cd u a := fun a => by
    induction a with
    | zero => rw [st, st, h _ (by omega), h (io l + 1) (by omega)]
    | succ a ih => rw [st, st, ih, m _ 0 (by omega), m _ 1 (by omega)]
  have f : Rows.hf w l cc cd u = Rows.hf w' l cc cd u := funext fun a => by rw [Rows.hf, Rows.hf, s, m _ 0 (by omega), m _ 1 (by omega)]
  unfold gX gA gB gC; simp only [f, s, show l ≠ 3 by omega, if_false]
  congr; funext g a b; split_ifs <;> try rfl
  rw [h _ (by omega)]
abbrev Sym := ℕ × ℕ → Bool
def one (a n : ℕ) : Sym := fun t => decide (t = (a, n))
def zi (p : ℕ) (k : Fin 8) (c : Fin 4) : ℕ := 32 * p + 4 * k + c
def symW (l p x : ℕ) : Pl Sym := fun k c => if x < 32 * 2 ^ ns l then one 0 (brev (ns l) (x / 32) + 2 ^ ns l * brev 11 (x % 32 * 64 + zi p k c)) else 0
def symU (l p g : ℕ) : Pl Sym := if l = 0 then wire0 (symW 0 p) g else fun k c => if g < 128 then one 1 (brev 7 g + 128 * brev 6 (zi p k c)) else 0
def coef (a l k x n : ℕ) : K := let z := brev 6 (x / 128)
  toK (gX k (symW l (z / 32)) l (fun k c => one 2 (zi (z / 32) k c)) (fun k c => one 2 (64 + zi (z / 32) k c)) (symU l (z / 32)) (brev 7 (x % 128)) (.ofNat 8 (z / 4)) (.ofNat 4 z) (a, n))
/-- BLAKE3's four planes as a layered system; pl = the blocks of an instance by slot, ct = the constants of its two calls -/
def n4 (ne : ℕ) (pl : ℕ → ℕ → ℕ → ℕ → Option ℕ) (ct : ℕ → ℕ → ℕ → D) : Sys K where
  ne := ne
  ns := ns
  w := coef 0
  t := coef 1
  c := coef 2
  ct l _ d e y := let t := ct d e (y / 32 % 2); toK ((if y < 64 then plane t.a t.b l else plane t.c t.d l) (.ofNat 8 (y / 4)) (.ofNat 4 y))
  pl l i d e s := pl i d e (brev (ns l) s)
  out x := brev 7 (x % 128) / 4 = 28
theorem n4_bits (ne pl ct) : (n4 ne pl ct : Sys K).Bits := ⟨fun _ _ _ _ => toK_bit _, fun _ _ _ _ => toK_bit _, fun _ _ _ _ => toK_bit _, fun _ _ _ _ _ => toK_bit _⟩
def calB (nJ : ℕ) (W : T2 K) (pl : ℕ → Option ℕ) (p x : ℕ) : Pl Bool := fun k c => x < 128 && rd nJ W (pl (x / 32)) (brev 11 (x % 32 * 64 + zi p k c)) = 1
theorem ip_one (m a b n) (f : ℕ → K) : ip m (fun i => toK (one a n (b, i))) f = if b = a ∧ n < 2 ^ m then f n else 0 := by
  by_cases e : b = a <;> simp [ip, toK, one, e]
theorem zi_eq {p} (h : p < 2) (k c) (o) : (64 * o + zi p k c) / 32 % 2 = p ∧ Fin.ofNat 8 ((64 * o + zi p k c) / 4) = k ∧ Fin.ofNat 4 (64 * o + zi p k c) = c ∧ zi p k c < 64 := by
  simp only [zi, Fin.ext_iff, Fin.val_ofNat]; omega
theorem n4_low {ne pl ct nJ} {W : T2 K} (hW : ∀ J u, Bit (W J u)) (i d e) {p} (hp : p < 2) : ∀ l < 4, ∀ g < 128, ∀ k c,
    (n4 ne pl ct).low nJ W (l + 1) i d e (brev 7 g + 128 * brev 6 (zi p k c)) =
      toK (gT (calB nJ W (pl i d e) p) (plane (ct d e p).a (ct d e p).b) (plane (ct d e p).c (ct d e p).d) l g k c) := by
  intro l; induction l using Nat.strong_induction_on with | _ l ih => ?_
  intro hl g hg k c
  set w := calB nJ W (pl i d e) p
  let φ : Sym → K := fun v => ip (ns l + 11) (fun n => toK (v (0, n))) ((n4 ne pl ct).wv nJ W l i d e) + ip 13 (fun n => toK (v (1, n))) ((n4 ne pl ct).low nJ W l i d e)
    + ip 7 (fun n => toK (v (2, n))) ((n4 ne pl ct).ct l i d e)
  have ha : ∀ x y, φ (x + y) = φ x + φ y := fun x y => by simp only [φ, ip, Pi.add_apply, toK_add, add_mul, sum_add_distrib]; ring
  have h0 : φ 0 = 0 := by have := ha 0 0; rw [add_zero] at this; linear_combination -this
  have t0 : (toK 0 : K) = 0 := rfl
  have eW : ∀ x, x < 32 * 2 ^ ns l ∨ 128 ≤ x → (symW l p x).map φ = (w x).map toK := fun x hx => funext fun k => funext fun c => by
    have : 32 * 2 ^ ns l ≤ 128 := by unfold ns; split_ifs <;> norm_num
    simp only [Pl.map, symW, w, calB]; split_ifs with y
    · have a := brev_lt (ns l) (x / 32); have b := brev_lt 11 (x % 32 * 64 + zi p k c)
      simp only [φ, ip_one, true_and, one_ne_zero, false_and, if_false, add_zero, OfNat.ofNat_ne_zero, Sys.wv, n4]
      rw [if_pos (by rw [pow_add]; nlinarith), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt a, zero_add,
        brev_brev (by omega), decide_eq_true (show x < 128 by omega), Bool.true_and, toK_dec (rd_bit hW _ _)]
    · rw [h0, decide_eq_false (by omega)]; rfl
  have eC : ∀ o < 2, Pl.map φ (fun k c => one 2 (64 * o + zi p k c)) = (if o = 0 then plane (ct d e p).a (ct d e p).b l else plane (ct d e p).c (ct d e p).d l).map toK :=
    fun o ho => funext fun k => funext fun c => by
      have := zi_eq hp k c o
      simp only [Pl.map, φ, ip_one, n4, this, show 64 * o + zi p k c < 64 ↔ o = 0 by omega, show 64 * o + zi p k c < 2 ^ 7 by omega]; simp
  have eU : ∀ g, (symU l p g).map φ = (U w (plane (ct d e p).a (ct d e p).b) (plane (ct d e p).c (ct d e p).d) l g).map toK := fun g => by
    cases l with
    | zero => rw [symU, if_pos rfl, U, ← wire0_map φ h0, ← wire0_map toK t0]; congr; funext x; exact eW x (by simp [ns]; omega)
    | succ l =>
      funext k c; simp only [Pl.map, symU, U, Nat.succ_ne_zero, if_false]; split_ifs with y
      · have a := brev_lt 7 g; have b := brev_lt 6 (zi p k c)
        simp only [φ, ip_one, ← ih l (by omega) (by omega) g y, show brev 7 g + 128 * brev 6 (zi p k c) < 2 ^ 13 by omega]; simp
      · rw [h0, gT_eq]; simp [gA, gC, show ¬ g < 112 by omega, show ¬ g < 116 by omega]; rfl
  have key : ∀ j, (n4 ne pl ct).form nJ W l j ((n4 ne pl ct).low nJ W l) i d e (brev 7 g + 128 * brev 6 (zi p k c)) =
      toK (gX j w l (plane (ct d e p).a (ct d e p).b l) (plane (ct d e p).c (ct d e p).d l) (U w (plane (ct d e p).a (ct d e p).b) (plane (ct d e p).c (ct d e p).d) l) g k c) := fun j => by
    have a := brev_lt 7 g; have z := zi_eq hp k c 0
    have c0 := eC 0 (by omega); have c1 := eC 1 (by omega)
    simp only [mul_zero, zero_add, mul_one, if_true, one_ne_zero, if_false] at z c0 c1
    have : φ (gX j (symW l p) l (fun k c => one 2 (zi p k c)) (fun k c => one 2 (64 + zi p k c)) (symU l p) g k c) = _ := gX_map φ ha h0 ..
    rw [gX_map toK toK_add t0, ← c0, ← c1, ← funext eU]
    refine Eq.trans ?_ (this.trans ?_)
    · show ip _ (coef 0 l j _) _ + ip _ (coef 1 l j _) _ + ip _ (coef 2 l j _) _ = _
      unfold coef
      simp only [show (brev 7 g + 128 * brev 6 (zi p k c)) / 128 = brev 6 (zi p k c) by omega, show (brev 7 g + 128 * brev 6 (zi p k c)) % 128 = brev 7 g by omega,
        brev_brev (show g < 2 ^ 7 from hg), brev_brev (show zi p k c < 2 ^ 6 from z.2.2.2), show zi p k c / 32 = p by omega, z.2.1, z.2.2.1]
      rfl
    · by_cases y : l = 1 ∨ l = 2
      · rw [gX_congr (fun x hx => eW x (.inl (by have := Nat.one_le_two_pow (n := ns l); omega))) y]
      · congr; funext x; exact eW x (by rw [show ns l = 2 by unfold ns; rw [if_pos (by omega)]]; omega)
  simp only [Sys.low, key]; rw [gT_eq, ← toK_mul, ← toK_add]; rfl
theorem n4_join {ne pl ct nJ} {W : T2 K} (hW : ∀ J u, Bit (W J u)) (h : (n4 ne pl ct).Rows nJ W 3) {i d e p} (hi : i < 4) (hd : d < 128) (he : e < 2 ^ ne) (hp : p < 2) :
    NPlaneb (calB nJ W (pl i d e) p) (ct d e p) := by
  have z : ∀ b : Bool, (toK b : K) = 0 → b = false := fun b => by cases b <;> simp [toK]
  have lt : ∀ g k c, brev 7 g + 128 * brev 6 (zi p k c) < 2 ^ 13 := fun g k c => by have a := brev_lt 7 g; have b := brev_lt 6 (zi p k c); omega
  refine ⟨fun g hg k c => z _ ?_, fun l hl j hj k c => z _ ?_⟩
  · by_contra n; exact h.1 ⟨i, hi, d, hd, e, he, _, lt g k c, by rwa [n4_low hW i d e hp 3 (by omega) g hg]⟩
  · by_contra n
    refine h.2 (l + 1) hl ⟨i, hi, d, hd, e, he, _, lt (112 + j) k c, ?_⟩
    have a := brev_lt 7 (112 + j)
    rwa [Sys.outs, if_pos (by
      simp only [n4, show (brev 7 (112 + j) + 128 * brev 6 (zi p k c)) % 128 = brev 7 (112 + j) by omega, brev_brev (show 112 + j < 2 ^ 7 by omega), decide_eq_true_eq]; omega),
      n4_low hW i d e hp l (by omega) _ (by omega)]
end NormsMore
#print axioms n4_join
end TowerProofs
