import TowerProofs.SuccinctWeights
import TowerProofs.MaskOpening
import TowerProofs.KeccakPermutation
/-! The child: the Keccak layers and the lincheck on values, over any finite field of characteristic 2 with Y^3 = Y + 1; the tables are the exact pull-back. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs.KeccakLincheck
open IP IndexMaps KeccakPerm
variable {K Msg Cell : Type} [Field K] [Fintype K] [CharP K 2] (Y : K)
/-- lane j = x + 5 y, bit z -/
abbrev St (K : Type) := ℕ → ℕ → K
def dt (U G : St K) : K := ∑ p ∈ range 25 ×ˢ range 64, U p.1 p.2 * G p.1 p.2
def Lin (Φ : St K → K) : Prop := ∃ U, ∀ G, Φ G = dt U G
def iw (b : Prop) [Decidable b] : K := if b then Y + Y ^ 2 else 1 + Y ^ 2
def i8 (i : ℕ) : K := iw Y (i % 2 = 0) * iw Y (i / 2 % 2 = 0) * iw Y (i / 4 % 2 = 0)
def lag (i : ℕ) (t : K) : K := if i = 0 then 1 + Y ^ 2 * t + (1 + Y ^ 2) * t ^ 2 else if i = 1 then (1 + Y + Y ^ 2) * t + (Y + Y ^ 2) * t ^ 2 else (1 + Y) * t + (1 + Y) * t ^ 2
/-- s = the coins z5 z4 z3 z0 z1 z2 yh -/
def zl (s : List K) : ℕ → K := eqT (pick 0 s [3, 4, 5])
def zh (s : List K) : ℕ → K := eqT (pick 0 s [2, 1, 0])
def ey (s : List K) (t : K) (y : ℕ) : K := lag Y (y % 3) t * (s.getD 6 0 + if y < 3 then 1 else 0)
def rcb (k z : ℕ) : K := if k.testBit z then 1 else 0
def chiT (a : ℕ → K) (c : K) (x : ℕ) : K := a x + (a ((x + 1) % 5) + 1) * a ((x + 2) % 5) + if x = 0 then c else 0
/-- the pull-back of c^(x+1) ey(y) ez(z) through pi rho theta -/
def back (c : K) (e l h : ℕ → K) (G : St K) : K := dt (fun j z => c ^ (j % 5 + 1) * e (j / 5) * (l (z % 8) * h (z / 8))) (linB G)
variable (dK : Msg → ℕ → K) (ch : Cell → Option K)
def rnd (d : ℕ) (c : List K) (v : K) : IP Msg Cell (List K × K) := rounds ch d (fun rs v m x => v + ∑ i ∈ range d, (x ^ (i + 1) + c.getD rs.length 0) * dK m i) c.length [] v
def layer (k : ℕ) (a : List K × (St K → K) × K) : IP Msg Cell (List K × (St K → K) × K) := (rnd dK ch 2 a.1 a.2.2).bind fun r => (rnd dK ch 3 (List.replicate 7 Y) r.2).bind fun s =>
  send 6 fun h => chal ch fun t => send 5 fun m => chal ch fun c => let T := chiT (dK m) ((∑ z ∈ range 64, rcb k z * (zl s.1 (z % 8) * zh s.1 (z / 8))) * ey Y s.1 t 0)
  .ret (r.1, back c (ey Y s.1 t) (zl s.1) (zh s.1), ∑ x ∈ range 5, c ^ (x + 1) * dK m x + (s.2 + ∑ i ∈ range 6, (t ^ (i + 1) + (1 + Y ^ (i + 1))) * dK h i +
    a.2.1 fun j z => T (j % 5) * (ey Y s.1 t (j / 5) * iw Y (j / 5 < 3)) * (zl s.1 (z % 8) * i8 Y (z % 8) * (zh s.1 (z / 8) * i8 Y (z / 8)))))
/-- rc l = the constant of layer l -/
def layers (rc : ℕ → ℕ) : ℕ → List K × (St K → K) × K → IP Msg Cell (List K × (St K → K) × K)
  | 0, a => .ret a
  | l + 1, a => (layer Y dK ch (rc l) a).bind (layers rc l)
/-- n plain rounds, top bit first; gives the point (lowest bit first) and w -/
noncomputable def linc (n : ℕ) (om : Ev K) (v : K) : IP Msg Cell (List K × K) := (qrounds dK ch n v).bind fun p => send 1 fun w => check (p.2 = om p.1.reverse * dK w 0) (.ret (p.1.reverse, dK w 0))
variable {Y dK ch}
theorem lin_congr {a b : St K} (h : ∀ j < 25, ∀ z < 64, a j z = b j z) (j z) : linB a j z = linB b j z := by
  have c : ∀ x < 5, ∀ u < 64, colB a x u = colB b x u := fun x p u q => by simp only [colB]; rw [h _ (by omega) _ q, h _ (by omega) _ q, h _ (by omega) _ q, h _ (by omega) _ q, h _ (by omega) _ q]
  simp only [linB]; rw [h _ (by unfold src; omega) _ (by omega), c _ (by omega) _ (by omega), c _ (by omega) _ (by omega)]
theorem lin_back (W : St K) : Lin fun G => dt W (linB G) := ⟨fun i u => dt W fun j z => linB (M := St K) (fun j z i u => if i = j ∧ u = z then 1 else 0) j z i u, fun G => by
  have : ∀ j z, linB G j z = dt (linB (M := St K) (fun j z i u => if i = j ∧ u = z then 1 else 0) j z) G := fun j z =>
    (lin_congr (fun j a z b => by simp [dt, sum_product, ite_and, a, b]) j z).trans (linB_map (dt · G) (fun x y => by simp [dt, add_mul, sum_add_distrib]) _ j z)
  simp only [dt, sum_mul, mul_assoc] at this ⊢
  rw [sum_comm]; simp only [this, mul_sum]⟩
theorem back_lin (c : K) (e l h) : Lin (back c e l h) := lin_back fun j z => c ^ (j % 5 + 1) * e (j / 5) * (l (z % 8) * h (z / 8))
theorem Lin.mle {Φ} (h : Lin Φ) (r : List K) (G : ℕ → St K) : mle r (fun I => Φ (G I)) = Φ fun j z => mle r (G · j z) := by
  obtain ⟨U, e⟩ := h; simp only [e, dt]; exact folds_sum ..
def zo (m : ℕ) : ℕ := m / 8 % 8 + 8 * brev 3 (m % 8)
theorem sum7 {s : List K} (l : s.length = 7) (H : ℕ → ℕ → K) : mle s (fun m => H (m / 64) (zo m)) = ∑ z ∈ range 64, zl s (z % 8) * zh s (z / 8) * ((s.getD 6 0 + 1) * H 0 z + s.getD 6 0 * H 1 z) := by
  iterate 7 (obtain _ | ⟨_, s⟩ := s; · cases l)
  cases List.length_eq_zero_iff.mp (by simpa using l : s.length = 0)
  rename_i a b c d e f y
  have k := sum_app [a, b, c] ([d, e, f] ++ [y]) (m := 3) (n := 4) rfl fun v m => v * H (m / 64) (zo m)
  rw [sum_app [d, e, f] [y] (m := 3) (n := 1) rfl fun v m => ∑ x ∈ range (2 ^ 3), eqT [a, b, c] x * v * H ((x + 2 ^ 3 * m) / 64) (zo (x + 2 ^ 3 * m)), pow_one, sum_range_succ, sum_range_one, ← sum_add_distrib] at k
  rw [mle_eq, show 64 = 2 ^ 3 * 2 ^ 3 from rfl, sum_split, sum_comm]
  refine k.trans (sum_congr rfl fun u m => ?_)
  have m : u < 8 := mem_range.mp m
  rw [← sum_add_distrib, ← sum_brev 3 fun h => zl _ ((u + 2 ^ 3 * h) % 8) * _ * _]
  refine sum_congr rfl fun x n => ?_
  have n : x < 8 := mem_range.mp n
  have z : ∀ t, zo (x + 2 ^ 3 * (u + 2 ^ 3 * t)) = u + 2 ^ 3 * brev 3 x := fun t => by rw [zo, show (x + 2 ^ 3 * (u + 2 ^ 3 * t)) % 8 = x by omega]; omega
  rw [z, z, show (x + 2 ^ 3 * (u + 2 ^ 3 * 0)) / 64 = 0 by omega, show (x + 2 ^ 3 * (u + 2 ^ 3 * 1)) / 64 = 1 by omega, show (u + 2 ^ 3 * brev 3 x) % 8 = u by omega, show (u + 2 ^ 3 * brev 3 x) / 8 = brev 3 x by omega,
    show zh [a, b, c, d, e, f, y] (brev 3 x) = _ from eqT_rev [a, b, c] x n, show zl [a, b, c, d, e, f, y] u = eqT [d, e, f] u from rfl]
  rw [show eqT [y] 0 = y + 1 by simp [eqT, CharTwo.sub_eq_add, add_comm], show eqT [y] 1 = y by simp [eqT]]; simp; ring
/-- row yl + 3 yh of a table with five rows -/
def rw5 (T : St K) (i m : ℕ) : K := if i + 3 * (m / 64) < 5 then T (i + 3 * (m / 64)) (zo m) else 0
theorem fold5 {s : List K} (l : s.length = 7) (t) (T : St K) : ∑ i ∈ range 3, lag Y i t * mle s (rw5 T i) = ∑ y ∈ range 5, ∑ z ∈ range 64, ey Y s t y * (zl s (z % 8) * zh s (z / 8)) * T y z := by
  rw [sum_congr rfl fun i _ => by rw [show mle s (rw5 T i) = _ from sum7 l fun e z => if i + 3 * e < 5 then T (i + 3 * e) z else 0, mul_sum], sum_comm, sum_comm (s := range 5)]
  exact sum_congr rfl fun z _ => by simp [sum_range_succ, ey]; ring
theorem dt5 (U G : St K) : dt U G = ∑ x ∈ range 5, ∑ y ∈ range 5, ∑ z ∈ range 64, U (x + 5 * y) z * G (x + 5 * y) z := by rw [dt, sum_product, sum_comm (s := range 5)]; exact sum_split 5 5 _
/-! the tables -/
def cor (ql qh l h : ℕ → K) (o : ℕ) : K := (∑ i ∈ range (8 - o % 8), ql i * l (o % 8 + i)) * (∑ i ∈ range 8, qh i * h ((i + o / 8) % 8)) + (∑ i ∈ range (o % 8), ql (8 - o % 8 + i) * l i) * ∑ i ∈ range 8, qh i * h ((i + (o / 8 + 1)) % 8)
theorem cor_eq (ql qh l h : ℕ → K) {o} (b : o < 64) : ∑ z ∈ range 64, l (z % 8) * h (z / 8) * (ql ((z + 64 - o) % 64 % 8) * qh ((z + 64 - o) % 64 / 8)) = cor ql qh l h o := by
  rw [sum_nbij' (t := range (8 * 8)) (g := fun u => l ((u + o) % 8) * h ((u + o) % 64 / 8) * (ql (u % 8) * qh (u / 8))) (fun z => (z + 64 - o) % 64) (fun u => (u + o) % 64) (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
    (fun z m => by have := mem_range.mp m; congr 3 <;> omega), sum_split, cor, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [show range 8 = range (8 - o % 8 + o % 8) from congrArg _ (by omega), sum_range_add, sum_mul, sum_mul]
  congr 1 <;> refine sum_congr rfl fun i m => ?_ <;> have := mem_range.mp m
  · rw [show (i + 8 * a + o) % 8 = o % 8 + i by omega, show (i + 8 * a + o) % 64 / 8 = (a + o / 8) % 8 by omega, show (i + 8 * a) % 8 = i by omega, show (i + 8 * a) / 8 = a by omega]; ring
  · rw [show (8 - o % 8 + i + 8 * a + o) % 8 = i by omega, show (8 - o % 8 + i + 8 * a + o) % 64 / 8 = (a + (o / 8 + 1)) % 8 by omega, show (8 - o % 8 + i + 8 * a) % 8 = 8 - o % 8 + i by omega, show (8 - o % 8 + i + 8 * a) / 8 = a by omega]; ring
/-- tab, tab0 -/
theorem tab_eq (c : K) (e l h w ql qh : ℕ → K) : let col := fun x => ∑ y ∈ range 5, w (x + 5 * y); back c e l h (fun j z => w j * (ql (z % 8) * qh (z / 8))) =
    ∑ y ∈ range 5, c ^ (y + 1) * ∑ x ∈ range 5, e ((2 * x + 3 * y) % 5) * ((w (x + 5 * y) + col ((x + 5 * y + 4) % 5)) * cor ql qh l h (rho (x + 5 * y)) + col ((x + 5 * y + 1) % 5) * cor ql qh l h (rho (x + 5 * y) + 1)) := by
  intro col
  have r : ∀ j < 25, rho (src j) < 63 := by decide
  generalize hF : (fun i => (w i + col ((i + 4) % 5)) * cor ql qh l h (rho i) + col ((i + 1) % 5) * cor ql qh l h (rho i + 1)) = F
  rw [back, dt, sum_product, sum_congr rfl (g := fun j => c ^ (j % 5 + 1) * e (j / 5) * F (src j)) fun j m => by
    have := r j (mem_range.mp m)
    rw [← hF]; dsimp only; rw [← cor_eq _ _ _ _ (show rho (src j) < 64 by omega), ← cor_eq _ _ _ _ (show rho (src j) + 1 < 64 by omega), mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun z _ => by simp only [linB, colB, col, sum_range_succ, range_zero, sum_empty, show ((z + 64 - rho (src j)) % 64 + 63) % 64 = (z + 64 - (rho (src j) + 1)) % 64 by omega, Nat.reduceMul, add_zero]; ring]
  simp only [show ∀ i, _ = F i from congrFun hF]
  simp only [sum_range_succ, range_zero, sum_empty, src, Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod, Nat.reduceDiv]; ring
/-- the first table, wl(j) X^z -/
theorem top_eq (X : K) (wl T p ql qh : ℕ → K) : dt (fun j z => wl j * X ^ z) (fun j z => T (j % 5) * p (j / 5) * (ql (z % 8) * qh (z / 8))) =
    (∑ x ∈ range 5, (∑ y ∈ range 5, wl (x + 5 * y) * p y) * T x) * ((∑ i ∈ range 8, ql i * X ^ i) * ∑ i ∈ range 8, qh i * X ^ (8 * i)) := by
  rw [dt5, sum_mul_sum (range 8), sum_comm (s := range 8), sum_mul]
  refine sum_congr rfl fun x m => ?_
  rw [sum_mul, sum_mul]; refine sum_congr rfl fun y _ => (sum_split 8 8 _).trans ?_
  simp only [mul_sum, dm (mem_range.mp m)]; exact sum_congr rfl fun a _ => sum_congr rfl fun i n => by rw [(dm (mem_range.mp n) a).1, (dm (mem_range.mp n) a).2]; ring
theorem rc_eq {k} (m : k ∈ RC) (l h : ℕ → K) : ∑ z ∈ range 64, rcb k z * (l (z % 8) * h (z / 8)) = (∑ j ∈ range 8, rcb k j * l j) * h 0 + (∑ j ∈ range 7, rcb k (7 + 8 * (j + 1)) * h (j + 1)) * l 7 := by
  have b : ∀ k ∈ RC, ∀ a < 7, ∀ i < 7, k.testBit (i + 8 * (a + 1)) = false := by decide +kernel
  rw [show 64 = 8 * 8 from rfl, sum_split, sum_range_succ', add_comm, sum_mul, sum_mul]
  congr 1 <;> refine sum_congr rfl fun i n => ?_ <;> have n := mem_range.mp n
  · rw [(dm n 0).1, (dm n 0).2, mul_assoc]; rfl
  · rw [sum_range_succ, sum_eq_zero fun j u => by simp [rcb, b k m i n j (mem_range.mp u)], (dm (by omega) _).1, (dm (by omega) _).2]; ring
def bK (b : Bool) : K := if b then 1 else 0
/-- on bits a layer is a round of Keccak -/
theorem lay_bits {a : St K} {l : List TowerField.K} (h : ∀ j < 25, ∀ z < 64, a j z = bK ((l.getD j 0).getLsbD z)) (c) : ∀ j < 25, ∀ z < 64, layB 0 1 a c j z = bK (((chi c (lin l)).getD j 0).getLsbD z) := fun j p z q => by
  have x : ∀ u v, (bK (xor u v) : K) = bK u + bK v := fun u v => by cases u <;> cases v <;> simp [bK, CharTwo.add_self_eq_zero]
  have y : ∀ u v, (bK (and u v) : K) = bK u * bK v := fun u v => by cases u <;> cases v <;> simp [bK]
  have w := fun j z => (lin_congr h j z).trans (@linB_map _ _ ⟨xor⟩ _ bK x (fun j z => (l.getD j 0).getLsbD z) j z)
  rw [← lay_rep (a := fun j z => (l.getD j 0).getLsbD z) (fun _ _ _ _ => rfl) c j p z q, layB, w, w, w]
  show _ = bK ((_ ^^ ((_ ^^ true) && _)) ^^ _)
  rw [x, x, y, x]; congr 1; split <;> rfl
/-- lane j is word pl j of the row W (bit z at z + 64 pl j), or zero -/
def wire (n : ℕ) (pl : ℕ → Option ℕ) (W : ℕ → K) : St K := fun j z => (pl j).elim 0 fun u => trunc (2 ^ n) W (z + 64 * u)
theorem Lin.aff {Φ : St K → K} (h : Lin Φ) (n pl) : Aff n (fun W => Φ (wire n pl W)) ∧ Φ (wire n pl 0) = 0 := by
  obtain ⟨U, e⟩ := h; simp only [e, dt, wire]
  exact ⟨Aff.sum _ fun p => Aff.cmul _ (by cases pl p.1; exacts [Aff.const _ _, Aff.pad _ _]), sum_eq_zero fun p _ => by cases pl p.1 <;> simp [trunc]⟩
/-- tab(lf, lw, zl, zh): calls i < N with weights E i -/
theorem Lin.wire {Φ : St K → K} (h : Lin Φ) {a b c : List K} (l : a.length = 3 ∧ b.length = 3) (N) (E : ℕ → K) (pl : ℕ → ℕ → Option ℕ) : ∑ i ∈ range N, E i * Φ (wire (6 + c.length) (pl i) (eqT (a ++ (b ++ c)))) =
    Φ fun j z => (∑ i ∈ range N, E i * (pl i j).elim 0 (eqT c)) * (eqT a (z % 8) * eqT b (z / 8)) := by
  obtain ⟨U, e⟩ := h; simp only [e, dt, mul_sum, sum_mul]; rw [sum_comm]
  refine sum_congr rfl fun p m => sum_congr rfl fun i _ => ?_
  have z := mem_range.mp (mem_product.mp m).2
  rw [KeccakLincheck.wire]; cases pl i p.1 with
  | none => simp
  | some u =>
    have : trunc (2 ^ (6 + c.length)) (eqT (a ++ (b ++ c))) (p.2 + 64 * u) = eqT (a ++ (b ++ c)) (p.2 % 8 + 2 ^ 3 * (p.2 / 8 + 2 ^ 3 * u)) := by
      rw [show p.2 % 8 + 2 ^ 3 * (p.2 / 8 + 2 ^ 3 * u) = p.2 + 64 * u by omega, trunc]; split; rfl; exact (eqT_big _ _ (by rw [List.length_append, List.length_append, l.1, l.2, ← add_assoc]; exact not_lt.mp ‹_›)).symm
    rw [Option.elim_some, Option.elim_some, this, eqT_add _ _ l.1 (by omega), eqT_add _ _ l.2 (by omega)]; ring
variable [Fintype Cell] {ε : ℝ} (hc : Draw ε (6 / Fintype.card K) ch)
include hc
theorem rnd_safe {ι : Type} {d} (l : d ≤ 6) {c : List K} {F : (ι → K) → K} {t : ι → ℕ → K} {v} (hF : ∀ f : ι → K → K, (∀ m, Deg 1 (f m)) → Deg d fun x => F fun m => f m x) (h : v ≠ mle c fun I => F (t · I)) :
    Safe ε (fun o => o.1.length = c.length ∧ o.2 ≠ F fun m => mle o.1 (t m)) (rnd dK ch d c v) := by
  refine (safe_rounds hc (fun n rs v => n + rs.length = c.length ∧ v ≠ eqv c F t n rs) (fun n rs v m i => ?_) _ [] _ ⟨rfl, by rwa [mle_eq] at h⟩).mono fun o z => ?_
  · refine le_trans (pr_mono fun z e => ?_) ((eq_step (h := fun x => v + ∑ i ∈ range d, (x ^ (i + 1) + c.getD rs.length 0) * dK m i) hF (by omega)
      ((Deg.const _).add (Deg.sum _ fun j m => (((Deg.pow _).le (mem_range.mp m)).add (Deg.const _)).mulc _)) ?_ i.2).trans (by gcongr; exact_mod_cast l))
    · by_contra n; exact e ⟨by simp; omega, n⟩
    · simp only [zero_pow (Nat.succ_ne_zero _), one_pow, ← mul_sum]; linear_combination (c.getD rs.length 0 * ∑ i ∈ range d, dK m i) * two0 (K := K)
  · have l : o.1.length = c.length := by simpa using z.2
    exact ⟨l, eqv_end F t l ▸ z.1.2⟩
variable (hY : Y ^ 3 = Y + 1) {n : ℕ} (ρ : ℕ → K)
def Bad (n : ℕ) (ρ : ℕ → K) (A : ℕ → St K) (a : List K × (St K → K) × K) : Prop := a.1.length = n ∧ Lin a.2.1 ∧ a.2.2 ≠ mle a.1 fun I => a.2.1 (A I) + ρ I
include hY
theorem layer_safe {k} {A A' : ℕ → St K} (h : ∀ I, ∀ j < 25, ∀ z < 64, A' I j z = layB 0 1 (A I) k j z) {a} (b : Bad n ρ A' a) : Safe ε (Bad n ρ A) (layer Y dK ch k a) := by
  obtain ⟨b1, ⟨U, e⟩, b⟩ := b
  have t2 := two0 (K := K)
  have dT : ∀ {d} (f : ℕ → K → K) (g : K → K) x, (∀ i, Deg d (f i)) → Deg d g → Deg (d + d) fun y => chiT (f · y) (g y) x := fun f g x p q =>
    (((p _).le (by omega)).add (((p _).add (Deg.const _)).mul (p _))).add (by split; exacts [q.le (by omega), Deg.const _])
  refine (rnd_safe hc (by omega) (F := fun f : Option (ℕ × ℕ) → K => ∑ x ∈ range 5, ∑ y ∈ range 5, ∑ z ∈ range 64, U (x + 5 * y) z * chiT (fun x => f (some (x + 5 * y, z))) (if y = 0 then rcb k z else 0) x + f none)
    (t := fun o I => o.elim (ρ I) fun p => linB (A I) p.1 p.2) (fun f p => (Deg.sum _ fun _ _ => Deg.sum _ fun _ _ => Deg.sum _ fun _ _ => Deg.cmul _ (dT _ _ _ (fun _ => p _) (Deg.const _))).add ((p _).le one_le_two))
    fun z => b (z.trans (congrArg _ (funext fun I => ?_)))).bind fun r w => ?_
  · rw [e, dt5]
    refine congrArg (· + _) (sum_congr rfl fun x p => sum_congr rfl fun y q => sum_congr rfl fun z u => congrArg _ ?_)
    have p := mem_range.mp p; have q := mem_range.mp q
    rw [h I _ (by omega) _ (mem_range.mp u), layB, chiT, show nx (x + 5 * y) 1 = (x + 1) % 5 + 5 * y by unfold nx; omega, show nx (x + 5 * y) 2 = (x + 2) % 5 + 5 * y by unfold nx; omega]
    simp only [Option.elim, rcb, ← ite_and, ← and_assoc, show x = 0 ∧ y = 0 ↔ x + 5 * y = 0 by omega]
  obtain ⟨w1, w⟩ := w
  simp only [Option.elim] at w
  generalize hB : (fun j z => mle r.1 fun I => linB (A I) j z) = B
  simp only [show ∀ j z, (mle r.1 fun I => linB (A I) j z) = B j z from fun j z => congrFun (congrFun hB j) z] at w
  let T : ℕ → St K := fun x y z => if x < 5 then B (x + 5 * y) z else if x < 10 then U (x - 5 + 5 * y) z * (iw Y (y < 3) * (i8 Y (z % 8) * i8 Y (z / 8))) else if y = 0 then rcb k z else 0
  have T0 : ∀ x < 5, T x = fun y => B (x + 5 * y) := fun x p => by simp [T, p]
  have cg : ∀ {f g : ℕ → K} c, (∀ x < 5, f x = g x) → ∀ x < 5, chiT f c x = chiT g c x := fun c p x q => by rw [chiT, chiT, p _ q, p _ (Nat.mod_lt _ (by omega)), p _ (Nat.mod_lt _ (by omega))]
  refine (rnd_safe hc (by omega) (F := fun f : ℕ × ℕ → K => ∑ i ∈ range 3, ∑ x ∈ range 5, f (x + 5, i) * chiT (fun x => f (x, i)) (f (10, i)) x + mle r.1 ρ) (t := fun p => rw5 (T p.1) p.2)
    (fun f p => (Deg.sum _ fun _ _ => Deg.sum _ fun _ _ => (p _).mul (dT _ _ _ (fun _ => p _) (p _))).add (Deg.const _)) fun z => w (z.trans ?_)).bind fun s u m => ?_
  · have i1 : ∀ i < 8, eqT [Y, Y, Y] i * i8 Y i = 1 := fun i p => by
      have a : (1 - Y) * (Y + Y ^ 2) = 1 := by linear_combination -hY - t2
      have b : Y * (1 + Y ^ 2) = 1 := by linear_combination hY + Y * t2
      have c : ∀ q : Prop, ∀ _ : Decidable q, (if q then 1 - Y else Y) * iw Y q = 1 := fun q _ => by unfold iw; split; exacts [a, b]
      simp only [eqT, i8, show i / 4 / 2 = 0 by omega, show i / 2 / 2 = i / 4 by omega, if_true]
      linear_combination (exp := 1) ((if i / 2 % 2 = 0 then 1 - Y else Y) * iw Y (i / 2 % 2 = 0) * ((if i / 4 % 2 = 0 then 1 - Y else Y) * iw Y (i / 4 % 2 = 0))) * c (i % 2 = 0) _ + ((if i / 4 % 2 = 0 then 1 - Y else Y) * iw Y (i / 4 % 2 = 0)) * c (i / 2 % 2 = 0) _ + c (i / 4 % 2 = 0) _
    have o := mle_cmul (List.replicate 7 Y) (mle r.1 ρ) fun _ => 1
    rw [mle_one] at o; simp only [mul_one] at o
    rw [mle, mle_add, ← mle, ← mle, o]
    refine congrArg (· + _) ((sum7 (List.length_replicate ..) fun e z => ∑ i ∈ range 3, ∑ x ∈ range 5, (if i + 3 * e < 5 then T (x + 5) (i + 3 * e) z else 0) *
      chiT (fun x => if i + 3 * e < 5 then T x (i + 3 * e) z else 0) (if i + 3 * e < 5 then T 10 (i + 3 * e) z else 0) x).trans ?_)
    rw [sum_congr rfl fun x _ => sum_comm (s := range 5), sum_comm (s := range 5)]
    refine sum_congr rfl fun z p => ?_
    have p := mem_range.mp p
    have a := i1 (z % 8) (by omega); have b := i1 (z / 8) (by omega)
    have g : ∀ y, ∑ x ∈ range 5, T (x + 5) y z * chiT (fun x => T x y z) (T 10 y z) x = (iw Y (y < 3) * (i8 Y (z % 8) * i8 Y (z / 8))) * ∑ x ∈ range 5, U (x + 5 * y) z * chiT (fun x => B (x + 5 * y) z) (if y = 0 then rcb k z else 0) x := fun y => by
      rw [mul_sum]; exact sum_congr rfl fun x q => by have q := mem_range.mp q; rw [cg _ (fun x p => by rw [T0 x p]) x q]; simp [T, show x + 5 < 10 by omega]; ring
    rw [sum_comm (s := range 5)]
    simp only [sum_range_succ _ 2, sum_range_succ _ 1, sum_range_one, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLT, if_true, if_false, zero_mul, sum_const_zero]
    generalize hS : (fun y => ∑ x ∈ range 5, U (x + 5 * y) z * chiT (fun x => B (x + 5 * y) z) (if y = 0 then rcb k z else 0) x) = S
    replace g := fun y => (g y).trans (congrArg _ (congrFun hS y))
    rw [g, g, g, g, g]
    simp only [iw, Nat.reduceLT, if_true, if_false, sum_range_succ, range_zero, sum_empty]
    show eqT [Y, Y, Y] _ * eqT [Y, Y, Y] _ * ((Y + 1) * _ + Y * _) = _
    linear_combination (eqT [Y, Y, Y] (z / 8) * i8 Y (z / 8) * ((Y + 1) * (Y + Y ^ 2) * (S 0 + S 1 + S 2) + Y * (1 + Y ^ 2) * (S 3 + S 4))) * a + ((Y + 1) * (Y + Y ^ 2) * (S 0 + S 1 + S 2) + Y * (1 + Y ^ 2) * (S 3 + S 4)) * b +
      (S 0 + S 1 + S 2 + S 3 + S 4) * hY + ((Y + Y ^ 2) * (S 0 + S 1 + S 2) + Y * (S 3 + S 4)) * t2
  obtain ⟨u1, u⟩ := u
  let L := fun x t => ∑ i ∈ range 3, lag Y i t * mle s.1 (rw5 (T x) i)
  have dL : ∀ x, Deg 2 (L x) := fun x => Deg.sum _ fun i _ => Deg.mulc _ (by
    have a := fun c : K => (Deg.id.cmul c).le one_le_two; have b := fun c : K => (Deg.pow 2).cmul c
    unfold lag; split_ifs; exacts [((Deg.const _).add (a _)).add (b _), (a _).add (b _), (a _).add (b _)])
  refine safe_chal hc _ ((Deg.pr (d := 6) (f := fun t => s.2 + ∑ i ∈ range 6, (t ^ (i + 1) + (1 + Y ^ (i + 1))) * dK m i) (g := fun t => ∑ x ∈ range 5, L (x + 5) t * chiT (L · t) (L 10 t) x + mle r.1 ρ)
    ((Deg.const _).add (Deg.sum _ fun j m => (((Deg.pow _).le (mem_range.mp m)).add (Deg.const _)).mulc _)) ((Deg.sum _ fun _ _ => (dL _).mul (dT _ _ _ dL (dL _))).add (Deg.const _)) fun z => u ?_).trans (by norm_num)) fun t z q => ?_
  · have l0 : ∀ x, L x 0 = mle s.1 (rw5 (T x) 0) := fun x => by simp [L, sum_range_succ, lag]
    have l1 : ∀ x, L x 1 = mle s.1 (rw5 (T x) 1) := fun x => by
      simp [L, sum_range_succ, lag]; linear_combination ((1 + Y ^ 2) * mle s.1 (rw5 (T x) 0) + (Y + Y ^ 2) * mle s.1 (rw5 (T x) 1) + (1 + Y) * mle s.1 (rw5 (T x) 2)) * t2
    have l2 : ∀ x, L x Y = mle s.1 (rw5 (T x) 2) := fun x => by
      simp [L, sum_range_succ, lag]; linear_combination ((1 + Y) * mle s.1 (rw5 (T x) 0) + Y * mle s.1 (rw5 (T x) 1) + mle s.1 (rw5 (T x) 2)) * hY +
        ((1 + Y + Y ^ 2) * mle s.1 (rw5 (T x) 0) + (Y + Y ^ 2 + Y ^ 3) * mle s.1 (rw5 (T x) 1) + (Y + Y ^ 2) * mle s.1 (rw5 (T x) 2)) * t2
    have e0 := congrFun z 0; have e1 := congrFun z 1; have e2 := congrFun z Y
    simp only [l0, l1, l2, zero_pow (Nat.succ_ne_zero _), one_pow, add_mul, sum_add_distrib (s := range 6), zero_mul, one_mul, sum_const_zero] at e0 e1 e2
    rw [sum_range_succ, sum_range_succ, sum_range_one]
    linear_combination e0 + e1 + e2 + (mle r.1 ρ - s.2 - 2 * ∑ i ∈ range 6, dK m i - 2 * ∑ i ∈ range 6, Y ^ (i + 1) * dK m i) * t2
  have f5 : ∀ x, L x t = _ := fun x => fold5 (by simpa using u1) t (T x)
  have rc : (∑ z ∈ range 64, rcb k z * (zl s.1 (z % 8) * zh s.1 (z / 8))) * ey Y s.1 t 0 = L 10 t := by
    rw [f5, sum_eq_single_of_mem (s := range 5) 0 (by simp) fun y _ n => by simp [T, n], sum_mul]; exact sum_congr rfl fun _ _ => by simp [T]; ring
  have ph : ∀ F : ℕ → K, (a.2.1 fun j z => F (j % 5) * (ey Y s.1 t (j / 5) * iw Y (j / 5 < 3)) * (zl s.1 (z % 8) * i8 Y (z % 8) * (zh s.1 (z / 8) * i8 Y (z / 8)))) = ∑ x ∈ range 5, L (x + 5) t * F x := fun F => by
    rw [e, dt5]; refine sum_congr rfl fun x p => ?_
    have p := mem_range.mp p
    simp only [f5, sum_mul, T, show ¬ x + 5 < 5 by omega, show x + 5 < 10 by omega, if_true, if_false, dm p, Nat.add_sub_cancel]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  refine safe_chal hc _ ((comb_pr (n := 5) (r := fun x => dK q x - L x t) (v := s.2 + ∑ i ∈ range 6, (t ^ (i + 1) + (1 + Y ^ (i + 1))) * dK m i + ∑ x ∈ range 5, L (x + 5) t * chiT (dK q) (L 10 t) x) (t := mle r.1 ρ)
    (by_contra fun y => z ?_)).trans (by gcongr; norm_num)) fun c y => ⟨w1.trans b1, back_lin .., fun o => y ?_⟩
  · push Not at y
    rw [← y.1, sum_congr rfl fun x (p : x ∈ range 5) => by rw [← cg _ (fun x p => sub_eq_zero.mp (y.2 x p)) x (mem_range.mp p)]]
    linear_combination -(∑ x ∈ range 5, L (x + 5) t * chiT (dK q) (L 10 t) x) * t2
  · dsimp only at o
    rw [rc, ph, mle, mle_add, ← mle, ← mle, show mle r.1 (fun I => back c (ey Y s.1 t) (zl s.1) (zh s.1) (A I)) = dt _ _ from Lin.mle (Φ := dt _) ⟨_, fun _ => rfl⟩ r.1 fun I => linB (A I), hB, dt5, sum_congr rfl fun x (p : x ∈ range 5) => show ∑ y ∈ _, _ = c ^ (x + 1) * L x t by
      have p := mem_range.mp p; simp only [f5, mul_sum, T0 x p, dm p]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring] at o
    simp only [mul_sub, sum_sub_distrib]; linear_combination o
theorem layers_safe {rc} {A : ℕ → ℕ → St K} : ∀ l, (∀ k < l, ∀ I, ∀ j < 25, ∀ z < 64, A (k + 1) I j z = layB 0 1 (A k I) (rc k) j z) → ∀ a, Bad n ρ (A l) a → Safe ε (Bad n ρ (A 0)) (layers Y dK ch rc l a)
  | 0, _, _, b => b
  | l + 1, h, _, b => (layer_safe hc hY ρ (h l l.lt_succ_self) b).bind (layers_safe l fun k m => h k (by omega))
omit hY in
theorem linc_safe {om Om W v} (e : Ext n om Om) (h : v ≠ ip n Om W) : Safe ε (fun o => o.1.length = n ∧ o.2 ≠ mle o.1 W) (linc dK ch n om v) := by
  have rv : ∀ (r : List K) F, r.length = n → mle r (fun i => F (brev n i)) = mle r.reverse F := fun r F l => by rw [mle_eq, mle_eq, List.length_reverse, l]; exact sum_et r l fun v i => v * F i
  refine (qrounds_safe dK (hc.le (by gcongr; norm_num)) (fun k rs => ip k (folds rs fun i => Om (brev n i)) (folds rs fun i => W (brev n i))) (fun n rs => by simpa using ip_deg _ _ _) (fun n rs => by simp only [folds_snoc, ip_succ n])
    fun z => h (z.trans (sum_brev n fun i => Om i * W i))).bind fun p y w => safe_check fun c => ⟨by simpa using y.2, fun z => y.1 ?_⟩
  rw [c, show dK w 0 = _ from z, e _ (by simpa using y.2), ← rv _ _ y.2, ← rv _ _ y.2]; simp [ip, mle]
variable (Y dK ch) in
/-- the front of the child; F r Φ = the claim as a function of the row (inputs of the calls and rider) -/
noncomputable def front (rc : ℕ → ℕ) (l m : ℕ) (F : List K → (St K → K) → Val K) (a : List K × (St K → K) × K) : IP Msg Cell (List K × List K × K) :=
  (layers Y dK ch rc l a).bind fun b => (linc dK ch m (fun p => F b.1 b.2.1 (eqT p)) b.2.2).bind fun o => .ret (b.1, o)
/-- a false claim on the outputs (with the rider) ends in a false claim w on the row W r, the table folded at the instance coins -/
theorem front_safe {rc l m F} {A : ℕ → ℕ → St K} {W : List K → ℕ → K} (h : ∀ k < l, ∀ I, ∀ j < 25, ∀ z < 64, A (k + 1) I j z = layB 0 1 (A k I) (rc k) j z)
    (f : ∀ r Φ, r.length = n → Lin Φ → Aff m (F r Φ) ∧ F r Φ 0 = 0 ∧ F r Φ (W r) = mle r fun I => Φ (A 0 I) + ρ I) {a} (b : Bad n ρ (A l) a) :
    Safe ε (fun o => o.1.length = n ∧ o.2.1.length = m ∧ o.2.2 ≠ mle o.2.1 (W o.1)) (front Y dK ch rc l m F a) :=
  (layers_safe hc hY ρ l h a b).bind fun c x => have ⟨f1, f2, f3⟩ := f _ _ x.1 x.2.1
    (linc_safe hc (Om := cf (F c.1 c.2.1)) (W := W c.1) (fun p e => by rw [f1, f2, zero_add, mle_eq, e, ip_comm]) fun z => x.2.2 (by rw [← f3, f1, f2, zero_add]; exact z)).bind fun _ y => ⟨x.1, y⟩
#print axioms front_safe
#print axioms tab_eq
#print axioms rc_eq
end TowerProofs.KeccakLincheck
