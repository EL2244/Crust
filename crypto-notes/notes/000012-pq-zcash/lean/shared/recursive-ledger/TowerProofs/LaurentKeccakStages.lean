import TowerProofs.NlFrontRounds
/-! Stages, the Laurent step, Keccak-type layers with the skip polynomial. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open IP
variable {K Msg Cell : Type} [Field K] [Fintype K] [CharP K 2] (dK : Msg → ℕ → K) (s : Src K Cell) (c9 : Cell → Option K)
/-- A stage on tables t < nt over the clients (wires, and products not yet opened). Under weights w the sum splits into a constant, a linear part and
2^nh products <a e, .> <b w e, .>. -/
structure Stage (K : Type) where
  nh : ℕ
  cst : (ℕ → K) → K
  lin : (ℕ → K) → ℕ → K
  a : T2 K
  b : (ℕ → K) → T2 K
def Stage.Ok (g : Stage K) (nt : ℕ) (w y x : ℕ → K) : Prop := dot nt w y = g.cst w + (dot nt (g.lin w) x + ∑ e ∈ range (2 ^ g.nh), dot nt (g.a e) x * dot nt (g.b w e) x)
noncomputable def Stage.next (g : Stage K) (w : ℕ → K) (xs : List K) (a r : K) (t : ℕ) : K := g.lin w t + (r / xs.prod * ha xs (g.a · t) 0 + a / xs.prod * hb xs (g.b w · t) 0)
noncomputable def stages : List (Stage K) → List K → (ℕ → K) → K → IP Msg Cell (List K × (ℕ → K) × K)
  | [], c, w, v => .ret (c, w, v)
  | g :: l, c, w, v => (rounds (s.ch 1) 4 (fun rs v m r => v + c.getD rs.length 0 * (dK m 0 + dK m 1) + r * (dK m 0 + r * dK m 1)) c.length [] (v + g.cst w)).bind fun p =>
      (rounds (s.ch 1) 4 (fun _ v m r => dK m 0 + r * (v + r * dK m 1)) g.nh [] p.2).bind fun h => send 2 fun a => chal (s.ch 1) fun r => check (h.1.prod ≠ 0) <|
      stages l p.1 (g.next w h.1 (dK a 0) r) ((h.2 + r * dK a 0) / h.1.prod)
/-- x n = the tables when n stages are left -/
def StOk (nt : ℕ) (x : T2 K) (E : (ℕ → K) → Prop) : List (Stage K) → (ℕ → K) → Prop
  | [], w => E w
  | g :: l, w => g.Ok nt w (x (l.length + 1)) (x l.length) ∧ ∀ xs a r, StOk nt x E l (g.next w xs a r)
noncomputable def laur (v : K) : IP Msg Cell (K × K) := send 508 fun h => chal (s.ch 8) fun t => check (t ≠ 0) <|
  .ret (t, v + ∑ i ∈ range 127, dK h (127 + i) * t ^ (i + 1) + ∑ i ∈ range 127, dK h (126 - i) * t⁻¹ ^ (i + 1))
variable (C : LC K) (XB : ℕ → K → K)
/-- one layer up to the 25 lane values; lane i weighs x i; its gate is b i + (b (n1 i) + 1) b (n2 i) -/
noncomputable def kcore (n : ℕ) (n1 n2 : ℕ → ℕ) (τ o Wt x : ℕ → K) (v : K) : IP Msg Cell (K × List K × K × K) :=
  send 14 fun m => chal (s.ch 3) fun ga => send 762 fun H => chal c9 fun z => (rounds (s.ch 2) 6 (fun _ v m r => cub v (dK m) r) n []
    (∑ i ∈ range 382, XB i z * if i < 127 then dK H i else if i = 127 then ∑ j ∈ range 8, ga ^ j * if j < 7 then dK m j else v ^ 2 ^ 7 + ∑ j ∈ range 7, dK m j ^ 2 ^ (7 - j) else dK H (i - 1))).bind fun r =>
  send 50 fun b => check (r.2 = ∑ i ∈ range 25, mle r.1 (fun y => ∑ j ∈ range 8, (∑ d ∈ range 128, C.lag 7 z d * C.cj ga τ o j d) * (x i * Wt y) ^ 2 ^ j) * ((dK b (n1 i) + 1) * dK b (n2 i) + dK b i)) <|
  chal (s.ch 5) fun al => .ret (z, r.1, al, ∑ i ∈ range 25, al ^ i * dK b i)
variable [Fintype Cell] {ε : ℝ} {s} (hs : s.OK ε)
include hs
theorem stages_safe {nt n} {x : T3 K} {E : ℕ → (ℕ → K) → Prop} : ∀ l c w v, c.length = n → (∀ j < 2 ^ n, StOk nt (x j) (E j) l w) → v ≠ mle c (fun j => dot nt w (x j l.length)) →
    Safe ε (fun o => o.1.length = n ∧ (∀ j < 2 ^ n, E j o.2.1) ∧ o.2.2 ≠ mle o.1 fun j => dot nt o.2.1 (x j 0)) (stages dK s l c w v)
  | [], _, _, _, e, o, h => ⟨e, o, h⟩
  | g :: l, c, w, v, e, o, h => by
    refine (safe_rounds (hs.d 1 (a := (2 : ℕ))) (fun k rs v => k + rs.length = c.length ∧ v ≠ eqv c (fun f : (ℕ → K) → K => f (g.lin w) + ∑ e ∈ range (2 ^ g.nh), f (g.a e) * f (g.b w e))
      (fun F j => dot nt F (x j l.length)) k rs) (fun k rs v m i => ?_) _ [] _ ⟨rfl, fun z => h ?_⟩).bind fun p y => ?_
    · refine le_trans (pr_mono fun z e => ?_) (eq_step (d := 2) (h := fun r => v + c.getD rs.length 0 * (dK m 0 + dK m 1) + r * (dK m 0 + r * dK m 1))
        (fun f hf => ((hf _).le (by norm_num)).add (Deg.sum _ fun e _ => (hf _).mul (hf _))) (by omega) ((Deg.const _).add (Deg.id.mul (Deg.lin _ _))) ?_ i.2)
      · by_contra n; exact e ⟨by simp; omega, n⟩
      · linear_combination (c.getD rs.length 0 * (dK m 0 + dK m 1)) * two0 (K := K)
    · have := mle_cmul c (g.cst w) fun _ => 1
      rw [List.length_cons, mle_congr fun j l => (o j (e ▸ l)).1, mle, mle_add, ← mle, ← mle, mle_eq c fun _ => _ + _]
      simp only [eqv, List.length_nil, List.drop_zero, folds_nil, mul_one, mle_one] at z this
      rw [this, ip, ← z]; linear_combination -g.cst w * two0 (K := K)
    have l1 : p.1.length = c.length := by simpa using y.2
    have w1 := y.1.2
    have dm : ∀ F, mle p.1 (fun j => dot nt F (x j l.length)) = dot nt F fun t => mle p.1 (x · l.length t) := fun F => by simp only [dot, mle, folds_sum]
    rw [eqv_end _ _ l1] at w1
    simp only [dm] at w1
    generalize hρ : (fun t => mle p.1 (x · l.length t)) = ρ at w1 dm
    refine (safe_rounds (hs.d 1 (a := 2)) (fun n xs v => v ≠ ip n (ha xs fun e => dot nt (g.a e) ρ) (hb xs fun e => dot nt (g.b w e) ρ) + xs.prod * dot nt (g.lin w) ρ)
      (fun n xs v m i => ?_) _ [] _ fun e => w1 (by simpa only [List.prod_nil, one_mul, add_comm, ip, ha, hb, List.foldl_nil] using e)).bind fun q z a => ?_
    · simp only [ha, hb, List.foldl_append, List.foldl_cons, List.foldl_nil, List.prod_append, List.prod_singleton] at i ⊢
      generalize List.foldl (fun f x => hf 1 x f) _ xs = a at *
      generalize List.foldl (fun f x => hf x 1 f) _ xs = b at *
      refine le_trans (pr_mono fun z e => ?_) (pow_ne (n := 3) (a := fun i => [dK m 0, v, dK m 1].getD i 0) (b := fun i => [∑ i ∈ range (2 ^ n), a (2 * i) * b (2 * i + 1),
        ip (n + 1) a b + xs.prod * dot nt (g.lin w) ρ, ∑ i ∈ range (2 ^ n), a (2 * i + 1) * b (2 * i)].getD i 0) (m := 2) ⟨1, by norm_num, i⟩ (by norm_num))
      have : ip n (hf 1 z a) (hf z 1 b) = ∑ i ∈ range (2 ^ n), a (2 * i) * b (2 * i + 1) + z * ip (n + 1) a b + z ^ 2 * ∑ i ∈ range (2 ^ n), a (2 * i + 1) * b (2 * i) := by
        simp only [ip, sum_pow, hf, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
      rw [not_not, this] at e
      simp only [sum_range_succ, sum_range_zero, List.getD_cons_succ, List.getD_cons_zero]
      linear_combination e
    have ea : ha q.1 (fun e => dot nt (g.a e) ρ) 0 = dot nt (fun t => ha q.1 (g.a · t) 0) ρ := h_sum (fun _ => 1) id _ _ _ (fun t e => g.a e t) _
    have eb : hb q.1 (fun e => dot nt (g.b w e) ρ) 0 = dot nt (fun t => hb q.1 (g.b w · t) 0) ρ := h_sum id (fun _ => 1) _ _ _ (fun t e => g.b w e t) _
    have z1 := z.1; simp only [ip, pow_zero, sum_range_one, ea, eb] at z1
    refine safe_chal (hs.d 1) _ (pow_ne (n := 2) (a := ([q.2, dK a 0].getD · 0)) (b := ([dK a 0 * dot nt (fun t => hb q.1 (g.b w · t) 0) ρ + q.1.prod * dot nt (g.lin w) ρ,
      dot nt (fun t => ha q.1 (g.a · t) 0) ρ].getD · 0)) (m := 1) ?_ (by norm_num)) fun r n => safe_check fun s0 => stages_safe l _ _ _ (l1.trans e) (fun j l => (o j l).2 _ _ _) fun e => n ?_
    · by_contra n; push Not at n
      exact z1 ((n 0 (by norm_num)).trans (congrArg (· * _ + _) (n 1 (by norm_num))))
    · rw [dm, div_eq_iff s0] at e
      simp only [dot, Stage.next, add_mul, sum_add_distrib, mul_assoc, ← mul_sum, sum_range_succ _ 1, sum_range_one, List.getD_cons_succ, List.getD_cons_zero, pow_zero, pow_one, one_mul] at e ⊢
      rw [e]; field_simp; ring
/-- the Laurent step: an inner product of 128-entry tables becomes a product of values at 1/t and t -/
theorem laur_safe {n v} {U S : T2 K} (h : v ≠ ∑ p ∈ range n, dot 128 (U p) (S p)) :
    Safe ε (fun o => o.2 ≠ ∑ p ∈ range n, dot 128 (U p) (o.1⁻¹ ^ ·) * dot 128 (S p) (o.1 ^ ·)) (laur dK s v) := fun m => by
  refine safe_chal (hs.d 8) _ (pow_ne (n := 127 + 1 + 127) (a := fun i => if i < 127 then dK m i else if i = 127 then v else dK m (i - 1))
    (b := fun i => ∑ p ∈ range n, ∑ a ∈ range 128, ∑ b ∈ range 128, if i = 127 - a + b then U p a * S p b else 0) (m := 254) ⟨127, by norm_num, fun e => h ?_⟩ (by norm_num))
    fun t n => safe_check fun t0 e => n ?_
  · refine (by simpa using e : v = _).trans (sum_congr rfl fun p _ => sum_congr rfl fun a l => ?_)
    rw [sum_congr rfl fun b _ => if_congr (show _ ↔ a = b by have := mem_range.mp l; omega) rfl rfl, sum_ite_eq, if_pos l]
  have p : ∀ a < 128, t ^ 127 * t⁻¹ ^ a = t ^ (127 - a) := fun a l => by rw [pow_sub₀ _ t0 (by omega), inv_pow]
  refine Eq.trans ?_ ((congrArg (t ^ 127 * ·) e).trans ?_)
  · rw [sum_range_add, sum_range_succ, ← sum_range_reflect _ 127]
    simp only [mul_add, mul_sum, lt_irrefl, if_false, if_true]
    rw [add_assoc, add_comm]; congr 1; congr 1
    · exact sum_congr rfl fun i _ => by rw [if_neg (by omega), if_neg (by omega), show 127 + 1 + i - 1 = 127 + i by omega]; ring
    · refine sum_congr rfl fun i l => ?_
      have := mem_range.mp l
      rw [if_pos (by omega), mul_left_comm, p _ (by omega), mul_comm]; congr 2; omega
  · simp only [dot, mul_sum, sum_mul]
    rw [sum_comm (s := range (127 + 1 + 127))]; refine sum_congr rfl fun q _ => ?_
    rw [sum_comm, sum_comm (s := range (127 + 1 + 127))]; refine sum_congr rfl fun a l => ?_
    rw [sum_comm]; refine sum_congr rfl fun b k => ?_
    have := mem_range.mp l; have := mem_range.mp k
    simp only [mul_ite, mul_zero, sum_ite_eq', mem_range]
    rw [if_pos (by omega), pow_add, ← p a (by omega)]; ring
theorem batch_safe2 (sp : Split K) (TF : ℕ → K) (hT : Indep TF) {nc np nJ CL} {P : ℕ → Pair K} (h1 : nc ≤ 2) (h2 : np ≤ 2) (hP : ∀ k < np, (P k).c < nc)
    {B : ℕ → ℕ → ℕ → K} (hB : ∀ J g c, Bit (B J g c)) {f : ℕ → K} (hf : ∀ i, f i = ∑ c ∈ range 32, TF c * B (i / 64) (i % 64) c)
    (h : ∃ c < nc, CL c ≠ ∑ k ∈ range np with (P k).c = c, ip 11 (P k).U fun u => Sf nJ (fun J u => B J (sp.ug u) (sp.uc u)) (P k).w u + (P k).pb u) :
    Safe ε (fun o => o.2 ≠ ip (6 + nJ) o.1 f) (batch dK ⟨fun g => s.ch (g % 3), s.chv⟩ sp TF nc np CL P) := by
  set S := fun k => Sf nJ (fun J u => B J (sp.ug u) (sp.uc u)) (P k).w
  refine safe_chal (hs.d 0) _ (pow_ne h (m := 1) (by exact_mod_cast h1)) fun mu x => ?_
  refine (qrounds_safe dK (hs.d 1) (fun n rs => ∑ k ∈ range np, mu ^ (P k).c * ip n (folds rs (P k).U) (folds rs fun u => S k u + (P k).pb u))
    (fun n rs => Deg.sum _ fun k _ => Deg.cmul _ (by simpa using ip_deg _ _ _))
    (fun n rs => by simp only [folds_snoc, ip_succ n, mul_add, sum_add_distrib]) (fun e => x ?_)).bind fun r y a => safe_check fun c1 => ?_
  · rw [e, ← sum_fiberwise_of_maps_to (g := fun k => (P k).c) (t := range nc) fun k hk => mem_range.mpr (hP k (mem_range.mp hk))]
    refine sum_congr rfl fun c _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun k hk => by rw [(mem_filter.mp hk).2]; rfl
  have : ∃ k < np, dK a k ≠ mle r.1 (S k) := ex_ne (F := fun k x => mu ^ (P k).c * (mle r.1 (P k).U * (x + mle r.1 (P k).pb))) (by
    rw [← c1]; simpa [ip, ← mle_add, mle] using y.1)
  refine safe_chal (hs.d 0) _ (pow_ne this (m := 1) (by exact_mod_cast h2)) fun nu x m => safe_check fun c2 => ?_
  set w := fun J => ∑ k ∈ range np, nu ^ k * (P k).w J
  let t := fun c => ∑ g ∈ range 64, eqT (sp.xg r.1) g * ∑ J ∈ range (2 ^ nJ), w J * B J g c
  have : ∃ c < 32, dK m c ≠ t c := ex_ne (F := fun c x => eqT (sp.xc r.1) c * x) (by
    rw [← c2, ← sp.eq r.1 y.2 fun g c => ∑ J ∈ range (2 ^ nJ), w J * B J g c]
    refine fun e => x (e.trans ?_)
    rw [mle]; simp only [mle, ← folds_sum]; congr; funext u
    simp only [S, Sf, w, mul_sum, sum_mul, mul_assoc]; rw [sum_comm])
  refine safe_chal (hs.v 0 (by norm_num) le_rfl) _ (by simpa using (aff_pr 32 0 (fun j => ∑ c ∈ range 32, TF c * (dK m c - t c) ^ 2 ^ j)
    (.inr (moore hT (this.imp fun c h => ⟨h.1, sub_ne_zero.mpr h.2⟩))))) fun sg x e => x ?_
  simp only [sub_pow_char_pow, mul_sub, sum_sub_distrib, sub_eq_zero]
  refine e.trans ?_
  simp only [ip, sum_mul]; rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [mul_assoc, ← mul_sum]; congr 1
  rw [pow_add, sum_split]
  simp only [t, fr_sum (range 64), fr_sum (range (2 ^ nJ)), mul_pow, (hB _ _ _).pow, mul_sum, hf]
  rw [sum_comm (s := range 32), sum_comm]
  refine sum_congr rfl fun g hg => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => sum_congr rfl fun J _ => ?_
  have := mem_range.mp hg
  rw [show (g + 2 ^ 6 * J) / 64 = J by omega, show (g + 2 ^ 6 * J) % 64 = g by omega]
  simp only [← mul_assoc, ← sum_mul, mul_pow, w]; ring
variable {C XB c9} (hC : C.OK)
include hC
omit hs in
theorem key {A B D : T3 K} (hA : ∀ i d y, Bit (A i d y)) (hB : ∀ i d y, Bit (B i d y)) (hD : ∀ i d y, Bit (D i d y)) (n τ o Wt) :
    ∑ j ∈ range 8, (∑ d ∈ range 128, (∑ i ∈ range 4, τ i ^ 2 ^ j * C.TH i) * o d ^ 2 ^ j * ∑ y ∈ range (2 ^ n), Wt y ^ 2 ^ j *
      (C.skip (C.om d) A y * C.skip (C.om d) B y + C.skip (C.om d) D y)) ^ 2 ^ (7 - j) = (LC.CF n τ o Wt fun i d y => A i d y * B i d y + D i d y) ^ 2 ^ 7 := by
    simp only [LC.CF, ip, sum_mul, mul_sum, fr_sum]
    rw [sum_comm]; refine sum_congr rfl fun d hd => ?_
    rw [sum_comm, sum_comm (s := range 4)]; refine sum_congr rfl fun y _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun i hi => ?_
    have hd := mem_range.mp hd; have hi := mem_range.mp hi
    rw [mul_pow, mul_pow, mul_pow, (((hA i d y).mul (hB i d y)).add (hD i d y)).pow, ← LC.trace hC (hA · d y) (hB · d y) hi, ← LC.trace1 hC (hD · d y) hi,
      ← sum_add_distrib, ← sum_range_reflect _ 8]
    simp only [LC.skip_om hC hd, mul_sum (range 8)]
    refine sum_congr rfl fun j hj => ?_
    have hj := mem_range.mp hj
    have p : ∀ x : K, (x ^ 2 ^ (8 - 1 - j)) ^ 2 ^ j = x ^ 2 ^ 7 := fun x => by rw [← pow_mul, ← pow_add]; congr 2; omega
    rw [show 7 - (8 - 1 - j) = j by omega, ← add_pow_char_pow, ← mul_add]
    simp only [mul_pow, p]; ring
omit hs in
theorem skip_one (z) (X : T3 K) (y) : C.skip z (fun i d y => X i d y + 1) y = C.skip z X y + 1 := by
  have := ((Deg.sum (range 128) fun d h => C.lag_deg 7 d (mem_range.mp h)).sub (Deg.const 1)).zero (x := fun d : Fin 128 => C.om d) (s := univ) (fun a b e => by
    by_contra n; exact zero_ne_one ((prod_eq_zero (i := b.1) (by simp [Fin.val_inj, Ne.symm n]) (sub_eq_zero.mpr e)).symm.trans (hC.n7 a a.2))) (by simp)
    (fun d _ => by simpa [sub_eq_zero] using C.lag_sum (m := 7) d.2 (hC.n7 d d.2) fun _ => 1) z
  simp only [LC.skip, mul_add, sum_add_distrib, mul_one, hC.one, sub_eq_zero.mp this]
theorem kcore_safe (h9 : Draw ε ((381 : ℕ) / Fintype.card K) c9) (hX : ∀ i < 382, Deg 381 (XB i) ∧ ∑ d ∈ range 128, XB i (C.om d) = if i = 127 then 1 else 0)
    {B : ℕ → T3 K} (hB : ∀ k i d y, Bit (B k i d y)) {n n1 n2 τ o Wt x v} (hn : ∀ i < 25, n1 i < 25 ∧ n2 i < 25)
    (h : v ≠ ∑ k ∈ range 25, LC.CF n τ o (fun y => x k * Wt y) fun i d y => (B (n1 k) i d y + 1) * B (n2 k) i d y + B k i d y) :
    Safe ε (fun a => a.2.1.length = n ∧ a.2.2.2 ≠ ∑ k ∈ range 25, a.2.2.1 ^ k * mle a.2.1 (C.skip a.1 (B k))) (kcore dK s c9 C XB n n1 n2 τ o Wt x v) := by
  let M := fun k j z => ∑ y ∈ range (2 ^ n), (x k * Wt y) ^ 2 ^ j * ((C.skip z (B (n1 k)) y + 1) * C.skip z (B (n2 k)) y + C.skip z (B k) y)
  intro m
  refine safe_chal (hs.d 3) _ (pow_ne (n := 8) (a := fun j => if j < 7 then dK m j else v ^ 2 ^ 7 + ∑ j ∈ range 7, dK m j ^ 2 ^ (7 - j))
    (b := fun j => ∑ k ∈ range 25, ∑ d ∈ range 128, (∑ i ∈ range 4, τ i ^ 2 ^ j * C.TH i) * o d ^ 2 ^ j * M k j (C.om d)) (m := 7)
    (ex_ne (F := fun j x => x ^ 2 ^ (7 - j)) fun e => h (LeafProofGame.frob_inj 7 ?_)) (by norm_num)) fun ga y H => ?_
  · simp only [fr_sum (range 25), M, ← skip_one hC] at e ⊢
    rw [sum_comm (s := range 8) (t := range 25), sum_congr rfl fun k _ => key hC (fun i d y => (hB ..).add (.inr rfl)) (hB _) (hB _) n τ o _,
      sum_range_succ, sum_congr rfl fun j hj => by rw [if_pos (mem_range.mp hj)]] at e
    simp only [lt_irrefl, if_false, Nat.sub_self, pow_zero, pow_one] at e
    linear_combination e - (∑ j ∈ range 7, dK m j ^ 2 ^ (7 - j)) * two0 (K := K)
  generalize (∑ j ∈ range 8, ga ^ j * if j < 7 then dK m j else v ^ 2 ^ 7 + ∑ j ∈ range 7, dK m j ^ 2 ^ (7 - j)) = u at y ⊢
  refine safe_chal h9 _ ((Deg.sum _ fun i l => (hX i (mem_range.mp l)).1.mulc (if i < 127 then dK H i else if i = 127 then u else dK H (i - 1))).pr
    (g := fun z => ∑ j ∈ range 8, ∑ k ∈ range 25, (∑ d ∈ range 128, C.lag 7 z d * C.cj ga τ o j d) * M k j z) (Deg.sum _ fun j _ => Deg.sum _ fun k _ =>
      (Deg.sum _ fun d h => (C.lag_deg 7 d (mem_range.mp h)).mulc _).mul (Deg.sum _ fun y _ => Deg.cmul _ ((((C.skip_deg _ y).add (Deg.const 1)).mul (C.skip_deg _ y)).add
        ((C.skip_deg _ y).le (by norm_num))))) fun e => y ?_) fun z y => ?_
  · have := sum_congr (rfl : range 128 = _) fun d _ => congrFun e (C.om d)
    rw [sum_comm, sum_congr rfl fun i l => by rw [← sum_mul, (hX i (mem_range.mp l)).2], sum_comm] at this
    simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_range, Nat.reduceLT, if_true, lt_irrefl, if_false] at this
    refine this.trans (sum_congr rfl fun j _ => ?_)
    rw [sum_comm, mul_sum]; refine sum_congr rfl fun k _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun d l => ?_
    rw [show ∑ e ∈ range 128, _ = _ from C.lag_sum (m := 7) (mem_range.mp l) (hC.n7 d (mem_range.mp l)) _, LC.cj]; ring
  generalize hG : (fun k y => ∑ j ∈ range 8, (∑ d ∈ range 128, C.lag 7 z d * C.cj ga τ o j d) * (x k * Wt y) ^ 2 ^ j) = G
  simp only [fun k y => congrFun (congrFun hG k) y]
  refine (safe_rounds (hs.d 2 (a := (3 : ℕ))) (fun t rs v => v ≠ ∑ y ∈ range (2 ^ t), ∑ k ∈ range 25, folds rs (G k) y *
    ((folds rs (C.skip z (B (n1 k))) y + 1) * folds rs (C.skip z (B (n2 k))) y + folds rs (C.skip z (B k)) y)) (fun k rs v m i => ?_) n [] _ fun e => y (e.trans ?_)).bind
    fun r w b => safe_check fun c1 => safe_chal (hs.d 5) _ (pow_ne (n := 25) (a := dK b) (b := fun k => mle r.1 (C.skip z (B k))) (m := 24) ?_ (by norm_num)) fun al n => ⟨by simpa using w.2, n⟩
  · simp only [folds_snoc, not_not]
    refine Deg.pr ((Deg.const _).add (Deg.id.mul ((Deg.const _).add (Deg.id.mul (Deg.lin _ _))))) (Deg.sum _ fun y _ => Deg.sum _ fun _ _ =>
      (fold_deg _ y).mul ((((fold_deg _ y).add (Deg.const 1)).mul (fold_deg _ y)).add ((fold_deg _ y).le (by norm_num)))) fun e => i ?_
    have e0 := congrFun e 0; have e1 := congrFun e 1
    simp only [fold_zero, fold_one, cub] at e0 e1
    rw [sum_pow, sum_add_distrib, ← e0, ← e1]
    linear_combination -(dK m 0 + dK m 1 + dK m 2) * two0 (K := K)
  · simp only [folds_nil, ← hG, M, sum_mul (range 8), mul_sum (range (2 ^ n)), mul_assoc]
    rw [sum_comm, sum_comm (s := range 8)]; exact sum_congr rfl fun _ _ => sum_comm
  · by_contra n; push Not at n
    refine w.1 (c1.trans ?_)
    rw [pow_zero, sum_range_one]
    exact sum_congr rfl fun k l => by have l := mem_range.mp l; rw [n _ l, n _ (hn k l).1, n _ (hn k l).2]; rfl
end TowerProofs
