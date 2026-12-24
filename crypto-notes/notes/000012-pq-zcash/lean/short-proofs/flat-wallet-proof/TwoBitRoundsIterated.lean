import PairedRounds
import BackEndCommonLemmas

/-! Two bits a round, iterated (Q, Hh, Ee), pads allowed; an odd last bit is a
plain round.  A coin c gives the pair κ c. -/
open Polynomial Finset
namespace SampledLists
open Pt
open UniformProbability (Pr Pr_mono Pr_false)
variable {K : Type} [Field K] [Fintype K]
local notation "q" => (Fintype.card K : ℚ)
abbrev M2 (K : Type) := Fin 3 → Fin 3 → K
/-- a coin law under which a nonzero form of bidegree (2,2) vanishes with chance ≤ ε -/
structure Coin2 (K : Type) [Field K] [Fintype K] where
  C : Type
  fin : Fintype C
  κ : C → K × K
  ε : ℚ
  ok : ∀ d : M2 K, d ≠ 0 → @Pr C fin (fun c => bi d (κ c).1 (κ c).2 = 0) ≤ ε
/-- (x, x^n), n ≥ 3: 2 + 2n roots -/
def coinPow (K : Type) [Field K] [Fintype K] (n : ℕ) (hn : 3 ≤ n) : Coin2 K where
  C := K
  fin := inferInstance
  κ x := (x, x ^ n)
  ε := (2 + 2 * n : ℕ) / Fintype.card K
  ok d h := by
    obtain ⟨a, h⟩ := Function.ne_iff.1 h
    obtain ⟨b, h⟩ := Function.ne_iff.1 h
    refine le_trans (Pr_mono fun x e => ?_) (Pr_poly (g := ∑ a : Fin 3, ∑ b : Fin 3, monomial (a + n * b) (d a b))
      (fun z => h ?_) (natDegree_sum_le_of_forall_le _ _ fun a _ => natDegree_sum_le_of_forall_le _ _ fun b _ =>
        (natDegree_monomial_le _).trans (by have := Nat.mul_le_mul_left n (Nat.le_of_lt_succ b.2); omega)))
    · simpa only [bi, eval_finsetSum, eval_monomial, pow_add, pow_mul, mul_comm (d _ _)] using e
    · have := congrArg (coeff · (a + n * b)) z
      have k : ∀ a' b' : Fin 3, (a' + n * b' = a + n * b) ↔ b' = b ∧ a' = a := fun a' b' => by
        fin_cases b <;> fin_cases b' <;> simp [Fin.ext_iff] <;> omega
      simpa [coeff_monomial, k, ite_and] using this
/-- two independent coins -/
def coinTwo (K : Type) [Field K] [Fintype K] : Coin2 K :=
  ⟨K × K, inferInstance, Prod.swap, (2 * 2 : ℕ) / Fintype.card K, fun _ h => Pr_bi h⟩

def p1 (c : Fin 3 → K) (x : K) : K := ∑ a : Fin 3, x ^ (a : ℕ) * c a
lemma bi3 (c : M2 K) (x y : K) : bi c x y = ∑ a : Fin 3, ∑ b : Fin 3, x ^ (a : ℕ) * y ^ (b : ℕ) * c a b := rfl
variable (a0 : Fin 3) (Z : Coin2 K)
def up1 (μ h : Fin 3 → K) (x v : K) : K := p1 h x + x ^ (a0 : ℕ) * (v - ∑ a, μ a * h a)
def iter2 : (l : ℕ) → (Fin l → Fin 3 → K) → K → Pt ((Fin l → K) × K)
  | 0, _, v => ret (Fin.elim0, v)
  | 1, μ, v => round (2 / q) (Fin 3 → K) K inferInstance fun h x => ret (fun _ => x, up1 a0 (μ 0) h x v)
  | l + 2, μ, v => round Z.ε (M2 K) Z.C Z.fin fun h c =>
      (iter2 l (fun b => μ b.succ.succ) (up2 a0 a0 (fun a b => μ 0 a * μ 1 b) h (Z.κ c).1 (Z.κ c).2 v)).bind
        fun o => ret (Fin.cons (Z.κ c).1 (Fin.cons (Z.κ c).2 o.1), o.2)
/-- the rider with pads (pad n = pads of the round at which n bits are left) -/
def rid2 (pad : ℕ → M2 K) : (l : ℕ) → (Fin l → Fin 3 → K) → (Fin l → K) → K → K
  | 0, _, _, ρ => ρ
  | 1, μ, x, ρ => up1 a0 (μ 0) (pad 1 0) (x 0) ρ
  | l + 2, μ, x, ρ => rid2 pad l (fun b => μ b.succ.succ) (fun b => x b.succ.succ)
      (up2 a0 a0 (fun a b => μ 0 a * μ 1 b) (pad (l + 2)) (x 0) (x 1) ρ)
lemma rid2_zero : ∀ l μ (x : Fin l → K) ρ, rid2 a0 0 l μ x ρ = (∏ b, x b ^ (a0 : ℕ)) * ρ
  | 0, _, _, _ => by simp [rid2]
  | 1, _, _, _ => by simp [rid2, up1, p1]
  | l + 2, _, _, _ => by rw [rid2, rid2_zero]; simp [up2, bi, Fin.prod_univ_succ]; ring
lemma Coin2.pos : 0 ≤ Z.ε := le_trans (@UniformProbability.Pr_nonneg _ Z.fin _) (Z.ok 1 one_ne_zero)
lemma iter2_triv : ∀ l μ (v : K), Holds (fun _ => True) (iter2 a0 Z l μ v) ∧ Wins (fun _ => True) (iter2 a0 Z l μ v)
  | 0, _, _ => ⟨.ret trivial, .ret trivial⟩
  | 1, _, _ => ⟨.round (fun _ _ => False) (fun _ => by rw [Pr_false (by simp)]; positivity) fun _ _ _ => .ret trivial,
      .round 0 fun _ => .ret trivial⟩
  | l + 2, _, _ => ⟨.round (fun _ _ => False) (fun _ => by rw [@Pr_false _ Z.fin _ (by simp)]; exact Z.pos)
      fun _ _ _ => (iter2_triv l _ _).1.bind fun _ _ => .ret trivial,
      .round 0 fun _ => (iter2_triv l _ _).2.bind fun _ _ => .ret trivial⟩

lemma p1_inj (h3 : 2 < Fintype.card K) {c d : Fin 3 → K} (h : ∀ x, p1 c x = p1 d x) : c = d := by
  by_contra n
  have := Pr_pow (w := 3) (sub_ne_zero.2 n)
  simp only [Pi.sub_apply, mul_sub, sum_sub_distrib, sub_eq_zero, show ∀ x : K, (∑ a : Fin 3, x ^ (a : ℕ) * c a =
    ∑ a : Fin 3, x ^ (a : ℕ) * d a) = True from fun x => eq_true (h x), Pr] at this
  rw [div_le_div_iff_of_pos_right (by positivity)] at this
  simp at this; omega
lemma p1_poly (c : Fin 3 → K) : ∃ g : K[X], g.natDegree ≤ 2 ∧ ∀ x, p1 c x = g.eval x :=
  ⟨C (c 2) * X ^ 2 + C (c 1) * X + C (c 0), natDegree_quadratic_le, fun x => by simp [p1, Fin.sum_univ_three]; ring⟩

variable {V : Type} (fo : K → V → V → V)
def f1 {l : ℕ} (x : K) (T : (Fin (l + 1) → Bool) → V) (c : Fin l → Bool) : V :=
  fo x (T (Fin.cons false c)) (T (Fin.cons true c))
def fall : (l : ℕ) → (Fin l → K) → ((Fin l → Bool) → V) → V
  | 0, _, T => T Fin.elim0
  | l + 1, x, T => fall l (Fin.tail x) (f1 fo (x 0) T)
/-- one fold is quadratic in the coin and μ reads the weighted sum of the two ends -/
def Step (P : V → K) (μ : Fin 3 → K) (w : Bool → K) : Prop :=
  μ a0 = 1 ∧ ∀ u t, ∃ c, (∀ x, P (fo x u t) = p1 c x) ∧ ∑ a, μ a * c a = w false * P u + w true * P t
variable {a0 fo} {P : V → K} (h3 : 2 < Fintype.card K)
  (cm : ∀ x y a b c d, fo y (fo x a b) (fo x c d) = fo x (fo y a c) (fo y b d))
include h3 cm
lemma stepTwo {μ ν w w'} (s : Step a0 fo P μ w) (s' : Step a0 fo P ν w') (a b c d : V) : ∃ k : M2 K,
    (∀ x y, P (fo y (fo x a b) (fo x c d)) = bi k x y) ∧ ∑ i, ∑ j, μ i * ν j * k i j =
      w' false * (w false * P a + w true * P b) + w' true * (w false * P c + w true * P d) := by
  obtain ⟨k, hk⟩ := bi_exists (e := 2) h3 (fun x y => P (fo y (fo x a b) (fo x c d)))
    (fun y => by obtain ⟨e, e1, -⟩ := s.2 (fo y a c) (fo y b d); simpa only [cm _ y, e1] using p1_poly e)
    (fun x => by obtain ⟨e, e1, -⟩ := s'.2 (fo x a b) (fo x c d); simpa only [e1] using p1_poly e)
  obtain ⟨e, e1, e2⟩ := s.2 a b
  obtain ⟨f, f1, f2⟩ := s.2 c d
  have := p1_inj h3 (c := fun i => ∑ j, ν j * k i j) (d := fun i => w' false * e i + w' true * f i) fun x => by
    obtain ⟨g, g1, g2⟩ := s'.2 (fo x a b) (fo x c d)
    obtain rfl := p1_inj h3 (c := g) (d := fun j => ∑ i : Fin 3, x ^ (i : ℕ) * k i j) fun y => by
      rw [← g1, hk, bi3]; simp only [p1, Fin.sum_univ_three]; ring
    rw [e1, f1] at g2
    simp only [p1, Fin.sum_univ_three] at g2 ⊢
    linear_combination g2
  refine ⟨k, hk, ?_⟩
  have t := congrFun this
  simp only [mul_assoc, ← mul_sum, t, ← e2, ← f2]
  simp only [Fin.sum_univ_three]; ring

theorem iter2_rd (pad : ℕ → M2 K) : ∀ l (μ : Fin l → Fin 3 → K) (w : Fin l → Bool → K)
    (T : (Fin l → Bool) → V) (ρ : K), (∀ b, Step a0 fo P (μ b) (w b)) →
    Rd (iter2 a0 Z l μ) (fun _ => True) (∑ c, (∏ b, w b (c b)) * P (T c) + ρ)
      fun x => P (fall fo l x T) + rid2 a0 pad l μ x ρ
  | 0, _, _, T, ρ, _ => by
    have : ∑ c, (∏ b : Fin 0, (1 : K)) * P (T c) = P (T Fin.elim0) := by simp; congr
    simp only [Fin.prod_univ_zero] at this ⊢
    rw [this]; exact ⟨fun _ h => .ret fun _ => h, .ret fun _ => rfl⟩
  | 1, μ, w, T, ρ, s => by
    obtain ⟨c, c1, c2⟩ := (s 0).2 (T (Fin.cons false Fin.elim0)) (T (Fin.cons true Fin.elim0))
    have e : ∑ c, (∏ b, w b (c b)) * P (T c) = ∑ a, μ 0 a * c a := by rw [c2, sum_cube]; simp; congr
    have f : ∀ x : K, P (fall fo 1 (fun _ => x) T) = p1 c x := c1
    have m := (s 0).1
    rw [e]
    refine ⟨fun v n => .round (fun h x => up1 a0 (μ 0) h x v = p1 c x + up1 a0 (μ 0) (pad 1 0) x ρ) (fun h => ?_)
      fun _ x k => .ret fun _ => by rw [← f] at k; exact k, .round (c + pad 1 0) fun x => .ret fun _ => ?_⟩
    · refine le_trans (Pr_mono fun x k => ?_) ((Pr_pow (w := 3) (c := h - c - pad 1 0 + Pi.single a0
        (v - ρ - ∑ a, μ 0 a * (h a - pad 1 0 a))) fun z => n ?_).trans (by norm_num))
      · simp only [up1, p1, Pi.add_apply, Pi.sub_apply, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib,
          Pi.single_apply, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true] at k ⊢
        linear_combination k
      · have := congrArg (fun d => ∑ a, μ 0 a * d a) z
        simp only [Pi.add_apply, Pi.sub_apply, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, Pi.zero_apply,
          Pi.single_apply, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true, m, sum_const_zero] at this
        linear_combination this
    · show up1 a0 _ _ x _ = P (fall fo 1 (fun _ => x) T) + up1 a0 (μ 0) (pad 1 0) x ρ
      rw [f]; simp only [up1, p1, Pi.add_apply, mul_add, sum_add_distrib]; ring
  | l + 2, μ, w, T, ρ, s => by
    choose k k1 k2 using fun c : Fin l → Bool => stepTwo h3 cm (s 0) (s 1) (T (Fin.cons false (Fin.cons false c)))
      (T (Fin.cons true (Fin.cons false c))) (T (Fin.cons false (Fin.cons true c))) (T (Fin.cons true (Fin.cons true c)))
    let g : M2 K := fun i j => ∑ c, (∏ b : Fin l, w b.succ.succ (c b)) * k c i j
    have e : ∑ c, (∏ b, w b (c b)) * P (T c) = ∑ i, ∑ j, μ 0 i * μ 1 j * g i j := by
      rw [sum_cube, sum_cube]
      simp only [Fin.sum_univ_three, g, mul_sum, ← sum_add_distrib] at k2 ⊢
      refine sum_congr rfl fun c _ => ?_
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.succ_zero_eq_one]
      linear_combination -(∏ b : Fin l, w b.succ.succ (c b)) * k2 c
    have f : ∀ x y, ∑ c, (∏ b : Fin l, w b.succ.succ (c b)) * P (f1 fo y (f1 fo x T) c) = bi g x y := fun x y => by
      simp only [f1, k1, bi3, Fin.sum_univ_three, g, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun c _ => by ring
    have ih := fun x y => iter2_rd pad l (fun b => μ b.succ.succ) (fun b => w b.succ.succ) (f1 fo y (f1 fo x T))
      (up2 a0 a0 (fun a b => μ 0 a * μ 1 b) (pad (l + 2)) x y ρ) fun b => s _
    simp only [f] at ih
    have lin : ∀ (h p : M2 K) x y v r, up2 a0 a0 (fun a b => μ 0 a * μ 1 b) (h + p) x y (v + r) =
        up2 a0 a0 (fun a b => μ 0 a * μ 1 b) h x y v + up2 a0 a0 (fun a b => μ 0 a * μ 1 b) p x y r :=
      fun _ _ _ _ _ _ => by simp only [up2, bi, Pi.add_apply, mul_add, sum_add_distrib]; ring
    have R := round2 a0 a0 (fun a b => μ 0 a * μ 1 b) (by simp only [(s _).1, mul_one]) g
    rw [e]
    refine ⟨fun v n => .round _ (fun h => ?_) fun h c (k : ¬ _ = _) =>
      ((ih _ _).sound _ k).bind fun o a => .ret a, .round (g + pad (l + 2)) fun c => ?_⟩
    · obtain ⟨d, d0, d1⟩ := (R (h - pad (l + 2)) 0 (v - ρ)).1 fun z => n (by linear_combination z)
      refine le_trans (@Pr_mono _ Z.fin _ _ fun c k => ?_) (Z.ok d d0)
      have := lin (h - pad (l + 2)) (pad (l + 2)) (Z.κ c).1 (Z.κ c).2 (v - ρ) ρ
      rw [sub_add_cancel, sub_add_cancel] at this
      linear_combination k - this - d1 (Z.κ c).1 (Z.κ c).2
    · have := (R g 0 0).2 (Z.κ c).1 (Z.κ c).2
      rw [add_zero, mul_zero, add_zero] at this
      rw [lin, this]
      exact (ih _ _).compl.bind fun o a => .ret a

omit cm
variable {A B : Type} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
omit h3 in
def fo2 (wa wb : K → Bool → K) (x : K) (u t : A × B) : A × B :=
  (wa x false • u.1 + wa x true • t.1, wb x false • u.2 + wb x true • t.2)
omit h3 in
lemma fall2 (wa wb : K → Bool → K) : ∀ l (x : Fin l → K) (T : _ → A) (T' : _ → B),
    fall (fo2 wa wb) l x (fun c => (T c, T' c)) = (tfold wa x T, tfold wb x T')
  | 0, _, _, _ => by simp [fall, tfold_zero]
  | l + 1, x, T, T' => by
    rw [← Fin.cons_self_tail x, tfold_cons, tfold_cons, ← fall2]; rfl
omit h3 in
lemma fo2_cm (wa wb : K → Bool → K) (x y) (a b c d : A × B) : fo2 wa wb y (fo2 wa wb x a b) (fo2 wa wb x c d) =
    fo2 wa wb x (fo2 wa wb y a c) (fo2 wa wb y b d) := by ext <;> simp only [fo2] <;> module
variable {l : ℕ} (pad : ℕ → M2 K)
/-- **Q** -/
theorem Q_rd {P : A → K} (hP : Deg P 2) (τ : Fin l → K) (T : _ → A) (ρ : K) :
    Rd (iter2 0 Z l fun b => ![1, τ b, τ b]) (fun _ => True) (∑ c, (∏ b, eqw (τ b) (c b)) * P (T c) + ρ)
      fun x => P (tfold eqw x T) + rid2 0 pad l (fun b => ![1, τ b, τ b]) x ρ := by
  have := iter2_rd Z (a0 := 0) (P := fun z : A × A => P z.1) h3 (fo2_cm eqw eqw) pad l (fun b => ![1, τ b, τ b])
    (fun b => eqw (τ b)) (fun c => (T c, T c)) ρ fun b => ⟨rfl, fun u t => by
      obtain ⟨g, g1, g2⟩ := hP u.1 t.1
      have k : ∀ x, P ((1 - x) • u.1 + x • t.1) = p1 (fun a => g.coeff a) x := fun x => by
        rw [g2, eval_eq_sum_range' (Nat.lt_succ_of_le g1), Finset.sum_range]; simp only [p1, mul_comm]
      have k0 := k 0
      have k1 := k 1
      refine ⟨_, k, ?_⟩
      simp [p1, Fin.sum_univ_three, eqw] at k0 k1 ⊢
      rw [k0, k1]; ring⟩
  simpa only [fall2] using this
variable (β : A →ₗ[K] B →ₗ[K] K) (T : (Fin l → Bool) → A) (T' : (Fin l → Bool) → B) (ρ : K)
/-- **Hh** -/
theorem Hh_rd : Rd (iter2 1 Z l fun _ => ![0, 1, 0]) (fun _ => True) (∑ c, β (T c) (T' c) + ρ)
    fun x => β (tfold tw x T) (tfold tws x T') + rid2 1 pad l (fun _ => ![0, 1, 0]) x ρ := by
  have := iter2_rd Z (a0 := 1) (P := fun z : A × B => β z.1 z.2) h3 (fo2_cm tw tws) pad l (fun _ => ![0, 1, 0])
    (fun _ _ => 1) (fun c => (T c, T' c)) ρ fun b => ⟨rfl, fun u t =>
      ⟨![β u.1 t.2, β u.1 u.2 + β t.1 t.2, β t.1 u.2], fun x => by
        simp [p1, Fin.sum_univ_three, fo2, tw, tws]; ring, by simp [Fin.sum_univ_three]⟩⟩
  simpa only [fall2, prod_const_one, one_mul] using this
/-- **Ee** (μ_0 = 2 = 0 in characteristic 2) -/
theorem Ee_rd : Rd (iter2 1 Z l fun _ => ![2, 1, 1]) (fun _ => True) (∑ c, β (T c) (T' c))
    fun x => β (tfold eqw x T) (tfold eqw x T') := by
  have := iter2_rd Z (a0 := 1) (P := fun z : A × B => β z.1 z.2) h3 (fo2_cm eqw eqw) 0 l (fun _ => ![2, 1, 1])
    (fun _ _ => 1) (fun c => (T c, T' c)) 0 fun b => ⟨rfl, fun u t =>
      ⟨![β u.1 u.2, β u.1 (t.2 - u.2) + β (t.1 - u.1) u.2, β (t.1 - u.1) (t.2 - u.2)], fun x => by
        simp [p1, Fin.sum_univ_three, fo2, eqw]; ring, by simp [Fin.sum_univ_three]; ring⟩⟩
  simpa only [fall2, prod_const_one, one_mul, rid2_zero, mul_zero, add_zero] using this
omit h3 in
/-- state N: a nonzero table keeps a nonzero eq-fold -/
theorem aliveEqFold (a0) : ∀ l μ (v : K) (T : (Fin l → Bool) → A), T ≠ 0 →
    Holds (fun o => tfold eqw o.1 T ≠ 0) (iter2 a0 Z l μ v)
  | 0, _, _, T, h => .ret fun e => h (funext fun c => by
      rw [tfold_zero] at e; rw [Subsingleton.elim c Fin.elim0]; exact e)
  | 1, _, _, T, h => .round (fun _ x => fold1 eqw x T = 0)
      (fun _ => (Pr_fold1 oneRoot_eqw h).trans (by gcongr; norm_num)) fun _ x hx => .ret fun e => hx (funext fun c => by
        have := tfold_cons eqw x Fin.elim0 T
        rw [tfold_zero, show Fin.cons x Fin.elim0 = fun _ : Fin 1 => x from funext fun i => by fin_cases i; rfl] at this
        rw [Subsingleton.elim c Fin.elim0]; exact this.symm.trans e)
  | l + 2, _, _, T, h => by
    refine .round (fun _ c => fold1 eqw (Z.κ c).2 (fold1 eqw (Z.κ c).1 T) = 0) (fun _ => ?_)
      fun _ _ hx => (aliveEqFold a0 l _ _ _ hx).bind fun o ho => .ret (by rwa [tfold_cons, tfold_cons])
    obtain ⟨c, hc⟩ := Function.ne_iff.1 h
    obtain ⟨f, hf⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff K _).1 hc)
    let t := fun i j => f (T (Fin.cons i (Fin.cons j (Fin.tail (Fin.tail c)))))
    have k : ∀ x y, bi ![![t false false, t false true - t false false, 0], ![t true false - t false false,
        t true true - t true false - t false true + t false false, 0], 0] x y =
        f (fold1 eqw y (fold1 eqw x T) (Fin.tail (Fin.tail c))) := fun x y => by
      simp [bi, Fin.sum_univ_three, fold1, eqw, t]; ring
    refine le_trans (@Pr_mono _ Z.fin _ _ fun c e => (k _ _).trans (by rw [e]; simp)) (Z.ok _ fun z => hf ?_)
    have := k (if c 0 then 1 else 0) (if Fin.tail c 0 then 1 else 0)
    rw [z] at this
    rw [← Fin.cons_self_tail c, ← Fin.cons_self_tail (Fin.tail c)]
    revert this
    cases c 0 <;> cases Fin.tail c 0 <;> simp [bi, fold1, eqw] <;> exact Eq.symm

omit h3
/-- tail with one coin, ro_i = r^(2^i): 2^(n-1) roots -/
def tail1 (n : ℕ) (v : K) : Pt (((Fin n → K) × (Fin n → K)) × K) :=
  round ((2 ^ (n - 1) : ℕ) / q) (Fin n → K) K inferInstance fun m r =>
    ret ((m, fun i => r ^ 2 ^ (i : ℕ)), v + ∑ i : Fin n, r ^ 2 ^ (i : ℕ) * m i)
theorem tail1_rd {n : ℕ} (A B : Fin n → K) (ρ : K) : Rd (tail1 n) (fun _ => True) (∑ i, A i * B i + ρ)
    fun o => ∑ i, o.1 i * B i + ∑ i, o.2 i * A i + ρ := by
  refine ⟨fun v hv => .round _ (fun m => le_trans (Pr_mono fun r (e : _ = _) => ?_) (Pr_poly (g :=
    C (v - ∑ i, m i * B i - ρ) + ∑ i : Fin n, monomial (2 ^ (i : ℕ)) (m i - A i)) (fun z => hv ?_) ?_))
    fun _ _ h => .ret fun _ => h, .round A fun r => .ret fun _ => by ring⟩
  · simp only [eval_add, eval_C, eval_finsetSum, eval_monomial, mul_comm (_ - _), mul_sub, sum_sub_distrib]
    linear_combination e
  · obtain rfl : m = A := funext fun j => by
      have := congrArg (coeff · (2 ^ (j : ℕ))) z
      simpa [coeff_monomial, coeff_C, Fin.val_inj, sub_eq_zero, -map_sub, -map_sum] using this
    simp only [sub_self, map_zero, sum_const_zero, add_zero, C_eq_zero] at z
    linear_combination z
  · exact (natDegree_add_le _ _).trans (max_le (by simp [-map_sub]) (natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_monomial_le _).trans (Nat.pow_le_pow_right two_pos (by omega))))
end SampledLists
#print axioms SampledLists.Q_rd
#print axioms SampledLists.Hh_rd
#print axioms SampledLists.Ee_rd
#print axioms SampledLists.aliveEqFold
#print axioms SampledLists.tail1_rd
