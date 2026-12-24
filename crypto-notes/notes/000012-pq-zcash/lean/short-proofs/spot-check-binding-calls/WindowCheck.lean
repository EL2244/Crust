import Mathlib
import WindowTheorem

open Finset

/-! ### A checker for the window condition, in integers, with its proof of soundness

For θ = a/b, each stratum gets a table that bounds Σ and the moment at every count. Two machines
combine the tables: an exact knapsack, and its Lagrangian relaxation. -/
namespace SpotCheckBinding.CascadeBinding
open CascadePassMoment

/-! Moments. -/
section moments
variable {P : ℝ}

lemma binE_mono (hP : 1 ≤ P) {m : ℕ} {f g : ℕ → ℝ} (h : ∀ k ≤ m, f k ≤ g k) : binE m P f ≤ binE m P g := by
  have : 0 ≤ 1 - 1 / P := sub_nonneg.2 ((div_le_one (by linarith)).2 hP)
  refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h k (by simpa [Nat.lt_succ_iff] using hk)) ?_) (by positivity)
  have : 0 ≤ P := by linarith
  positivity

lemma binE_one (m : ℕ) : binE m P (fun _ => 1) = 1 := by
  have := add_pow (1 / P) (1 - 1 / P) m
  rw [add_sub_cancel, one_pow] at this
  exact (sum_congr rfl fun _ _ => by ring).trans this.symm

lemma binE_lin (m : ℕ) (x : ℝ) (f g : ℕ → ℝ) :
    binE m P (fun k => x * f k + g k) = x * binE m P f + binE m P g := by
  simp only [binE, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring

lemma binE_mul (m : ℕ) (g : ℕ → ℝ) :
    binE (m + 1) P (fun k => k * g k) = (m + 1) / P * binE m P fun k => g (k + 1) := by
  rw [binE, sum_range_succ', binE, mul_sum]
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_add_right]
  refine sum_congr rfl fun k _ => ?_
  have : ((m + 1 : ℕ) : ℝ) * m.choose k = (m + 1).choose (k + 1) * (k + 1 : ℕ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq m k
  push_cast at this ⊢
  linear_combination (-(1 / P) ^ (k + 1) * (1 - 1 / P) ^ (m - k) * g (k + 1)) * this

/-- P^a E[(c + Bin(n - c, 1/P))^a]. -/
def NN (n P : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | a + 1, c => c * P * NN n P a c + (n - c) * NN n P a (c + 1)

lemma NN_eq (n P : ℕ) (hP : 0 < P) : ∀ a c, c ≤ n →
    binE (n - c) P (fun k => ((c : ℝ) + k) ^ a) * P ^ a = NN n P a c
  | 0, c, _ => by simp [binE_one, NN]
  | a + 1, c, h => by
    have e : (fun k : ℕ => ((c : ℝ) + k) ^ (a + 1)) = fun k : ℕ => (c : ℝ) * ((c : ℝ) + k) ^ a + (k : ℝ) * ((c : ℝ) + k) ^ a := by
      funext k; ring
    have hP' : (P : ℝ) ≠ 0 := by positivity
    rw [e, binE_lin, NN]; push_cast; rw [← NN_eq n P hP a c h]
    rcases h.eq_or_lt with rfl | h'
    · simp [binE]; ring
    · obtain ⟨m, hm⟩ : ∃ m, n - c = m + 1 := ⟨n - c - 1, by omega⟩
      rw [← NN_eq n P hP a (c + 1) h', show n - (c + 1) = m by omega, hm, binE_mul]
      have : (fun k : ℕ => ((c : ℝ) + (k + 1 : ℕ)) ^ a) = fun k : ℕ => (((c + 1 : ℕ) : ℝ) + k) ^ a := by
        funext k; push_cast; ring
      rw [this]; push_cast; field_simp; ring

lemma NN_succ (n P : ℕ) (hP : 0 < P) : ∀ a c, NN n P a c ≤ NN n P a (c + 1)
  | 0, _ => le_rfl
  | a + 1, c => by
    have h1 := Nat.mul_le_mul_left (c * P) (NN_succ n P hP a c)
    have h2 := Nat.mul_le_mul_left (n - (c + 1)) (NN_succ n P hP a (c + 1))
    have h3 := Nat.mul_le_mul_right (NN n P a (c + 1)) (show n - c ≤ n - (c + 1) + P by omega)
    simp only [NN]; nlinarith

lemma NN_le (n P : ℕ) (hP : 0 < P) : ∀ a c, NN n P a c ≤ ((c + a) * P + n) ^ a
  | 0, _ => le_rfl
  | a + 1, c => by
    have h1 := Nat.mul_le_mul_left (c * P) (NN_succ n P hP a c)
    have h2 := NN_le n P hP a (c + 1)
    rw [show c + 1 + a = c + (a + 1) by ring] at h2
    rw [NN, pow_succ']
    refine le_trans ?_ (Nat.mul_le_mul (show c * P + (n - c) ≤ _ from
      add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)) h2)
    rw [add_mul]; omega

/-- The factor of a stratum in the window condition. -/
noncomputable def mom (n σ : ℕ) (θ : ℝ) (c : ℕ) : ℝ :=
  binE (n - c) (2 ^ σ) fun k => (((c : ℝ) + k) / n) ^ θ

lemma mom_nonneg (n σ θ c) : 0 ≤ mom n σ θ c := by
  have := binE_mono (P := 2 ^ σ) (one_le_pow₀ one_le_two) (m := n - c) (f := fun _ => 0)
    (g := fun k => (((c : ℝ) + k) / n) ^ θ) fun k _ => by positivity
  simpa [binE, mom] using this

lemma mom_le_one {n c : ℕ} (σ) {θ : ℝ} (hθ : 0 ≤ θ) (h : c ≤ n) : mom n σ θ c ≤ 1 := by
  rw [← binE_one (P := 2 ^ σ) (n - c)]
  refine binE_mono (one_le_pow₀ one_le_two) fun k hk => Real.rpow_le_one (by positivity)
    (div_le_one_of_le₀ ?_ (by positivity)) hθ
  exact_mod_cast (by omega : c + k ≤ n)

/-- Jensen's inequality. -/
lemma mom_pow {n c : ℕ} (σ a b : ℕ) (hb : 0 < b) (h : c ≤ n) :
    mom n σ (a / b) c ^ b * ((n * 2 ^ σ) ^ a : ℕ) ≤ NN n (2 ^ σ) a c := by
  have hq : (0 : ℝ) ≤ 1 - 1 / 2 ^ σ := sub_nonneg.2 ((div_le_one (by positivity)).2 (one_le_pow₀ one_le_two))
  have j := Real.pow_arith_mean_le_arith_mean_pow (range (n - c + 1))
    (fun k => ((n - c).choose k : ℝ) * ((1 / 2 ^ σ) ^ k * (1 - 1 / 2 ^ σ) ^ (n - c - k)))
    (fun k => (((c : ℝ) + k) / n) ^ ((a : ℝ) / b)) (fun _ _ => by positivity)
    (by simpa [binE] using binE_one (P := 2 ^ σ) (n - c)) (fun _ _ => by positivity) b
  rw [← NN_eq n _ (by positivity) a c h, mom, binE, binE]
  simp only [mul_assoc] at j ⊢
  push_cast
  refine (mul_le_mul_of_nonneg_right j (by positivity)).trans ?_
  rw [mul_pow, ← mul_assoc, sum_mul _ _ ((n : ℝ) ^ a)]
  refine mul_le_mul_of_nonneg_right (sum_le_sum fun k _ => ?_) (by positivity)
  rw [← Real.rpow_natCast (_ ^ _) b, ← Real.rpow_mul (by positivity),
    div_mul_cancel₀ _ (by positivity), Real.rpow_natCast, mul_assoc, mul_assoc, mul_assoc]
  gcongr
  rcases eq_or_ne ((n : ℝ) ^ a) 0 with e | e
  · rw [e, mul_zero]; positivity
  · rw [div_pow, div_mul_cancel₀ _ e]

/-- With no right call and θ = 1/b: some digest must be lucky. -/
lemma mom_zero (n σ b : ℕ) (hb : 0 < b) :
    mom n σ ((1 : ℕ) / b) 0 ^ b * ((2 ^ σ) ^ b * n : ℕ) ≤ (n ^ b : ℕ) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by positivity
  have h1 := NN_eq n (2 ^ σ) (by positivity) 1 0 n.zero_le
  have h2 := binE_lin (P := 2 ^ σ) n ((n : ℝ)⁻¹ ^ ((b : ℝ)⁻¹)) (fun k => k) fun _ => 0
  have h3 : mom n σ ((1 : ℕ) / b) 0 ≤ (n : ℝ)⁻¹ ^ ((b : ℝ)⁻¹) * (n / 2 ^ σ) := by
    simp only [NN, Nat.cast_zero, zero_add, pow_one, Nat.sub_zero, zero_mul, mul_one] at h1
    push_cast at h1
    rw [← (eq_div_iff (by positivity)).2 h1, ← add_zero (_ * _),
      show (0 : ℝ) = binE n (2 ^ σ) fun _ => 0 by simp [binE], ← h2]
    refine binE_mono (one_le_pow₀ one_le_two) fun k _ => ?_
    simp only [Nat.cast_zero, zero_add, Nat.cast_one, one_div, add_zero]
    rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity), mul_comm]
    gcongr
    rcases k.eq_zero_or_pos with rfl | hk
    · simp [Real.zero_rpow, hb.ne']
    · exact Real.rpow_le_self_of_one_le (by exact_mod_cast hk)
        (inv_le_one_of_one_le₀ (by exact_mod_cast hb))
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mom_nonneg _ _ _ _) h3 b) (by positivity)).trans
    (le_of_eq ?_)
  rw [mul_pow, Real.rpow_inv_natCast_pow (by positivity) hb.ne', div_pow]; push_cast; field_simp
end moments

/-! Tables. The recursors and force keep the kernel's evaluation strict. -/
def force {β : Type} (x : ℕ) (k : ℕ → β) : β := Nat.rec (k 0) (fun p _ => k p.succ) x
@[simp] lemma force_eq {β : Type} (x : ℕ) (k : ℕ → β) : force x k = k x := by cases x <;> rfl
noncomputable def forceZ {β : Type} (x : ℤ) (k : ℤ → β) : β :=
  Int.rec (fun n => force n fun n => k (.ofNat n)) (fun n => force n fun n => k (.negSucc n)) x
@[simp] lemma forceZ_eq {β : Type} (x : ℤ) (k : ℤ → β) : forceZ x k = k x := by
  cases x <;> simp [forceZ]

noncomputable def rowStep (n P : ℕ) (l : List ℕ) : ℕ → ℕ → List ℕ :=
  List.rec (fun _ _ => []) (fun y _ ih c x =>
    force (Nat.add (Nat.mul (Nat.mul c P) x) (Nat.mul (Nat.sub n c) y)) fun v =>
      force c.succ fun c1 => v :: ih c1 y) l
noncomputable def rows (n P w a : ℕ) : List ℕ :=
  Nat.rec (List.replicate w 1) (fun _ ih => List.rec [] (fun x r _ => rowStep n P r 0 x) ih) a

def Rep (n P a : ℕ) : ℕ → List ℕ → Prop
  | _, [] => True
  | c, x :: r => x = NN n P a c ∧ Rep n P a (c + 1) r

lemma rowStep_rep {n P a : ℕ} : ∀ r c x, Rep n P a c (x :: r) → Rep n P (a + 1) c (rowStep n P r c x)
  | [], _, _, _ => trivial
  | y :: r, c, x, h => by
    have : rowStep n P (y :: r) c x = (c * P * x + (n - c) * y) :: rowStep n P r (c + 1) y := by
      simp [rowStep]
    rw [this]
    exact ⟨by rw [h.1, h.2.1]; rfl, rowStep_rep r _ _ h.2⟩

lemma rows_rep (n P w : ℕ) : ∀ a, Rep n P a 0 (rows n P w a)
  | 0 => by
    show Rep n P 0 0 (List.replicate w 1)
    suffices ∀ c, Rep n P 0 c (List.replicate w 1) from this 0
    induction w with
    | zero => exact fun _ => trivial
    | succ w ih => exact fun c => ⟨rfl, ih _⟩
  | a + 1 => by
    have := rows_rep n P w a
    show Rep _ _ _ _ (List.rec [] (fun x r _ => rowStep n P r 0 x) (rows n P w a))
    cases h : rows n P w a with
    | nil => trivial
    | cons x r => exact rowStep_rep r 0 x (h ▸ this)

/-- The exact row, then a closed bound for each count below w. -/
noncomputable def more (n P a k : ℕ) : ℕ → List ℕ :=
  Nat.rec (fun _ => []) (fun _ ih c => force c.succ fun c' => ((c + a) * P + n) ^ a :: ih c') k
noncomputable def extend (n P a w : ℕ) (l : List ℕ) : ℕ → List ℕ :=
  List.rec (fun c => more n P a (w - c) c) (fun x _ ih c => force c.succ fun c' => x :: ih c') l

def Above (n P a : ℕ) : ℕ → List ℕ → Prop
  | _, [] => True
  | c, x :: r => NN n P a c ≤ x ∧ Above n P a (c + 1) r

lemma more_above {n P a : ℕ} (hP : 0 < P) : ∀ k c, Above n P a c (more n P a k c)
  | 0, _ => trivial
  | k + 1, c => ⟨NN_le n P hP a c, more_above hP k _⟩
lemma extend_above {n P a w : ℕ} (hP : 0 < P) : ∀ l c, Rep n P a c l → Above n P a c (extend n P a w l c)
  | [], _, _ => more_above hP _ _
  | _ :: l, _, h => ⟨h.1.ge, extend_above hP l _ h.2⟩

/-- A guess at log2; every use is checked. -/
noncomputable def lg (x : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ s => s) (fun k _ ih x s =>
    force (Nat.shiftRight x k) fun y => Bool.rec (force (Nat.add s k) (ih y)) (ih x s) (Nat.beq y 0))
    [131072, 65536, 32768, 16384, 8192, 4096, 2048, 1024, 512, 256, 128, 64, 32, 16, 8, 4, 2, 1] x 0
noncomputable def up (x : ℕ) : ℕ := force (lg x) fun k =>
  if x ≤ 2 ^ k then k else if x ≤ 2 ^ (k + 1) then k + 1 else x
lemma le_up (x : ℕ) : x ≤ 2 ^ up x := by
  simp only [up, force_eq]; split_ifs with a b
  exacts [a, b, Nat.lt_two_pow_self.le]
noncomputable def lossOf (b U nu de : ℕ) : ℕ := force (nu ^ U) fun x => force (de ^ U) fun y =>
  force (lg (y / x) / b) fun l => if x * 2 ^ (l * b) ≤ y then l else 0

/-- ρ^U = 1/2. -/
noncomputable def rho (U : ℕ) : ℝ := (1 / 2) ^ (U : ℝ)⁻¹
lemma rho_pos (U) : 0 < rho U := by unfold rho; positivity
lemma rho_le (U) : rho U ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
lemma rho_pow {U : ℕ} (h : 0 < U) : rho U ^ U = 1 / 2 := Real.rpow_inv_natCast_pow (by norm_num) h.ne'

lemma lossOf_ok {b U nu de : ℕ} (hb : 0 < b) (hU : 0 < U) (hd : 0 < de) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1)
    (h : x ^ b * de ≤ nu) : x ≤ rho U ^ lossOf b U nu de := by
  simp only [lossOf, force_eq]; split_ifs with c
  swap; · simpa
  generalize lg _ / b = l at *
  refine le_of_pow_le_pow_left₀ (n := b * U) (by positivity) (pow_pos (rho_pos U) l).le ?_
  have c : (nu : ℝ) ^ U * 2 ^ (l * b) ≤ de ^ U := by exact_mod_cast c
  have h := pow_le_pow_left₀ (by positivity) h U
  rw [← pow_mul, show l * (b * U) = U * (l * b) by ring, pow_mul (rho U), rho_pow hU, one_div, inv_pow,
    ← one_div, le_div_iff₀ (by positivity), pow_mul]
  rw [mul_pow] at h
  have hd : (0 : ℝ) < de ^ U := by positivity
  have : (0 : ℝ) < 2 ^ (l * b) := by positivity
  nlinarith

/-- From the count c on: Σ + o is at most S, at most X with the replacement, and the loss is l/U bits. -/
structure Ent where
  c : ℕ
  S : ℕ
  X : ℕ
  l : ℕ

/-- Counts are grouped: a group that starts at c has 1 + c / g members. -/
noncomputable def build (n σ a b U g o de : ℕ) (r : List ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List Ent :=
  List.rec (fun _ _ lo S X _ => [⟨lo, S, X, 0⟩])
    (fun x _ ih c ch lo S X nx => force c.succ fun c' =>
      force (Nat.div (Nat.mul ch (Nat.sub n c)) c') fun ch' => Bool.rec (ih c' ch' lo S X nx)
        (force (if c = 0 ∧ a = 1 then lossOf b U (n ^ b) ((2 ^ σ) ^ b * n) else lossOf b U x de) fun l =>
          force (min (σ * n) (up ch' + σ * (n - c')) + o) fun S' => force (c' + 1 + c' / g) fun nx' =>
            ⟨lo, S, X, l⟩ :: ih c' ch' c' S' S nx') (Nat.ble nx c')) r
/-- Exact moments below the count c1, the closed bound below c2, and no loss from there on. -/
noncomputable def table (n σ a b U c1 c2 : ℕ) : List Ent :=
  force (3 + up (n + 1)) fun o => force (2 ^ σ) fun P => force ((n * P) ^ a) fun de =>
    force (σ * n + o) fun p => force (2 * a + 16) fun g =>
      build n σ a b U g o de (extend n P a c2 (rows n P (c1 + a) a) 0) 0 1 0 p p 1

def Covers (n σ : ℕ) (θ ρ : ℝ) (t : List Ent) (c : ℕ) : Prop :=
  ∃ e ∈ t, e.c ≤ c ∧ supF σ n c + oF n ≤ e.S ∧ supF σ n (c - 1) + oF n ≤ e.X ∧ mom n σ θ c ≤ ρ ^ e.l

lemma supF_le (σ n c : ℕ) : supF σ n c ≤ min (σ * n) (up (n.choose c) + σ * (n - c)) := by
  refine le_min ?_ ?_ <;> refine (Nat.clog_le_iff_le_pow one_lt_two).2 ?_
  · exact min_le_left _ _
  · rw [pow_add]; exact (min_le_right _ _).trans (Nat.mul_le_mul_right _ (le_up _))

lemma build_covers {n σ a b U g o : ℕ} (hn : 0 < n) (hb : 0 < b) (hU : 0 < U) (ho : oF n ≤ o) :
    ∀ r c lo S X nx, Above n (2 ^ σ) a c r → lo ≤ c → supF σ n lo + oF n ≤ S →
    supF σ n (lo - 1) + oF n ≤ X → ∀ c', lo ≤ c' → c' ≤ n → Covers n σ (a / b) (rho U)
      (build n σ a b U g o ((n * 2 ^ σ) ^ a) r c (n.choose c) lo S X nx) c'
  | [], c, lo, S, X, _, _, _, hS, hX, c', h, h' =>
    ⟨_, List.mem_singleton_self _, h, (add_le_add (supF_antitone σ n h) le_rfl).trans hS,
      (add_le_add (supF_antitone σ n (by omega)) le_rfl).trans hX, mom_le_one σ (by positivity) h'⟩
  | x :: r, c, lo, S, X, nx, hr, hl, hS, hX, c', h, h' => by
    have e : Nat.div (Nat.mul (n.choose c) (Nat.sub n c)) c.succ = n.choose (c + 1) := by
      show n.choose c * (n - c) / (c + 1) = _
      rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ c.succ_pos]
    have i1 := build_covers (g := g) hn hb hU ho r (c + 1) lo S X nx hr.2 (by omega) hS hX c' h h'
    have i2 := build_covers (g := g) hn hb hU ho r (c + 1) (c + 1) _ S (c + 1 + 1 + (c + 1) / g) hr.2 le_rfl
      (add_le_add (supF_le σ n (c + 1)) ho) ((add_le_add (supF_antitone σ n hl) le_rfl).trans hS) c'
    simp only [build, force_eq, e] at i1 i2 ⊢
    cases Nat.ble nx c.succ
    · exact i1
    rcases le_or_gt c' c with k | k
    · refine ⟨_, List.mem_cons_self, h, (add_le_add (supF_antitone σ n h) le_rfl).trans hS,
        (add_le_add (supF_antitone σ n (by omega)) le_rfl).trans hX, ?_⟩
      have m0 := mom_nonneg n σ (a / b) c'
      have m1 := mom_le_one σ (θ := a / b) (by positivity) h'
      dsimp only; split_ifs with z
      · obtain ⟨rfl, rfl⟩ := z
        obtain rfl : c' = 0 := by omega
        exact lossOf_ok hb hU (by positivity) m0 m1 (mom_zero n σ b hb)
      · exact lossOf_ok hb hU (by positivity) m0 m1 ((mom_pow σ a b hb h').trans (Nat.cast_le.2
          ((monotone_nat_of_le_succ (NN_succ n _ (by positivity) a) k).trans hr.1)))
    · obtain ⟨e, he, H⟩ := i2 k h'
      exact ⟨e, List.mem_cons_of_mem _ he, H⟩

theorem table_covers {n b U : ℕ} (σ a c1 c2 : ℕ) (hn : 0 < n) (hb : 0 < b) (hU : 0 < U) {c : ℕ}
    (h : c ≤ n) : Covers n σ (a / b) (rho U) (table n σ a b U c1 c2) c := by
  have ho : oF n ≤ 3 + up (n + 1) :=
    add_le_add le_rfl ((Nat.clog_le_iff_le_pow one_lt_two).2 (le_up _))
  have hS := add_le_add ((supF_le σ n 0).trans (min_le_left _ _)) ho
  simp only [table, force_eq]
  have := build_covers (σ := σ) (a := a) (g := 2 * a + 16) hn hb hU ho _ 0 0 _ _ 1
    (extend_above (w := c2) (by positivity) _ _ (rows_rep n _ (c1 + a) a)) le_rfl hS hS c c.zero_le h
  rwa [Nat.choose_zero_right] at this

/-! Machines. sem st f L g: a run of strata with loss L and gain g, with the replacement if f. -/
structure Mach (G : ℕ) where
  St : Type
  sem : St → Bool → ℕ → ℤ → Prop
  step : St → List Ent → St
  close : St → List Ent → Bool
  mono : ∀ {st f f' L g g'}, sem st f L g → f ≤ f' → g' ≤ g → sem st f' L g'
  step_ok : ∀ {st t e f L g}, e ∈ t → sem st f L g →
    sem (step st t) f (L + e.l) (g + e.S - 640 * e.c) ∧
    (f = false → sem (step st t) true (L + e.l) (g + e.X - 640 * e.c))
  close_ok : ∀ {st t e L g}, close st t = true → e ∈ t →
    (sem st true L g → 566 < g + e.S → G ≤ L + e.l) ∧ (sem st false L g → 566 < g + e.X → G ≤ L + e.l)

noncomputable def Mach.go {G : ℕ} (m : Mach G) (tb : ℕ → List Ent) (lo hi k i : ℕ) : m.St → Option m.St :=
  Nat.rec some (fun i ih st => if lo ≤ k + i + 1 → k + i + 1 ≤ hi → m.close st (tb (k + i)) = true
    then ih (m.step st (tb (k + i))) else none) i

/-- A run through j + i strata is a run through the last i, then through the other j. -/
lemma Mach.go_add {G : ℕ} {m : Mach G} {tb lo hi k} (j : ℕ) : ∀ (i : ℕ) {st} (st') {r},
    m.go tb lo hi (k + j) i st = some st' → m.go tb lo hi k j st' = r → m.go tb lo hi k (j + i) st = r
  | 0, _, _, _, h, h' => by cases h; exact h'
  | i + 1, st, st', r, h, h' => by
    have e (k i) : m.go tb lo hi k (i + 1) st = if lo ≤ k + i + 1 → k + i + 1 ≤ hi →
      m.close st (tb (k + i)) = true then m.go tb lo hi k i (m.step st (tb (k + i))) else none := rfl
    rw [e, add_assoc k j i] at h
    rw [← add_assoc, e]
    split_ifs at h ⊢
    exact go_add j i st' h h'

/-- The table of stratum s. -/
noncomputable def tables (n σ : ℕ → ℕ) (cap : ℕ → ℕ × ℕ) (a b U s : ℕ) : List Ent :=
  force (n s) fun n => force (σ s) fun σ => force (cap s).1 fun c1 => force (cap s).2 fun c2 =>
    table n σ a b U c1 c2

section sound
variable (M : ℕ) (n σ : ℕ → ℕ) (J lam : ℕ)

/-- The window condition at one T. -/
def Win (T : ℕ) : Prop := ∃ θ : ℝ, 0 < θ ∧ ∀ c c' : ℕ → ℕ, (∀ s, c s ≤ n s) → OneOff c' c →
  ((640 : ℕ) : ℤ) - 74 < window M 640 c (fun s => supF (σ s) (n s) (c' s) + oF (n s)) T J →
  ∏ s ∈ univ.filter (fun s : Fin J => T ≤ s.val + 1), mom (n s) (σ s) θ (c s)
    ≤ (1 / 2) ^ 133 * ((1 / 2) ^ lam) ^ θ

variable {G : ℕ} (m : Mach G) (a b U : ℕ)
def Inv (k : ℕ) (st : m.St) : Prop := ∀ (c c' : ℕ → ℕ) (s0 : ℕ), (∀ s, c s ≤ n s) →
  (∀ s, c' s = c s ∨ (s = s0 ∧ c' s + 1 = c s)) →
  ∃ L, ∏ s ∈ Ico k J, mom (n s) (σ s) (a / b) (c s) ≤ rho U ^ L ∧ m.sem st (decide (k ≤ s0)) L
    (∑ s ∈ Ico k J, (((supF (σ s) (n s) (c' s) + oF (n s) : ℕ) : ℤ) - (640 : ℕ) * c s))

/-- The strata from k on are processed, and the windows of [lo, hi] among them are closed. -/
def Done (lo hi k : ℕ) (st : m.St) : Prop :=
  k ≤ J ∧ Inv n σ J m a b U k st ∧ ∀ T, k < T → T ≤ J → lo ≤ T → T ≤ hi → Win M n σ J lam T

variable {M n σ J lam m a b U}
lemma Done.init {lo hi st} (h : ∀ f, m.sem st f 0 0) : Done M n σ J lam m a b U lo hi J st :=
  ⟨le_rfl, fun _ _ _ _ _ => ⟨0, by simp, by simpa using h _⟩, fun _ _ _ => by omega⟩

lemma prod_win (f : ℕ → ℝ) (T : ℕ) :
    ∏ s ∈ univ.filter (fun s : Fin J => T ≤ s.val + 1), f s = ∏ s ∈ Ico (T - 1) J, f s := by
  rw [prod_filter, Fin.prod_univ_eq_prod_range (fun s => if T ≤ s + 1 then f s else 1), ← prod_filter]
  congr 1; ext s; simp; omega

lemma target (hb : 0 < b) (hU : 0 < U) (hG : U * (133 * b + a * lam) ≤ G * b) {L : ℕ} (h : G ≤ L) :
    rho U ^ L ≤ (1 / 2) ^ 133 * ((1 / 2 : ℝ) ^ lam) ^ ((a : ℝ) / b) := by
  refine (pow_le_pow_of_le_one (rho_pos U).le (rho_le U) h).trans
    (le_of_pow_le_pow_left₀ hb.ne' (by positivity) ?_)
  rw [← pow_mul, mul_pow, ← Real.rpow_natCast (_ ^ (_ / _ : ℝ)) b, ← Real.rpow_mul (by positivity),
    div_mul_cancel₀ _ (by positivity), Real.rpow_natCast, ← pow_mul, ← pow_mul, ← pow_add, ← rho_pow hU,
    ← pow_mul, mul_comm lam]
  exact pow_le_pow_of_le_one (rho_pos U).le (rho_le U) hG

theorem Done.next (hn : ∀ s, 0 < n s) (ha : 0 < a) (hb : 0 < b) (hU : 0 < U)
    (hG : U * (133 * b + a * lam) ≤ G * b) {cap : ℕ → ℕ × ℕ} {lo hi k : ℕ} : ∀ {i st st'},
    m.go (tables n σ cap a b U) lo hi k i st = some st' →
    Done M n σ J lam m a b U lo hi (k + i) st → Done M n σ J lam m a b U lo hi k st'
  | 0, _, _, h, d => by cases h; exact d
  | i + 1, st, st', h, ⟨d0, d1, d2⟩ => by
    simp only [Mach.go, show tables n σ cap a b U (k + i) = table (n (k + i)) (σ (k + i)) a b U
      (cap (k + i)).1 (cap (k + i)).2 by simp [tables]] at h
    split_ifs at h with hc
    have hk : k + i < J := d0
    refine Done.next hn ha hb hU hG h ⟨hk.le, fun c c' s0 hc h0 => ?_, fun T h1 h2 h3 h4 => ?_⟩
    · obtain ⟨L, p, q⟩ := d1 c c' s0 hc h0
      obtain ⟨e, he, e1, e2, e3, e4⟩ := table_covers (σ (k + i)) a (cap (k + i)).1 (cap (k + i)).2 (hn _) hb hU (hc (k + i))
      refine ⟨L + e.l, ?_, ?_⟩
      · rw [prod_eq_prod_Ico_succ_bot hk, pow_add, mul_comm]
        exact mul_le_mul p e4 (mom_nonneg _ _ _ _) (pow_pos (rho_pos U) L).le
      · rw [sum_eq_sum_Ico_succ_bot hk]
        obtain ⟨s1, s2⟩ := m.step_ok he q
        rcases h0 (k + i) with z | ⟨z, z'⟩
        · refine m.mono s1 (by simp only [Bool.le_iff_imp, decide_eq_true_eq]; omega) ?_
          rw [z, add_assoc k i 1]; push_cast at *; omega
        · refine m.mono (s2 (by simp; omega)) (by simp [← z]) ?_
          rw [show c' (k + i) = c (k + i) - 1 by omega, add_assoc k i 1]; push_cast at *; omega
    · rcases (show k + i + 1 ≤ T from h1).eq_or_lt with rfl | h1
      swap; · exact d2 T h1 h2 h3 h4
      refine ⟨a / b, by positivity, fun c c' hc' ⟨s0, h0⟩ hw => ?_⟩
      obtain ⟨L, p, q⟩ := d1 c c' s0 hc' h0
      obtain ⟨e, he, e1, e2, e3, e4⟩ := table_covers (σ (k + i)) a (cap (k + i)).1 (cap (k + i)).2 (hn _) hb hU (hc' (k + i))
      rw [prod_win (fun s => mom (n s) (σ s) (a / b) (c s)), Nat.add_sub_cancel,
        prod_eq_prod_Ico_succ_bot hk, mul_comm]
      refine (mul_le_mul p e4 (mom_nonneg _ _ _ _) (pow_pos (rho_pos U) L).le).trans ?_
      rw [← pow_add]
      obtain ⟨s1, s2⟩ := m.close_ok (L := L) (hc h3 h4) he
      simp only [window, base] at hw
      refine target hb hU hG ?_
      rcases h0 (k + i) with z | ⟨z, z'⟩
      · refine s1 (m.mono q (Bool.le_true _) le_rfl) ?_
        rw [z] at hw; rw [← add_assoc k i 1]; push_cast at *; omega
      · refine s2 (m.mono q (by rw [decide_eq_false (by omega)]) le_rfl) ?_
        rw [show c' (k + i) = c (k + i) - 1 by omega] at hw; rw [← add_assoc k i 1]; push_cast at *; omega

theorem Done.zero (ha : 0 < a) (hb : 0 < b) (hU : 0 < U) (hG : U * (133 * b + a * lam) ≤ G * b)
    {lo hi st} (d : Done M n σ J lam m a b U lo hi 0 st) (h : m.close st [⟨0, M, M, 0⟩] = true) :
    Win M n σ J lam 0 := by
  refine ⟨a / b, by positivity, fun c c' hc ⟨s0, h0⟩ hw => ?_⟩
  obtain ⟨L, p, q⟩ := d.2.1 c c' s0 hc h0
  rw [prod_win (fun s => mom (n s) (σ s) (a / b) (c s))]
  refine p.trans (target hb hU hG ((m.close_ok h List.mem_cons_self).1 (m.mono q (Bool.le_true _) le_rfl) ?_))
  exact lt_of_lt_of_eq hw (add_comm _ _)
end sound

/-! The Lagrangian machine: triples (p, A, D), with the multiplier q/p per unit of loss. -/
noncomputable def best (f : Ent → ℤ) (t : List Ent) : ℤ → ℤ :=
  List.rec (fun s => s) (fun e _ ih s => forceZ (max s (f e)) ih) t
lemma le_best (f : Ent → ℤ) : ∀ t s, s ≤ best f t s ∧ ∀ e ∈ t, f e ≤ best f t s
  | [], _ => ⟨le_rfl, by simp⟩
  | e :: t, s => by
    have := le_best f t (max s (f e))
    simp only [best, forceZ_eq, List.mem_cons, forall_eq_or_imp] at this ⊢
    exact ⟨(le_max_left _ _).trans this.1, (le_max_right _ _).trans this.1, this.2⟩

noncomputable def lagrange (G q : ℕ) : Mach G where
  St := List (ℕ × ℤ × ℤ)
  sem st f L g := ∀ x ∈ st, 0 ≤ x.2.2 ∧ x.1 * g - q * L ≤ x.2.1 + if f then x.2.2 else 0
  step st t := st.map fun x => force x.1 fun p =>
    forceZ (best (fun e => p * (e.S - 640 * e.c) - q * e.l) t (-2 ^ 64)) fun g0 =>
    forceZ (best (fun e => p * (e.X - 640 * e.c) - q * e.l) t (-2 ^ 64)) fun g1 =>
    forceZ (x.2.1 + g0) fun A => forceZ (max x.2.2 (g1 - g0)) fun D => (p, A, D)
  close st t := st.any fun x => t.all fun e =>
    decide (x.2.1 + x.2.2 + q * (G - 1 - e.l) < x.1 * (567 - e.S)) &&
    decide (x.2.1 + q * (G - 1 - e.l) < x.1 * (567 - e.X))
  mono {st f f' L g g'} h hf hg x hx := by
    obtain ⟨h1, h2⟩ := h x hx
    have := mul_le_mul_of_nonneg_left hg (Int.natCast_nonneg x.1)
    refine ⟨h1, ?_⟩
    cases f <;> cases f' <;> first | exact absurd hf (by decide) | (simp at h2 ⊢; linarith)
  step_ok {st t e f L g} he h := by
    refine ⟨fun y hy => ?_, fun hf y hy => ?_⟩ <;>
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      obtain ⟨h1, h2⟩ := h x hx
      have a := (le_best (fun e => x.1 * (e.S - 640 * e.c) - q * e.l) t (-2 ^ 64)).2 e he
      have b := (le_best (fun e => x.1 * (e.X - 640 * e.c) - q * e.l) t (-2 ^ 64)).2 e he
      simp only [force_eq, forceZ_eq]
      generalize best _ t _ = g0 at *
      generalize best _ t _ = g1 at *
      have c1 := le_max_left x.2.2 (g1 - g0)
      have c2 := le_max_right x.2.2 (g1 - g0)
      refine ⟨h1.trans c1, ?_⟩
      cases f <;> simp only [Bool.false_eq_true, if_true, if_false, reduceCtorEq] at * <;> push_cast <;> linarith
  close_ok {st t e L g} h he := by
    obtain ⟨x, hx, h⟩ := List.any_eq_true.1 h
    have := List.all_eq_true.1 h e he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    refine ⟨fun s hg => ?_, fun s hg => ?_⟩ <;>
    · have s := (s x hx).2
      by_contra hc
      have a := mul_le_mul_of_nonneg_left (show (L : ℤ) ≤ G - 1 - e.l by omega) (Int.natCast_nonneg q)
      have b := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt hg) (Int.natCast_nonneg x.1)
      simp only [Bool.false_eq_true, if_true, if_false] at s
      linarith [this.1, this.2]

/-! The knapsack machine: entry i of a list bounds the gain at loss at most i. -/
noncomputable def raise (d : ℤ) (F : List ℤ) : List ℤ → List ℤ :=
  List.rec (fun _ => []) (fun f _ ih R =>
    List.rec [] (fun r R' _ => forceZ (max r (f + d)) fun v => v :: ih R') R) F
noncomputable def relax (d : ℤ) (F : List ℤ) (l : ℕ) : List ℤ → List ℤ :=
  Nat.rec (raise d F) (fun _ ih R => List.rec [] (fun r R' _ => r :: ih R') R) l

lemma raise_cons (d f r : ℤ) (F R) : raise d (f :: F) (r :: R) = max r (f + d) :: raise d F R :=
  forceZ_eq (max r (f + d)) fun v => v :: raise d F R
lemma raise_ok (d : ℤ) : ∀ (F R : List ℤ) (i : ℕ) y, (raise d F R)[i]? = some y →
    (∃ r, R[i]? = some r ∧ r ≤ y) ∧ ∃ f, F[i]? = some f ∧ f + d ≤ y
  | [], _, _, _, h => by simp [raise] at h
  | _ :: _, [], _, _, h => by simp [raise] at h
  | f :: F, r :: R, 0, y, h => by
    simp only [raise_cons, List.getElem?_cons_zero, Option.some.injEq] at h
    exact ⟨⟨r, rfl, h ▸ le_max_left _ _⟩, f, rfl, h ▸ le_max_right _ _⟩
  | f :: F, r :: R, i + 1, y, h => by
    simp only [raise_cons, List.getElem?_cons_succ] at h
    exact raise_ok d F R i y h

lemma relax_ok (d : ℤ) (F : List ℤ) : ∀ (l : ℕ) (R : List ℤ) (i : ℕ) y, (relax d F l R)[i]? = some y →
    (∃ r, R[i]? = some r ∧ r ≤ y) ∧ (l ≤ i → ∃ f, F[i - l]? = some f ∧ f + d ≤ y)
  | 0, R, i, y, h => ⟨(raise_ok d F R i y h).1, fun _ => (raise_ok d F R i y h).2⟩
  | _ + 1, [], _, _, h => by simp [relax] at h
  | l + 1, r :: R, 0, y, h => ⟨⟨r, rfl, (Option.some.inj h).le⟩, by omega⟩
  | l + 1, r :: R, i + 1, y, h => by
    have := relax_ok d F l R i y h
    exact ⟨this.1, fun hl => by simpa using this.2 (by omega)⟩

noncomputable def sweep (F : List ℤ) (f : Ent → ℤ) (t : List Ent) : List ℤ → List ℤ :=
  List.rec (fun R => R) (fun e _ ih R => forceZ (f e) fun d => ih (relax d F e.l R)) t

lemma sweep_ok (F : List ℤ) (f : Ent → ℤ) : ∀ (t : List Ent) (R : List ℤ) (i : ℕ) y,
    (sweep F f t R)[i]? = some y → (∃ r, R[i]? = some r ∧ r ≤ y) ∧
      ∀ e ∈ t, e.l ≤ i → ∃ x, F[i - e.l]? = some x ∧ x + f e ≤ y
  | [], _, _, y, h => ⟨⟨y, h, le_rfl⟩, by simp⟩
  | e :: t, R, i, y, h => by
    rw [show sweep F f (e :: t) R = sweep F f t (relax (f e) F e.l R) from
      forceZ_eq (f e) fun d => sweep F f t (relax d F e.l R)] at h
    obtain ⟨⟨r, h1, h2⟩, h3⟩ := sweep_ok F f t _ i y h
    obtain ⟨⟨r', k1, k2⟩, k3⟩ := relax_ok _ F _ R i r h1
    refine ⟨⟨r', k1, k2.trans h2⟩, List.forall_mem_cons.2 ⟨fun hl => ?_, h3⟩⟩
    obtain ⟨x, a, b⟩ := k3 hl
    exact ⟨x, a, b.trans h2⟩

noncomputable def knapsack (G : ℕ) : Mach G where
  St := List ℤ × List ℤ
  sem st f L g := ∀ i x, L ≤ i →
    (f = false → st.1[i]? = some x → g ≤ x) ∧ (st.2[i]? = some x → g ≤ x)
  step st t := (sweep st.1 (fun e => e.S - 640 * e.c) t (List.replicate G (-2 ^ 64)),
    sweep st.2 (fun e => e.S - 640 * e.c) t
      (sweep st.1 (fun e => e.X - 640 * e.c) t (List.replicate G (-2 ^ 64))))
  close st t := t.all fun e => decide (G ≤ e.l) ||
    ((st.2[G - 1 - e.l]?.any fun x : ℤ => decide (x + e.S ≤ 566)) &&
      st.1[G - 1 - e.l]?.any fun x : ℤ => decide (x + e.X ≤ 566))
  mono {st f f' L g g'} h hf hg i x hi := by
    refine ⟨fun e k => hg.trans ((h i x hi).1 ?_ k), fun k => hg.trans ((h i x hi).2 k)⟩
    subst e; cases f; exacts [rfl, absurd hf (by decide)]
  step_ok {st t e f L g} he h := by
    refine ⟨fun i y hi => ⟨fun hf k => ?_, fun k => ?_⟩, fun hf i y hi => ⟨by simp, fun k => ?_⟩⟩
    · obtain ⟨x, a, b⟩ := (sweep_ok _ _ t _ i y k).2 e he (by omega)
      have := (h _ x (by omega)).1 hf a; omega
    · obtain ⟨x, a, b⟩ := (sweep_ok _ _ t _ i y k).2 e he (by omega)
      have := (h _ x (by omega)).2 a; omega
    · obtain ⟨r, k, c⟩ := (sweep_ok _ _ t _ i y k).1
      obtain ⟨x, a, b⟩ := (sweep_ok _ _ t _ i r k).2 e he (by omega)
      have := (h _ x (by omega)).1 hf a; omega
  close_ok {st t e L g} h he := by
    have := List.all_eq_true.1 h e he
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true] at this
    refine ⟨fun s hg => ?_, fun s hg => ?_⟩ <;> by_contra hc <;>
      rcases this with _ | ⟨⟨x, a, b⟩, y, c, d⟩ <;> try omega
    · have := (s _ x (by omega)).2 a; omega
    · have := (s _ y (by omega)).1 rfl c; omega

/-- A shape that serves a length serves every smaller one. -/
theorem WindowCondition.shorter {M M' C J : ℕ} {n σ : ℕ → ℕ} {δ τ : ℝ} (hM : M' ≤ M)
    (h : WindowCondition M n σ C J δ τ) : WindowCondition M' n σ C J δ τ := fun T hT =>
  have ⟨θ, h0, H⟩ := h T hT
  ⟨θ, h0, fun c c' a b w => H c c' a b (w.trans_le (by
    unfold window; cases T <;> simp only [base] <;> omega))⟩

/-! Shapes as lists, first stratum first. -/
def nOf (sh : List (ℕ × ℕ)) (s : ℕ) : ℕ := (sh.getD s (1, 0)).1
def sOf (sh : List (ℕ × ℕ)) (s : ℕ) : ℕ := (sh.getD s (1, 0)).2

lemma shape_all {sh : List (ℕ × ℕ)} {p : ℕ × ℕ → Prop} (h : ∀ x ∈ sh, p x) (h1 : p (1, 0)) (s : ℕ) :
    p (nOf sh s, sOf sh s) := by
  unfold nOf sOf
  rcases lt_or_ge s sh.length with k | k
  · rw [List.getD_eq_getElem _ _ k]; exact h _ (List.getElem_mem k)
  · rwa [List.getD_eq_default _ _ k]

instance (G q : ℕ) : DecidableEq (lagrange G q).St := inferInstanceAs (DecidableEq (List (ℕ × ℤ × ℤ)))
lemma lagrange_init (G q : ℕ) (ps : List ℕ) (f) :
    (lagrange G q).sem (ps.map fun p => (p, 0, 0)) f 0 0 := by
  intro x hx; obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx; simp
lemma knapsack_init (G : ℕ) (f) : (knapsack G).sem (List.replicate G 0, List.replicate G 0) f 0 0 := by
  intro i x _
  have : (List.replicate G (0 : ℤ))[i]? = some x → 0 ≤ x := fun h =>
    (List.eq_of_mem_replicate (List.mem_of_getElem? h)).ge
  exact ⟨fun _ => this, this⟩

#print axioms Done.next
#print axioms Done.zero
end SpotCheckBinding.CascadeBinding
