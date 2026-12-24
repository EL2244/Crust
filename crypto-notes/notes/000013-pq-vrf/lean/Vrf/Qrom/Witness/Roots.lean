import Vrf.Qrom.Witness.Hide
import Vrf.Qrom.Plant
import Vrf.Qrom.Hide
import Quantum.Witness.HideMore
/-! # Controls for the factors j, q and d under the root -/
noncomputable section
namespace Vrf.Qrom.Witness
open Classical Common Function
open Matrix hiding single vec
open Quantum hiding mean mean_map mean_bind mean_const mean_mul mean_mono mean_add
open Hiding.Wit hiding spot low probe
open scoped ENNReal

/-! ## The hiding lemma -/
def pairs : Prog (Fin 8) (fun _ => Bool) Bool := (Hiding.Wit.probe (M := 4) double (· = 1)).shadow ()
def deep : Prog (Fin 16) (fun _ => Bool) Bool := (twice 16).shadow ()
/-- A routine of two calls gains 3/4 at ε = 1/8 (Spotted), and two layers gain 735/1024 at ε = 1/16. Both pass the bound with j or
d left out, which is 2 sqrt(1/8). -/
def HideRoots : Prop := (Counted all all 2 1 1 0 pairs ∧ spot.chance .closed true pairs yes = 3 / 4 ∧
    spot.chance .closed false pairs yes = 0 ∧ 2 * √(1 * 1 * (1 / 8) : ℝ) < 3 / 4) ∧
  (spots 16).Ok all all ∧ (spots 16).Hidden .closed all all (1 / 16) ∧ Counted all all 1 2 2 0 deep ∧
    (spots 16).chance .closed true deep yes = 735 / 1024 ∧ (spots 16).chance .closed false deep yes = 0 ∧
    2 * √(1 * 2 * (1 / 16) : ℝ) < 735 / 1024
/-- Each of j, q and d bounds what it names: no attacker with smaller counts plays these programs. -/
def Floors : Prop := ¬ Counted all all 1 1 1 0 pairs ∧ ¬ Counted all all 1 2 1 0 deep ∧ ¬ Counted all all 1 1 2 0 deep ∧
  ∀ n m, ¬ Counted all all 0 n m 1 probe ∧ ¬ Counted all all n 0 m 1 probe ∧ ¬ Counted all all n m 0 1 probe

/-! ## The planting lemma -/
/-- Measures the input register. -/
def place (n : ℕ) (i : Fin (n + 1)) : Matrix (regs (n + 1)).Basis (regs (n + 1)).Basis ℂ :=
  diagonal fun z => if z.1 0 = i then 1 else 0
/-- Steps of Grover's search with the routines f. -/
def steps {X : Type} {n : ℕ} (f : Fin (n + 1) → Prog X (fun _ => Bool) (ZMod 2)) : ℕ → Tree (regs (n + 1)) X (fun _ => Bool) (Fin (n + 1))
  | 0 => .act n (place n) .ret
  | k + 1 => .layer {0} f (.act 0 (turn (vec (flat (n + 1)))) fun _ => steps f k)
/-- Two steps on 32 points. -/
def far : Prog (Fin 32) (fun _ => Bool) (Fin 32) := (steps single 2).shadow (vec (flat 32))
/-- One step on 16 pairs of points, with a routine that reads both. The output is the pair. -/
def either (x : Fin 16) : Prog (Fin 16 × Bool) (fun _ => Bool) (ZMod 2) :=
  .ask (x, false) fun r => .ask (x, true) fun r' => .ret (if r || r' then 1 else 0)
def wide : Prog (Fin 16 × Bool) (fun _ => Bool) (Fin 16) := (steps either 1).shadow (vec (flat 16))
section
variable {X Y : Type} [Fintype X] [Nonempty X] (part : X → Y) (p : Prog X (fun _ => Bool) Y)
def marks (w : Option X) (x : X) : Bool := decide (w = some x)
/-- From the table with no mark, each table with one mark. -/
def marking : Planting (Option X) Y := ⟨X, fun w _ => ind (w = none), fun _ => some, fun _ i y => y = part i⟩
/-- One of 32 points is marked, or none, and the output must be the part of the marked point. A part has c points. The
premises of Plant hold at ε = 1/33 and ε' = c/33, those of Family at 1/32 and c/32, and p wins with chance v in the mean over marks. -/
def Found (c : ℕ) (v : ℝ) : Prop := let τ := unif (Option X); let win w y := ∃ i, w = some i ∧ y = part i
  let H (w : Option X) (x : X) (s : Unit) : PMF (Bool × Unit) := .pure (marks w x, s)
  ((marking part).Covers τ win ∧ mean τ (fun w => ⨆ z, (marking part).load marks w z) ≤ .ofReal (1 / 33) ∧
    mean τ (fun w => ⨆ y, (marking part).heap w y) ≤ .ofReal (c / 33) ∧ wins τ marks p win = 32 / 33 * v) ∧
  (∀ w, Still all (H w)) ∧ (∀ x s, ∑' i, unif X i * ind (H (some i) x s ≠ H none x s) ≤ .ofReal (1 / 32)) ∧
    (∀ y, ∑' i, unif X i * ind (y = part i) ≤ .ofReal (c / 32)) ∧
    ∑' i, unif X i * mean (lawWith (H (some i)) p ()) (fun y => ind (y.1 = part i)) = .ofReal v
/-- Each answer is true, and so lucky, with chance 1/256. -/
def seldom (_ : X) : PMF Bool := (unif (Fin 256)).map fun v => decide (v = 0)
end
/-- Plant and Family need d and j. The bounds with d or j left out are under the chances. -/
def PlantRoots : Prop := (Counted all all 1 2 2 0 far ∧ Found id far 1 (78961 / 131072) ∧
    (√(1 / 33) + 2 * √(2 * (1 / 33))) ^ 2 < 32 / 33 * (78961 / 131072 : ℝ) ∧ (√(1 / 32) + 2 * √(2 * (1 / 32))) ^ 2 < (78961 / 131072 : ℝ)) ∧
  Counted all all 2 1 1 0 wide ∧ Found Prod.fst wide 2 (121 / 256) ∧
    (√(2 / 33) + 2 * √(1 / 33)) ^ 2 < 32 / 33 * (121 / 256 : ℝ) ∧ (√(2 / 32) + 2 * √(1 / 32)) ^ 2 < (121 / 256 : ℝ)
/-- Lucky needs d and j too. -/
def LuckyRoots : Prop :=
  let one (y : Fin 32) : Prog (Fin 32) (fun _ => Bool) Prop := .ask y fun r => .ret r
  let two (y : Fin 16) : Prog (Fin 16 × Bool) (fun _ => Bool) Prop := .ask (y, false) fun r => .ask (y, true) fun r' => .ret (r ∨ r')
  (∀ (X : Type), Rare (seldom (X := X)) all (fun g z => g z) (1 / 256)) ∧
  ((∀ y, Law.Calls all (one y) 1) ∧ (∀ g y, ∀ r ∈ (fixed g (logged (one y))).support, r.1 → ∃ z ∈ r.2, g z) ∧
    Core.work 2 1 1 * (1 / 256) < (Env.random seldom).Pr (far >>= one)) ∧
  (∀ y, Law.Calls all (two y) 2) ∧ (∀ g y, ∀ r ∈ (fixed g (logged (two y))).support, r.1 → ∃ z ∈ r.2, g z) ∧
    Core.work 1 1 2 * (1 / 256) < (Env.random seldom).Pr (wide >>= two)
def RootsClaim : Prop := HideRoots ∧ Floors ∧ PlantRoots ∧ LuckyRoots

theorem root_lt {x y : ℝ} (hy : 0 < y) (h : 4 * x < y ^ 2) : 2 * √x < y := by
  have : √x < y / 2 := (Real.sqrt_lt' (by positivity)).2 (by linarith [show (y / 2) ^ 2 = y ^ 2 / 4 by ring])
  linarith
theorem roots_lt {x : ℝ} (hx : 0 < x) : (√x + 2 * √(2 * x)) ^ 2 < 15 * x ∧ (√(2 * x) + 2 * √x) ^ 2 < 12 * x := by
  have t : √2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have s : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have e : √x ^ 2 = x := Real.sq_sqrt hx.le
  rw [Real.sqrt_mul zero_le_two, show √x + 2 * (√2 * √x) = (1 + 2 * √2) * √x by ring, show √2 * √x + 2 * √x = (√2 + 2) * √x by ring,
    mul_pow, mul_pow, e]
  constructor <;> nlinarith
theorem spot_value {N : ℕ} [NeZero N] (b : Bool) (p) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ w, (fixed (Hiding.Wit.spot N b w) p true).toReal = c) : (spots N).chance .closed b p yes = c :=
  spot_chance b _ hc (fun w => by rw [← h w, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]; rfl) (mean_const _ _)
theorem pairs_value (b : Bool) (w : Fin 8) : (fixed (Hiding.Wit.spot 8 b w) pairs true).toReal = if b then 3 / 4 else 0 := by
  rw [pairs, probe_value (M := 4) (f := double) _ b (half w) (· = 1) fun x => by simp only [double, lawWith, PMF.pure_bind, pair_marks]]
  cases b <;> norm_num
theorem deep_value (b : Bool) (w : Fin 16) : (fixed (Hiding.Wit.spot 16 b w) deep true).toReal = if b then 735 / 1024 else 0 := by
  rw [deep, twice_value]; cases b <;> norm_num
theorem hideRoots : HideRoots := by
  have one (x : Fin 16) : Reads all all (single x) 1 := ⟨rfl, le_rfl, fun _ => trivial⟩
  exact ⟨⟨⟨Hiding.Wit.probe (M := 4) double _, probe_meets fun x => ⟨rfl, one_le_two, fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩⟩, .refl _⟩,
    spot_value _ _ (by norm_num) (pairs_value true), spot_value _ _ le_rfl (pairs_value false),
    root_lt (by norm_num) (by norm_num)⟩, spot_ok fun _ u => u, spot_hidden _ _ (by norm_num) fun _ _ _ => by norm_num,
    ⟨twice 16, ⟨mass_flat, fun _ => ⟨one, by decide, by decide, turn_keeps mass_flat, fun _ =>
      ⟨one, by decide, by decide, caps_last mass_flat _⟩⟩⟩, .refl _⟩,
    spot_value _ _ (by norm_num) (deep_value true),
    spot_value _ _ le_rfl (deep_value false), root_lt (by norm_num) (by norm_num)⟩
theorem floors : Floors := by
  have gap {N : ℕ} [NeZero N] {p j q d h} {v : ℝ} (c : Counted all all j q d h p) (t : (spots N).chance .closed true p yes = v)
      (f : (spots N).chance .closed false p yes = 0) : v ≤ 2 * √(j * q * d * (1 / N)) + h * (1 / N) := by
    have := (hide _ _ _ _ _ (spots N) .closed p yes all all j q d h (1 / N) (by positivity) (Lifting.tabled_fixed _ _)
      (spot_ok fun _ u => u) (spot_hidden _ _ (by positivity) fun _ _ _ => le_rfl) c).1.1
    rw [t, f, event_all, sub_zero, add_zero] at this
    exact (le_abs_self v).trans this
  obtain ⟨⟨-, a, b, c⟩, -, -, -, d, e, f⟩ := hideRoots
  obtain ⟨-, -, -, g, i, -⟩ := gains
  refine ⟨fun u => ?_, fun u => ?_, fun u => ?_, fun n m => ⟨fun u => ?_, fun u => ?_, fun u => ?_⟩⟩
  · have := gap u a b; norm_num at this c; linarith
  · have := gap u d e; norm_num at this f; linarith
  · have := gap u d e; norm_num at this f; linarith
  all_goals have := gap u g i; norm_num at this

theorem place_keeps (n : ℕ) : ∑ i, (place n i)ᴴ * place n i = 1 := by
  ext z y
  simp only [place, diagonal_conjTranspose, diagonal_mul_diagonal, Matrix.sum_apply, diagonal_apply, one_apply]
  split <;> simp [apply_ite]
theorem mass_place {n : ℕ} (i : Fin (n + 1)) (w) : mass (place n i *ᵥ vec w) = w i ^ 2 := by
  have : place n i *ᵥ vec w = vec fun x => if x = i then w x else 0 := by
    funext z; rw [place, mulVec_diagonal]; by_cases h : z.1 0 = i <;> simp [vec, h]
  rw [this, mass_vec]; simp
def amp (M : ℝ) : ℕ → ℝ → ℝ → ℝ | 0, a, b => a + b | k + 1, a, b => amp M k (a + 2 * -(2 * a + b) / M) (- -(2 * a + b))
theorem steps_value {X : Type} {n : ℕ} {f : Fin (n + 1) → Prog X (fun _ => Bool) (ZMod 2)} (g : X → Bool) (s : Fin (n + 1))
    (hf : ∀ x, lawWith (fun y (_ : Unit) => .pure (g y, ())) (f x) () = .pure (if decide (x = s) then 1 else 0, ())) (k a b)
    (m : mass (vec (mix s a b)) = 1) :
    fixed g ((steps f k).shadow (vec (mix s a b))) s = .ofReal (amp (n + 1 : ℕ) k a b ^ 2 / (n + 1 : ℕ)) := by
  induction k generalizing a b with
  | zero =>
    change (born (place n) _).bind PMF.pure s = _
    rw [PMF.bind_pure, born_apply (by convert place_keeps n) (mass_pos.1 (by rw [m]; exact one_pos)), m, mass_place, div_one, mix, if_pos rfl,
      div_pow, Real.sq_sqrt (Nat.cast_nonneg _), amp]
  | succ k ih =>
    rw [steps, fixed_layer g hf, fixed_turn]
    have := (mass_turn mass_flat 0 _).trans ((mass_shift (S := regs (n + 1)) {0} (fun x : Fin (n + 1) => if decide (x = s) then (1 : ZMod 2) else 0) _).trans m)
    rw [shift_vec, flip_mix, turn_mix] at this ⊢
    exact ih _ _ this
theorem steps_counted {X : Type} {n j : ℕ} {f : Fin (n + 1) → Prog X (fun _ => Bool) (ZMod 2)} (hf : ∀ x, Reads all all (f x) j) (k) :
    Counted all all j k k 0 ((steps f k).shadow (vec (flat (n + 1)))) := by
  refine counted_tree mass_flat ?_ (.refl _)
  induction k with
  | zero => exact ⟨by convert place_keeps n, fun _ => trivial⟩
  | succ k ih => exact ⟨hf, by simp, by simp, turn_keeps mass_flat, fun _ => by simpa using ih⟩
theorem far_value (i : Fin 32) : fixed (marks (some i)) far i = .ofReal (78961 / 131072) := by
  rw [far, flat_eq i, steps_value _ i (fun x => by simp [law_single, marks, eq_comm]) 2 1 0 (flat_eq i ▸ mass_flat)]
  norm_num [amp]
theorem wide_value (i : Fin 16 × Bool) : fixed (marks (some i)) wide i.1 = .ofReal (121 / 256) := by
  rw [wide, flat_eq i.1, steps_value _ i.1 (fun x => ?_) 1 1 0 (flat_eq i.1 ▸ mass_flat)]
  · norm_num [amp]
  · obtain ⟨y, _ | _⟩ := i <;> by_cases h : x = y <;> simp [either, lawWith, marks, h, eq_comm (a := y)]
theorem far_counted : Counted all all 1 2 2 0 far := steps_counted (f := single) (fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩) 2
theorem wide_counted : Counted all all 2 1 1 0 wide :=
  steps_counted (f := either) (fun _ => ⟨rfl, one_le_two, fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩⟩) 1
attribute [local irreducible] far wide
theorem found {X Y : Type} [Fintype X] [Nonempty X] {part : X → Y} {p : Prog X (fun _ => Bool) Y} (n : Fintype.card X = 32) {c : ℕ} {v : ℝ}
    (hv : 0 ≤ v) (hc : ∀ y, ∑ i, ind (y = part i) ≤ c) (hp : ∀ i, fixed (marks (some i)) p (part i) = .ofReal v) : Found part p c v := by
  have t (w : Option X) : unif (Option X) w = .ofReal (1 / 33) := by
    rw [unif_apply, Fintype.card_option, n, one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
  have t' (w : X) : unif X w = .ofReal (1 / 32) := by rw [unif_apply, n, one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
  have small {f : Option X → ℝ≥0∞} {k : ℕ} (u : ∀ w, f w ≤ ind (w = none) * k) : mean (unif _) f ≤ .ofReal (k / 33) := by
    refine (mean_mono _ fun w _ => (u w).trans_eq (mul_comm ..)).trans_eq ?_
    rw [mean_mul, mean_ind_eq, t, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_one_div]
  have only (z : X) {E : X → Prop} (u : ∀ i, E i → i = z) : ∑' i, ind (E i) ≤ 1 :=
    (ENNReal.tsum_le_tsum fun i => ind_mono (u i)).trans_eq (by simp [ind])
  refine ⟨⟨?_, (small (k := 1) fun w => iSup_le fun z => ?_).trans_eq (by simp), small fun w => iSup_le fun y => ?_, ?_⟩,
    fun _ _ _ _ => ⟨_, rfl⟩, fun x s => ?_, fun y => ?_, ?_⟩
  · rintro _ _ ⟨i, rfl, rfl⟩
    exact le_trans (by simp [marking, t]) (ENNReal.le_tsum (none, i))
  · by_cases h : w = none
    · subst h
      simpa [marking, Planting.load] using only z fun i u => by simpa [marks] using u
    · simp [marking, Planting.load, h]
  · simp only [marking, Planting.heap, tsum_fintype, ← Finset.mul_sum]
    exact mul_le_mul_right (hc y) _
  · rw [wins, mean, tsum_fintype, Fintype.sum_option]
    simp only [reduceCtorEq, false_and, exists_false, ind_false, mean_const, Option.some.injEq, exists_eq_left', mean_ind_eq, hp, t]
    simp [n, hv]; ring
  · simp only [t', ENNReal.tsum_mul_left]
    exact (mul_le_mul_right (only x fun i u => by_contra fun e => u (by simp [marks, e])) _).trans_eq (mul_one _)
  · simp only [t', tsum_fintype, ← Finset.mul_sum]
    refine (mul_le_mul_right (hc y) _).trans_eq ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  · refine .trans (congrArg (mean (unif X)) (funext fun i => ?_)) (mean_const _ _)
    rw [← hp i, Quantum.fixed_eq_lawWith, ← mean_ind_eq, mean_map]
theorem one_hit {X : Type} [Fintype X] (y : X) : ∑ i, ind (y = i) = 1 := by simp [ind]
theorem plantRoots : PlantRoots := by
  refine ⟨⟨far_counted,
    found (c := 1) (part := id) (by simp) (by norm_num) (fun y => by simp [one_hit]) far_value,
    (roots_lt (by norm_num)).1.trans (by norm_num), (roots_lt (by norm_num)).1.trans (by norm_num)⟩,
    wide_counted,
    found (c := 2) (by simp) (by norm_num) (fun y => by
      simp [Fintype.sum_prod_type_right, one_hit, one_add_one_eq_two]) wide_value, ?_, ?_⟩
  · rw [div_eq_mul_one_div 2]; exact (roots_lt (by norm_num)).2.trans (by norm_num)
  · rw [div_eq_mul_one_div 2]; exact (roots_lt (by norm_num)).2.trans (by norm_num)
theorem seldom_true {X : Type} (x : X) : seldom x true = .ofReal (1 / 256) := by
  rw [seldom, ← mean_ind_eq, mean_map, ← show _ = ENNReal.ofReal (1 / 256) from one_of (0 : Fin 256)]; simp [eq_comm]
theorem seldom_false {X : Type} (x : X) : seldom x false = .ofReal (255 / 256) := by
  have := (seldom x).tsum_coe
  rw [tsum_fintype, Fintype.sum_bool, seldom_true] at this
  rw [show (255 / 256 : ℝ) = 1 - 1 / 256 by norm_num, ENNReal.ofReal_sub _ (by norm_num), ENNReal.ofReal_one]
  exact ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top ((add_comm ..).trans this)
theorem lucky_low {X Y : Type} [Fintype X] {part : X → Y} {p : Prog X (fun _ => Bool) Y} {verify : Y → Prog X (fun _ => Bool) Prop}
    (n : Fintype.card X = 32) {v : ℝ} (hp : ∀ i, fixed (marks (some i)) p (part i) = .ofReal v)
    (ok : ∀ i, mean (fixed (marks (some i)) (verify (part i))) ind = 1) :
    32 * ((1 / 256) * (255 / 256) ^ 31 * v) ≤ (Env.random seldom).Pr (p >>= verify) := by
  rw [Env.Pr, law_random_pi, ← mean_ind_true, mean_bind]
  refine (ENNReal.ofReal_le_iff_le_toReal (mean_ne_top _ fun _ => mean_ind_le_one _ _)).1 (le_trans (le_of_eq ?_)
    (ENNReal.tsum_le_tsum (g := fun i : X => _) (f := fun _ => .ofReal ((1 / 256) * (255 / 256) ^ 31 * v)) (fun i => ?_) |>.trans
      (ENNReal.tsum_comp_le_tsum_of_injective (f := fun i : X => marks (some i)) (fun i i' e => ?_) _)))
  · rw [tsum_fintype, Finset.sum_const, Finset.card_univ, n, ENNReal.ofReal_mul (by norm_num)]; simp
  · rw [pi_at _ _ i, Finset.prod_congr rfl fun k hk => (congrArg (seldom k) (show marks (some i) k = false by
      simpa [marks] using (Finset.ne_of_mem_erase hk).symm)).trans (seldom_false k), Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, n, show marks (some i) i = true by simp [marks], seldom_true,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
    refine mul_le_mul_right (le_trans ?_ (mean_fixed_bind _ p verify ind).ge) _
    exact le_trans (by simp only [hp, ok, mul_one, le_refl]) (ENNReal.le_tsum (part i))
  · simpa [marks, eq_comm] using congrFun e i
theorem luckyRoots : LuckyRoots := by
  refine ⟨fun X => ⟨fun _ _ _ => rfl, fun g z => ?_⟩, ⟨fun _ => ⟨le_rfl, fun _ => trivial⟩, fun g y r hr u => ?_,
    lt_of_lt_of_le ?_ (lucky_low (part := id) (by simp) far_value fun i => ?_)⟩,
    fun _ => ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, fun g y r hr u => ?_,
    lt_of_lt_of_le ?_ (lucky_low (part := Prod.fst) (by simp) wide_value fun i => ?_)⟩
  · simp only [update_self]; exact ((mean_ind_eq ..).trans (seldom_true z)).le
  · cases (PMF.mem_support_pure_iff _ _).1 hr
    exact ⟨y, by simp, u⟩
  · have := (roots_lt (x := 1) one_pos).1
    rw [Core.work]; norm_num at this ⊢; linarith
  · exact (mean_pure _ ind).trans (by simp [marks])
  · cases (PMF.mem_support_pure_iff _ _).1 hr
    exact u.elim (fun v => ⟨_, by simp, v⟩) fun v => ⟨_, by simp, v⟩
  · have := (roots_lt (x := 1) one_pos).2
    rw [Core.work]; norm_num at this ⊢; linarith
  · exact (mean_pure _ ind).trans (by obtain ⟨y, _ | _⟩ := i <;> simp [marks])
theorem rootsClaim : RootsClaim := ⟨hideRoots, floors, plantRoots, luckyRoots⟩
end Vrf.Qrom.Witness
