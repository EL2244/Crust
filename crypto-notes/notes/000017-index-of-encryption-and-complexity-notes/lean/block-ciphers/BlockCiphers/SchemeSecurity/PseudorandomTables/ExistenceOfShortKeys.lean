import Mathlib
import BlockCiphers.Definitions.SchemeSecurity
import BlockCiphers.SchemeSecurity.Background.Translation.PropertiesAgainstClasses
import BlockCiphers.SchemeSecurity.Background.Arithmetic.ComparingSecurityLevels
import BlockCiphers.SchemeSecurity.Background.Translation.NaturalPropertiesAsAvoiders
import BlockCiphers.SchemeSecurity.PseudorandomTables.MinimaxByMultiplicativeWeights
import BlockCiphers.SchemeSecurity.PseudorandomTables.TablesWithShortKeys
import ThreeXors.IndependentFactors.RunningTime.RootClassesAndColors

/-! Proves `codesAt`: if there is no natural property against NC¹, then there are pseudorandom tables with short
keys. Tests that reject all small branching programs are amplified by shifts, minimax gives a pseudorandom
distribution on the tables of such programs, and a universal program evaluates them from their descriptions. -/

noncomputable section
namespace Pke.WeakPrfs
open ThreeXors ThreeXors.Bridge ThreeXors.Split ThreeXors.Nat' Filter Pke Pke.Keys Pke.Natural Finset Classical

def cutF {m : ℕ} (n : ℕ) : Formula (Fin m) → Formula (Fin n)
  | .var i => if h : i.1 < n then .var ⟨i, h⟩ else .const 0
  | .const c => .const c
  | .gate op l r => .gate op (cutF n l) (cutF n r)
def extF {n : ℕ} (m : ℕ) (x : V n) : V m := fun i => if h : i.1 < n then x ⟨i, h⟩ else 0
theorem cutF_depth {m n : ℕ} (φ : Formula (Fin m)) : (cutF n φ).depth = φ.depth := by
  induction φ with
  | var i => unfold cutF; split <;> rfl
  | const c => rfl
  | gate op p q ih ih' => simp only [cutF, Formula.depth, ih, ih']
theorem cutF_val {m n : ℕ} (φ : Formula (Fin m)) (x : V n) : (cutF n φ).val x = φ.val (extF m x) := by
  induction φ with
  | var i =>
    unfold cutF
    by_cases h : i.1 < n
    · rw [dite_eq_left h]; exact (show extF m x i = x ⟨i, h⟩ from dite_eq_left h).symm
    · rw [dite_eq_right h]; exact (show extF m x i = 0 from dite_eq_right h).symm
  | const c => rfl
  | gate op p q ih ih' => simp only [cutF, Formula.val, ih, ih']
theorem extF_inj {n m : ℕ} (h : n ≤ m) : Function.Injective (extF (n := n) m) := fun x y e => funext fun i => by
  have := congrFun e ⟨i.1, lt_of_lt_of_le i.2 h⟩
  simpa only [extF, i.2, dite_true] using this

theorem liftF {n m D S : ℕ} (h : n ≤ m) (nat : Natural (n := n) (IsFormula D) S) : Natural (n := m) (IsFormula D) S := by
  obtain ⟨A, circ, d, r⟩ := natural_iff.1 nat
  refine natural_iff.2 ⟨fun T => A fun x => T (extF m x), circ.comp_proj (f := fun (T : V m → F2) x => T (extF m x)) (.pi fun x => IsProj.apply _), ?_, ?_⟩
  · have := law_restrict (Ω := F2) (extF_inj h)
    rw [← this, pr_law] at d
    exact d
  · rintro T ⟨φ, deep, eq⟩
    exact r _ ⟨cutF n φ, (cutF_depth φ).trans_le deep, fun x => (eq _).trans (cutF_val φ x).symm⟩

theorem deltaFree {q : ℕ} (h : NoPropertyAgainstFormulas 1 q) (a b : ℕ) (hb : 0 < b) : NoPropertyAgainstFormulas a b := by
  obtain ⟨d, N, h⟩ := h
  refine ⟨d * (a * q + 1) + d, N + 2, fun n hn k hk nat => ?_⟩
  have long : n ≤ n ^ (a * q + 1) := Nat.le_self_pow (by omega) n
  have k1 : k ≤ n ^ a := (Nat.le_self_pow hb.ne' k).trans hk
  refine h (n ^ (a * q + 1)) (by omega) k ?_ (natural_mono (liftF long nat) le_rfl fun T ⟨φ, deep, eq⟩ => ⟨φ, deep.trans ?_, eq⟩)
  · rw [pow_one]
    refine (Nat.pow_le_pow_left k1 q).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  · generalize a * q + 1 = e
    have h1 : n ^ e ≤ 2 ^ ((n.log2 + 1) * e) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.lt_log2_self (n := n)).le _
    have h2 := log2_mono h1
    rw [Nat.log2_two_pow] at h2
    have := Nat.mul_le_mul_left d h2
    nlinarith [Nat.zero_le (d * n.log2)]

theorem unary {α : Type} [Bits α] {f : α → F2} {S : ℕ} (h : HasProg f S) (u : F2 → F2) : HasProg (fun x => u (f x)) (S + 1) := by
  by_cases e : u 0 = u 1
  · refine ((IsAffine.const (β := F2) (u 0)).hasProg.mono (by omega)).congr fun x => ?_
    rcases F2.eq_zero_or_one (f x) with h | h <;> simp [h, e]
  · refine (h.add_const (u 0)).congr fun x => ?_
    rcases F2.eq_zero_or_one (f x) with h | h
    · simp [h]
    · rw [h, add_comm]
      exact (F2.add_one_eq_of_ne (Ne.symm e)).symm

theorem formula_prog {m : ℕ} (φ : Formula (Fin m)) : HasProg (fun x : V m => (φ.val x : F2)) (6 ^ φ.depth) := by
  induction φ with
  | var i => exact (IsProj.apply i).isAffine.hasProg
  | const c => exact (IsAffine.const (β := F2) c).hasProg
  | gate op l r hl hr =>
    let o : F2 → F2 → F2 := op
    have hl := hl.mono (Nat.pow_le_pow_right (by omega) (le_max_left l.depth r.depth))
    have hr := hr.mono (Nat.pow_le_pow_right (by omega) (le_max_right l.depth r.depth))
    have pos : 0 < 6 ^ max l.depth r.depth := by positivity
    refine (((unary hr (o 0)).add (hl.mul (unary hr fun b => o 0 b + o 1 b))).mono ?_).congr fun x => ?_
    · simp only [Formula.depth, pow_succ]; omega
    · change o (l.val x) (r.val x) = _
      generalize (r.val x : F2) = q
      rcases F2.eq_zero_or_one (l.val x) with h | h
      · erw [h]; simp
      · erw [h]; simp [← add_assoc, CharTwo.add_self_eq_zero]

theorem shift_prog {n M : ℕ} (a : Fin n → Fin M) (g : Fin (n * M + 1) → F2) :
    HasProg (shift a g) (n * (n * M + 1) * 2 + 1) := by
  have := HasProg.weightedSum (α := V n) (G := ZMod (n * M + 1)) univ (b := fun i x => x i) (T := 1)
    (fun i => ((a i : ℕ) : ZMod (n * M + 1))) (fun i _ => (IsProj.apply i).isAffine.hasProg) fun z => g ⟨z.val, ZMod.val_lt z⟩
  simp only [card_univ, Fintype.card_fin, ZMod.card] at this
  refine this.congr fun x => congrArg g (Fin.ext ?_)
  have e : (∑ i ∈ univ.filter fun i => x i = 1, ((a i : ℕ) : ZMod (n * M + 1))) = ((wt a x : ℕ) : ZMod (n * M + 1)) := by
    rw [wt, Nat.cast_sum, Finset.sum_filter]
    exact sum_congr rfl fun i _ => by split_ifs <;> simp
  simp only [e]
  exact (ZMod.val_cast_of_lt (Nat.lt_succ_of_le (wt_le a x))).symm

/-- What a single shift costs. -/
def cost (n : ℕ) : ℕ := n * (n * (2 * n + 1) + 1) * 2 + 2

theorem stepP {n R Z : ℕ} {α : ℝ} (h : Avoider {T : Keys.Table (Fin n) | HasProg T (R + cost n)} Z α) :
    Avoider {T : Keys.Table (Fin n) | HasProg T R} (Z + (Z + 1) + 1) (min (1 / 2) (5 / 4 * α)) := by
  obtain ⟨A, circ, dens, rej⟩ := h
  obtain ⟨⟨a, g⟩, little⟩ := exists_shift
    (fun ω : (Fin n → Fin (2 * n + 1)) × (Fin (n * (2 * n + 1) + 1) → F2) => shift ω.1 ω.2) (bias_shift n)
    (fun T => if A T = 1 then 1 else 0) fun T => by split_ifs <;> simp
  dsimp only at little
  have forms := shift_prog a g
  generalize shift a g = s at little forms
  refine ⟨fun T => A T + A (T + s) + A T * A (T + s),
    circ.op (fun p q => p + q + p * q) (circ.comp_add_const s), ?_, fun T hT => ?_⟩
  · let _ : DecidableEq (Fin n → F2) := fun _ _ => propDecidable _
    rw [pr_eq] at dens ⊢
    have each (T : Keys.Table (Fin n)) : (if A T + A (T + s) + A T * A (T + s) = 1 then (1 : ℝ) else 0) =
        (if A T = 1 then 1 else 0) + (if A (T + s) = 1 then 1 else 0) -
          (if A T = 1 then 1 else 0) * if A (T + s) = 1 then 1 else 0 := by
      generalize A T = p; generalize A (T + s) = q
      rcases F2.eq_zero_or_one p with rfl | rfl <;> rcases F2.eq_zero_or_one q with rfl | rfl
      · simp
      · simp
      · simp
      · rw [ite_eq_left (by decide)]; simp
    simp only [each]
    rw [sum_sub_distrib, sum_add_distrib, sum_shift (fun T => if A T = 1 then (1 : ℝ) else 0) s]
    have below : (∑ T, (if A T = 1 then (1 : ℝ) else 0) * if A (T + s) = 1 then 1 else 0) ≤
        ∑ T, if A T = 1 then (1 : ℝ) else 0 := Finset.sum_le_sum fun T _ => by split_ifs <;> simp
    have nn : (0 : ℝ) ≤ ∑ T, if A T = 1 then (1 : ℝ) else 0 := Finset.sum_nonneg fun T _ => by split_ifs <;> simp
    have pos : (0 : ℝ) < Fintype.card ((Fin n → F2) → F2) := Nat.cast_pos.2 Fintype.card_pos
    generalize (∑ T, (if A T = 1 then (1 : ℝ) else 0) * if A (T + s) = 1 then 1 else 0) = o at *
    generalize (∑ T, if A T = 1 then (1 : ℝ) else 0) = x at *
    generalize (Fintype.card ((Fin n → F2) → F2) : ℝ) = N at *
    rw [le_div_iff₀ pos] at dens ⊢
    rcases le_total x (N / 2) with le | le
    · refine (mul_le_mul_of_nonneg_right (min_le_right ..) pos.le).trans ?_
      have h1 : x ^ 2 ≤ x * (N / 2) := by rw [sq]; exact mul_le_mul_of_nonneg_left le nn
      have h2 : N * (4 * o) ≤ N * (3 * x) := by linarith
      have h3 := le_of_mul_le_mul_left h2 pos
      linarith
    · refine (mul_le_mul_of_nonneg_right (min_le_left ..) pos.le).trans ?_
      linarith
  · have h1 : A T = 0 := rej T (HasProg.mono hT (Nat.le_add_right ..))
    have h2 : A (T + s) = 0 := rej _ ((HasProg.add hT forms).mono (by unfold cost; omega))
    simp only [h1, h2, add_zero, mul_zero]

theorem stepsP {n : ℕ} (i : ℕ) : ∀ {R Z : ℕ} {α : ℝ},
    Avoider {T : Keys.Table (Fin n) | HasProg T (R + i * cost n)} Z α →
    Avoider {T : Keys.Table (Fin n) | HasProg T R} (2 ^ i * (Z + 2)) (min (1 / 2) ((5 / 4) ^ i * α)) := by
  induction i with
  | zero =>
    intro R Z α h
    rw [zero_mul, add_zero] at h
    exact h.mono (fun _ h => h) (by rw [pow_zero]; omega) ((min_le_right ..).trans (by simp))
  | succ i ih =>
    intro R Z α h
    rw [add_one_mul, ← add_assoc] at h
    refine (ih (stepP h)).mono (fun _ h => h) (le_of_eq (by ring)) (le_min (min_le_left ..) ?_)
    have one : (1 : ℝ) ≤ (5 / 4) ^ i := one_le_pow₀ (by norm_num)
    rcases le_total (1 / 2) (5 / 4 * α) with le | le
    · rw [min_eq_left le]
      exact (min_le_left ..).trans (by linarith)
    · rw [min_eq_right le]
      exact (min_le_right ..).trans (le_of_eq (by ring))

theorem ampP {n R Z j : ℕ} (h : Avoider {T : Keys.Table (Fin n) | HasProg T (R + 4 * j * cost n)} Z (1 / 2 ^ j)) :
    Avoider {T : Keys.Table (Fin n) | HasProg T R} (2 ^ (4 * j) * (Z + 2)) (1 / 2) := by
  refine (stepsP (4 * j) h).mono (fun _ h => h) le_rfl (le_min le_rfl ?_)
  have : (2 : ℝ) ^ j ≤ (5 / 4) ^ (4 * j) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) j
  rw [mul_one_div, le_div_iff₀ (by positivity)]
  have pos : (0 : ℝ) < 2 ^ j := by positivity
  linarith

theorem six_pow (d n : ℕ) (hn : n ≠ 0) : 6 ^ (d * n.log2 + d) ≤ 8 ^ d * n ^ (3 * d) := by
  have h : 2 ^ n.log2 ≤ n := Nat.log2_self_le hn
  calc _ ≤ (2 ^ 3) ^ (d * n.log2 + d) := Nat.pow_le_pow_left (by norm_num) _
    _ = 8 ^ d * (2 ^ n.log2) ^ (3 * d) := by
        rw [pow_add, mul_comm, ← pow_mul 2 n.log2, ← pow_mul 2 3 (d * _)]
        congr 2; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

/-- There is a pseudorandom multiset of tables, each of which has a program of polynomial size. -/
theorem multisetP {δ : ℝ} (one : 1 < δ) (h : NoPropertyAgainstFormulas 1 1) : ∃ e, ∀ᶠ n in atTop,
    ∃ (K : Type) (_ : _root_.Finite K) (_ : Nonempty K) (T : K → Keys.Table (Fin n)),
      (∀ y, HasProg (T y) (n ^ e)) ∧ Pseudorandom (IndependentFactors.level δ n) (1 / IndependentFactors.level δ n) T := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  obtain ⟨a, lt⟩ := exists_nat_gt δ
  obtain ⟨D, N, h⟩ := deltaFree h a 1 one_pos
  obtain ⟨d, mm⟩ := minimaxStatement
  have up := upExp_floor_rpow (show 0 ≤ δ by linarith)
  have hj : UpExp (fun n : ℕ => ⌊(n : ℝ) ^ δ⌋₊ + 2) δ := up.add_const (by linarith) 2
  have hn : UpExp (fun n : ℕ => n) δ := UpExp.id.mono one.le
  have c1 : UpExp cost 4 := by
    have i := UpExp.id
    have := (((i.mul ((i.mul ((i.const_mul 2).add_const zero_le_one 1)).add_const (by norm_num) 1)).mul (UpExp.const 2))).add_const
      (by norm_num) 2
    exact this.mono (by norm_num)
  obtain ⟨e, he⟩ := (((UpExp.id.pow (3 * D)).const_mul (8 ^ D)).add_max ((hj.const_mul 4).mul c1)).exists_eventually_le_pow
  refine ⟨e, ?_⟩
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1, he,
    (((hj.const_mul 4).add ((hj.add hn).const_mul d)).add_const (by linarith) 2).eventually_le (LowExp.id.pow a) (by simpa using lt)]
    with n hN pos he size
  refine mm {T | HasProg T (n ^ e)} _ (IndependentFactors.level_pos ..) fun av => ?_
  refine h n hN (n ^ a) (by simp) (natural_iff.2 ?_)
  unfold IndependentFactors.level at av
  generalize ⌊(n : ℝ) ^ δ⌋₊ = k at *
  refine (ampP (R := 8 ^ D * n ^ (3 * D)) (Z := 2 ^ (d * (k + 2 + n))) (j := k + 2)
    (av.mono (fun T hT => HasProg.mono hT he) ?_ ?_)).mono (fun T ⟨φ, deep, eq⟩ => ?_) (le_trans ?_ (pow size)) le_rfl
  · rw [mul_comm, pow_mul]
    refine Nat.pow_le_pow_left ?_ d
    have := pow (show k ≤ k + n by omega)
    have := pow (show n ≤ k + n by omega)
    have := Nat.two_pow_pos (k + n)
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [add_right_comm k 2 n, pow_add 2 (k + n)]
    omega
  · rw [pow_add]; push_cast; rw [mul_comm]; norm_num
  · exact ((formula_prog φ).mono ((Nat.pow_le_pow_right (by omega) deep).trans (six_pow D n (by omega)))).congr eq
  · rw [add_assoc (4 * (k + 2)), pow_add 2 (4 * (k + 2))]
    refine Nat.mul_le_mul_left _ ?_
    have := Nat.two_pow_pos (d * (k + 2 + n))
    rw [pow_add 2 (d * (k + 2 + n))]
    omega

theorem codesAt {δ : ℝ} (one : 1 < δ) (h : ThreeXors.NoPropertyAgainstFormulas 1 1) : CodesAt δ := by
  obtain ⟨e, h⟩ := multisetP one h
  have i := UpExp.id
  have b := ((i.pow e).add_const (by positivity) 1).pow 2
  have p := b.mul ((i.const_mul 2).add_const zero_le_one 4)
  have l := b.mul (i.add_const zero_le_one 1)
  obtain ⟨c, hc⟩ := (((p.add_const (by positivity) 1).pow 2).mul
    ((l.add_max i).add_const (by positivity) 3)).exists_eventually_le_pow
  refine ⟨c + 2, by omega, ?_⟩
  filter_upwards [h, hc, eventually_ge_atTop 1] with n ⟨K, _, _, T, prog, sec⟩ hc pos
  replace hc := hc.trans (Nat.pow_le_pow_right pos (show c ≤ c + 2 by omega))
  revert hc
  suffices key : ∀ lam B : ℕ, (∀ y, HasProg (T y) B) →
      ((B + 1) ^ 2 * (2 * n + 4) + 1) ^ 2 * ((B + 1) ^ 2 * (n + 1) + n + 3) ≤ lam →
      ∃ (Ω : Type) (_ : _root_.Finite Ω) (_ : Nonempty Ω) (dk : Ω → V lam) (ev : V lam → V n → F2),
        HasProg (fun p : V lam × V n => ev p.1 p.2) lam ∧ HasCirc (fun p : V lam × V n => ev p.1 p.2) lam ∧
        Pseudorandom (IndependentFactors.level δ n) (1 / IndependentFactors.level δ n) fun ω => ev (dk ω) from key _ _ prog
  clear prog
  intro lam B prog hc
  have card : Fintype.card (WIdx B (Fin n)) = (B + 1) ^ 2 * (n + 1) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_option]; ring
  have h1 : (B + 1) ^ 2 * (n + 1) ≤ lam :=
    le_trans (le_trans (by omega) (Nat.le_mul_of_pos_left _ (by positivity))) hc
  have h2 : (B + 1) ^ 2 * (2 * n + 4) ≤ lam :=
    le_trans (le_trans (le_trans (Nat.le_succ _) (Nat.le_self_pow two_ne_zero _)) (Nat.le_mul_of_pos_right _ (by omega))) hc
  obtain ⟨ι⟩ : Nonempty (WIdx B (Fin n) ↪ Fin lam) := Function.Embedding.nonempty_of_card_le (by rw [card]; simpa using h1)
  choose a ha using fun y => hasProg_iff_univ_fun.1 (prog y)
  have u := hasProg_univProg B (Fin n)
  have proj : IsProj fun p : V lam × V n => ((fun w => p.1 (ι w), p.2) : (WIdx B (Fin n) → F2) × (Fin n → F2)) := by fun_prop
  rw [Fintype.card_fin] at u
  refine ⟨K, inferInstance, inferInstance, fun y => Function.extend ι (a y) 0, fun k x => univProg B (fun w => k (ι w)) x,
    (u.comp_affine proj.isAffine).mono h2, (u.hasCirc.comp_proj proj).mono (le_trans (le_of_eq ?_) hc), ?_⟩
  · simp only [len_prod, len_fun, len_F2, card, Fintype.card_fin, mul_one]
  · simp only [ι.injective.extend_apply]
    convert sec using 2 with y
    exact (ha y).symm

end Pke.WeakPrfs
