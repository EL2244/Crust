import Mathlib
import BlockCiphers.Definitions.SchemeSecurity
import BlockCiphers.SchemeSecurity.Background.Translation.PropertiesAgainstClasses
import BlockCiphers.SchemeSecurity.Background.Translation.HardSumsAndProducts
import BlockCiphers.SchemeSecurity.Background.Translation.NaturalPropertiesAsAvoiders
import BlockCiphers.SchemeSecurity.Encryption.FromTablesAndHints
import BlockCiphers.SchemeSecurity.PseudorandomTables.MinimaxByMultiplicativeWeights
import ThreeXors.Background.Translation.SumsAndAffineForms

/-! If there is no natural property against tables with forehead forms, then amplification and minimax give
pseudorandom tables with such forms (`tableAt'_of_noNatural`). Formulas of logarithmic depth have such forms, so the
absence of natural properties against NC1 suffices (`nc1GivesForms`). -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 1024
namespace Pke.WeakPrfs
open ThreeXors ThreeXors.Bridge ThreeXors.Split ThreeXors.Nat' Filter Pke Pke.Keys Pke.Split Pke.Natural Pke.BiasedNoise.Node

theorem pr_sum (Ω : Type) [Fintype Ω] [Nonempty Ω] (E : Ω → Prop) [DecidablePred E] :
    (unif Ω).pr E = (∑ ω, if E ω then (1 : ℝ) else 0) / Fintype.card Ω := by
  rw [← Fintype.expect_eq_sum_div_card, ← ex_unif, ← Law.pr_eq]

theorem sum_ite_bounds {Ω : Type} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    0 ≤ (∑ ω, if E ω then (1 : ℝ) else 0) ∧ (∑ ω, if E ω then (1 : ℝ) else 0) ≤ Fintype.card Ω := by
  refine ⟨Finset.sum_nonneg fun ω _ => by split_ifs <;> norm_num, ?_⟩
  calc _ ≤ ∑ _ω : Ω, (1 : ℝ) := Finset.sum_le_sum fun ω _ => by split_ifs <;> norm_num
    _ = _ := by simp

theorem frac_close {A B k q r L : ℝ} (hk : 0 < k) (hM : 0 < k * q + r) (hL : 0 < L) (A0 : 0 ≤ A) (Ak : A ≤ k) (B0 : 0 ≤ B)
    (Br : B ≤ r) (big : r * L ≤ k * q + r) : |(q * A + B) / (k * q + r) - A / k| ≤ 1 / L := by
  have r0 : 0 ≤ r := B0.trans Br
  have e : (q * A + B) / (k * q + r) - A / k = (B * k - A * r) / ((k * q + r) * k) := by
    rw [eq_div_iff (mul_pos hM hk).ne', sub_mul, ← mul_assoc, div_mul_cancel₀ _ hM.ne', mul_comm (k * q + r) k, ← mul_assoc,
      div_mul_cancel₀ _ hk.ne']
    ring
  have h1 := mul_le_mul_of_nonneg_right Br hk.le
  have h2 := mul_le_mul_of_nonneg_right Ak r0
  have h3 := mul_nonneg B0 hk.le
  have h4 := mul_nonneg A0 r0
  have bound : r * k / ((k * q + r) * k) ≤ 1 / L := by
    rw [div_le_div_iff₀ (mul_pos hM hk) hL]
    have := mul_le_mul_of_nonneg_right big hk.le
    linarith [mul_right_comm r k L]
  have pos := mul_pos hM hk
  rw [e, abs_le]
  constructor
  · rw [neg_le, ← neg_div]
    exact (div_le_div_of_nonneg_right (by linarith [mul_comm k r]) pos.le).trans bound
  · exact (div_le_div_of_nonneg_right (by linarith) pos.le).trans bound

/-- Bits give almost uniform elements of a finite set. -/
theorem exists_close (K : Type) [_root_.Finite K] [Nonempty K] {L : ℕ} (hL : 0 < L) :
    ∃ (lam : ℕ) (g : V lam → K), Pke.Close (1 / L) (law g) (unif K) := by
  classical
  have := Fintype.ofFinite K
  have kpos : 0 < Fintype.card K := Fintype.card_pos
  obtain ⟨lam, hlam⟩ : ∃ lam, Fintype.card K * L ≤ 2 ^ lam := ⟨_, Nat.lt_two_pow_self.le⟩
  have split := Nat.div_add_mod (2 ^ lam) (Fintype.card K)
  have rlt := Nat.mod_lt (2 ^ lam) kpos
  generalize 2 ^ lam / Fintype.card K = q at split
  generalize 2 ^ lam % Fintype.card K = r at split rlt
  have card : Fintype.card (V lam) = Fintype.card (K × Fin q ⊕ Fin r) := by simp [split]
  let e := Fintype.equivOfCardEq card
  let g : K × Fin q ⊕ Fin r → K := Sum.elim Prod.fst fun _ => Classical.arbitrary K
  have : Nonempty (K × Fin q ⊕ Fin r) := ⟨e 0⟩
  refine ⟨lam, fun x => g (e x), fun E => ?_⟩
  rw [law_equiv e g, pr_law, pr_sum, pr_sum]
  obtain ⟨A0, Ak⟩ := sum_ite_bounds E
  obtain ⟨B0, Br⟩ := sum_ite_bounds fun _ : Fin r => E (Classical.arbitrary K)
  have big : r * L ≤ Fintype.card K * q + r := ((Nat.mul_le_mul_right L rlt.le).trans hlam).trans_eq split.symm
  have pos : 0 < Fintype.card K * q + r := split ▸ Nat.two_pow_pos lam
  have := frac_close (q := q) (L := L) (Nat.cast_pos.2 kpos) (r := r) (by exact_mod_cast pos) (Nat.cast_pos.2 hL) A0 Ak B0
    (by simpa using Br) (by exact_mod_cast big)
  have num : (∑ ω : K × Fin q ⊕ Fin r, if E (g ω) then (1 : ℝ) else 0) = q * (∑ ω : K, if E ω then (1 : ℝ) else 0) +
      ∑ _ω : Fin r, if E (Classical.arbitrary K) then (1 : ℝ) else 0 := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.mul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun x _ => ?_) rfl
    change (∑ _y : Fin q, if E x then (1 : ℝ) else 0) = _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have den : (Fintype.card (K × Fin q ⊕ Fin r) : ℝ) = Fintype.card K * q + r := by simp
  rw [num, den]
  exact this

theorem formsN' {n t u : ℕ} {T : Keys.Table (Fin n)} (h : IsShortSumOfProducts t u T) : FormsN T t (2 ^ u) := fun Z hZ => by
  classical
  obtain ⟨g, blind, eq⟩ := h fun i => if h : ∃ v, i ∈ Z v then some h.choose else none
  refine ⟨Fin (2 ^ u), inferInstance, g, by simp, fun j v x x' hx => blind j v x x' fun i hi => hx i fun mem => hi ?_,
    funext fun x => ?_⟩
  · have ex : ∃ v, i ∈ Z v := ⟨v, mem⟩
    rw [dite_eq_left ex]
    by_contra ne
    exact Finset.disjoint_left.1 (hZ fun h => ne (congrArg some h)) ex.choose_spec mem
  · refine Eq.trans ?_ (table_apply (X := Fin n) g x).symm
    exact (eq x).trans ((sum_eq _ _).trans (Finset.sum_congr rfl fun j _ => Split.prod_eq _ _))

theorem forms' {n t u : ℕ} {T : Keys.Table (Fin n)} (pos : 0 < t) (h : FormsN T t (2 ^ u)) : IsShortSumOfProducts t u T := fun owner => by
  classical
  have : Nonempty (Fin t) := ⟨⟨0, pos⟩⟩
  obtain ⟨g, free, e⟩ := (h (fun v => Finset.univ.filter fun i => owner i = some v) fun v w ne =>
    Finset.disjoint_left.2 fun i hi hj => ne (Option.some.inj
      ((Finset.mem_filter.1 hi).2.symm.trans (Finset.mem_filter.1 hj).2))).exists_fin
  refine ⟨g, fun j v x x' hx => free j v x x' fun i hi => hx i fun e => hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, e⟩),
    fun x => ?_⟩
  exact ((congrFun e x).trans (table_apply (X := Fin n) g x)).trans
    ((sum_eq _ _).trans (Finset.sum_congr rfl fun j _ => Split.prod_eq _ _)).symm

/-- By amplification and minimax. -/
theorem multiset' {a b : ℕ} {δ : ℝ} (hb : 0 < b) (one : 1 < δ) (lt : δ < (a : ℝ) / b) (h : NoPropertyAgainstSums a b) :
    ∃ p c, ∀ᶠ n in atTop, ∃ (K : Type) (_ : _root_.Finite K) (_ : Nonempty K) (T : K → Keys.Table (Fin n)),
      (∀ y, FormsN (T y) (n.log2 ^ (p + 1)) (2 ^ (root c n + root 1 n + 1))) ∧
      Pseudorandom (IndependentFactors.level δ n) (1 / IndependentFactors.level δ n) T := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  obtain ⟨c, amp⟩ := amplifyStatement
  obtain ⟨d, mm⟩ := minimaxStatement
  obtain ⟨p, c', N, h⟩ := h
  refine ⟨p, c', ?_⟩
  have up := upExp_floor_rpow (show 0 ≤ δ by linarith)
  have low := lowExp_floor_rpow (show 0 ≤ (a : ℝ) / b by linarith)
  have hj : UpExp (fun n : ℕ => ⌊(n : ℝ) ^ δ⌋₊ + 2) δ := up.add_const (by linarith) 2
  have hn : UpExp (fun n : ℕ => n) δ := UpExp.id.mono one.le
  filter_upwards [eventually_ge_atTop N, tendsto_log2.eventually_ge_atTop 2,
    ((hj.const_mul c).mul ((UpExp.id.add_const zero_le_one 1).pow 2)).eventually_le_two_pow (low_root 1) (by norm_num),
    (((hj.const_mul c).add (((hj.add hn).const_mul d).add hn)).add_const (by linarith) 2).eventually_le low lt]
    with n hn log terms size
  obtain ⟨u, hu, h⟩ := h n hn
  have le := le_root.2 hu
  have two : 2 ≤ n.log2 ^ (p + 1) := log.trans (Nat.le_self_pow p.succ_ne_zero _)
  have more : n.log2 ^ p ≤ n.log2 ^ (p + 1) := Nat.pow_le_pow_right (by omega) p.le_succ
  refine mm {T | FormsN T (n.log2 ^ (p + 1)) (2 ^ (root c' n + root 1 n + 1))} _ (IndependentFactors.level_pos ..) fun av => ?_
  refine h _ (floor_pow n a hb) (natural_iff.2 ?_)
  unfold IndependentFactors.level at av
  generalize ⌊(n : ℝ) ^ δ⌋₊ = k at *
  refine (amp n (n.log2 ^ (p + 1)) (2 ^ (root c' n + root 1 n)) (2 ^ (d * (k + 2 + n))) (k + 2) two
    (av.mono (fun T hT => FormsN.mono hT ?_) ?_ ?_)).mono
    (fun T hT => (players (formsN' hT) more).mono (pow (by omega))) (le_trans ?_ (pow size)) le_rfl
  · have := terms.trans (pow (Nat.le_add_left _ (root c' n)))
    rw [pow_succ 2]; omega
  · rw [mul_comm, pow_mul]
    refine Nat.pow_le_pow_left ?_ d
    have := pow (show k ≤ k + n by omega)
    have := pow (show n ≤ k + n by omega)
    have := Nat.two_pow_pos (k + n)
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [add_right_comm k 2 n, pow_add 2 (k + n)]
    omega
  · rw [pow_add]; push_cast; rw [mul_comm]; norm_num
  · rw [add_assoc (c * (k + 2)), pow_add 2 (c * (k + 2))]
    refine Nat.mul_le_mul_left _ ?_
    have := pow (show d * (k + 2 + n) ≤ d * (k + 2 + n) + n by omega)
    have := pow (show n ≤ d * (k + 2 + n) + n by omega)
    have := Nat.two_pow_pos (d * (k + 2 + n) + n)
    rw [pow_add 2 (d * (k + 2 + n) + n)]
    omega

/-- Fixing the first `n` bits. -/
theorem hasForm_of_formsN {n t R lam : ℕ} (pos : 0 < t) {T : V lam → Keys.Table (Fin (n + n))} (h : ∀ y, FormsN (T y) t R)
    (al : V n) {Z : Fin t → Finset (Fin n)} (hZ : Pairwise (Function.onFun Disjoint Z)) :
    Forehead.HasForm (fun y (x : V n) => T y (Fin.append al x)) Z (Fin R)
      (Fintype.card (V lam) * (len (V lam) + 2 * len (Keys.Table (Fin n)))) := by
  classical
  have : Nonempty (Fin t) := ⟨⟨0, pos⟩⟩
  let D (v : Fin t) : Finset (Fin (n + n)) := Finset.univ.filter fun i => ∃ j ∈ Z v, Fin.natAdd n j = i
  have hD : Pairwise (Function.onFun Disjoint D) := fun v w ne => Finset.disjoint_left.2 fun i hi hj => by
    obtain ⟨j, mj, ej⟩ := (Finset.mem_filter.1 hi).2
    obtain ⟨j', mj', ej'⟩ := (Finset.mem_filter.1 hj).2
    have : j = j' := Fin.ext (by have := congrArg Fin.val (ej.trans ej'.symm); simpa using this)
    exact Finset.disjoint_left.1 (hZ ne) mj (this ▸ mj')
  choose g free e using fun y => (h y D hD).exists_fin
  refine ⟨fun i v y x => g y i v (Fin.append al x), fun i v y x x' hx => free y i v _ _ fun j hj => ?_,
    fun i v => HasCirc.table _, fun y => funext fun x => ?_⟩
  · refine Fin.addCases (fun j _ => ?_) (fun j hj => ?_) j hj
    · simp only [Fin.append_left]
    · simp only [Fin.append_right]
      exact hx j fun mem => hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, j, mem, rfl⟩)
  · exact ((congrFun (e y) _).trans (table_apply (g y) _)).trans
      (table_apply (X := Fin n) (fun i v x => g y i v (Fin.append al x)) x).symm

theorem tableAt'_of_noNatural {a b : ℕ} {δ : ℝ} (hb : 0 < b) (one : 1 < δ) (lt : δ < (a : ℝ) / b) :
    ThreeXors.NoPropertyAgainstSums a b → ∃ w, ThreeXors.Split.Sub w ∧ TableAt' δ w := fun h => by
  obtain ⟨δ', above, below⟩ := exists_between lt
  have one' := one.trans above
  obtain ⟨p, c, h⟩ := multiset' hb one' below h
  have dbl : UpExp (fun n : ℕ => n + n) 1 := UpExp.id.add UpExp.id
  have sub (c : ℕ) : Sub fun n => root c (n + n) :=
    ⟨_, root_lt c, by simpa using (up_root c).comp dbl (by positivity) zero_le_one⟩
  have grow : Tendsto (fun n : ℕ => n + n) atTop atTop := (LowExp.id.add_right fun n => n).tendsto one_pos
  refine ⟨fun n => root c (n + n) + root 1 (n + n) + 1, ((sub c).add (sub 1)).add ⟨0, one_pos, UpExp.const 1⟩,
    2 * (p + 1), ?_⟩
  filter_upwards [grow.eventually h, drop one' above 1, tendsto_log2.eventually_ge_atTop 2, eventually_ge_atTop 1]
    with n ⟨K, _, _, T, form, sec⟩ room log pos
  have lv : IndependentFactors.level δ' n ≤ IndependentFactors.level δ' (n + n) := Nat.pow_le_pow_right two_pos (Nat.floor_mono
    (Real.rpow_le_rpow (Nat.cast_nonneg n) (Nat.cast_le.2 (Nat.le_add_right n n)) (by linarith)))
  have lpos := IndependentFactors.level_pos δ' n
  obtain ⟨lam, g, close⟩ := exists_close K lpos
  have room := room 2 (by simpa using Nat.pow_le_pow_right two_pos pos)
  have sec' : Pseudorandom (IndependentFactors.level δ n) (1 / IndependentFactors.level δ n) fun y => T (g y) := by
    have c₁ : (law fun y => T (g y)) ≈[IndependentFactors.level δ n, 1 / IndependentFactors.level δ' n] law T := (close.map T).indist
    refine (c₁.trans (Indist.mono sec (by omega) (one_div_le_one_div_of_le (Nat.cast_pos.2 lpos) (Nat.cast_le.2 lv)))).mono
      le_rfl ?_
    have := room.2
    push_cast at this
    linarith
  refine ⟨lam, Fintype.card (V lam) * (len (V lam) + 2 * len (Keys.Table (Fin n))), fun y x => T (g y) (Fin.append x.1 x.2), sec'.restrict (α := F2) append_inj,
    fun al Pl _ hPl Z hZ Λ hΛ => ?_⟩
  have cl : n.log2 ≤ Nat.clog 2 n := Nat.log2_eq_log_two ▸ Nat.log_le_clog 2 n
  have l2 : (n + n).log2 = n.log2 + 1 := by rw [← two_mul]; exact Nat.log2_two_mul (by omega)
  have few : (n + n).log2 ^ (p + 1) ≤ Fintype.card Pl := by
    refine le_trans ?_ hPl
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by rw [l2]; nlinarith) _
  have tpos : 0 < (n + n).log2 ^ (p + 1) := Nat.pow_pos (by omega)
  obtain ⟨e⟩ : Nonempty (Fin ((n + n).log2 ^ (p + 1)) ↪ Pl) := Function.Embedding.nonempty_of_card_le (by simpa using few)
  obtain ⟨ι⟩ : Nonempty (Fin (2 ^ (root c (n + n) + root 1 (n + n) + 1)) ↪ (Fin Λ → F2)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using Nat.pow_le_pow_right two_pos hΛ)
  have : Nonempty (Fin ((n + n).log2 ^ (p + 1))) := ⟨⟨0, tpos⟩⟩
  exact form_pad e ι (hasForm_of_formsN tpos (T := fun y => T (g y)) (fun y => form _) al
    fun v w ne => hZ fun h => ne (e.injective h))

theorem formulas (d : ℕ) : ∃ p c N, ∀ n ≥ N, ∀ T : ThreeXors.Table n, IsFormula (d * n.log2 + d) T →
    IsShortSumOfProducts (n.log2 ^ p) (root c n) T := by
  obtain ⟨a, c, -, hc, form⟩ := Forehead.hasForm_of_formula (16 ^ d + 8 * d + 1)
  have scale : ∀ᶠ n : ℕ in atTop, n ^ (c - 1) ≤ root c n ^ c := by
    refine (UpExp.id.pow (c - 1)).eventually_le ((low_root c).pow c) ?_
    obtain ⟨c, rfl⟩ : ∃ m, c = m + 1 := ⟨c - 1, by omega⟩
    rw [Nat.add_sub_cancel, ← mul_div_assoc, lt_div_iff₀ (Nat.cast_pos.2 (Nat.succ_pos _))]
    push_cast
    nlinarith
  obtain ⟨N, h⟩ := eventually_atTop.1 (form.and (scale.and ((tendsto_log2.eventually_ge_atTop 2).and
    (show ∀ᶠ n : ℕ in atTop, n ^ (16 ^ d + 8 * d) + (16 ^ d + 8 * d) ≤ n ^ (16 ^ d + 8 * d + 1) by
      generalize 16 ^ d + 8 * d = e; growth))))
  refine ⟨2 * a, c, N, fun n hn T ⟨φ, deep, eq⟩ => ?_⟩
  obtain ⟨form, scale, log, small⟩ := h n hn
  obtain ⟨ψ, val⟩ := full φ _ deep id
  have cl : Nat.clog 2 n ≤ n.log2 + 1 := Nat.clog_le_of_le_pow (Nat.lt_log2_self (n := n)).le
  refine forms' (Nat.pow_pos (by omega)) fun D hD => ?_
  obtain ⟨g, free, -, e⟩ := form (Fin n) (by simp) (Fin (n.log2 ^ (2 * a)))
    (by rw [Fintype.card_fin, pow_mul]; exact Nat.pow_le_pow_left (by nlinarith) _) D hD (root c n) scale
    Empty (by simp) n 2 _ ψ ((Bridge.size_le d n).trans small) (fun p => p.1) (IsProj.id.fst.isAffine)
  refine ⟨Fin (root c n) → F2, inferInstance, fun i j => g i j 0, by simp, fun i j => free i j 0, ?_⟩
  exact (funext fun x => (eq x).trans (val x).symm).trans (e 0)

end Pke.WeakPrfs

theorem ThreeXors.nc1GivesForms : ThreeXors.NC1GivesForms := fun _ _ ⟨d, N, h⟩ =>
  let ⟨p, c, N', form⟩ := Pke.WeakPrfs.formulas d
  ⟨p, c, N + N', fun n hn => ⟨ThreeXors.Split.root c n, ThreeXors.Split.le_root.1 (Nat.le_refl _), fun k hk nat =>
    h n (by omega) k hk (ThreeXors.Nat'.natural_mono nat (Nat.le_refl _) (form n (by omega)))⟩⟩
