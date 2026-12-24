import BlockCiphers.SchemeSecurity.PseudorandomTables.TablesWithForeheadForms
import BlockCiphers.SchemeSecurity.WeakPseudorandomFunction.MaskingBlindFactors
import ThreeXors.ThreeObjects.MatrixAndFunction.SumOfIndependentCopies

/-! Pseudorandom tables with forehead forms give a weak pseudorandom function of polylogarithmic depth whose public
inputs may depend on the key (`DecAt`, `decAt_of_tableAt`). Each level of the recursion divides the free coordinates
into disjoint blocks and removes one block for each factor, until the remaining table is small enough to be the key.
-/

open scoped Classical

section
noncomputable section
set_option synthInstance.maxSize 1024
namespace Pke.WeakPrfs
open Filter Notions Pke.Keys Pke.BiasedNoise Pke.IndependentFactors Pke.Split

variable {A A' : Type} [Finite A] [Finite A'] {κ π κ' π' s s' : ℕ} {ε ε' : ℝ} {f : V κ → V π → F2}

/-- Shallow decryption for `2 ^ (4 n + 3)` addresses, of depth `D n`, with key, point, width and
program size bounded by `2 ^ w n`. -/
def DecAt (δ : ℝ) (w D : ℕ → ℕ) : Prop :=
  ∀ᶠ n in atTop, ∃ (κ π : ℕ) (f : V κ → V π → F2), κ ≤ 2 ^ w n ∧ π ≤ 2 ^ w n ∧
    HasTower (fun p : V κ × V π => f p.1 p.2) (D n) (2 ^ w n) ∧ HasProg (fun p : V κ × V π => f p.1 p.2) (2 ^ w n) ∧
    Helped (V (4 * n + 3)) f (level δ n) (1 / level δ n)

end Pke.WeakPrfs
end
end

noncomputable section
set_option synthInstance.maxSize 1024
namespace Pke.WeakPrfs
open Filter Notions Pke.Keys Pke.BiasedNoise Pke.IndependentFactors Pke.Split

theorem tower_sum {α J : Type} [Bits α] [Fintype J] {g : J → α → F2} {B L : ℕ} (h : ∀ j, HasProg (g j) B)
    (hB : B ≤ 2 ^ L) : HasTower (fun x => ∑ j, g j x) (L + 1) (Fintype.card J * (B + 1) ^ 2 + 1) := by
  have top : HasTower (fun y : J → F2 => ∑ j, y j) 0 1 :=
    IsAffine.hasTower (IsAffine.sum _ fun j => (IsProj.apply j).isAffine)
  have := top.subst (f := fun x j => g j x) fun j => HasProg.hasTower (h j.1) hB
  simpa using this

/-- How many coordinates remain free after one level. -/
def less (P m : ℕ) : ℕ := m - m / P

theorem less_or (P r m : ℕ) (pos : 0 < P) : ∀ t, (less P)^[t] m ≤ r * P ∨ (less P)^[t] m + t * r ≤ m
  | 0 => .inr (by simp)
  | t + 1 => by
    rw [Function.iterate_succ_apply']
    have := less_or P r m pos t
    generalize (less P)^[t] m = x at *
    by_cases hx : x ≤ r * P
    · exact .inl ((Nat.sub_le ..).trans hx)
    · have : r ≤ x / P := (Nat.le_div_iff_mul_le pos).2 (by omega)
      have := Nat.div_le_self x P
      rw [less, add_mul]
      omega

theorem less_half (P m : ℕ) (pos : 0 < P) : (less P)^[2 * P] m ≤ m / 2 + P := by
  have lt := Nat.lt_div_mul_add (a := m) (b := 2 * P) (by omega)
  have le := Nat.div_mul_le_self m (2 * P)
  rcases less_or P (m / (2 * P) + 1) m pos (2 * P) with h | h
  · generalize m / (2 * P) = q at *
    have : q * (2 * P) = 2 * (q * P) := by ring
    rw [add_mul] at h
    omega
  · generalize m / (2 * P) = q at *
    have : 2 * P * (q + 1) = q * (2 * P) + 2 * P := by ring
    omega

theorem less_all (P m : ℕ) (pos : 0 < P) : ∀ k, (less P)^[2 * P * k] m ≤ m / 2 ^ k + 2 * P
  | 0 => by simp
  | k + 1 => by
    rw [mul_add, mul_one, add_comm (2 * P * k), Function.iterate_add_apply, pow_succ, ← Nat.div_div_eq_div_mul]
    have := less_all P m pos k
    have := less_half P ((less P)^[2 * P * k] m) pos
    omega

theorem exists_blocks {X Pl : Type} [Fintype X] [DecidableEq X] [Fintype Pl] (D : Finset X) :
    ∃ Z : Pl → Finset X, Pairwise (Function.onFun Disjoint Z) ∧
      ∀ v, (D ∪ Z v)ᶜ.card = less (Fintype.card Pl) Dᶜ.card := by
  obtain ⟨e⟩ : Nonempty (Pl × Fin (Dᶜ.card / Fintype.card Pl) ↪ {i // i ∈ Dᶜ}) :=
    Function.Embedding.nonempty_of_card_le (by
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
      exact Nat.mul_div_le ..)
  have inj : Function.Injective fun p => (e p).1 := Subtype.val_injective.comp e.injective
  refine ⟨fun v => Finset.univ.image fun j => (e (v, j)).1, fun v v' ne => Finset.disjoint_left.2 fun i hi hi' => ?_,
    fun v => ?_⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨j', -, eq⟩ := Finset.mem_image.1 hi'
    exact ne (congrArg Prod.fst (inj eq)).symm
  · have dis : Disjoint D (Finset.univ.image fun j => (e (v, j)).1) := Finset.disjoint_left.2 fun i hi hi' => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi'
      exact Finset.mem_compl.1 (e (v, j)).2 hi
    have card : (Finset.univ.image fun j => (e (v, j)).1).card = Dᶜ.card / Fintype.card Pl := by
      rw [Finset.card_image_of_injective _ fun j j' h => congrArg Prod.snd (inj h), Finset.card_univ, Fintype.card_fin]
    rw [Finset.card_compl, Finset.card_union_of_disjoint dis, card, less, Finset.card_compl, Nat.sub_sub]

theorem exists_levels {X Y J Pl : Type} [Fintype X] [DecidableEq X] [Finite Y] [Nonempty Y] [Fintype J] [Fintype Pl]
    {T : Y → Table X} {s b L G : ℕ} {ε : ℝ} (hT : Pseudorandom s ε T)
    (form : ∀ Z : Pl → Finset X, Pairwise (Function.onFun Disjoint Z) → ∃ h : J → Pl → Y → Table X,
      (∀ j v y, h j v y ∈ Bl (Z v)) ∧ ∀ y, T y = ∑ j, ∏ v, h j v y) (hL : Fintype.card Pl ≤ 2 ^ L)
    (hG : 2 * Fintype.card (J × Pl) + Fintype.card J * (Fintype.card Pl + 1) ^ 2 + 1 ≤ G) :
    ∀ t, ∃ (κ π : ℕ) (f : V κ → V π → F2), κ ≤ G ^ t * (2 ^ b * 9 + 1) ∧ π ≤ G ^ t * (2 ^ b * 9 + 1) ∧
      HasTower (fun p : V κ × V π => f p.1 p.2) (2 + t * (L + 2)) (G ^ t * (2 ^ b * 9 + 1)) ∧
      ∀ D : Finset X, (less (Fintype.card Pl))^[t] Dᶜ.card ≤ b → Sec f D s (G ^ t * ε)
  | 0 => by
    refine ⟨_, _, fun (k p : V (2 ^ b)) => ∑ a, k a * p a, by rw [pow_zero]; omega, by rw [pow_zero]; omega, ?_, fun D hD => ?_⟩
    · have := tower_sum (L := 1) (g := fun (a : Fin (2 ^ b)) (p : V (2 ^ b) × V (2 ^ b)) => p.1 a * p.2 a) (fun a =>
        (IsAffine.hasProg (by fun_prop)).mul (IsAffine.hasProg (by fun_prop))) le_rfl
      simpa using this
    · obtain ⟨Ω, i, j, P, a, b, c⟩ := sec_base (s := s) D hD
      exact ⟨Ω, i, j, P, a, b, c.mono le_rfl (by simpa using hT.nonneg)⟩
  | t + 1 => by
    obtain ⟨κ, π, f, hκ, hπ, tower, sec⟩ := exists_levels hT form hL hG t
    obtain ⟨a, ha⟩ := exists_isRenaming (J × Pl → V κ)
    obtain ⟨c, hc⟩ := exists_isRenaming (J × Pl → V π × F2)
    have pos : 0 < G ^ t * (2 ^ b * 9 + 1) := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.succ_pos _)
    rw [pow_succ G t, mul_right_comm (G ^ t)]
    generalize G ^ t * (2 ^ b * 9 + 1) = W at *
    have big := Nat.mul_le_mul_left W hG
    refine ⟨_, _, fun k p => ∑ j, ∏ v, ((c.symm p (j, v)).2 + f (a.symm k (j, v)) (c.symm p (j, v)).1), ?_, ?_, ?_,
      fun D hD => ?_⟩
    · simp only [len_fun, len_F2, Fintype.card_fin, mul_one]
      generalize Fintype.card (J × Pl) = N at *
      nlinarith [Nat.mul_le_mul_left N hκ, Nat.zero_le (W * (Fintype.card J * (Fintype.card Pl + 1) ^ 2))]
    · simp only [len_fun, len_prod, len_F2, Fintype.card_fin, mul_one]
      generalize Fintype.card (J × Pl) = N at *
      nlinarith [Nat.mul_le_mul_left N hπ, Nat.mul_le_mul_left N pos,
        Nat.zero_le (W * (Fintype.card J * (Fintype.card Pl + 1) ^ 2))]
    · have top := tower_sum (L := L) (g := fun (j : J) (y : (J × Pl → F2) × (J × Pl → F2)) =>
        ∏ v, (y.1 (j, v) + y.2 (j, v))) (fun j => HasProg.prod_const Finset.univ fun v _ =>
          IsAffine.hasProg (by fun_prop)) (by simpa using hL)
      have args : HasTowers (fun p : (J × Pl → V κ) × (J × Pl → V π × F2) =>
          (fun q => (p.2 q).2, fun q => f (p.1 q) (p.2 q).1)) (2 + t * (L + 2)) W :=
        (IsAffine.hasTowers (by fun_prop) pos).prodMk fun q => tower.comp_affine
          (f := fun p : (J × Pl → V κ) × (J × Pl → V π × F2) => (p.1 q.1, (p.2 q.1).1)) (by fun_prop)
      refine ((top.subst args).comp_affine (f := fun p : V _ × V _ => (a.symm p.1, c.symm p.2))
        ((ha.proj_symm.comp IsProj.id.fst).prodMk (hc.proj_symm.comp IsProj.id.snd)).isAffine).mono
        (le_of_eq (by ring)) ?_
      simp only [len_fun, len_prod, len_F2, mul_one, Finset.card_univ]
      generalize Fintype.card (J × Pl) = N at *
      generalize Fintype.card J * (Fintype.card Pl + 1) ^ 2 = M at *
      nlinarith [Nat.mul_le_mul_right (M + 1) pos]
    · obtain ⟨Z, dis, card⟩ := exists_blocks (Pl := Pl) D
      obtain ⟨h, blind, eq⟩ := form Z dis
      obtain ⟨Ω, i, j, P, x, y, z⟩ := (sec_step hT blind eq fun v => sec (D ∪ Z v) (by rw [card]; exact hD)).rename ha hc
      refine ⟨Ω, i, j, P, x, y, z.mono le_rfl ?_⟩
      have nn := hT.nonneg
      have one : (1 : ℝ) ≤ (G : ℝ) ^ t := one_le_pow₀ (Nat.one_le_cast.2 (by omega))
      have le : (2 * Fintype.card (J × Pl) + 1 : ℝ) ≤ G := by
        exact_mod_cast (show 2 * Fintype.card (J × Pl) + 1 ≤ G by omega)
      have h₁ := mul_le_mul_of_nonneg_right one nn
      have h₂ := mul_le_mul_of_nonneg_right le (mul_nonneg (zero_le_one.trans one) nn)
      rw [pow_succ]
      nlinarith

theorem two_floor_le {δ : ℝ} (hδ : 1 < δ) (n : ℕ) : 2 * ⌊(n : ℝ) ^ δ⌋₊ ≤ ⌊((4 * n + 3 : ℕ) : ℝ) ^ δ⌋₊ := by
  have nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have pw : (0 : ℝ) ≤ (n : ℝ) ^ δ := Real.rpow_nonneg nn δ
  refine Nat.le_floor ?_
  have h₁ := Nat.floor_le pw
  have h₂ : (2 : ℝ) ≤ (2 : ℝ) ^ δ := Real.self_le_rpow_of_one_le one_le_two hδ.le
  have h₃ : ((2 : ℝ) * n) ^ δ ≤ ((4 * n + 3 : ℕ) : ℝ) ^ δ :=
    Real.rpow_le_rpow (by linarith) (by push_cast; linarith) (by linarith)
  rw [Real.mul_rpow (by linarith) nn] at h₃
  have h₄ := mul_le_mul_of_nonneg_right h₂ pw
  push_cast at h₃ ⊢
  linarith

theorem decAt_of_tableAt {δ α : ℝ} {w : ℕ → ℕ} (hT : TableAt' δ w) (hw : UpExp w α) (hα : α < 1) (hδ : 1 < δ) :
    ∃ (w' : ℕ → ℕ) (α' : ℝ) (i : ℕ), α' < 1 ∧ UpExp w' α' ∧ (∀ n, w n ≤ w' n) ∧ DecAt δ w' (fun n => n.log2 ^ i) := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  obtain ⟨a, hT⟩ := hT
  let P (n : ℕ) := (n.log2 ^ 2) ^ a
  let t (n : ℕ) := 2 * P n * n.log2 ^ 2
  let g (n : ℕ) := w (4 * n + 3) + (2 * P n + 4)
  let s (n : ℕ) := g n * t n + (2 * P n + 4)
  have nn := le_max_right α 0
  have lt : max α 0 < 1 := max_lt hα one_pos
  have hw' := hw.mono (le_max_left α 0)
  have log : UpExp Nat.log2 0 := upExp_log_two.of_le (.of_forall fun _ => Nat.log2_eq_log_two.le)
  have hP : UpExp P 0 := by simpa using (log.pow 2).pow a
  have hP' : UpExp (fun n => 2 * P n + 4) (max α 0) := ((hP.const_mul 2).add_const le_rfl 4).mono nn
  have ht : UpExp t 0 := by simpa using (hP.const_mul 2).mul (log.pow 2)
  have hg : UpExp g (max α 0) := UpExp.add
    (by simpa using hw'.comp ((UpExp.id.const_mul 4).add_const zero_le_one 3) nn zero_le_one) hP'
  have hgt : UpExp (fun n => g n * t n) (max α 0) := by simpa using hg.mul ht
  have hs : UpExp s (max α 0) := hgt.add hP'
  refine ⟨fun n => (2 * s n + 4) * n.log2 ^ (4 * a + 4) + s n + w n, max α 0, 4 * a + 4, lt,
    (UpExp.add (by simpa using ((hs.const_mul 2).add_const nn 4).mul (log.pow (4 * a + 4))) hs).add hw',
    fun n => Nat.le_add_left .., ?_⟩
  have grow : Tendsto (fun n : ℕ => 4 * n + 3) atTop atTop :=
    ((LowExp.id.of_le (f := fun n => 4 * n + 3) (.of_forall fun n => by omega))).tendsto one_pos
  filter_upwards [grow.eventually hT, tendsto_log2.eventually_ge_atTop 3,
    hgt.eventually_le (lowExp_floor_rpow (zero_le_one.trans hδ.le)) (lt.trans hδ)] with n ⟨lam, S, T, prf, form⟩ hl loss
  have sq : n.log2 + 3 ≤ n.log2 ^ 2 := by nlinarith
  have hm : 4 * n + 3 < 2 ^ n.log2 ^ 2 := by
    have := Nat.lt_log2_self (n := n)
    refine lt_of_lt_of_le ?_ (pow sq)
    rw [pow_succ] at this
    rw [pow_add]
    omega
  have Ppos : 0 < P n := Nat.pow_pos (by omega)
  have players : Nat.clog 2 (4 * n + 3) ^ a ≤ Fintype.card (Fin (P n)) := by
    rw [Fintype.card_fin]
    exact Nat.pow_le_pow_left (Nat.clog_le_of_le_pow hm.le) a
  have table : Pseudorandom (level δ (4 * n + 3)) (1 / level δ (4 * n + 3))
      fun y (x : V (4 * n + 3)) => T y (0, x) := prf.restrict (α := F2) fun _ _ h => (Prod.mk.inj h).2
  have PP : P n + 1 ≤ 2 ^ P n := Nat.lt_two_pow_self
  obtain ⟨κ, π, f, hκ, hπ, tower, sec⟩ := exists_levels (J := Fin (w (4 * n + 3)) → F2) (Pl := Fin (P n))
    (b := 2 * P n) (L := P n) (G := 2 ^ g n) table
    (fun Z hZ => (form 0 _ players Z hZ _ le_rfl).imp fun _ h => ⟨h.1, h.2.2⟩) (by rw [Fintype.card_fin]; omega) (by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, g]
      rw [pow_add, pow_add, pow_mul']
      have := Nat.two_pow_pos (w (4 * n + 3))
      have sq' := Nat.pow_le_pow_left PP 2
      generalize 2 ^ w (4 * n + 3) = A at *
      generalize (2 ^ P n) ^ 2 = B at *
      generalize P n = p at *
      have : p ≤ B := by nlinarith
      nlinarith [Nat.mul_le_mul_left A sq', Nat.mul_le_mul_left A this, Nat.mul_le_mul this ‹0 < A›]) (t n)
  have wide : (2 ^ g n) ^ t n * (2 ^ (2 * P n) * 9 + 1) ≤ 2 ^ s n := by
    rw [← pow_mul, pow_add 2 (g n * t n), pow_add 2 (2 * P n)]
    have := Nat.two_pow_pos (2 * P n)
    exact Nat.mul_le_mul_left _ (by omega)
  have deep : 2 + t n * (P n + 2) ≤ n.log2 ^ (4 * a + 4) := by
    have e : n.log2 ^ (4 * a + 4) = P n * P n * n.log2 ^ 2 * n.log2 ^ 2 := by
      simp only [P, ← pow_mul, ← pow_add]
      congr 1
      ring
    have nine : 9 ≤ n.log2 ^ 2 := by nlinarith
    rw [e]
    simp only [t]
    generalize n.log2 ^ 2 = k at *
    generalize P n = p at *
    have h₁ : 1 ≤ p * p * k := Nat.mul_pos (Nat.mul_pos Ppos Ppos) (by omega)
    have h₂ : p * k ≤ p * p * k := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ Ppos)
    nlinarith [Nat.mul_le_mul_left (p * p * k) nine]
  replace tower := tower.mono deep wide
  have up : 2 ^ s n ≤ 2 ^ ((2 * s n + 4) * n.log2 ^ (4 * a + 4) + s n + w n) := pow (by omega)
  refine ⟨κ, π, f, (hκ.trans wide).trans up, (hπ.trans wide).trans up, tower.mono le_rfl up,
    (hasProg_of_tower tower).mono (pow (by omega)), ?_⟩
  have free : (less (Fintype.card (Fin (P n))))^[t n] (∅ : Finset (Fin (4 * n + 3)))ᶜ.card ≤ 2 * P n := by
    have := less_all (P n) (4 * n + 3) Ppos (n.log2 ^ 2)
    rw [Nat.div_eq_of_lt hm, zero_add] at this
    simpa [Finset.card_compl] using this
  have two := two_floor_le hδ n
  refine (sec ∅ free).helped.mono (pow (by omega)) ?_
  unfold level
  generalize ⌊((4 * n + 3 : ℕ) : ℝ) ^ δ⌋₊ = z at two ⊢
  push_cast
  rw [← pow_mul, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ one_le_two (by omega)

end Pke.WeakPrfs
