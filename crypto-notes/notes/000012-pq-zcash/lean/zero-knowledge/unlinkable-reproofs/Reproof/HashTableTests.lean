import Reproof.SymmetricSteps
import Reproof.ShownData
open Finset Classical
noncomputable section
namespace Reproofs.ShownLeak
open Reproofs Reproofs.Law
attribute [local irreducible] Law.E Law.bind Law.map Law.pi Law.unif Law.ret

theorem numRange {c ρ m w : ℝ} (c0 : 15 / 16 ≤ c) (c1 : c ≤ 1) (r1 : 1 ≤ ρ) (lo : 2.1 * ρ ≤ m)
    (hi : m ≤ 2.1 * ρ + 1) (hm : m = 3 ∨ 4 ≤ m) (hw : w ≤ 2 * c * (ρ ^ 2 - (1 - c))) :
    m ^ 3 ≤ 4 * c * ρ * (m ^ 2 - w) := by
  have k : 4 * c * ρ * (m ^ 2 - 2 * c * (ρ ^ 2 - (1 - c))) ≤ 4 * c * ρ * (m ^ 2 - w) := by gcongr
  refine le_trans ?_ k
  have cc : c ^ 2 ≤ 31 / 16 * c - 15 / 16 := by nlinarith
  have a7 : 7 * (1 - c) ≤ 8 * c ^ 2 * ρ * (1 - c) := by
    have : 7 ≤ 8 * c ^ 2 * ρ := by nlinarith
    gcongr
  have r3 : 0 ≤ ρ ^ 3 := by positivity
  rcases hm with rfl | h4
  · have r2 : ρ ≤ 10 / 7 := by linarith
    have h3 : ρ ^ 3 ≤ 1 + 4.47 * (ρ - 1) := by
      have : ρ ^ 2 + ρ + 1 ≤ 4.47 := by nlinarith
      nlinarith
    have b : c ^ 2 * ρ ^ 3 ≤ (31 / 16 * c - 15 / 16) * (1 + 4.47 * (ρ - 1)) := by
      gcongr; linarith
    nlinarith [mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 r2), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 r1)]
  · have up : m ≤ 2.8 * ρ := by linarith
    have g : 4 * (15 / 16) * ρ * m ^ 2 - 8 * (15 / 16) ^ 2 * ρ ^ 3 ≤ 4 * c * ρ * m ^ 2 - 8 * c ^ 2 * ρ ^ 3 := by
      have : 4 * ρ ^ 2 ≤ m ^ 2 := by nlinarith
      have : 0 ≤ ρ * (m ^ 2 - 2 * (c + 15 / 16) * ρ ^ 2) := mul_nonneg (by linarith) (by nlinarith)
      nlinarith [mul_nonneg (sub_nonneg.2 c0) this]
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 lo) (sub_nonneg.2 up)) (show 0 ≤ m + 1.15 * ρ by linarith),
      mul_nonneg (sq_nonneg ρ) (sub_nonneg.2 lo)]

variable {O J A V Z : Type} [AddCommGroup A] [AddCommGroup V] [Fintype J] [Finite A] [Fintype V]
  [Finite Z] [Nonempty Z] (S : Shown O J A V)

/-- the two tables of hash values that could explain a digest -/
def Shown.tab (o : O) (h : J → A × V → Z) (i : J × V) : Z × Z :=
  (h i.1 (S.u o false i.1 + S.T o i.1 i.2, i.2), h i.1 (S.u o true i.1 + S.T o i.1 i.2, i.2))

theorem Shown.tab_unif (o : O) (φ : (J × V → Z × Z) → ℝ) :
    ((unif (J → A × V → Z)).E fun h => φ (S.tab o h)) = (unif (J × V → Z × Z)).E φ := by
  have := swap_snd (fun q : (J → A × V → Z) × (J × V → Z × Z) =>
    (fun j x => if x.1 = S.u o false j + S.T o j x.2 then (q.2 (j, x.2)).1
      else if x.1 = S.u o true j + S.T o j x.2 then (q.2 (j, x.2)).2 else q.1 j x, S.tab o q.1))
    (fun q => Prod.ext (funext fun j => funext fun x => by
        simp only [Shown.tab]; split_ifs with a b
        · rw [← a]
        · rw [← b]
        · rfl)
      (funext fun i => by simp [Shown.tab, (S.ne o i.1).symm])) φ
  simpa using this

/-- a test that reads the tables and the digests -/
theorem Shown.world_E (μ : Law (O × (J → V))) (b : Bool) (ψ : O → (J × V → Z × Z) → (J → Z) → ℝ) :
    ((S.world Z μ b).E fun x => ψ x.2.1 (S.tab x.2.1 x.1) x.2.2) = μ.E fun p =>
      (unif (J × V → Z × Z)).E fun G => ψ p.1 G fun j => bif b then (G (j, p.2 j)).2 else (G (j, p.2 j)).1 := by
  simp only [Shown.world, E_bind, E_map]
  rw [E_comm]
  refine E_congr _ fun p => ?_
  rw [← S.tab_unif p.1]
  cases b <;> rfl

omit [AddCommGroup V] in
theorem split_tab (φ : (J → V → Z) → (J → V → Z) → ℝ) :
    ((unif (J × V → Z × Z)).E fun G => φ (fun j s => (G (j, s)).1) fun j s => (G (j, s)).2)
      = (unif (J → V → Z)).E fun G₁ => (pi fun _ : J => pi fun _ : V => unif Z).E (φ G₁) := by
  simp only [pi_unif]
  rw [← E_unif_prod fun q => φ q.1 q.2]
  exact E_unif_equiv ⟨fun G => (fun j s => (G (j, s)).1, fun j s => (G (j, s)).2),
    fun q i => (q.1 i.1 i.2, q.2 i.1 i.2), fun _ => rfl, fun _ => rfl⟩ fun q => φ q.1 q.2

theorem Shown.shown_leak_cover (μ : Bool → Law (O × (J → V))) :
    1 - (1 - (1 - (Nat.card Z : ℝ)⁻¹) ^ Fintype.card V) ^ Fintype.card J
      ≤ SD (S.world Z (μ false) false) (S.world Z (μ true) true) := by
  let ψ : O → (J × V → Z × Z) → (J → Z) → ℝ := fun _ G d =>
    ∏ j, (1 - ∏ s, if (G (j, s)).2 = d j then 0 else 1)
  have b : ∀ (G : J × V → Z × Z) (d : J → Z) j, 0 ≤ (∏ s, if (G (j, s)).2 = d j then 0 else 1 : ℝ) ∧
      (∏ s, if (G (j, s)).2 = d j then 0 else 1 : ℝ) ≤ 1 := fun G d j =>
    ⟨prod_nonneg fun _ _ => by split_ifs <;> norm_num,
     prod_le_one₀ (fun _ _ => by split_ifs <;> norm_num) fun _ _ => by split_ifs <;> norm_num⟩
  have := le_SD (S.world Z (μ false) false) (S.world Z (μ true) true)
    (fun x => ψ x.2.1 (S.tab x.2.1 x.1) x.2.2)
    (fun x => prod_nonneg fun j _ => by linarith [(b (S.tab x.2.1 x.1) x.2.2 j).2])
    (fun x => prod_le_one₀ (fun j _ => by linarith [(b (S.tab x.2.1 x.1) x.2.2 j).2])
      fun j _ => by linarith [(b (S.tab x.2.1 x.1) x.2.2 j).1])
  rw [S.world_E, S.world_E] at this
  have e1 : ∀ (p : O × (J → V)) (G : J × V → Z × Z), (ψ p.1 G fun j => (G (j, p.2 j)).2) = 1 :=
    fun p G => prod_eq_one fun j _ => by rw [prod_eq_zero (mem_univ (p.2 j)) (by simp)]; simp
  have e0 : ∀ p : O × (J → V), ((unif (J × V → Z × Z)).E fun G => ψ p.1 G fun j => (G (j, p.2 j)).1)
      = (1 - (1 - (Nat.card Z : ℝ)⁻¹) ^ Fintype.card V) ^ Fintype.card J := fun p => by
    rw [split_tab fun G₁ G₂ => ∏ j, (1 - ∏ s, if G₂ j s = G₁ j (p.2 j) then 0 else 1), ← E_const (unif (J → V → Z)) (_ ^ _)]
    refine E_congr _ fun G₁ => ?_
    rw [E_pi_prod _ fun j (g : V → Z) => 1 - ∏ s, if g s = G₁ j (p.2 j) then (0 : ℝ) else 1]
    rw [← card_univ (α := J), ← prod_const]
    refine prod_congr rfl fun j _ => ?_
    rw [E_sub, E_const, E_pi_prod (fun _ : V => unif Z) fun _ z => if z = G₁ j (p.2 j) then (0 : ℝ) else 1]
    simp [E_ite]
  simp only [Bool.cond_true, Bool.cond_false, e0, e1, E_const] at this
  linarith [(abs_le.mp this).1]

theorem Shown.shown_leak_support (μ : Bool → Law (O × (J → V))) :
    1 - (μ true).w.support.card * (Nat.card Z : ℝ)⁻¹ ^ Fintype.card J
      ≤ SD (S.world Z (μ false) false) (S.world Z (μ true) true) := by
  let ψ : O → (J × V → Z × Z) → (J → Z) → ℝ := fun _ G d =>
    if ∃ q ∈ (μ true).w.support, ∀ j, (G (j, q.2 j)).2 = d j then 1 else 0
  have := le_SD (S.world Z (μ false) false) (S.world Z (μ true) true)
    (fun x => ψ x.2.1 (S.tab x.2.1 x.1) x.2.2) (fun x => by simp only [ψ]; split_ifs <;> norm_num)
    (fun x => by simp only [ψ]; split_ifs <;> norm_num)
  rw [S.world_E, S.world_E] at this
  have e1 : ((μ true).E fun p => (unif (J × V → Z × Z)).E fun G => ψ p.1 G fun j => (G (j, p.2 j)).2) = 1 := by
    rw [← E_const (μ true) 1]
    refine E_congr' _ fun p hp => ?_
    rw [← E_const (unif (J × V → Z × Z)) 1]
    exact E_congr _ fun G => ite_eq_left ⟨p, Finsupp.mem_support_iff.mpr hp, fun _ => rfl⟩
  have e0 : ((μ false).E fun p => (unif (J × V → Z × Z)).E fun G => ψ p.1 G fun j => (G (j, p.2 j)).1)
      ≤ (μ true).w.support.card * (Nat.card Z : ℝ)⁻¹ ^ Fintype.card J := E_le _ fun p => by
    refine (E_mono _ (g := fun G => ∑ q ∈ (μ true).w.support,
      ∏ j, if (G (j, q.2 j)).2 = (G (j, p.2 j)).1 then 1 else 0) fun G => ?_).trans (le_of_eq ?_)
    · have n : ∀ q ∈ (μ true).w.support,
          (0 : ℝ) ≤ ∏ j, if (G (j, q.2 j)).2 = (G (j, p.2 j)).1 then 1 else 0 :=
        fun q _ => prod_nonneg fun _ _ => by split_ifs <;> norm_num
      simp only [ψ]; split_ifs with h
      · obtain ⟨q, hq, e⟩ := h
        exact le_trans (by simp [e]) (single_le_sum n hq)
      · exact sum_nonneg n
    · rw [E_sum, sum_eq_card_nsmul (b := (Nat.card Z : ℝ)⁻¹ ^ Fintype.card J), nsmul_eq_mul]
      intro q _
      rw [split_tab fun G₁ G₂ => ∏ j, if G₂ j (q.2 j) = G₁ j (p.2 j) then 1 else 0, ← E_const (unif (J → V → Z)) (_ ^ _)]
      refine E_congr _ fun G₁ => ?_
      rw [E_pi_prod _ fun j (g : V → Z) => if g (q.2 j) = G₁ j (p.2 j) then (1 : ℝ) else 0]
      rw [← card_univ (α := J), ← prod_const]
      refine prod_congr rfl fun j _ => ?_
      rw [E_pi_coord (fun _ : V => unif Z) (q.2 j) fun z => if z = G₁ j (p.2 j) then (1 : ℝ) else 0, E_ite]
      simp
  simp only [Bool.cond_true, Bool.cond_false, e1] at this
  linarith [(abs_le.mp this).1]

omit [AddCommGroup V] in
/-- the sign test, given the salts -/
theorem sign_E (s : J → V) (b : Bool) {p : ℝ} (hp : p = (Nat.card Z : ℝ)⁻¹) :
    ((unif (J × V → Z × Z)).E fun G => if 0 < ∑ i : J × V,
        stp (bif b then (G (i.1, s i.1)).2 else (G (i.1, s i.1)).1) (G i) then (1 : ℝ) else 0)
      = (unif (J → Z × Z)).E fun c =>
        walk (p * (1 - p)) (Fintype.card J * Fintype.card V - Fintype.card J) fun z =>
          if 0 < (bif b then -1 else 1) * ((univ.filter fun j => (c j).1 ≠ (c j).2).card : ℤ) + z then 1 else 0 := by
  rw [← swap_fst (α := J × V → Z × Z) (β := J → Z × Z) (fun q => (fun i => if i.2 = s i.1 then q.2 i.1 else q.1 i,
    fun j => q.1 (j, s j))) (fun q => Prod.ext (funext fun i => by
      dsimp only; split_ifs with h
      · rw [← h]
      · rfl) (by simp)), E_comm]
  refine E_congr _ fun c => ?_
  have im : (univ.filter fun i : J × V => i.2 = s i.1) = univ.image fun j => (j, s j) := by
    ext ⟨j, v⟩; simp [eq_comm]
  have inj : Function.Injective fun j => (j, s j) := fun _ _ h => (Prod.mk.inj h).1
  have cd : (univ.filter fun i : J × V => ¬ i.2 = s i.1).card
      = Fintype.card J * Fintype.card V - Fintype.card J := by
    have := card_filter_add_card_filter_not (s := univ) fun i : J × V => i.2 = s i.1
    rw [im, card_image_of_injective _ inj, card_univ, card_univ, Fintype.card_prod] at this; omega
  rw [← cd, ← sum_walk (fun i : J × V => bif b then (c i.1).2 else (c i.1).1) hp]
  refine E_congr _ fun G => ?_
  simp only [ite_true]
  rw [← sum_filter_add_sum_filter_not univ fun i : J × V => i.2 = s i.1, im, sum_image inj.injOn]
  congr 3
  · rw [card_filter]; push_cast; rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : (c j).1 = (c j).2 <;> cases b <;> simp [stp, h, eq_comm]
  · exact sum_congr rfl fun i hi => by rw [ite_eq_right (mem_filter.mp hi).2]

theorem Shown.shown_leak_hashed (μ : Bool → Law (O × (J → V))) (h16 : 16 ≤ Nat.card Z)
    (hN : Fintype.card J * Nat.card Z ≤ Fintype.card V) :
    √(Fintype.card J * (Nat.card Z / Fintype.card V)) / 4
      ≤ SD (S.world Z (μ false) false) (S.world Z (μ true) true) := by
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (Nat.card Z : ℝ)⁻¹ := ⟨_, rfl⟩
  have := le_SD (S.world Z (μ false) false) (S.world Z (μ true) true)
    (fun x => if 0 < ∑ i : J × V, stp (x.2.2 i.1) (S.tab x.2.1 x.1 i) then 1 else 0)
    (fun x => by split_ifs <;> norm_num) (fun x => by split_ifs <;> norm_num)
  have w := fun b => S.world_E (μ b) b fun _ (G : J × V → Z × Z) d =>
    if 0 < ∑ i : J × V, stp (d i.1) (G i) then 1 else 0
  rw [w, w] at this
  simp only [sign_E _ _ hp, E_const] at this
  simp only [Bool.cond_true, Bool.cond_false, one_mul, neg_mul, ← E_sub] at this
  refine le_trans ?_ ((le_abs_self _).trans this)
  set N := Fintype.card J with hNd
  set v := Fintype.card V
  have z16 : (16 : ℝ) ≤ Nat.card Z := by exact_mod_cast h16
  have hN' : (N : ℝ) * Nat.card Z ≤ v := by exact_mod_cast hN
  have p0 : 0 < p := by rw [hp]; positivity
  have pz : p * Nat.card Z = 1 := by rw [hp]; field_simp
  have p16 : p ≤ 1 / 16 := by nlinarith
  have a0 : 0 ≤ p * (1 - p) := mul_nonneg p0.le (by linarith)
  have a1 : p * (1 - p) ≤ 1 / 4 := by nlinarith
  have yl : ∀ c : J → Z × Z, (univ.filter fun j => (c j).1 ≠ (c j).2).card ≤ N := fun c => card_le_univ _
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · refine le_trans (by simp [h0]) (E_nonneg _ fun c => ?_)
    have e : (univ.filter fun j => (c j).1 ≠ (c j).2).card = 0 := by have := yl c; omega
    rw [e]; simp
  have n1 : (1 : ℝ) ≤ N := by exact_mod_cast h0
  have v0 : (0 : ℝ) < v := by nlinarith
  have vp : (N : ℝ) ≤ v * p := by nlinarith
  obtain ⟨ρ, ρ0, ρ2⟩ : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ^ 2 = N * (v * p) := ⟨√_, Real.sqrt_nonneg _, Real.sq_sqrt (by positivity)⟩
  have Nρ : (N : ℝ) ≤ ρ := by nlinarith [abs_le_of_sq_le_sq' (show (N : ℝ) ^ 2 ≤ ρ ^ 2 by nlinarith) ρ0]
  obtain ⟨m, lo, hi⟩ : ∃ m : ℕ, 2.1 * ρ ≤ m ∧ (m : ℝ) ≤ 2.1 * ρ + 1 :=
    ⟨⌈2.1 * ρ⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  have m2 : 2 < m := by exact_mod_cast (show (2 : ℝ) < m by linarith)
  have Nm : N ≤ m := by exact_mod_cast (show (N : ℝ) ≤ m by linarith)
  have mp : (0 : ℝ) < m := by linarith
  set W : ℝ := ((N * v - N : ℕ) : ℝ) * (2 * (p * (1 - p))) with hW
  have key := numRange (c := 1 - p) (ρ := ρ) (m := m) (w := W) (by linarith) (by linarith) (by linarith) lo hi
    (by rcases (show m = 3 ∨ 4 ≤ m by omega) with h | h
        · left; exact_mod_cast h
        · right; exact_mod_cast h)
    (by rw [hW, Nat.cast_sub (Nat.le_mul_of_pos_right _ (by exact_mod_cast v0)), ρ2]; push_cast; nlinarith)
  have EY : ((unif (J → Z × Z)).E fun c => ((univ.filter fun j => (c j).1 ≠ (c j).2).card : ℝ)) = N * (1 - p) := by
    simp only [card_filter, Nat.cast_sum, E_sum]
    rw [sum_eq_card_nsmul (b := 1 - p), nsmul_eq_mul, card_univ]
    intro j _
    rw [← pi_unif, E_pi_coord (fun _ : J => unif (Z × Z)) j fun g => ((if g.1 ≠ g.2 then 1 else 0 : ℕ) : ℝ), E_unif_prod, E_comm,
      ← E_const (unif Z) (1 - p)]
    refine E_congr _ fun y => ?_
    rw [show 1 - p = p * 0 + (1 - p) * 1 by ring, hp, ← E_ite y]
    exact E_congr _ fun x => by by_cases h : x = y <;> simp [h]
  have sq : √(N * (Nat.card Z / v : ℝ)) = N / ρ := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), div_mul_div_comm, ← sq ρ, ρ2, hp]
    field_simp
  calc _ ≤ N * (1 - p) * ((1 - W / (m : ℝ) ^ 2) / m) := by
        have ρp : 0 < ρ := by linarith
        rw [sq, show N * (1 - p) * ((1 - W / (m : ℝ) ^ 2) / m)
          = N / ρ / 4 * (4 * (1 - p) * ρ * ((m : ℝ) ^ 2 - W) / (m : ℝ) ^ 3) by field_simp]
        exact le_mul_of_one_le_right (by positivity) ((one_le_div (by positivity)).mpr key)
    _ ≤ _ := by
        rw [← EY, ← E_mul']
        refine E_mono _ fun c => ?_
        rw [← mul_div_assoc, div_le_iff₀ mp]
        exact gap_lower a0 a1 _ _ m ((yl c).trans Nm) (by omega)
end Reproofs.ShownLeak
