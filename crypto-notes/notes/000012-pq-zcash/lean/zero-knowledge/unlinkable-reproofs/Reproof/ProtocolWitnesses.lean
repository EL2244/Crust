import Reproof.ProtocolHiding
/-! Challenges that are good, and a small circuit. -/
open Finset Classical Polynomial Module
noncomputable section
namespace Reproofs.Protocol
open Pad

section cube
variable {F : Type} [Field F] [CharP F 2] {g : F}
/-- u_i is g^(2^(e i)) or that plus one -/
def Near (g : F) (e : ℕ → ℕ) (u : ℕ → F) : Prop := ∀ i, u i = g ^ 2 ^ e i ∨ u i = g ^ 2 ^ e i + 1

theorem Near.eqn_ne {e u} (h : Near g e u) (g0 : g ≠ 0) (g1 : g ≠ 1) (n p : ℕ) : eqn n u p ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun i _ z => ?_
  have a : g ^ 2 ^ e i ≠ 0 := pow_ne_zero _ g0
  have b : g ^ 2 ^ e i + 1 ≠ 0 := by
    rw [← one_pow (M := F) (2 ^ e i), ← add_pow_char_pow]
    exact pow_ne_zero _ fun h => g1 (CharTwo.add_eq_zero.mp h)
  have t := two0 (F := F)
  rcases h i with e | e <;> rw [e] at z <;> split_ifs at z
  · exact a (by linear_combination z - t)
  · exact b (by linear_combination z)
  · exact b (by linear_combination z - t)
  · exact a (by linear_combination z - t)

theorem pow_mem (U : AddSubgroup F) {u : ℕ → F} (n : ℕ) (h : ∀ i < n, u i = g ^ 2 ^ i ∨ u i = g ^ 2 ^ i + 1)
    (c : F) (m : ∀ p < 2 ^ n, eqn n u p * c ∈ U) : ∀ e < 2 ^ n, g ^ e * c ∈ U := by
  induction n generalizing c with
  | zero => intro e he; obtain rfl : e = 0 := by omega
            simpa [eqn] using m 0 (by simp)
  | succ n ih =>
    have ih := ih fun i l => h i (by omega)
    have a := ih ((1 + u n) * c) fun p l => by
      have := m (p + 2 ^ n * 0) (by omega)
      rwa [eqn_split _ _ _ _ l, (eqn_one _).1, mul_assoc] at this
    have b := ih (u n * c) fun p l => by
      have := m (p + 2 ^ n * 1) (by omega)
      rwa [eqn_split _ _ _ _ l, (eqn_one _).2, mul_assoc] at this
    have t := two0 (F := F)
    intro e he
    by_cases l : e < 2 ^ n
    · convert add_mem (a e l) (b e l) using 1; linear_combination (- g ^ e * u n * c) * t
    · obtain ⟨d, rfl⟩ : ∃ d, e = d + 2 ^ n := ⟨e - 2 ^ n, by omega⟩
      rcases h n (by omega) with q | q
      · convert b d (by omega) using 1; rw [q]; ring
      · convert a d (by omega) using 1; rw [q]; linear_combination (- g ^ d * c) * t

/-- a non-zero table has a non-zero extension at some point of γ + {0, 1}^n -/
theorem ext_ne (γ A : ℕ → F) (n p : ℕ) (h : ∃ j < 2 ^ n, A (j + 2 ^ n * p) ≠ 0) :
    ∃ y, (∀ i, y i = γ i ∨ y i = γ i + 1) ∧ ext n y A p ≠ 0 := by
  induction n generalizing p with
  | zero =>
    obtain ⟨j, l, h⟩ := h
    obtain rfl : j = 0 := by omega
    exact ⟨γ, fun _ => .inl rfl, by simpa [ext_zero] using h⟩
  | succ n ih =>
    obtain ⟨j, l, h⟩ := h
    obtain ⟨y, hy, e⟩ : ∃ y, (∀ i, y i = γ i ∨ y i = γ i + 1) ∧
        (ext n y A (2 * p) ≠ 0 ∨ ext n y A (2 * p + 1) ≠ 0) := by
      by_cases b : j < 2 ^ n
      · obtain ⟨y, hy, e⟩ := ih (2 * p) ⟨j, b, by rwa [← mul_assoc, ← pow_succ]⟩
        exact ⟨y, hy, .inl e⟩
      · obtain ⟨y, hy, e⟩ := ih (2 * p + 1) ⟨j - 2 ^ n, by omega, by
          rwa [show j - 2 ^ n + 2 ^ n * (2 * p + 1) = j + 2 ^ (n + 1) * p by
            rw [mul_add, ← mul_assoc, ← pow_succ]; omega]⟩
        exact ⟨y, hy, .inr e⟩
    have u : ∀ t, ext (n + 1) (Function.update y n t) A p
        = (1 + t) * ext n y A (2 * p) + t * ext n y A (2 * p + 1) := fun t => by
      rw [ext_succ, Function.update_self, ext_congr fun i l => Function.update_of_ne l.ne t y]
    have v : ∀ t, t = γ n ∨ t = γ n + 1 → ∀ i, Function.update y n t i = γ i ∨ Function.update y n t i = γ i + 1 :=
      fun t ht i => by
        by_cases q : i = n
        · rwa [q, Function.update_self]
        · rw [Function.update_of_ne q]; exact hy i
    by_contra z
    push Not at z
    have a := z _ (v _ (.inl rfl))
    have b := z _ (v _ (.inr rfl))
    rw [u] at a b
    have t := two0 (F := F)
    generalize ext n y A (2 * p) = s, ext n y A (2 * p + 1) = s' at *
    have q : s' = s := by linear_combination b - a - s * t
    have : s = 0 := by rw [q] at a; linear_combination a - γ n * s * t
    exact e.elim (· this) (· (q.trans this))
end cube

namespace Setup
variable {K F J : Type} [Field K] [Field F] [Algebra K F] [CharP F 2] (S : Setup K F J) (P : Constraints F)
local notation "ι" => algebraMap K F
local notation "β₂" => ZMod.castHom (dvd_refl 2) F

omit [CharP F 2] in
include S in
theorem card_K : Nat.card K = 2 ^ 64 := by simp [Nat.card_congr S.bits.toEquiv]
omit [CharP F 2] in
include S in
theorem card_F : Nat.card F = 2 ^ 192 := by
  rw [Nat.card_congr S.tri.toEquiv, Nat.card_fun, S.card_K, Nat.card_fin, ← pow_mul]

/-- a generator of F over k, with its powers below the degree d as a basis -/
theorem gen (k F : Type) [Field k] [Field F] [Algebra k F] [Finite F] {a d : ℕ} (hk : Nat.card k = 2 ^ a)
    (hF : Nat.card F = 2 ^ (a * d)) (ha : 0 < a) (hd : 1 < d) : ∃ g : F, g ≠ 0 ∧ g ≠ 1 ∧
      ∀ U : Submodule k F, ∀ c ≠ 0, (∀ e < d, g ^ e * c ∈ U) → U = ⊤ := by
  have : Finite k := Finite.of_injective _ (algebraMap k F).injective
  let pb := Field.powerBasisOfFiniteOfSeparable k F
  have r : pb.dim = d := by
    have := Module.natCard_eq_pow_finrank (K := k) (V := F)
    rw [hk, hF, ← pow_mul, pb.finrank] at this
    exact (Nat.eq_of_mul_eq_mul_left ha (Nat.pow_right_injective le_rfl this)).symm
  refine ⟨pb.gen, fun e => pb.basis.ne_zero ⟨1, by omega⟩ (by simp [e]), fun e => absurd
    (pb.basis.injective (a₁ := ⟨0, by omega⟩) (a₂ := ⟨1, by omega⟩) (by simp [e])) (by simp), fun U c c0 h => ?_⟩
  refine eq_top_iff.mpr fun v _ => ?_
  rw [← div_mul_cancel₀ v c0, ← pb.basis.sum_repr (v / c), sum_mul]
  exact sum_mem fun i _ => by
    rw [smul_mul_assoc, pb.basis_eq_pow]; exact U.smul_mem _ (h i (r ▸ i.2))

/-- challenges with the given values, and λ₁ = λ₂ = λ₃ = 1 -/
def coins (ζ α : F) (ξ r' r'' : ℕ → F) (i : ℕ) : S.Ch :=
  ⟨if i < 2 then ζ else if i < S.ν + 10 then ξ (i - 2) else if i = S.ν + 11 then α
    else if S.ν + 12 ≤ i ∧ i < S.ν + 26 then r' (i - (S.ν + 12))
    else if S.ν + 28 ≤ i ∧ i < S.ν + S.k + 28 then r'' (i - (S.ν + 28)) else 1,
    0, fun _ => ⟨0, S.strata_rng.2⟩⟩

theorem good_coins [Finite F] (h8 : 8 ≤ S.nr) (h : ∃ κ, ∃ r < 2 ^ 14, ∃ y < 2 ^ 14, P.mat κ r y ≠ 0) :
    ∃ c, S.GoodC P c := by
  let _ := ZMod.algebra F 2
  obtain ⟨g, g0, g1, hg⟩ := gen (ZMod 2) F (a := 1) (d := 192) (by simp) S.card_F one_pos (by norm_num)
  obtain ⟨w, w0, w1, hw⟩ := gen K F (a := 64) (d := 3) S.card_K S.card_F (by norm_num) (by norm_num)
  obtain ⟨κ, r, hr, y₀, hy, h⟩ := h
  have k := S.k_rng
  have kν : 8 ≤ 8 - S.k + S.ν := (Nat.pow_le_pow_iff_right one_lt_two).mp (S.cube.1.trans S.cube.2)
  obtain ⟨α, hα⟩ : ∃ α : F, α * β₂ (P.mat 0 r y₀) + α ^ 2 * β₂ (P.mat 1 r y₀) + β₂ (P.mat 2 r y₀) ≠ 0 := by
    have z : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    have g2 : g + g ^ 2 ≠ 0 := fun e => g1 (mul_left_cancel₀ g0 (by linear_combination e - g * two0 (F := F)))
    rcases z (P.mat 2 r y₀) with c | c
    · rcases z (P.mat 0 r y₀) with a | a <;> rcases z (P.mat 1 r y₀) with b | b
      · exact (h (by fin_cases κ <;> assumption)).elim
      · exact ⟨1, by simp [a, b, c]⟩
      · exact ⟨1, by simp [a, b, c]⟩
      · exact ⟨g, by simpa [a, b, c] using g2⟩
    · exact ⟨0, by simp [c]⟩
  obtain ⟨y, -, hy'⟩ := ext_ne 0 (fun j => α * β₂ (P.mat 0 (j + 256 * (r / 256)) y₀)
    + α ^ 2 * β₂ (P.mat 1 (j + 256 * (r / 256)) y₀) + β₂ (P.mat 2 (j + 256 * (r / 256)) y₀)) 8 0
    ⟨r % 256, by omega, by rwa [mul_zero, add_zero, Nat.mod_add_div]⟩
  let C := fun r' => S.coins (ι (S.D (r / 256))) α (fun i => if i < 8 then y i else g ^ 2 ^ (i - S.k)) r'
    fun i => w ^ 2 ^ i
  have cξ : ∀ r', ∀ i < S.ν + 8, S.ξ (C r') i = if i < 8 then y i else g ^ 2 ^ (i - S.k) := fun r' i l => by
    simp only [ξ, C, coins]; rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  have cr : ∀ r', ∀ i < 14, S.r' (C r') i = r' i := fun r' i l => by
    simp only [Setup.r', C, coins]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  have cw : ∀ r', eqn S.k (S.r'' (C r')) = eqn S.k fun i => w ^ 2 ^ i := fun r' => eqn_congr fun i l => by
    simp only [r'', C, coins]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
      Nat.add_sub_cancel_left]
  have one : ∀ r' i, i = S.ν + 10 ∨ i = S.ν + 26 ∨ i = S.ν + S.k + 28 → (C r' i).a ≠ 0 := fun r' i l => by
    simp only [C, coins]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact one_ne_zero
  have cM : ∀ r', S.M P (C r') = S.M P (C 0) := fun r' => Ag.e_M P (n := S.ν + 12) (fun j l => by
    simp only [C, coins, if_neg (show ¬ (S.ν + 12 ≤ j ∧ j < S.ν + 26) by omega)]) le_rfl
  have M0 : S.M P (C 0) y₀ ≠ 0 := by
    have i0 : r / 256 ∈ range 64 := mem_range.mpr (by omega)
    have a : S.α (C 0) = α := by
      simp only [Setup.α, C, coins]; rw [if_neg (by omega), if_neg (by omega), if_pos trivial]
    rw [M, a, show S.ζ (C 0) = ι (S.D (r / 256)) from rfl, sum_eq_single_of_mem _ i0,
      eqn_congr (y' := y) fun i l => (cξ 0 i (by omega)).trans (if_pos l)]
    · simpa only [Lg, Lagrange.eval_basis_self S.D_injOn i0, one_mul, ext_top, Nat.reducePow] using hy'
    · intro j _ hj
      simp only [Lg, Lagrange.eval_basis_of_ne (v := fun i => ι (S.D i)) hj i0, zero_mul, sum_const_zero]
  obtain ⟨r', hr', v⟩ := ext_ne (fun i => g ^ 2 ^ if i < 8 - S.k then i else 5 + (i - (8 - S.k)))
    (S.M P (C 0)) 14 0 ⟨y₀, hy, M0⟩
  have nw : Near w id fun i => w ^ 2 ^ i := fun _ => .inl rfl
  have split : ∀ (a q : ℕ) (u : ℕ → F), a ≤ 3 → q < 2 ^ a → eqn S.k u q = eqn a u q * eqn (S.k - a) (sh a u) 0 :=
    fun a q u l b => by rw [← eqn_split a _ u 0 b, Nat.add_sub_cancel' (by omega)]; rfl
  refine ⟨C r', one _ _ (.inl rfl), one _ _ (.inr (.inl rfl)), one _ _ (.inr (.inr rfl)), ?_, ?_, ?_, ?_⟩
  · rwa [v₁, cM, ext_congr (cr r')]
  · rw [cw]; exact nw.eqn_ne w0 w1 _ _
  · have ur : eqn S.k (S.urow (C r')) = eqn S.k (sh (8 - S.k) r') := eqn_congr fun i l => cr r' _ (by omega)
    have nr : Near g (5 + ·) (sh (8 - S.k) r') := fun i => by simpa [sh] using hr' (8 - S.k + i)
    let u := fun i => if i < 5 then S.upos (C r') i else sh (8 - S.k) r' (i - 5)
    rw [← AddSubgroup.toZModSubmodule_toAddSubgroup 2 (AddSubgroup.closure _), hg (AddSubgroup.toZModSubmodule 2 _)
      (eqn (S.k - 3) (sh 3 (sh (8 - S.k) r')) 0) (Near.eqn_ne (e := fun i => 5 + (3 + i)) (fun i => nr _) g0 g1 _ _)
      fun e l => pow_mem _ (u := u) 8 (fun i l => ?_) _ (fun p l => ?_) e (by omega)]
    · rfl
    · simp only [u]
      split_ifs with a
      · unfold upos
        split_ifs with b
        · rw [cr _ _ (by omega)]; simpa only [if_pos b] using hr' i
        · rw [cξ _ _ (by omega), if_neg (by omega)]; exact .inl (by congr 2; omega)
      · simpa only [show 5 + (i - 5) = i by omega] using nr (i - 5)
    · refine AddSubgroup.subset_closure ⟨p / 32, by omega, 64 + p % 32, by omega, by omega, ?_⟩
      rw [ϖ, if_pos (by omega), ur, split 3 _ _ le_rfl (by omega), Nat.add_sub_cancel_left]
      conv_lhs => rw [← Nat.mod_add_div p (2 ^ 5)]
      rw [show 8 = 5 + 3 from rfl, eqn_split 5 3 u _ (Nat.mod_lt _ (by norm_num)), eqn_congr (y := u) (y' := S.upos (C r')) fun i l => if_pos l,
        show sh 5 u = sh (8 - S.k) r' from funext fun i => by simp [u, sh]]
      ring_nf
  · refine hw _ (eqn (S.k - 2) (sh 2 fun i => w ^ 2 ^ i) 0) (Near.eqn_ne (e := (2 + ·)) (fun i => nw _) w0 w1 _ _)
      fun e l => (pow_mem (Submodule.span K _).toAddSubgroup 2 (fun i _ => nw i) _ (fun p l => ?_) e (by omega) :)
    exact Submodule.subset_span ⟨p, by omega, by rw [cw, split 2 p _ (by omega) l]⟩

theorem Ag.good {S : Setup K F J} {c c' : ℕ → S.Ch} (h : Ag (S.ν + S.k + 31) c c') (g : S.GoodC P c) :
    S.GoodC P c' := by
  have e := eqn_congr (h.e_r'' (e := S.k) (by omega))
  exact ⟨h.e_lam₁ (by omega) ▸ g.lam₁, h.e_lam₂ (by omega) ▸ g.lam₂, h.e_lam₃ (by omega) ▸ g.lam₃,
    h.e_v₁ P (by omega) ▸ g.v₁, e ▸ g.qs, h.e_ϖ (by omega) ▸ g.bits, e ▸ g.rows⟩

omit [CharP F 2] in
theorem feed_range (c : ℕ → S.Ch) (n : ℕ) : Ag n c (S.feed ((List.range n).map c).reverse) := fun j l => by
  rw [feed, List.reverse_reverse, List.getD_eq_getElem _ _ (by simpa using l)]; simp

/-- at λ₃ = 0 the vector f₁ shows a combination of the rows -/
theorem not_pwi [Finite K] [Finite F] {x W W'} (h : S.Valid P x W) (h' : S.Valid P x W') {q p : ℕ}
    (hp : 256 ≤ p) (n : W q p ≠ W' q p) : ¬ (S.iop P).PWI fun _ _ => True := fun pw => by
  have r : q < S.nr ∧ p < S.pmax := by
    by_contra a; exact n ((h.zero q p (by omega)).trans (h'.zero q p (by omega)).symm)
  obtain ⟨y, -, e⟩ := ext_ne 0 (fun q => ι (W q p) + ι (W' q p)) S.k 0
    ⟨q, r.1.trans_le S.rows.2, fun e => n ((algebraMap K F).injective (CharTwo.add_eq_zero.mp e))⟩
  let c : ℕ → S.Ch := fun i => ⟨if i < S.ν + S.k + 28 then y (i - (S.ν + 28)) else 0, 0,
    fun _ => ⟨0, S.strata_rng.2⟩⟩
  let cs := ((List.range (S.ν + S.k + 31)).map c).reverse
  have l : cs.length = S.ν + S.k + 31 := by simp [cs]
  have g : Ag cs.length (S.feed cs) c := fun j hj => (S.feed_range c _ j (l ▸ hj)).symm
  have f : ∀ W μ, (S.gather (fed ((S.iop P).msg x W μ) cs)).f₁ ⟨p, r.2⟩ = ext S.k y (fun q => ι (W q p)) 0 :=
    fun W μ => by
      rw [fed_parts P W x μ cs g, l, gather_parts]
      simp only [all, fW, lam₃, c, lt_irrefl, if_false, zero_mul, add_zero, put, if_neg (not_lt.mpr hp)]
      rw [ext_congr (y' := y) fun i l => by simp only [r'']; rw [if_pos (by omega), Nat.add_sub_cancel_left]]
  have a := pw x W W' (fed ((S.iop P).msg x W 0) cs, cs) h h' l trivial
  have b : 0 < (S.iop P).p x W (fed ((S.iop P).msg x W 0) cs, cs) :=
    lt_of_lt_of_le (by simp [iop, Nat.card_pos]) (Law.w_le_E _ 0 fun _ => by split_ifs <;> norm_num)
  obtain ⟨μ, -, m⟩ := Law.E_ne_zero _ (a ▸ b).ne'
  rw [ext_plus, ← f W 0, ← f W' μ, of_not_not fun t => m (if_neg t), CharTwo.add_self_eq_zero] at e
  exact e rfl

/-- the weights that pick the word W[q, 256 + p] -/
def pick (q p : ℕ) : ℕ → ℕ → F := fun q' p' => if q' = q ∧ p' = 256 + p then 1 else 0
end Setup
open Setup

/-- A small circuit.  In each block, bit 0 of word 10 is the product of bit 0 of words 8 and 9.
Lane 1 has W[3,256] W[3,257] = W[0,257] and W[3,258] = W[3,259].  Lane 2 relates W[4,256] W[4,257]
to W[4,258]. -/
def toy (F : Type) [Field F] : Constraints F where
  mat κ r y := if r = 0 ∧ y = 8 + κ then 1 else 0
  form κ l v := if l = 1 ∧ v = 0 then ![pick 3 0, pick 3 1, pick 0 1] κ
    else if l = 2 ∧ v = 0 then ![pick 4 0, pick 4 1, 0] κ
    else if l = 2 ∧ v = 1 then ![0, 0, pick 4 2] κ else 0
  lin l v := if l = 1 ∧ v = 0 then pick 3 2 + pick 3 3 else 0
  form_off κ l v q p h := by
    have : ∀ a b, pick (F := F) a b q p = 0 := fun a b => if_neg (by omega)
    split_ifs <;> fin_cases κ <;> simp [this]
  lin_off l v q p h := by
    have : ∀ a b, pick (F := F) a b q p = 0 := fun a b => if_neg (by omega)
    split_ifs <;> simp [this]

theorem toy_valid {K F J : Type} [Field K] [Field F] [Algebra K F] (S : Setup K F J)
    (hs : S.ν = 12 ∧ S.k = 6 ∧ 5 ≤ S.nr ∧ S.nl = 2 ∧ S.dot 1 = false ∧ S.dot 2 = true ∧ 260 ≤ S.pmax)
    (x : Fin 8 → K) (W : ℕ → ℕ → K) (hW : ∀ q p, ¬ (q < 5 ∧ 256 ≤ p ∧ p < 260) → W q p = 0) :
    S.Valid (toy F) x W ↔ x 0 = 1 ∧ (∀ j, W (S.pub j).1 (S.pub j).2 = x j) ∧
      S.bits (W 2 256) 0 * S.bits (W 2 257) 0 = S.bits (W 2 258) 0 ∧
      W 3 256 * W 3 257 = W 0 257 ∧ W 3 258 + W 3 259 = 0 ∧
      eqn 3 (sh 3 S.r₀) 0 * algebraMap K F (W 4 256 * W 4 257) + eqn 3 (sh 3 S.r₀) 1 * algebraMap K F (W 4 258) = 0 := by
  obtain ⟨hν, hk, hn, hl, d1, d2, hp⟩ := hs
  have pk : ∀ q < 5, ∀ p < 4, S.ip W (pick q p) = algebraMap K F (W q (256 + p)) := fun q a p b => by
    rw [← S.val_wrd W 0 (by omega) (by omega), ← S.val_wts W 0]; rfl
  have ap : ∀ (κ : Fin 3) b r, app ((toy F).mat κ) (S.z W b) r
      = if r = 0 ∧ b = 64 then S.bits (W 2 (256 + κ)) 0 else 0 := fun κ b r => by
    have := κ.2
    rw [app, sum_eq_single_of_mem (8 + κ : ℕ) (mem_range.mpr (by omega))
      fun y _ n => by simp only [toy, n, and_false, if_false, zero_mul]]
    simp only [toy, and_true, z, hk, show 2 ^ (8 - 6) = 4 from rfl, show (8 + κ : ℕ) % 256 / 4 = 2 by omega,
      show (8 + κ : ℕ) % 4 = κ by omega, show (8 + κ : ℕ) / 256 = 0 by omega, ite_and]
    split_ifs
    · omega
    · exact mul_zero _
    · rw [one_mul, show b = 64 by omega]; rfl
    · rw [hW _ _ (by omega), map_zero, nat_zero, mul_zero]
    · exact zero_mul _
    · exact zero_mul _
  have add : S.ip W (pick 3 2 + pick 3 3) = algebraMap K F (W 3 258 + W 3 259) := by
    rw [map_add, ← pk 3 (by omega) 2 (by omega), ← pk 3 (by omega) 3 (by omega)]
    simp only [ip, Pi.add_apply, mul_add, tot_add]
  have inj := (algebraMap K F).injective
  constructor
  · intro h
    refine ⟨h.one, h.pub, ?_, inj ?_, inj ?_, ?_⟩
    · simpa [ap] using h.bit 64 (by simp [hν]) 0 (by simp)
    · simpa [ent, toy, pk] using h.mul 1 (by simp [hl]) d1 0 (by simp)
    · simpa [toy, add] using h.lin 1 (by simp [hl]) 0 (by simp)
    · simpa [ent, toy, pk, sum_range_succ, ip_zero] using h.dot 2 (by simp [hl]) d2 0 (by simp)
  · rintro ⟨a, b, c, d, e, f⟩
    refine ⟨a, fun q p h => hW q p (by omega), fun β _ r _ => ?_, fun l m t v _ => ?_, fun l m t v _ => ?_,
      fun l _ v _ => ?_, b⟩
    · simp only [ap]; split_ifs
      exacts [c, mul_zero _]
    · obtain rfl : l = 1 := by
        have := mem_Icc.mp m
        by_contra n; rw [show l = 2 by omega, d2] at t; cases t
      by_cases v0 : v = 0 <;> simp [ent, toy, pk, v0, ip_zero, ← d]
    · obtain rfl : l = 2 := by
        have := mem_Icc.mp m
        by_contra n; rw [show l = 1 by omega, d1] at t; cases t
      by_cases v0 : v = 0
      · simpa [ent, toy, pk, sum_range_succ, ip_zero, v0] using f
      · refine sum_eq_zero fun i _ => ?_
        simp [ent, toy, ip_zero, show i + 8 * v ≠ 1 by omega, v0]
    · simp only [toy]; split_ifs
      · rw [add, e, map_zero]
      · exact S.ip_zero W
end Reproofs.Protocol
