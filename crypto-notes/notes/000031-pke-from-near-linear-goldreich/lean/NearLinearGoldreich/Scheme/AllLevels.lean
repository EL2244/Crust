import NearLinearGoldreich.Scheme.Compression
import NearLinearGoldreich.Scheme.Generator
import NearLinearGoldreich.Scheme.TwoScales
import ThreeXors.GeneralTheorem.ExplicitTree.EncryptionAlongIndices

/-! # One scheme for all levels

The scheme takes compression from the scale m^g and a generator from the scale m. At the security parameter t it uses the
largest m with m^(g²) ≤ log t. -/
noncomputable section
namespace NearLinearGoldreich
open Filter Pke Pke.Keys Pke.BiasedNoise Pke.IndependentFactors Pke.Unif Pke.WeakPrfs.Lin NearLinearGoldreich.Scheme
open Pke.GeneralProof (EncI alongSt four_parts_le)

/-- **Corollary 12.6.** At every large scale z there are compression and a generator, computed in time 2^O(N) for N = z^g.
Both are secure at the level L if the three conditions hold at the level 60 L, and L is a large multiple of N. -/
theorem Scheme.one_scale (c : ℕ) : ∃ g z₀ K P : ℕ, 12 ≤ g ∧ ∀ {α : Type} {e : α → Unif.Tree} {z J : α → ℕ} (L : α → ℕ), (∀ a, z₀ ≤ z a) →
    PTime e z → PTime e (fun a => 2 ^ z a ^ g) → PTime e J →
    (∃ Y, PBound e Y ∧ Schemes.HasNoisyEncoding e (fun a => z a ^ g) (fun a => P * z a ^ 5) (fun a => z a ^ 6 / 2) J L fun a =>
      (K * z a ^ g ≤ L a ∧ Conditions c g (z a) (60 * L a)) ∧ (2 ^ L a + 1) * Y a ≤ 2 ^ (2 * L a)) ∧
    Schemes.HasGenerator e J L fun a => K * z a ^ g ≤ L a ∧ Conditions c g (z a) (60 * L a) := by
  obtain ⟨K, P, compression⟩ := Scheme.compression
  obtain ⟨K', generator⟩ := Scheme.generator
  have large := large_κ
  generalize Sig.ka = κ at compression generator large
  obtain ⟨g, hg, scales⟩ := exists_scales (show 0 < κ by omega) c
  obtain ⟨z₀, scales⟩ := eventually_atTop.1 (scales (K + K'))
  refine ⟨g, z₀, K + K', P, hg, fun {α e z J} L large hz points hJ => ?_⟩
  choose B hB using fun a => scales (z a) (large a)
  obtain rfl : (fun a => (B a).z) = z := funext hB
  obtain ⟨Y, hY, compression⟩ := compression (B := B) L (Nat.le_add_right K K') ⟨hz, points⟩ hJ
  exact ⟨⟨Y, hY, compression.mono fun a h => ⟨⟨(Nat.mul_le_mul_right _ (Nat.le_add_right K K')).trans h.1.1, h.1.2⟩, h.2⟩⟩,
    (generator (B := B) L (Nat.le_add_left K' K) ⟨hz, points⟩ hJ).mono fun a h =>
      ⟨(Nat.mul_le_mul_right _ (Nat.le_add_left K' K)).trans h.1, h.2.mono (by omega)⟩⟩

/-- The code of the number m with time 2^n. -/
def Scheme.code (m n : ℕ) : Unif.Tree := Coded.enc (m, 2 ^ n)

theorem Scheme.code_size {m n : ℕ} (pos : 0 < m) (le : m ≤ n) : (Scheme.code m n).size + 1 ≤ 2 ^ (4 * n) := by
  show (Coded.enc m).size + (Coded.enc (2 ^ n)).size + 1 + 1 ≤ _
  have := n.lt_two_pow_self
  have := Nat.pow_le_pow_right two_pos (show n + 3 ≤ 4 * n by omega)
  rw [pow_add] at this
  rw [size_enc_nat, size_enc_nat]
  omega

/-- The three conditions hold at the level L at both scales m and m^g. -/
def Scheme.AtBothScales (c g m L : ℕ) : Prop := Conditions c g m L ∧ Conditions c g (m ^ g) L

/-- The three algorithms are circuits with at most T gates, inputs and outputs. -/
def Scheme.HasSize {ω k r l : ℕ} (E : Cca.System (V ω) (V k) (V r) F2 (V l)) (T : ℕ) : Prop :=
  ω + k + r + l + 2 ≤ T ∧ HasCirc E.key T ∧ HasCirc (fun p : V k × F2 × V r => E.enc p.1 p.2.1 p.2.2) T ∧
    HasCirc (fun p : V ω × V l => E.dec p.1 p.2) T

/-- Polynomial time gives polynomial size. -/
theorem Scheme.exists_size {α : Type} {e : α → Unif.Tree} {ω k r l : α → ℕ}
    {E : ∀ a, Cca.System (V (ω a)) (V (k a)) (V (r a)) F2 (V (l a))} (time : UCca e E) :
    ∃ j, ∀ a T, ((e a).size + 1) ^ j ≤ T → HasSize (E a) T := by
  obtain ⟨s₁, poly₁, key⟩ := PTime.hasCirc (f := fun a => (E a).key) time.key (.cube time.secret) (.cube time.key_len)
  obtain ⟨s₂, poly₂, enc⟩ := PTime.hasCirc (f := fun a (p : V (k a) × F2 × V (r a)) => (E a).enc p.1 p.2.1 p.2.2) time.enc
    (.prod (.cube time.key_len) (.prod (.const F2) (.cube time.coins))) (.cube time.text)
  obtain ⟨s₃, poly₃, dec⟩ := PTime.hasCirc (f := fun a (p : V (ω a) × V (l a)) => (E a).dec p.1 p.2) time.dec
    (.prod (.cube time.secret) (.cube time.text)) (.const (F2 × F2))
  obtain ⟨j, total⟩ := (((poly₁.add poly₂).add poly₃).add
    ((((time.secret.addNat time.key_len).addNat time.coins).addNat time.text).pbound)).add (.const 2)
  refine ⟨j, fun a T le => ?_⟩
  have : s₁ a + s₂ a + s₃ a + (ω a + k a + r a + l a) + 2 ≤ T := (total a).trans le
  exact ⟨by omega, (key a).mono (by omega), (enc a).mono (by omega), (dec a).mono (by omega)⟩

/-- Security against larger attackers is security against smaller ones. -/
theorem Scheme.secure_mono {ω k r l s s' : ℕ} {ε ε' : ℝ} {E : Cca.System (V ω) (V k) (V r) F2 (V l)} (h : E.Secure s' ε')
    (pos : 0 < s) (le : s ≤ s') (worse : ε' ≤ ε) : E.Secure s ε := by
  have more {Q R X Y : Type} [Bits Q] [Bits R] [Bits X] [Bits Y] {A : (Q → R) → X → Y} (small : QueryCirc A s) : QueryCirc A s' := by
    obtain ⟨circuit, q, queries, determined⟩ := small
    refine ⟨circuit.mono le, fun j => q ⟨j % s, Nat.mod_lt _ pos⟩, fun j => (queries _).mono le,
      fun O O' x same => determined O O' x fun j => ?_⟩
    simpa [Nat.mod_eq_of_lt j.2] using same (j.castLE le)
  exact fun τ _ A₁ A₂ small₁ small₂ => (h τ A₁ A₂ (more small₁) (more small₂)).trans worse

theorem Scheme.loss_le {Y N j L : ℕ} (hY : Y ≤ 2 ^ (4 * N * j)) (pos : 0 < N) (high : (4 * j + 1) * N ≤ L) :
    (2 ^ L + 1) * Y ≤ 2 ^ (2 * L) := by
  rw [show (4 * j + 1) * N = 4 * N * j + N by ring] at high
  have double : 2 ^ L + 1 ≤ 2 ^ (L + 1) := Nat.pow_lt_pow_right one_lt_two L.lt_succ_self
  exact (Nat.mul_le_mul double hY).trans ((pow_add 2 _ _).ge.trans (Nat.pow_le_pow_right two_pos (by omega)))

/-- **Theorem 6.8.** Let N = m^(g²). For all large m there is a scheme of size 2^(a N) that runs in time 2^O(N) and whose keys
are correct, except for a fraction 2^(-2^m). If β ≤ 2^m and the three conditions hold at the level a (β + N), then attackers
of size 2^β have advantage at most 2^-β. -/
theorem schemes_at_two_scales (c : ℕ) : ∃ g a m₀ : ℕ, 12 ≤ g ∧
    ExistsUCca (fun m : {m : ℕ // m₀ ≤ m} => Scheme.code m.1 ((m.1 ^ g) ^ g)) fun m _ _ _ _ E =>
      HasSize E (2 ^ (a * (m.1 ^ g) ^ g)) ∧ E.Correct (lv (2 ^ m.1)) ∧
        ∀ β ≤ 2 ^ m.1, AtBothScales c g m.1 (a * (β + (m.1 ^ g) ^ g)) → E.Secure (2 ^ β) (lv β) := by
  obtain ⟨g, z₀, K, P, hg, objects⟩ := one_scale c
  have up (z : ℕ) : z ≤ z ^ g := Nat.le_self_pow (by omega) z
  -- For large z, the saving z⁶/2 is more than enough.
  have saving (i : ℕ) : ∀ᶠ z : ℕ in atTop, i * (P * z ^ 5 + 4 * z) ≤ z ^ 6 / 2 := by growth
  have few : ∀ᶠ z : ℕ in atTop, z ^ g ≤ 2 ^ z := by growth
  -- Work at the highest level L at which the conditions hold, among the levels that can occur.
  choose L best using fun m : ℕ => Alt.best (fun L => AtBothScales c g m (60 * L)) (m * (2 ^ m + 1 + (m ^ g) ^ g))
  let e (m : {m : ℕ // z₀ ≤ m}) := Scheme.code m.1 ((m.1 ^ g) ^ g)
  let e' (m : {m : ℕ // z₀ ≤ m}) := Scheme.code m.1 (m.1 ^ g)
  have given : PTime e fun m => ((m.1, 2 ^ (m.1 ^ g) ^ g) : ℕ × ℕ) := PTree.self
  have given' : PTime e' fun m => ((m.1, 2 ^ m.1 ^ g) : ℕ × ℕ) := PTree.self
  have hm : PTime e fun m => m.1 := given.fst
  have hm' : PTime e' fun m => m.1 := given'.fst
  have points : PTime e fun m => 2 ^ (m.1 ^ g) ^ g := given.snd
  have points' : PTime e' fun m => 2 ^ m.1 ^ g := given'.snd
  have he : PTime e fun m => ((m.1, 2 ^ m.1 ^ g) : ℕ × ℕ) :=
    hm.pair (PTime.powNat (.const 2) (hm.powConst g) (points.pbound.two_pow_of_le fun m => up (m.1 ^ g)))
  have hJ : PTime e' fun m => 2 ^ m.1 + 3 := (PTime.powNat (.const 2) hm' (points'.pbound.two_pow_of_le fun m => up m.1)).addNat (.const 3)
  have hJ' : PTime e' fun m => 2 ^ m.1 + 3 + 1 := hJ.succ
  -- Compression at the scale m^g, and the generator at the scale m.
  obtain ⟨Y, ⟨j, loss⟩, compression⟩ := (objects (z := fun m : {m : ℕ // z₀ ≤ m} => m.1 ^ g) (J := fun m => 2 ^ m.1 + 3 + 1)
    (fun m => L m.1) (fun m => m.2.trans (up m.1)) (hm.powConst g) points (hJ'.pull (fun m => m) he)).1
  have generator := (objects (fun m : {m : ℕ // z₀ ≤ m} => L m.1) (fun m => m.2) hm' points' hJ').2
  obtain ⟨i, _, _, _, _, E, time, scheme⟩ := encryption_of_two_scales (J := fun m : {m : ℕ // z₀ ≤ m} => 2 ^ m.1 + 3)
    compression generator he points hJ
  obtain ⟨z₁, saving⟩ := eventually_atTop.1 ((saving i).and few)
  obtain ⟨j', circuits⟩ := exists_size time
  obtain ⟨a, ha⟩ : ∃ a, i + K + 4 * j + j' < a := ⟨_, Nat.lt_succ_self _⟩
  obtain ⟨m₀, hm₀⟩ : ∃ m₀, z₀ + z₁ + a < m₀ := ⟨_, Nat.lt_succ_self _⟩
  let φ (m : {m : ℕ // m₀ ≤ m}) : {m : ℕ // z₀ ≤ m} := ⟨m.1, by have := m.2; omega⟩
  refine ⟨g, 120 * a, m₀, hg, _, _, _, _, fun m => E (φ m), time.pull (e' := fun m => e (φ m)) φ PTree.self, fun ⟨m, large⟩ => ?_⟩
  have mz := up m
  have zN := up (m ^ g)
  have size := Scheme.code_size (show 0 < m by omega) (mz.trans zN)
  have size' := (Scheme.code_size (show 0 < m by omega) mz).trans (Nat.pow_le_pow_right two_pos (Nat.le_add_left _ (P * (m ^ g) ^ 5)))
  obtain ⟨saving, few⟩ := saving (m ^ g) (by omega)
  obtain ⟨correct, secure⟩ := scheme (φ ⟨m, large⟩) (P * (m ^ g) ^ 5 + 4 * m ^ g) (show 0 < (m ^ g) ^ g by omega) size
    (few.trans (Nat.pow_le_pow_right two_pos (by omega))) (show P * (m ^ g) ^ 5 < _ by omega) size' saving
  have rare := four_parts_le (J := 2 ^ m + 3) (x := 2 ^ m) (by omega)
  have rare' := four_parts_le (J := 2 ^ m + 3) (x := 2 ^ m + 1) (by omega)
  refine ⟨circuits _ _ ((pow_le_pow_mul size j').trans (Nat.pow_le_pow_right two_pos ?_)), correct.trans rare, fun β (hβ : β ≤ 2 ^ m) holds => ?_⟩
  · exact (mul_right_comm ..).trans_le (Nat.mul_le_mul_right _ (show 4 * j' ≤ 120 * a by omega))
  -- One more bit of security pays for the strings that are not good.
  have lower : 60 * (a * (β + 1 + (m ^ g) ^ g)) ≤ 120 * a * (β + (m ^ g) ^ g) :=
    (Nat.mul_le_mul_left 60 (Nat.mul_le_mul_left a (show _ ≤ 2 * (β + (m ^ g) ^ g) by omega))).trans_eq (by ring)
  obtain ⟨high, below, above⟩ := best m (a * (β + 1 + (m ^ g) ^ g)) (Nat.mul_le_mul (by omega) (by omega))
    ⟨holds.1.mono lower, holds.2.mono lower⟩
  have level (k x : ℕ) (hk : k ≤ a := by omega) (hx : x ≤ β + 1 + (m ^ g) ^ g := by omega) : k * x ≤ L m :=
    (Nat.mul_le_mul hk hx).trans high
  have affordable := loss_le ((loss (φ ⟨m, large⟩)).trans (pow_le_pow_mul size j)) (by omega) (level (4 * j + 1) ((m ^ g) ^ g))
  refine secure_mono (secure (β + 1) (level i (β + 1 + (m ^ g) ^ g)) ⟨⟨level K ((m ^ g) ^ g), above⟩, affordable⟩
    ⟨level K (m ^ g), below⟩) (Nat.two_pow_pos β) (Nat.pow_le_pow_right two_pos β.le_succ) ?_
  have half := Schemes.loss_lv (Z := 2) (x := 1) (β := β) (L := β + 1) le_rfl le_rfl
  have half' := Schemes.loss_lv (Z := 2) (x := 1) (β := β) (L := 2 ^ m + 1) le_rfl (by omega)
  have : (0 : ℝ) ≤ 1 / 2 ^ (2 ^ m + 3) := by positivity
  show lv (β + 1) + 3 * (1 / 2 ^ (2 ^ m + 3)) ≤ lv β
  rw [Nat.cast_two] at half half'
  generalize (1 : ℝ) / 2 ^ (2 ^ m + 3) = η at rare' this ⊢
  linarith

/-- Theorem 6.8 for all levels at once, with the three algorithms as maps from one string to another. -/
theorem Scheme.on_strings (c : ℕ) : ∃ g, 12 ≤ g ∧ ∃ E : ℕ → ThreeXors.Scheme,
    (ThreeXors.PolyTime _ _ (fun t => (E t).key) ∧ ThreeXors.PolyTime _ _ (fun t => (E t).enc) ∧
      ThreeXors.PolyTime _ _ fun t => (E t).dec) ∧
    (AtAllLevels (Split c g) → AtAllLevels (Shallow g) → AtAllLevels Hint →
      ∀ A, ∀ᶠ t : ℕ in atTop, (E t).CCA (2 ^ t.log2 ^ A)) := by
  obtain ⟨g, a, m₀, hg, _, _, _, _, E₀, fast, good⟩ := schemes_at_two_scales c
  have schemes : EncI (fun m : {m : ℕ // m₀ ≤ m} => Scheme.code m.1 ((m.1 ^ g) ^ g)) (·.1)
      fun m β => β ≤ 2 ^ m.1 ∧ AtBothScales c g m.1 (a * (β + (m.1 ^ g) ^ g)) :=
    ⟨_, _, _, _, E₀, fast, fun m => ⟨(good m).2.1, fun β holds => secure_mono ((good m).2.2 β holds.1 holds.2) (Nat.two_pow_pos β)
      le_rfl (le_add_of_nonneg_right (by positivity))⟩⟩
  have pos : 0 < g * g := Nat.mul_pos (by omega) (by omega)
  have ht : PTime (Coded.enc : ℕ → Unif.Tree) fun t => t := .self
  have hm := (ht.log2.nthRoot (g * g)).maxNat (.const m₀)
  have budget : PBound (Coded.enc : ℕ → Unif.Tree) fun t => 2 ^ (max ((g * g).nthRoot t.log2) m₀ ^ g) ^ g :=
    ((ht.pbound.two_pow_of_le_log 1 fun t => (one_mul _).ge).mul (.const (2 ^ m₀ ^ (g * g)))).of_le fun t => by
      have := Nat.pow_nthRoot_le (a := t.log2) (.inl pos.ne')
      rw [← pow_add, ← pow_mul]
      exact Nat.pow_le_pow_right two_pos (by rcases max_choice ((g * g).nthRoot t.log2) m₀ with h | h <;> rw [h] <;> omega)
  have time := hm.pair (PTime.powNat (.const 2) ((hm.powConst g).powConst g) budget)
  let scale (t : ℕ) : {m : ℕ // m₀ ≤ m} := ⟨max ((g * g).nthRoot t.log2) m₀, le_max_right ((g * g).nthRoot t.log2) m₀⟩
  obtain ⟨E, b, t₀, key, enc, dec, secure⟩ := alongSt _ _ _ _ scale schemes time
  refine ⟨g, hg, E, ⟨key, enc, dec⟩, fun split shallow hint A => ?_⟩
  obtain ⟨A', hA'⟩ : ∃ A', A' = 2 * (g * g) * (A + 1) * 16 := ⟨_, rfl⟩
  have below : ∀ᶠ z : ℕ in atTop, z ^ A' ≤ 2 ^ z := by growth
  obtain ⟨z₀, holds⟩ := eventually_atTop.1 (below.and ((split A').and ((shallow A').and (hint A'))))
  refine eventually_atTop.2 ⟨t₀ + 2 ^ (z₀ + m₀ + a + b + 2 + 2) ^ (g * g), fun t large => ?_⟩
  have : 0 < 2 ^ (z₀ + m₀ + a + b + 2 + 2) ^ (g * g) := Nat.two_pow_pos _
  obtain ⟨big, low, high⟩ := nthRoot_bounds (u₀ := z₀ + m₀ + a + b + 2) pos ((Nat.le_log2 (show t ≠ 0 by omega)).2 (by omega))
  replace secure := secure t (by omega) (t.log2 ^ A)
  simp only [scale, max_eq_left (show m₀ ≤ (g * g).nthRoot t.log2 by omega)] at secure
  generalize (g * g).nthRoot t.log2 = m at big low high secure
  show (E t).CCA (2 ^ t.log2 ^ A)
  generalize t.log2 = M at low high secure ⊢
  have mM := (Nat.le_self_pow pos.ne' m).trans low
  have level : (a + 1) * (M ^ A + b * M + (m ^ g) ^ g) ≤ m ^ A' := by
    have top := pow_le_pow_mul high (A + 1)
    have h₁ := (Nat.pow_le_pow_right (show 0 < M by omega) A.le_succ).trans top
    have h₂ := (Nat.le_self_pow A.succ_ne_zero M).trans top
    have h₃ := low.trans h₂
    rw [hA', pow_mul m _ 16, ← pow_mul m g]
    generalize m ^ (2 * (g * g) * (A + 1)) = X at h₁ h₂ h₃
    generalize M ^ A = β at h₁
    generalize m ^ (g * g) = N at h₃
    have two : 2 ≤ X := by omega
    have : a ≤ X := by omega
    have : b ≤ X := by omega
    monomial_bound two
  rw [add_one_mul] at level
  have at_scale (z) (hz : m ≤ z) : Conditions c g z (a * (M ^ A + b * M + (m ^ g) ^ g)) :=
    let ⟨_, split, shallow, hint⟩ := holds z (by omega)
    Conditions.mono ⟨split, shallow, hint⟩ (((Nat.le_add_right ..).trans level).trans (Nat.pow_le_pow_left hz _))
  have := (holds m (by omega)).1
  exact secure (by omega) ⟨by omega, at_scale m le_rfl, at_scale _ (Nat.le_self_pow (by omega) m)⟩

/-! ## The size of g -/

/-- The constant κ of the scheme has more than 6000 bits. -/
theorem Scheme.le_log_κ : 6000 ≤ Nat.log 2 Sig.ka := by
  have degree (i : ℕ) : 2 ^ 34 * 3 ^ i ≤ Sig.sN i := by
    induction i with
    | zero => simpa only [Sig.R_eq, pow_zero, mul_one] using Sig.sN_zero
    | succ i ih => have := Sig.sN_succ i; rw [pow_succ 3]; omega
  have large : 2 ^ 86 ≤ Sig.s := le_trans (by norm_num) (Sig.R_eq ▸ degree 33 : 2 ^ 34 * 3 ^ 33 ≤ Sig.sN Sig.R)
  have content (h i) : 2 ^ 86 * Sig.wD h i ≤ Sig.W h i := (Nat.mul_le_mul_right _ (large.trans (Nat.le_succ _))).trans (Sig.W_ge h i)
  have carrier (h) {x : ℕ} (low : 2 ^ x ≤ Sig.wD h 0) (i : ℕ) : 2 ^ (x + 87 * i) ≤ Sig.wD h i := by
    induction i with
    | zero => exact low
    | succ i ih =>
      have := Sig.le_wD_succ h i
      have := content h i
      rw [show x + 87 * (i + 1) = x + 87 * i + 87 by ring, pow_add]
      omega
  have first := carrier .item (x := 0) (le_trans (by have := Sig.wB_zero; omega) (Sig.wB_le _ 0)) (Sig.R + 1)
  have second := carrier .inp (first.trans (Sig.wD_le_inp .item nofun 0)) (Sig.R + 1)
  have width := (Nat.mul_le_mul_left (2 ^ 86) second).trans ((content ..).trans (Sig.W_le _ _ le_rfl))
  have tracks : Sig.wt ≤ (Sig.consts 0).n₀ :=
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (Fintype.card_pos_iff.2 ⟨.inp⟩))).trans (Nat.le_add_right ..)
  rw [← pow_add] at width
  exact le_trans (by rw [Sig.R_eq]; decide) (Nat.le_log_of_pow_le one_lt_two
    (width.trans (tracks.trans ((Nat.le_mul_of_pos_left _ two_pos).trans (Nat.le_add_left ..)))))

/-- **Why ξ = 1/(2g) is so small.** The tree of the scheme fits only if g ≥ 2^(2^18000). -/
theorem Scheme.exponent_large {c g m : ℕ} (B : Scale Sig.ka c g m) : 18000 ≤ Nat.log 2 (Nat.log 2 g) := by
  have large := large_κ
  have bits := le_log_κ
  have many := Nat.le_log_of_pow_le one_lt_two (B.two_pow_segments_le (by omega))
  generalize Sig.ka = κ at large bits many
  have cube : κ ^ 3 ≤ segments κ := by unfold segments steps; nlinarith [Nat.zero_le (κ ^ 3), Nat.zero_le (κ ^ 2)]
  have := Nat.le_log_of_pow_le one_lt_two ((pow_mul 2 (Nat.log 2 κ) 3).le.trans
    ((Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) 3).trans (cube.trans many)))
  omega

end NearLinearGoldreich
