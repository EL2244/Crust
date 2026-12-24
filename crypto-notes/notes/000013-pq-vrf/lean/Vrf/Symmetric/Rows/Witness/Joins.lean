import Vrf.Symmetric.Rows.Ideal
import Vrf.Symmetric.Rows.Witness.Sets
/-! # Numbers from the bridges -/
noncomputable section
namespace Vrf.Symmetric.Rows.Joins
open Classical Vrf.Core Vole Fintype AsconVrf
open Common hiding right beside
set_option exponentiation.threshold 400
abbrev In := Bits (Fin 256)

theorem nv_le {Γ : Gadget} {τ b} (v : Even Γ τ b) {Tail Com : Type} [Fintype Tail] [Fintype Com] [Inhabited Com] {dm ln}
    (R : Rel Γ.K (Fin 128 ⊕ Tail) Empty) (h : R.more = 0) : (nv (Γ.lean (Fin 128) Tail Empty Com dm ln) R : ℝ) ≤ 2 ^ 30 := by
  have a : ∑ i, 2 ^ (Γ.n i + 1) ≤ 20 * 2 ^ 22 := (Finset.sum_le_card_nsmul _ _ (2 ^ 22) fun i _ =>
    Nat.pow_le_pow_right two_pos (v.low i)).trans (by rw [Finset.card_univ, card_fin]; exact Nat.mul_le_mul_right _ v.few)
  have e : card Γ.E = 312 := Nat.card_eq_fintype_card.symm.trans v.products
  have : 4 * ∑ i, 2 ^ (Γ.n i + 1) + 2 * card Γ.E + 2 * R.more + 16 ≤ 2 ^ 30 := by omega
  exact_mod_cast this
theorem rest_le {k s : ℝ} (hk : 0 ≤ k ∧ k ≤ 2 ^ 30) (hs : s ≤ 1 / 2 ^ 700) :
    (2 ^ 63 : ℕ) * s + 4 * ((2 ^ 96 : ℕ) + 2 * (2 ^ 63 : ℕ) * k) ^ 2 / 2 ^ 256 ≤ 1 / 2 ^ 59 := by
  have e : s ≤ 1 / 2 ^ 200 := hs.trans (by gcongr <;> norm_num)
  have d : (((2 ^ 96 : ℕ) : ℝ) + 2 * (2 ^ 63 : ℕ) * k) ^ 2 ≤ (2 ^ 97) ^ 2 := pow_le_pow_left₀ (by have := hk.1; positivity) (by push_cast; linarith) 2
  generalize (((2 ^ 96 : ℕ) : ℝ) + 2 * (2 ^ 63 : ℕ) * k) ^ 2 = N at d ⊢
  push_cast; linarith
theorem nv_aes (P : Cipher.Params) (h : Cipher.nvHide P ≤ 2 ^ 24) : Cipher.nv P ≤ 2 ^ 25 := by
  have : ∑ i, 2 ^ (P.G.n i + 1) * (2 * Cipher.blocks P i + 4) = ∑ i, 2 ^ (P.G.n i + 2) * (Cipher.blocks P i + 2) :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [Cipher.nvHide] at h; rw [Cipher.nv, this]; omega
theorem hideErr_mono (P : Cipher.Params) (ν q : ℕ) {n n' : ℕ} (h : n ≤ n') : Cipher.hideErr₂ P ν q n ≤ Cipher.hideErr₂ P ν q n' := by
  have : 0 ≤ (Cipher.faker P).stuck := ENNReal.toReal_nonneg
  have := Nat.choose_le_choose (ν + 1) h
  simp only [Cipher.hideErr₂, Cipher.crowd]; gcongr
theorem hide_le {P : Cipher.Params} (h : Hides P) : Cipher.hideErr₂ P 2 (2 ^ 96) (2 ^ 63) ≤ 1 / 2 ^ 34 := by
  refine (hideErr_mono P 2 _ (n' := 2 ^ 64) (by norm_num)).trans ((h.2 _ (by norm_num)).trans ?_)
  rw [show (-35 : ℝ) = -((35 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two, Real.rpow_natCast]; norm_num
/-- **The AES-mode VRF** at 4,170 and 3,799 bytes, for 2^96 calls of each kind, AES among them, 2^63 requests and 2^63 challenges. The player of the reduction bounds its
advantage at AES itself, and wins with chance 2^-26 at ideal ciphers. -/
theorem mode_figures : let R := (Aes.aesMode In).beside fun _ : Ciphers => Blk; let ρ := modeLaw In
    let E := beside (.random ρ) (.fixed aesBoth); let I := beside (.random ρ) (idealCipher _ _)
    (∀ Γ, Γ = Crt.even 9 115 → let C := Aes.aesModeCircuit Γ.K; let z := sizes 115 15
      ∀ A, Asks A (2 ^ 96) (2 ^ 63) → Also A Sum.isLeft (2 ^ 63) (2 ^ 96) (2 ^ 96) → Also A Sum.isRight (2 ^ 63) (2 ^ 96) (2 ^ 96) →
      let X := R.leanLister Γ C 15 17 z (.derived ()) (0 : Blk) A
      ((R.frame _).user (R.leanSystem Γ C 15 17 z (.derived ())) _).pseudorandom (R.outer (Nizk.rom E Pt.law)) (fun _ => unif _) A ≤
        (modeOn In).listing E X + 1 / 2 ^ 58 ∧ (modeOn In).listing I X ≤ 1 / 2 ^ 26) ∧
    ∀ u : Setting, u.G = Crt.even 7 110 → u.b = 110 → u.c = 8 * 17 → u.Wired → Finite u.Lane → let C := Aes.aesModeCircuit u.G.K
      ∀ A, Asks A (2 ^ 96) (2 ^ 63) → Also A Sum.isLeft (2 ^ 63) (2 ^ 96) (2 ^ 96) → Also A Sum.isRight (2 ^ 63) (2 ^ 96) (2 ^ 96) →
      let X := R.aesLister u C 15 2 (0 : Blk) A
      ((R.frame _).user (R.aesSystem u C 15) _).pseudorandom (R.outer (beside (.random (withFixed ρ aesBoth)) (Cipher.ideal _))) (fun _ => unif _) A ≤
        (modeOn In).listing E X + 1 / 2 ^ 34 ∧ (modeOn In).listing I X ≤ 1 / 2 ^ 26 := by
  intro R ρ E I
  refine And.intro ?_ ?_
  · intro Γ g C z A a b c X
    have v : Even Γ 9 115 := even (by decide) g
    have p : Priced Γ 15 17 115 z := priced v (by rw [v.τ]; decide +kernel) (by omega)
    obtain ⟨x, y⟩ := (idealBridges.1 In).1 Γ (g ▸ (Witness.sets_exist (9, 115) (by decide)).1.some) 17 115 z () p (by rw [v.τ]; omega) A _ _ _ _ _ _ a b c
    refine ⟨x.trans ?_, (y (2 ^ 100) (by norm_num) (by norm_num)).trans (by norm_num)⟩
    simp only [add_assoc]
    exact add_le_add_right ((add_le_add_right (rest_le ⟨Nat.cast_nonneg _, nv_le v _ rfl⟩ (stuck_small _ (by decide +kernel) p.chal rfl)) _).trans
      (by norm_num)) _
  · intro u g hb hc w f C A a b c X
    have mo : Modest 7 110 (8 * 17) (8 * 128) 15 := by decide +kernel
    obtain ⟨ok, -, -, -, -, -, hi, -⟩ := aesFacts (mode_meets (In := In)) (by decide +kernel) (by decide) (Aes.Main.sets (7, 110) (by decide)) (by norm_num)
      (by omega) mo u g hb hc w
    have n := nv_aes _ (modest (mode_meets (In := In)) mo u g hc).2
    obtain ⟨x, y⟩ := (idealBridges.1 In).2 u 2 ok (even (by decide) g).exact two_pos inferInstance f A _ _ _ _ _ _ a b c
    exact ⟨x.trans (add_le_add_right (hide_le hi) _), (y (2 ^ 100) ((Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ n) _)) _).trans (by norm_num)) (by norm_num)).trans (by norm_num)⟩
theorem choose_le : ((2 ^ 63 + 2 ^ 63).choose 2 : ℝ) ≤ 2 ^ 128 := by exact_mod_cast (Nat.choose_le_pow _ 2).trans (by norm_num)
/-- **Ascon's 128-bit form** at 3,488 and 3,197 bytes, in the same way. -/
theorem short_figures : let R := (Ascon128.short In).beside fun _ : Bool × Ascon128.Block => Ascon128.Block
    let E := beside (.random fun _ => unif _) (.fixed (both Ascon.P)); let I := beside (.random fun _ => unif _) (idealPerm _)
    (∀ Γ, Γ = Crt.even 9 114 → let C := Ascon128.shortCircuit In Γ.K; let z := sizes 114 9
      ∀ A, Asks A (2 ^ 96) (2 ^ 63) → Also A Sum.isLeft (2 ^ 63) (2 ^ 96) (2 ^ 96) → Also A Sum.isRight (2 ^ 63) (2 ^ 96) (2 ^ 96) →
      let X := R.leanLister Γ C 9 17 z (.derived ()) (0 : Ascon128.Block) A
      ((R.frame _).user (R.leanSystem Γ C 9 17 z (.derived ())) _).pseudorandom (R.outer (Nizk.rom E Pt.law)) (fun _ => unif _) A ≤
        (shortOn In).listing E X + 1 / 2 ^ 58 ∧ (shortOn In).listing I X ≤ 1 / 2 ^ 28) ∧
    ∀ u : Setting, u.G = Crt.even 7 109 → u.b = 109 → u.c = 8 * 17 → u.Wired → Finite u.Lane → let C := Ascon128.shortCircuit In u.G.K
      ∀ A, Asks A (2 ^ 96) (2 ^ 63) → Also A Sum.isLeft (2 ^ 63) (2 ^ 96) (2 ^ 96) → Also A Sum.isRight (2 ^ 63) (2 ^ 96) (2 ^ 96) →
      let X := R.aesLister u C 9 2 (0 : Ascon128.Block) A
      ((R.frame _).user (R.aesSystem u C 9) _).pseudorandom (R.outer (beside (.random (withFixed (fun _ => unif _) (both Ascon.P))) (Cipher.ideal _)))
        (fun _ => unif _) A ≤ (shortOn In).listing E X + 1 / 2 ^ 34 ∧ (shortOn In).listing I X ≤ 1 / 2 ^ 28 := by
  intro R E I
  have ch := choose_le
  refine And.intro ?_ ?_
  · intro Γ g C z A a b c X
    have v : Even Γ 9 114 := even (by decide) g
    have p : Priced Γ 9 17 114 z := priced v (by rw [v.τ]; decide +kernel) (by omega)
    obtain ⟨x, y⟩ := (idealBridges.2.1 In).1 Γ (g ▸ (Witness.sets_exist (9, 114) (by decide)).1.some) 17 114 z () p (by rw [v.τ]; omega) A _ _ _ _ _ _ a b c
    refine ⟨x.trans ?_, y.trans ?_⟩
    · simp only [add_assoc]
      exact add_le_add_right ((add_le_add_right (rest_le ⟨Nat.cast_nonneg _, nv_le v _ rfl⟩ (stuck_small _ (by decide +kernel) p.chal rfl)) _).trans
        (by norm_num)) _
    · generalize (((2 ^ 63 + 2 ^ 63).choose 2 : ℕ) : ℝ) = t at ch ⊢; push_cast; linarith
  · intro u g hb hc w f C A a b c X
    have mo : Modest 7 109 (8 * 17) (8 * 88) 9 := by decide +kernel
    obtain ⟨ok, -, -, -, -, -, hi, -⟩ := aesFacts (short_meets (In := In)) (by decide +kernel) (by decide) (Aes.Main.sets (7, 109) (by decide)) (by norm_num)
      (by omega) mo u g hb hc w
    have n := nv_aes _ (modest (short_meets (In := In)) mo u g hc).2
    obtain ⟨x, y⟩ := (idealBridges.2.1 In).2 u 2 ok (even (by decide) g).exact two_pos inferInstance f A _ _ _ _ _ _ a b c
    refine ⟨x.trans (add_le_add_right (hide_le hi) _), y.trans ?_⟩
    have n' := (Nat.cast_le (α := ℝ)).2 n
    generalize (((2 ^ 63 + 2 ^ 63).choose 2 : ℕ) : ℝ) = t at ch ⊢; push_cast at n' ⊢; linarith
/-- **The AES-sum VRF** at 4,415 bytes. -/
theorem sum_figure (x : In) (u : Setting) (g : u.G = Crt.even 7 110) (hb : u.b = 110) (hc : u.c = 8 * 17) (w : u.Wired) (f : Finite u.Lane) :
    let R := Aes.aesSum In; let C := Aes.aesSumCircuit (In := In) u.G.K; let P := R.params u C 15
    ∀ B, Asks B (2 ^ 96) (2 ^ 63) → Also B Sum.isRight (2 ^ 63) (2 ^ 96) (2 ^ 96) → ∃ m ≤ 2 ^ 99,
      ((R.frame _).user (R.aesSystem u C 15) _).pseudorandom (R.outer (beside (.random (sumLaw In)) (Cipher.ideal P))) (fun _ => unif _) B ≤
        prp (sumSetting In).world (sumSetting In).aes (sumLister In x m (R.aesLister u C 15 2 0 B)) + 1 / 2 ^ 26 := by
  intro R C P B a b
  have mo : Modest 7 110 (8 * 17) (8 * 216) 15 := by decide +kernel
  obtain ⟨ok, -, -, -, -, -, hi, -⟩ := aesFacts (sum_meets (In := In)) (by decide +kernel) (by decide) (Aes.Main.sets (7, 110) (by decide)) (by norm_num)
    (by omega) mo u g hb hc w
  have n := nv_aes _ (modest (sum_meets (In := In)) mo u g hc).2
  refine ⟨2 * 2 * (2 ^ 96 + 2 ^ 63 * Cipher.nv P), (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ n) _)).trans (by norm_num),
    (idealBridges.2.2 In x u 2 ok (even (by decide) g).exact two_pos inferInstance f B _ _ _ _ _ (2 ^ 98) a b (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).trans ?_⟩
  rw [add_assoc]; exact add_le_add_right ((add_le_add_right (hide_le hi) _).trans (by norm_num)) _
end Vrf.Symmetric.Rows.Joins
