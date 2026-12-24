import Vrf.Ring.Cipher.Witness.Headline
/-! # The join to an ideal permutation, read back -/
noncomputable section
namespace Vrf.Ring.QHonest.Witness
open Common Classical Vrf.Ideal Vrf.Qrom Vrf.Ring.Scheme
open Vrf.Core (work)
/-- At the code's objects, in both suites, the named tellers and all listers have the bounds of an ideal permutation. -/
theorem joined_at (s : ℕ) (u : (Code.salted s).Outputs (Code.saltedLanes s) Code.In Code.In) (q d h n : ℕ) :
    let F' := mode (W₀ := .none) (A := Option Code.In) inMap outMap
    let Both {C : Scheme (hashed asconWorld (Option Code.In) Block) KeyBits Code.In Code.In Block} (L : C.Listed) (T : C.Told) (E₀ : Env C.Z C.RZ) :=
      let E : Env _ (C.Side (BitVec 256)) := Scheme.side E₀
      (∀ A : L.Player (BitVec 256) (2 ^ 29) Prop, n ≤ 2 ^ 65 → L.Lands T A q d h n → tell C.F E (L.teller T A) = tell modeAt E (L.teller T A).toMode ∧
        tell F' E (L.teller T A).toMode ≤ √(8 * work q (max d (n + 1)) (h + 2 * n) / 2 ^ 128) + 1 / 2 ^ 60 ∧
        tell F' E (L.teller T A).toMode ≤ 2 * √(2 * (1 / 2 ^ 128) * q * d) + √(8 * (1 / 2 ^ 128) * q * (n + 1)) +
          2 * (1 / 2 ^ 128) * (h + 2 * n : ℕ) + 1 / 2 ^ 60) ∧
      ∀ B, Lists B all 1 q d h n → twin C.F E B = twin modeAt E (B.via toMode) ∧ twin F' E (B.via toMode) ≤ work q d (h + 3 * n) / 2 ^ 160
    (∀ L, Both L (Setup.told u _) (.random ((Code.salted s).called _ _ _ asconWorld u).ν)) ∧
      ∀ L, Both L ((Code.aes s _ _).told u _) (Setup.Aes.ideal u) :=
  have k := joinedIdeal _ _ _ _ u
  ⟨fun L => let r := k.1 L _ (2 ^ 29) q d h n; ⟨fun A => r.1 A le_rfl, r.2⟩, fun L => let r := k.2 _ L _ (2 ^ 29) q d h n; ⟨fun A => r.1 A le_rfl, r.2⟩⟩
theorem split_lt {q h n : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hh : h ≤ 2 ^ 120) (hn : n ≤ 2 ^ 65) (s : 2 * a + b ≤ 0.45)
    (x : 2 * (1 / 2 ^ 128) * (q : ℝ) * q < a ^ 2) (y : 8 * (1 / 2 ^ 128) * (q : ℝ) * (n + 1) < b ^ 2) :
    splitCost q q (h + 2 * n) n (1 / 2 ^ 128) + 1 / 2 ^ 60 < 1 / 2 := by
  have x := (Real.sqrt_lt' ha).2 x
  have y := (Real.sqrt_lt' hb).2 y
  have z : ((h + 2 * n : ℕ) : ℝ) ≤ 2 ^ 121 := by exact_mod_cast (by omega : h + 2 * n ≤ 2 ^ 121)
  have w : 2 * (1 / 2 ^ 128) * ((h + 2 * n : ℕ) : ℝ) ≤ 1 / 2 ^ 6 := by linarith
  unfold splitCost; linarith [show (1 / 2 ^ 6 + 1 / 2 ^ 60 : ℝ) < 0.05 by norm_num]
/-- At the code's objects, in both suites, with 2^29 members and 2^120 classical calls: the named tellers stay below 1/2 at 2^58 queries
after 2^64 requests and at 2^61 after 2^32, with as many layers as queries and the one further request of a framer. -/
theorem joined_figures (s : ℕ) (u : (Code.salted s).Outputs (Code.saltedLanes s) Code.In Code.In) (h n : ℕ) (hh : h ≤ 2 ^ 120) :
    let F' := mode (W₀ := .none) (A := Option Code.In) inMap outMap
    let Both {C : Scheme (hashed asconWorld (Option Code.In) Block) KeyBits Code.In Code.In Block} (L : C.Listed) (T : C.Told) (E₀ : Env C.Z C.RZ) :=
      let E : Env _ (C.Side (BitVec 256)) := Scheme.side E₀
      ∀ A : L.Player (BitVec 256) (2 ^ 29) Prop,
        (n ≤ 2 ^ 64 + 1 → L.Lands T A (2 ^ 58) (2 ^ 58) h n → tell F' E (L.teller T A).toMode < 1 / 2) ∧
        (n ≤ 2 ^ 32 + 1 → L.Lands T A (2 ^ 61) (2 ^ 61) h n → tell F' E (L.teller T A).toMode < 1 / 2)
    (∀ L, Both L (Setup.told u _) (.random ((Code.salted s).called _ _ _ asconWorld u).ν)) ∧
      ∀ L, Both L ((Code.aes s _ _).told u _) (Setup.Aes.ideal u) := by
  have k := joinedIdeal _ _ _ _ u
  have a (hn : n ≤ 2 ^ 64 + 1) := split_lt (q := 2 ^ 58) (n := n) (a := 1 / 40) (b := 2 / 5) (by norm_num) (by norm_num) hh (by omega) (by norm_num)
    (by norm_num) (by have : (n : ℝ) ≤ 2 ^ 64 + 1 := by exact_mod_cast hn
                      push_cast; linarith)
  have b (hn : n ≤ 2 ^ 32 + 1) := split_lt (q := 2 ^ 61) (n := n) (a := 1 / 5) (b := 1 / 100) (by norm_num) (by norm_num) hh (by omega) (by norm_num)
    (by norm_num) (by have : (n : ℝ) ≤ 2 ^ 32 + 1 := by exact_mod_cast hn
                      push_cast; linarith)
  exact ⟨fun L A => ⟨fun hn l => ((k.1 L _ _ _ _ h n).1 A le_rfl (by omega) l).2.2.trans_lt (a hn),
      fun hn l => ((k.1 L _ _ _ _ h n).1 A le_rfl (by omega) l).2.2.trans_lt (b hn)⟩,
    fun L A => ⟨fun hn l => ((k.2 _ L _ _ _ _ h n).1 A le_rfl (by omega) l).2.2.trans_lt (a hn),
      fun hn l => ((k.2 _ L _ _ _ _ h n).1 A le_rfl (by omega) l).2.2.trans_lt (b hn)⟩⟩
/-- The form that counts requests apart is within 4n/2^128 of the form in work, with no charge in the work for the two calls that a teller
makes for each request. -/
theorem split_le {t : ℝ} {q d h n : ℕ} (one : t ≤ 1) (hn : n ≤ 2 ^ 65) (s : t ≤ splitCost q d (h + 2 * n) n (1 / 2 ^ 128) + 1 / 2 ^ 60) :
    t ≤ √(8 * work q (max d (n + 1)) h / 2 ^ 128) + 1 / 2 ^ 59 := by
  set m : ℝ := max (d : ℝ) (n + 1)
  have n0 : (n : ℝ) ≤ 2 ^ 65 := by exact_mod_cast hn
  have q0 : (0 : ℝ) ≤ q := by positivity
  have h0 : (0 : ℝ) ≤ h := by positivity
  have e : √(8 * work q m h / 2 ^ 128) = √(8 / 2 ^ 128 * h) + 2 * √(8 / 2 ^ 128 * (q * m)) := by
    rw [work, show 8 * (√h + 2 * √(q * m)) ^ 2 / 2 ^ 128 = 8 / 2 ^ 128 * (√h + 2 * √(q * m)) ^ 2 by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity) h, Real.sqrt_mul (by positivity) (q * m)]
    ring
  have a : 2 * √(2 * (1 / 2 ^ 128) * q * d : ℝ) ≤ √(8 / 2 ^ 128 * (q * m)) := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * (1 / 2 ^ 128) * q * d by positivity)
    have := mul_le_mul_of_nonneg_left (le_max_left (d : ℝ) (n + 1)) q0
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  have b : √(8 * (1 / 2 ^ 128) * q * (n + 1) : ℝ) ≤ √(8 / 2 ^ 128 * (q * m)) := by
    have := mul_le_mul_of_nonneg_left (le_max_right (d : ℝ) (n + 1)) q0
    exact Real.sqrt_le_sqrt (by nlinarith)
  have r := Real.sqrt_nonneg (8 / 2 ^ 128 * (q * m) : ℝ)
  rw [e]
  rcases le_total (h : ℝ) (2 ^ 128) with w | w
  · have c : 2 * (1 / 2 ^ 128) * (h : ℝ) ≤ √(8 / 2 ^ 128 * h) := Real.le_sqrt_of_sq_le (by nlinarith)
    unfold splitCost at s; push_cast at s; linarith
  · have c : (1 : ℝ) ≤ √(8 / 2 ^ 128 * h) := Real.one_le_sqrt.2 (by linarith)
    linarith [show (0 : ℝ) ≤ 1 / 2 ^ 59 by positivity]
/-- At the code's objects, in both suites, with up to 2^29 members and 2^65 requests: the named tellers have the bound in work, where the
work counts the `h` classical calls of the attacker and the verifier, and requests as rounds alone. -/
theorem joined_work (s : ℕ) (u : (Code.salted s).Outputs (Code.saltedLanes s) Code.In Code.In) (U q d h n : ℕ) (hU : U ≤ 2 ^ 29) (hn : n ≤ 2 ^ 65) :
    let F' := mode (W₀ := .none) (A := Option Code.In) inMap outMap
    let Both {C : Scheme (hashed asconWorld (Option Code.In) Block) KeyBits Code.In Code.In Block} (L : C.Listed) (T : C.Told) (E₀ : Env C.Z C.RZ) :=
      let E : Env _ (C.Side (BitVec 256)) := Scheme.side E₀
      ∀ A : L.Player (BitVec 256) U Prop, L.Lands T A q d h n →
        tell F' E (L.teller T A).toMode ≤ √(8 * work q (max d (n + 1)) h / 2 ^ 128) + 1 / 2 ^ 59
    (∀ L, Both L (Setup.told u _) (.random ((Code.salted s).called _ _ _ asconWorld u).ν)) ∧
      ∀ L, Both L ((Code.aes s _ _).told u _) (Setup.Aes.ideal u) := by
  have k := joinedIdeal _ _ _ _ u
  have one {G : Type} {RG : G → Type} (E : Env G RG) (D : Teller (ideal .none (Option Code.In) Block) RG U KeyBits (Option Code.In) Block Prop) :
      tell (mode (W₀ := .none) (A := Option Code.In) inMap outMap) E D ≤ 1 := by
    have r : 0 ≤ tellReal (mode (W₀ := .none) (A := Option Code.In) inMap outMap) E D ∧ tellReal _ E D ≤ 1 := QIdeal.chance_mem _ _
    have s : 0 ≤ tellIdeal E D ∧ tellIdeal E D ≤ 1 := QIdeal.chance_mem _ _
    exact abs_le.2 ⟨by linarith [r.1, s.2], by linarith [r.2, s.1]⟩
  exact ⟨fun L A l => split_le (one _ _) hn ((k.1 L _ U q d h n).1 A hU hn l).2.2,
    fun L A l => split_le (one _ _) hn ((k.2 _ L _ U q d h n).1 A hU hn l).2.2⟩
/-- The same for every teller with the budget of `Lands`. -/
theorem lands_work (X G : Type) [Fintype X] (RG : G → Type) (E : Env G RG) (U q d h n v : ℕ)
    (D : Teller (hashed asconWorld (Option X) Block) RG U KeyBits (Option X) Block Prop) (tb : Quantum.Tabled E all) (hU : U ≤ 2 ^ 29)
    (hn : n ≤ 2 ^ 65) (fit : D.Fits all 1 q d (h + 2 * n) v) (off : Law.Calls (Tell.off none) D n) :
    tell (mode (W₀ := .none) (A := Option X) inMap outMap) E D.toMode ≤ √(8 * work q (max d (n + 1)) h / 2 ^ 128) + 1 / 2 ^ 59 := by
  refine split_le ?_ hn (lands_both tb hU hn fit off).2
  have r : 0 ≤ tellReal (mode (W₀ := .none) (A := Option X) inMap outMap) E D.toMode ∧ tellReal _ E D.toMode ≤ 1 := QIdeal.chance_mem _ _
  have s : 0 ≤ tellIdeal E D.toMode ∧ tellIdeal E D.toMode ≤ 1 := QIdeal.chance_mem _ _
  exact abs_le.2 ⟨by linarith [r.1, s.2], by linarith [r.2, s.1]⟩
end Vrf.Ring.QHonest.Witness
