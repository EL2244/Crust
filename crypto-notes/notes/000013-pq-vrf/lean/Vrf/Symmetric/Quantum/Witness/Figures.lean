import Vrf.Symmetric.Quantum.Main
import Vrf.Symmetric.Quantum.Witness.Fresh
import Vrf.Vole.Proof.CompleteFigures
import Vrf.Vole.Sound.Witness.Real
import Vrf.Vole.Gadget.Depths
/-! # The three forms at Ascon's sets of trees, with commitments of 136 bits -/
noncomputable section
namespace Vrf.Symmetric.Quantum.Witness
open Classical Vrf.Core Vole Qrom AsconVrf
open Common hiding right
open Nizk (rom)

/-- At most 2^64 requests, and the work 2^100 with each request as a layer, or with the reduction's hashes. -/
def Within (q d h n : ℕ) : Prop := n ≤ 2 ^ 64 ∧ work q (max d (n + 1)) (h + 1 : ℕ) ≤ 2 ^ 100 ∧ work q d (h + 1 + 2 * n + 3 : ℕ) ≤ 2 ^ 100
/-- δ is at most 2^-13 and the advantage of B at Ascon's permutation, which is at most 2^-12 at an ideal one. -/
def Level {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (δ : ℝ) (B : Calling (hashFrame In V).keyed.tested) : Prop :=
  let C := keyedOn (V := V) direct In (·.elim)
  δ ≤ 1 / 2 ^ 13 + C.telling (beside (rom (.random (law direct In)) ν) (.fixed (both Ascon.P))) (unif _) (unif _) (ordered B) ∧
    C.telling (idealWorld direct In (.random ν)) (unif _) (unif _) (ordered B) ≤ 1 / 2 ^ 12
/-- The same for each player against D within these counts. -/
def Levels {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (D : Told (Ans direct In) V) (ω : PMF D.F.PK) (η : PMF D.F.Val)
    (B : (μ : PMF Cipher.Dg) → Calling (D.outputs Cipher.Dg) → Calling (hashFrame In V).keyed.tested) : Prop :=
  ∀ μ (A : Calling (D.outputs Cipher.Dg)) q d h n, A.Meets q d h n → Within q d h n →
    Level ν ((D.simulator _ ω η).delta (Normal.world (rom (.random (law direct In)) ν) _ μ) (fun _ => μ) A.real) (B μ A)
/-- The counts admit 2^32 quantum queries in sequence, 2^64 classical ones and 2^64 requests. -/
def Counts : Prop := Within (2 ^ 32) (2 ^ 32) (2 ^ 64) (2 ^ 64)
/-- A claim at each set (τ, b): the two that are priced with hashed trees, at 4 ms and 40 ms, and nine trees with 112 bits, a set priced for AES trees. -/
def EachSet (P : Gadget → ℕ → Prop) : Prop := ∀ x ∈ [(12, 118), (9, 114), (9, 112)], ∀ Γ, Γ = Crt.even x.1 x.2 → P Γ x.2
/-- The sizes of the three forms, with counters that pass below 2^(b − 64)/9. -/
abbrev sizesAt (b : ℕ) : Sizes := { sizes with num := 2 ^ (b - 64) / 9 }
abbrev sentAt (b : ℕ) : Sizes := { sent with num := 2 ^ (b - 64) / 9 }
abbrev RecordAt (Γ : Gadget) := Script (S := (lean In Γ 136 sizes (.keyed () 0) 0).S) (AsconVrf.rel In Γ.K) (St In × Unit)
abbrev longAt (Γ : Gadget) (b : ℕ) [Fintype (St In)] [Fintype (RecordAt Γ)] : Sizes :=
  { Salt := St In × Unit, D := RecordAt Γ, Sent := Unit, Key := Bits (Fin 256), counters := 2 ^ 32, num := 2 ^ (b - 64) / 9, den := 2 ^ 64,
    covers := false, binds := false, neSalt := ⟨⟨0, 0, 0, 0, 0, ()⟩, ()⟩,
    neD := ⟨(⟨0, 0, 0, 0, 0, ()⟩, (⟨0, 0, 0, 0, 0, ()⟩, ()), 0, ()), none, fun _ => none, none⟩ }
/-- **Digests,** with a hashed salt and a key of 256 bits for the coins. -/
def DigestsAt : Prop := EachSet fun Γ b => let L := AsconVrf.form In Γ 136 (sizesAt b) (.keyed () 0) .hashed
  let D := withKey In Γ 136 (sizesAt b) (.keyed () 0) .hashed (digests (S := L.S) L.R L.X) id rfl
  Levels Pt.law D (unif _) (unif _) (passed D)
/-- **Runs,** where the salt is the statement. Statements and transcripts are finitely many. -/
def RunsAt : Prop := EachSet fun Γ b => Finite (St In) ∧ Finite (RecordAt Γ) ∧ ∀ [Fintype (St In)] [Fintype (RecordAt Γ)],
  let L := AsconVrf.form In Γ 136 (longAt Γ b) (.keyed () 0) (.direct (.refl _))
  let D := withKey In Γ 136 (longAt Γ b) (.keyed () 0) (.direct (.refl _)) (running (S := L.S) L.R L.X (.refl _)) id rfl
  Levels Pt.law D (unif _) (unif _) (passed D)
/-- **Named hashes,** with fresh coins and 256 sent bits. -/
def NamedAt : Prop := EachSet fun Γ b => let N := named In Γ 136 (sentAt b) .fresh
  ∀ μ (A : Calling (N.outputs Cipher.Dg)) q d h n, A.Meets q d h n → Within q d h n →
    Level Pt.law ((N.simulator _ (unif _) (unif _)).delta (Normal.world (hashWorld In Γ 136 (sentAt b)) _ μ) (fun _ => μ) A.real)
      (passedNamed In Γ 136 (sentAt b) .fresh μ A)

theorem counts : Counts := by
  have r {x a : ℝ} (ha : 0 ≤ a) (h : x ≤ a ^ 2) : √x ≤ a := Real.sqrt_le_iff.2 ⟨ha, h⟩
  have w {q d c : ℝ} (a : q * d ≤ (2 ^ 48 + 1) ^ 2) (b : c ≤ (2 ^ 33) ^ 2) : work q d c ≤ 2 ^ 100 :=
    (pow_le_pow_left₀ (by positivity) (add_le_add (r (by positivity) b) (mul_le_mul_of_nonneg_left (r (by positivity) a) zero_le_two)) 2).trans (by norm_num)
  exact ⟨le_rfl, w (by norm_num) (by norm_num), w (by norm_num) (by norm_num)⟩
theorem root {x : ℝ} (k : ℕ) (h : x ≤ (1 / 2 ^ k) ^ 2) : √x ≤ 1 / 2 ^ k := Real.sqrt_le_iff.2 ⟨by positivity, h⟩
section
variable {q d h n : ℕ} (w : Within q d h n)
include w
theorem Within.work {c : ℝ} (hc : c ≤ h + 2 * n + 4) : work q d c ≤ 2 ^ 100 :=
  le_trans (by unfold Core.work; push_cast; gcongr; linarith) w.2.2
theorem Within.few : (n : ℝ) ≤ 2 ^ 64 := by exact_mod_cast w.1
theorem Within.level {Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {δ ε : ℝ} {B₀ B h'} (hh : h' ≤ h + 1) (l : Lands ν B₀ B q d h' n)
    (a : δ ≤ ε + 1 / 2 ^ 128 + (hashFrame In V).keyed.telling (rom (.random (law direct In)) ν) (unif _) (unif _) B₀ + √(Core.work q d h / 2 ^ 320))
    (e : ε ≤ 1 / 2 ^ 14 + 1 / 2 ^ 15) : Level ν δ B := by
  have h' : (h' : ℝ) ≤ h + 1 := by exact_mod_cast hh
  have s := root 78 (x := Core.work q d h / 2 ^ 320) ((div_le_div₀ (by positivity) (w.work (by linarith [n.cast_nonneg (α := ℝ)])) (by positivity)
    (pow_le_pow_right₀ one_le_two (by omega : 256 ≤ 320))).trans (by norm_num))
  generalize √(Core.work q d h / 2 ^ 320) = x at s a
  refine ⟨l.1 ▸ a.trans (by norm_num at s e ⊢; linarith), (l.2.2.2 (2 ^ 100) w.1 (le_trans ?_ w.2.1) (w.work (by push_cast; linarith)) (by norm_num)).trans ?_⟩
  · unfold Core.work; push_cast; gcongr
  · have : √(8.07 * (2 : ℝ) ^ 100 / 2 ^ 128) ≤ 3 / 2 ^ 14 := Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
    norm_num at this ⊢; linarith
end
theorem stuck_le (z : Sizes) (h₁ : z.counters = 2 ^ 32) (h₂ : z.num = 2 ^ 48 / 9) (h₃ : z.den = 2 ^ 64) (C dg n₀ sa co) :
    (leanFaker (Crt.even 9 112) (Head := Fin 128) (Tail := Fin 712) (Pad := Empty) (Com := Bits (Fin 136)) (dm := 8) (ln := 4)
      (R := AsconVrf.rel In _) z C dg n₀ sa co).stuck ≤ 1 / 2 ^ 200 := by
  have := leanFigure (Crt.even 9 112) { z with D := Bits (Fin 256), finD := inferInstance, neD := inferInstance } 112 9 0 (by omega) (by omega) (by omega) le_rfl
    (Crt.exact_sets (9, 112) (by decide)).2.2.1 h₁ h₂ h₃ (Real.card_bits 256)
  rw [stall, min_eq_left (Nat.succ_le_of_lt Fintype.card_pos), Nat.cast_succ, Nat.cast_zero, zero_add, one_mul] at this
  refine ((hashedStuck ..).trans_le (by exact this)).trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega)))
/-- What the figures use of a set. -/
structure Fit (Γ : Gadget) (b : ℕ) : Prop where
  (exact : Γ.Exact) (chal : Nat.card Γ.Chal = 2 ^ b) (trees : 9 ≤ Γ.τ) (turns : ∑ i, (Γ.n i + 1) ≤ 128) (lo : 109 ≤ b) (hi : b ≤ 128)
theorem eachSet {P : Gadget → ℕ → Prop} (h : ∀ Γ b, Fit Γ b → P Γ b) : EachSet P := fun x hx Γ e => by
  have k : 7 * x.1 ≤ x.2 ∧ x.2 ≤ 22 * x.1 ∧ 109 ≤ x.2 ∧ x.2 ≤ 128 ∧ 9 ≤ x.1 ∧ ∑ i, ((Crt.even x.1 x.2).n i + 1) ≤ 128 := by
    clear * - hx; revert x; decide +kernel
  obtain ⟨a, b, c, d, f, g⟩ := k
  have := Crt.depths.2 _ _ a b (by omega) d
  exact e ▸ h _ _ ⟨this.1, this.2, f, g, c, d⟩
theorem Fit.stuck {Γ b} (v : Fit Γ b) (z : Sizes) (h₁ : z.counters = 2 ^ 32) (h₂ : z.num = 2 ^ (b - 64) / 9) (h₃ : z.den = 2 ^ 64) (C dg n₀ sa co) :
    (leanFaker Γ (Head := Fin 128) (Tail := Fin 712) (Pad := Empty) (Com := Bits (Fin 136)) (dm := 8) (ln := 4)
      (R := AsconVrf.rel In _) z C dg n₀ sa co).stuck ≤ 1 / 2 ^ 200 := by
  have := leanFigure Γ { z with D := Bits (Fin 256), finD := inferInstance, neD := inferInstance } b 9 0 v.lo v.hi (by omega) le_rfl
    v.chal h₁ h₂ h₃ (Real.card_bits 256)
  rw [stall, min_eq_left (Nat.succ_le_of_lt Fintype.card_pos), Nat.cast_succ, Nat.cast_zero, zero_add, one_mul] at this
  refine ((hashedStuck ..).trans_le (by exact this)).trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega)))
theorem finite_at (Γ z co sa) : let L := AsconVrf.form In Γ 136 z co sa; Finite (Pt (S := L.S) L.R L.X) := by
  intro L
  exact @finite_pt L.S L.R L.X finite_st _ _ _ (inferInstanceAs (Finite Unit)) (inferInstanceAs (Finite Unit)) _ _ _ _
theorem finite_record (Γ) : Finite (RecordAt Γ) := by
  let L := lean In Γ 136 sizes (.keyed () 0) 0
  have : Finite L.R.St := finite_st
  have : Finite L.R.M0 := inferInstanceAs (Finite Unit)
  have : Finite L.R.Msg := inferInstanceAs (Finite Unit)
  have := finite_st
  have : Finite L.S.First := inferInstance
  have : Finite ((Fin L.S.ln → L.S.K) × (Fin L.S.ln → L.S.K) × L.R.Msg) := inferInstance
  have : Finite ((Fin L.S.dm → L.S.K) × L.S.K) := inferInstance
  exact @Finite.instProd _ _ inferInstance (@Finite.instProd _ _ inferInstance inferInstance)
theorem stuck_nonneg {S R Z V} {O : Ops (S := S) R Z V} (F : Faker O) : 0 ≤ F.stuck := ENNReal.toReal_nonneg
theorem salted_le {M η β l t W n m : ℝ} (hM : M = 2 ^ 256) (hη : η ≤ 1 / 2 ^ 252) (hβ : β ≤ 1 / 2 ^ 290) (hl : l ≤ 1 / 2 ^ 256) (t0 : 0 ≤ t) (ht : t ≤ 1 / 2 ^ 200)
    (W0 : 0 ≤ W) (hW : W ≤ 2 ^ 100) (n0 : 0 ≤ n) (hn : n ≤ 2 ^ 64) (hm : m ≤ 1 / 2 ^ 54) :
    salted (2 ^ 128) η β l t W n m + chained 3 M W n ≤ 1 / 2 ^ 14 + 1 / 2 ^ 15 := by
  have a := root 14 (x := W / 2 ^ 128) ((div_le_div_of_nonneg_right hW (by positivity)).trans (by norm_num))
  have b := root 76 (x := W * η) ((mul_le_mul_of_nonneg_left hη W0).trans ((mul_le_mul_of_nonneg_right hW (by positivity)).trans (by norm_num)))
  have c := root 78 (x := W * l) ((mul_le_mul_of_nonneg_left hl W0).trans ((mul_le_mul_of_nonneg_right hW (by positivity)).trans (by norm_num)))
  have d := root 46 (x := W * n / 2 ^ 256) ((div_le_div_of_nonneg_right (mul_le_mul hW hn n0 (by positivity)) (by positivity)).trans (by norm_num))
  have e : n * t ≤ 2 ^ 64 * (1 / 2 ^ 200) := mul_le_mul hn ht t0 (by positivity)
  have f : n ^ 2 ≤ (2 ^ 64) ^ 2 := pow_le_pow_left₀ n0 hn 2
  have g : β ≤ 1 / 2 ^ 200 := hβ.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega)))
  rw [salted, chained, hM]
  norm_num at a b c d e f g hm ⊢; linarith
theorem running_le {M t W n : ℝ} {τ : ℕ} (hτ : 9 ≤ τ) (hM : M = 2 ^ 256) (t0 : 0 ≤ t) (ht : t ≤ 1 / 2 ^ 200) (W0 : 0 ≤ W) (hW : W ≤ 2 ^ 100) (hn : n ≤ 2 ^ 64) :
    √(W * (max (1 / 2 ^ 128) (1 / (2 ^ 136) ^ τ) + t)) + 2 * (n * t + (0 + 0)) + √(W * (1 / M)) ≤ 1 / 2 ^ 14 + 1 / 2 ^ 15 := by
  rw [hM, max_eq_left (one_div_le_one_div_of_le (by positivity) (by rw [← pow_mul]; exact pow_le_pow_right₀ one_le_two (by omega)))]
  have a : √(W * (1 / 2 ^ 128 + t)) ≤ 5 / 2 ^ 16 := Real.sqrt_le_iff.2 ⟨by positivity,
    (mul_le_mul hW (add_le_add le_rfl ht) (by positivity) (by positivity)).trans (by norm_num)⟩
  have c := root 78 (x := W * (1 / 2 ^ 256)) ((mul_le_mul_of_nonneg_right hW (by positivity)).trans (by norm_num))
  have e : n * t ≤ 2 ^ 64 * (1 / 2 ^ 200) := mul_le_mul hn ht t0 (by positivity)
  norm_num at a c e ⊢; linarith
theorem card_bits : (Fintype.card (Bits (Fin 256)) : ℝ) = 2 ^ 256 := by rw [Real.card_bits]; norm_num
theorem square_le {W : ℝ} (W0 : 0 ≤ W) (hW : W ≤ 2 ^ 100) : W ^ 2 / 2 ^ 256 ≤ 1 / 2 ^ 56 :=
  (div_le_div_of_nonneg_right (pow_le_pow_left₀ W0 hW 2) (by positivity)).trans (by norm_num)
theorem digestsAt : DigestsAt := eachSet fun Γ b v => by
  intro L D μ A q d h n m w
  have i := (Main.idealGame In Γ 136 (sizesAt b) (.keyed () 0) .hashed (digests (S := L.S) L.R L.X) id rfl _ μ q d h n).1 A m
  have s := leanSizes L (Fintype.card_fin _) v.trees v.turns (Real.card_bits 256)
  have n0 := n.cast_nonneg (α := ℝ)
  refine w.level h.le_succ i.2 (Main.digests In Γ 136 (sizesAt b) (.keyed () 0) .hashed v.exact (finite_at ..) trivial rfl (by omega) 128 _ μ _ q d h n i.1).2 ?_
  refine salted_le card_bits s.1 s.2 (le_of_eq (congrArg (1 / ·) card_bits)) (stuck_nonneg _) (v.stuck (sizesAt b) rfl rfl rfl ..) (sq_nonneg _)
    (w.work (c := h) (by linarith)) n0 w.few ?_
  show 0 + _ / (Fintype.card (Bits (Fin 256)) : ℝ) ≤ _
  rw [card_bits, zero_add]
  exact (square_le (sq_nonneg _) (w.work (by linarith))).trans (by norm_num)
theorem namedAt : NamedAt := eachSet fun Γ b v => by
  intro N μ A q d h n m w
  let L := lean In Γ 136 (sentAt b) .fresh 0
  have i := (Main.named In Γ 136 (sentAt b) .fresh trivial).2.2
  have s := leanSizes L (Fintype.card_fin _) v.trees v.turns (Real.card_bits 256)
  have n0 := n.cast_nonneg (α := ℝ)
  refine w.level le_rfl (i.1 μ A q d h n m) (i.2.2 rfl v.exact (finite_at Γ (sentAt b) .fresh .hashed) rfl (by omega) 128 μ A q d h n m) ?_
  refine salted_le card_bits s.1 s.2 (by positivity) (stuck_nonneg _) (v.stuck (sentAt b) rfl rfl rfl ..) (sq_nonneg _)
    (w.work (c := h) (by linarith)) n0 w.few ?_
  show _ / (Fintype.card (Bits (Fin 256)) : ℝ) + _ / (Fintype.card (Bits (Fin 256)) : ℝ) ≤ _
  have := square_le (W := work q d (h + n + 1)) (sq_nonneg _) (w.work (c := h + n + 1) (by linarith))
  have f : (n : ℝ) ^ 2 ≤ (2 ^ 64) ^ 2 := pow_le_pow_left₀ n0 w.few 2
  rw [card_bits]; norm_num at this f ⊢; linarith
theorem runsAt : RunsAt := eachSet fun Γ b v => ⟨finite_st, finite_record Γ, by
  intro _ _ L D μ A q d h n m w
  have i := (Main.idealGame In Γ 136 (longAt Γ b) (.keyed () 0) (.direct (.refl _)) (running (S := L.S) L.R L.X (.refl _)) id rfl _ μ q d h n).1 A m
  have n0 := n.cast_nonneg (α := ℝ)
  refine w.level h.le_succ i.2 (Main.runs In Γ 136 (longAt Γ b) (.keyed () 0) (.direct (.refl _)) v.exact (finite_at ..) trivial rfl (.refl _) _ μ _ q d h n i.1).2 ?_
  exact running_le v.trees card_bits (stuck_nonneg _) (v.stuck (longAt Γ b) rfl rfl rfl ..) (sq_nonneg _) (w.work (c := h) (by linarith)) w.few⟩
end Vrf.Symmetric.Quantum.Witness
