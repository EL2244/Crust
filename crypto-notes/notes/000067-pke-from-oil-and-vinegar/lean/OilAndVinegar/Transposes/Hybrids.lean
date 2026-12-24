import OilAndVinegar.Transposes.Reduction

/-!
# The map without transposes looks random (Section 6.3)

By the reduction, the outputs of Ψ look random when its pairs `Z` are disguised ones. Those pairs look random
themselves, and completing them to samples of Ψ needs none of their secrets. So Ψ looks random on uniform inputs too.
-/

noncomputable section
namespace OilAndVinegar.Transposes
open Complexity Cryptography Matrix

-- The types here are long tuples of matrices, so their instances are large.
set_option synthInstance.maxSize 1024

variable {F : Type} [Field F] [Fintype F] [Coded F]

section Time
variable {α : Type} {e : α → Tree} {R C S T : α → Type} [∀ a, Fintype (R a)] [∀ a, Coded (R a)] [∀ a, Fintype (C a)]
  [∀ a, Coded (C a)] [∀ a, Fintype (S a)] [∀ a, Coded (S a)] [∀ a, Fintype (T a)] [∀ a, Coded (T a)]

@[ptime] theorem ptime_Ψ {key : ∀ a, Key F (S a) (T a) × Factors F (R a) (C a) (T a)}
    {x : ∀ a, Blocks F (R a) (C a) (S a) (T a)} (hC : Listed e C) (hT : Listed e T) (h : PTime e key) (hx : PTime e x) :
    PTime e fun a => Ψ (key a) (x a) := by
  polytime

@[ptime] theorem ptime_correction {left : ∀ a, Fin 4 → Matrix (S a) (R a) F} {right : ∀ a, Fin 4 → Matrix (C a) (S a) F}
    {masks : ∀ a, Factors F (R a) (C a) (T a)} {Z : ∀ a, Bool → Matrix (R a) (C a) F} (hC : Listed e C) (hS : Listed e S)
    (hT : Listed e T) (h_left : PTime e left) (h_right : PTime e right) (h_masks : PTime e masks) (hZ : PTime e Z) :
    PTime e fun a => correction (left a) (right a) (masks a) (Z a) := by
  polytime

@[ptime] theorem ptime_convert [∀ a, DecidableEq (S a)] (σ : F)
    {shared : ∀ a, Key F (R a) (S a) × Factors F (Rows (R a) (S a)) (R a ⊕ S a) (T a)}
    {sample : ∀ a, Input F (S a) (T a) × Matrix (T a) (T a) F}
    {ξ : ∀ a, Bool → Input F (R a) (S a) × Matrix (S a) (R a) F}
    (hR : Listed e R) (hS : Listed e S) (hT : Listed e T) (h_shared : PTime e shared) (h_sample : PTime e sample)
    (hξ : PTime e ξ) : PTime e fun a => convert σ (shared a) (sample a) (ξ a) := by
  have hZ : PTime e fun a w => disguise σ (shared a).1 ((sample a).1.1 w) (ξ a w) := by polytime
  have correction := ptime_correction (hR.sum hS) hS hT (ptime_leftFactor σ hR hS h_shared.fst)
    (ptime_rightFactor hR hS h_shared.fst) h_shared.snd hZ
  have rest := PTime.add (by polytime) (h_sample.fst.snd.pair h_sample.snd) correction
  exact (hZ.pair rest.fst).pair rest.snd

end Time

variable [Bits F] [Faithful F] {K R C S₁ S T L : ℕ → Type} [∀ n, Fintype (R n)] [∀ n, Coded (R n)] [∀ n, Fintype (C n)]
  [∀ n, Coded (C n)] [∀ n, Fintype (S₁ n)] [∀ n, Coded (S₁ n)] [∀ n, Fintype (S n)] [∀ n, Coded (S n)]
  [∀ n, Fintype (T n)] [∀ n, Coded (T n)] [∀ n, Finite (L n)] [∀ n, Coded (L n)] {keys : ∀ n, Law (K n)}
  {pairs : ∀ n, K n → Law (Bool → Matrix (R n) (C n) F)} {σ : F}

/-- 𝒯 is efficient, so it cannot tell pairs that look random from uniform ones. -/
theorem completed_alike (hR : Listed enc R) (hC : Listed enc C) (hS : Listed enc S) (hT : Listed enc T)
    (hL : Listed enc L) (random : LooksRandom fun n => (keys n).bind fun k => (pairs n k).iid (L n)) :
    (fun n => completed (S n) (T n) (L n) (unif _)) ≋
      fun n => (keys n).bind fun k => completed (S n) (T n) (L n) (pairs n k) :=
  (random.each_sample_shared hL (fun _ => unif _) (fun _ => unif _) (fun n => complete (S := S n) (T := T n))
    (by polytime)).symm

/-- Pairs that look random still do when uniform matrices are attached. -/
theorem padded_looksRandom (hR : Listed enc R) (hC : Listed enc C) (hS : Listed enc S) (hT : Listed enc T)
    (hL : Listed enc L) (random : LooksRandom fun n => (keys n).bind fun k => (pairs n k).iid (L n)) :
    LooksRandom fun n => (keys n).bind fun k => padded (S n) (T n) (L n) (pairs n k) :=
  random.each_sample hL (fun _ => unif _) (fun n => attach (S := S n) (T := T n)) (by polytime)
    (.of_forall fun _ _ => rfl) (.of_forall fun _ => attach_uniform)

/-- For disguised pairs, completing looks like padding: these are the outputs of the reduction on real and on uniform
samples. -/
theorem completed_alike_padded (hσ : σ * σ = 1) (hS₁ : Listed enc S₁) (hS : Listed enc S) (hT : Listed enc T)
    (hL : Listed enc L) (hard : LooksRandom fun n => (unif (Key F (S n) (T n))).bind fun κ => samples (L n) (Φ σ κ)) :
    (fun n => (unif (Key F (S₁ n) (S n))).bind fun κ₁ => completed (S n) (T n) (L n) ((disguised σ κ₁).iid Bool)) ≋
      fun n => (unif (Key F (S₁ n) (S n))).bind fun κ₁ => padded (S n) (T n) (L n) ((disguised σ κ₁).iid Bool) := by
  classical
  simp only [samples_eq_iid] at hard
  simpa only [convert_all_real hσ, convert_all_uniform] using
    hard.each_sample_shared hL (fun _ => unif _) (fun _ => unif _) (fun n => convert (S₁ := S₁ n) σ) (by ptime)

/-- **Ψ looks random on uniform inputs,** if Φ does in the formats `(S₁, S)` and `(S, T)`. -/
theorem Ψ_looksRandom (hσ : σ * σ = 1) (hS₁ : Listed enc S₁) (hS : Listed enc S) (hT : Listed enc T) (hL : Listed enc L)
    (first : LooksRandom fun n => (unif (Key F (S₁ n) (S n))).bind fun κ => samples (L n × Bool) (Φ σ κ))
    (second : LooksRandom fun n => (unif (Key F (S n) (T n))).bind fun κ => samples (L n) (Φ σ κ)) :
    LooksRandom fun n => (unif (Key F (S n) (T n) × Factors F (Rows (S₁ n) (S n)) (S₁ n ⊕ S n) (T n))).bind fun key =>
      samples (L n) (Ψ key) := by
  have pairs := disguised_looksRandom hS₁ hS hL first
  have rows := (hS₁.sum hS₁).sum (hS.sum hS)
  have columns := hS₁.sum hS
  simp only [← completed_unif]
  calc (fun n => completed (S n) (T n) (L n) (unif _))
    _ ≋ fun n => (unif (Key F (S₁ n) (S n))).bind fun κ₁ => completed (S n) (T n) (L n) ((disguised σ κ₁).iid Bool) :=
      completed_alike rows columns hS hT hL pairs
    _ ≋ fun n => (unif (Key F (S₁ n) (S n))).bind fun κ₁ => padded (S n) (T n) (L n) ((disguised σ κ₁).iid Bool) :=
      completed_alike_padded hσ hS₁ hS hT hL second
    _ ≋ fun n => unif _ := padded_looksRandom rows columns hS hT hL pairs

end OilAndVinegar.Transposes
