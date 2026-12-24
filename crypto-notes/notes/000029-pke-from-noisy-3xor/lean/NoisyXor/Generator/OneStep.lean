import NoisyXor.Generator.Die
import NoisyXor.Levels

/-! # One application: from words to words (Lemma 6.2)

The seed has a word of `h` bits at each position, that is, `h` secrets. Each output of a local map tosses its die and
yields a word. All dice are tossed in advance, for every string of true values, so that the coins do not depend on the map
or the seed. -/

noncomputable section
namespace NoisyXor
open Complexity Cryptography

variable {G : GateSet} {k h s τ : ℕ} {μ ε : ℝ} {X Y Z W I : Type}

/-- The true values of one output: its predicate, applied bit by bit to its `k` words. -/
def trueValues (P : Str k → F2) (words : Fin k → Str h) : Str h := fun t => P (words · t)

/-- The coins of one application: a mask, and a toss for each output and each string of true values. -/
abbrev StepCoins (I : Type) (h : ℕ) (W : Type) : Type := Str h × (I → Str h → W)

/-- The paper's `Γ`. -/
def applyOnce (f : LocalMap k X I) (σ : X → Str h) (coins : StepCoins I h W) (i : I) : W :=
  coins.2 i (coins.1 + trueValues (f i).2 fun j => σ ((f i).1 j))

section
variable [Fintype W] [Nonempty W] [Fintype I] (B : Bets W)

/-- A uniform mask and a sampling family. -/
def Bets.coins (μ : ℝ) (I : Type) [Fintype I] (h : ℕ) : Law (StepCoins I h W) :=
  (unif (Str h)).prod ((Law.pi fun ξ : Str h => B.die μ ξ).iid I)

/-- **Lemma 6.2(c).** Thanks to the mask, the chance of an error is the same for every map and every seed. -/
theorem Bets.applyOnce_error (f : LocalMap k X I) (σ : X → Str h) (i : I) :
    ((B.coins μ I h).pr fun coins => applyOnce f σ coins i ≠
      favoriteFace (B.die μ (coins.1 + trueValues (f i).2 fun j => σ ((f i).1 j)))) = B.error μ h := by
  rw [Bets.error, ← ex_unif_comp (law_add_right (trueValues (f i).2 fun j => σ ((f i).1 j))), Bets.coins, Law.pr_prod]
  refine Law.ex_congr _ fun mask => ?_
  simp only [applyOnce]
  generalize mask + _ = ξ
  exact (Law.pr_pi_apply (fun _ : I => Law.pi fun ξ : Str h => B.die μ ξ) i (· ξ ≠ favoriteFace (B.die μ ξ))).trans
    (Law.pr_pi_apply (fun ξ : Str h => B.die μ ξ) ξ (· ≠ favoriteFace (B.die μ ξ)))

/-- A uniform word at each position is the same as `h` uniform secrets. -/
theorem unif_words (X : Type) [Finite X] (h : ℕ) :
    unif (X → Str h) = ((unif (X → F2)).iid (Fin h)).map fun x a t => x t a := by
  rw [← unif_fun]
  exact (law_bijective (Equiv.piComm fun (_ : Fin h) (_ : X) => F2).bijective).symm

/-- **Lemma 6.2(b).** The words look uniform. -/
theorem Bets.applyOnce_looks_uniform [Bits W] [Bits X] [Faithful X] [Fintype X] {F : Law (LocalMap k X I)}
    (hard : LooksUniformGiven G (s + Fintype.card I * tableSize (((Fin k → X) × (Str k → F2)) × F2) W) ε F
      (noisyOutputs μ)) :
    LooksUniformGiven G s (h * ε) F fun f => (unif (X → Str h)).bind fun σ => (B.coins μ I h).map (applyOnce f σ) := by
  refine (LooksUniformGiven.mix (unif (Str h)) (B.tosses_look_uniform (μ := μ)
    (value := fun (o : (Fin k → X) × (Str k → F2)) (x : X → F2) => o.2 (x ∘ o.1)) hard)).congr fun f => ?_
  rw [unif_words]
  refine (Law.bind_comm ((unif (X → F2)).iid (Fin h)) (unif (Str h)) fun x mask =>
    ((Law.pi fun ξ : Str h => B.die μ ξ).iid I).map fun γ => applyOnce f (fun a t => x t a) (mask, γ)).trans ?_
  refine Law.bind_congr _ fun mask => Law.bind_congr _ fun x => ?_
  refine (Law.pi_map (fun _ : I => Law.pi fun ξ : Str h => B.die μ ξ)
    fun i γ => γ fun t => mask t + (f i).2 (x t ∘ (f i).1)).symm.trans ?_
  exact congrArg Law.pi (funext fun i => Law.pi_map_apply (fun ξ : Str h => B.die μ ξ) _)

end

/-! ## Sizes

All positions, words and numbers of outputs have at most `τ` bits. Then every map in one application has size `2 ^ O(τ)`. -/

/-- The logarithm of a bound on the sizes in one application. -/
def stepCost (k τ : ℕ) : ℕ := 4 * (k * τ + τ + 2 ^ k + 1) + 3

variable [Bits X] [Faithful X] [Fintype X] [Fintype I] [Bits Z]

theorem dice_cost (hI : Fintype.card I ≤ 2 ^ τ) (hX : len X ≤ τ) (hZ : len Z ≤ τ) :
    Fintype.card I * tableSize (((Fin k → X) × (Str k → F2)) × F2) Z ≤ 2 ^ stepCost k τ := by
  have := Nat.mul_le_mul_left k hX
  have := k.two_pow_pos
  refine (mul_le_two_pow hI (tableSize_le (a := k * τ + τ + 2 ^ k + 1) ?_ (by omega))).trans (two_pow_le ?_)
  · simp [len_prod, len_fun]; omega
  · rw [stepCost]; omega

/-- **Lemma 6.2(a).** Each output looks up `k` values, and applies any function to them and its truth table. -/
theorem hasCirc_lookups [Bits Y] [Faithful Y] [Fintype Y] (φ : I → (Str k → F2) → (Fin k → Y) → Z)
    (hI : Fintype.card I ≤ 2 ^ τ) (hX : len X ≤ τ) (hY : len Y ≤ τ) (hZ : len Z ≤ τ) :
    HasCirc (fun (p : LocalMap k X I × (X → Y)) i => φ i (p.1 i).2 fun j => p.2 ((p.1 i).1 j)) (2 ^ stepCost k τ) := by
  have each (i : I) : HasCirc (fun p : LocalMap k X I × (X → Y) => φ i (p.1 i).2 fun j => p.2 ((p.1 i).1 j))
      (tableSize ((Str k → F2) × (Fin k → Y)) Z + (0 + Fintype.card (Fin k) * (0 + 0 + tableSize X Y))) :=
    (HasCirc.table fun q : (Str k → F2) × (Fin k → Y) => φ i q.1 q.2).comp
      (f := fun p : LocalMap k X I × (X → Y) => ((p.1 i).2, fun j => p.2 ((p.1 i).1 j)))
      (.prodMk (IsProj.hasCirc (by fun_prop)) (.pi_const fun j =>
        HasCirc.lookup (T := fun p : LocalMap k X I × (X → Y) => p.2) (a := fun p => (p.1 i).1 j)
          (IsProj.hasCirc (by fun_prop)) (IsProj.hasCirc (by fun_prop))))
  refine (HasCirc.pi_const each).mono ?_
  have := Nat.mul_le_mul_left k hY
  have hk : k < 2 ^ k := Nat.lt_two_pow_self
  obtain ⟨a, ha⟩ : ∃ a, a = k * τ + τ + 2 ^ k + 1 := ⟨_, rfl⟩
  have lookup : tableSize X Y ≤ 2 ^ (2 * a + 2) := tableSize_le (by omega) (by omega)
  have table : tableSize ((Str k → F2) × (Fin k → Y)) Z ≤ 2 ^ (2 * a + 2) :=
    tableSize_le (by simp [len_prod, len_fun]; omega) (by omega)
  refine (mul_le_two_pow hI (b := k + (2 * a + 2)) ?_).trans (two_pow_le (by rw [stepCost]; omega))
  rw [Fintype.card_fin, pow_add]
  nlinarith

end NoisyXor
