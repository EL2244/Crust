import NearLinearGoldreich.Conditions
import NearLinearGoldreich.Walk.Notions
import Foundations.Prob.Shared

/-! # A generator on a grid (Lemma 9.4(a) and (b))

An address is a point of an h-dimensional grid. Parities run along every line of the grid, each line with its own secrets, and
the entry at a point is a coin that has been tilted toward the h parities there. The entries look uniform, and yet they are
nearly always `Dec` of these parities. -/
open scoped Classical

noncomputable section
set_option synthInstance.maxSize 1024
namespace NearLinearGoldreich.Rounds
open Finset Function Pke

/-- Independent copies of a string that is hidden by noise may be laid out in any way. -/
theorem hidden_copies {Pub Secret ι I I' : Type} [Finite Pub] [Nonempty Pub] [Bits Pub] [Finite Secret] [Nonempty Secret] [Fintype ι]
    [Finite I] [Finite I'] {Λ : Pub → Secret → I → F2} {b ε : ℝ} {S S' t : ℕ} (hidden : HiddenByNoise b S ε Λ)
    (circuit : ∀ σ i, HasCirc (Λ · σ i) t) {place : I' → ι × I} (distinct : Injective place) (size : S' + (2 * S' + 1) * (t + 1) ≤ S) :
    HiddenByNoise b S' (Fintype.card ι * ε) fun p (σ : ι → Secret) i => Λ p (σ (place i).1) (place i).2 := by
  intro Coin _ _ e rate
  have pick (T : Type) [Finite T] [Nonempty T] : (law fun (y : ι → I → T) i => y (place i).1 (place i).2) = unif _ :=
    (law_equiv (Equiv.curry ι I T).symm fun y i => y (place i)).trans (law_restrict distinct)
  have coins : (law fun ω : Pub × (ι → Secret × (I → Coin)) =>
      (ω.1, fun k => (ω.2 k).1, fun i => (ω.2 (place i).1).2 (place i).2)) = unif _ :=
    law_pair_unif (Y := fun _ (ω : ι → Secret × (I → Coin)) => (fun k => (ω k).1, fun i => (ω (place i).1).2 (place i).2)) law_id fun _ =>
      (law_equiv (Equiv.arrowProdEquivProdArrow ι (fun _ => Secret) fun _ => I → Coin)
        fun ω => (ω.1, fun i => ω.2 (place i).1 (place i).2)).trans (law_pair_unif law_id fun _ => pick Coin)
  have copies := Pseudorandom.shared (ι := ι) (P := fun p (k : Secret × (I → Coin)) i => Λ p k.1 i + e (k.2 i)) (hidden Coin e rate)
    (fun k => .pi fun i => (HasCirc.op (· + ·) (circuit k.1 i) (IsProj.hasCirc (s := 0) (IsProj.const (e (k.2 i))))).localCirc) size
  unfold Pseudorandom
  rw [← law_comp coins]
  exact copies.map_proj (f := fun v => (v.1, fun i => v.2 (place i).1 (place i).2)) (by fun_prop) (law_pair_unif law_id fun _ => pick F2)

/-- An address of h parts, with m bits each. -/
abbrev Grid (h m : ℕ) : Type := Fin h → V m

variable {b : ℝ} {q h m v K : ℕ} (W : Walk b q h)

/-- The parities on the h lines through α. The line in the direction t is named by α with its part t erased. -/
def alongLines (p : Wiring m v K) (σ : Fin h → Grid h m → Secrets v K) (α : Grid h m) : V h :=
  fun t => parity (σ t (update α t 0)) p (α t)

/-- Secrets for all lines, and a coin for each point. -/
abbrev GridCoins (m v K : ℕ) : Type := (Fin h → Grid h m → Secrets v K) × (Grid h m → W.Coin)

/-- One row of the paper's matrix θ. -/
def generator (p : Wiring m v K) (s : GridCoins W m v K) (α : Grid h m) : F2 := W.toss (alongLines p s.1 α) (s.2 α)

theorem law_alongLines [NeZero K] (p : Wiring m v K) (α : Grid h m) : law (alongLines p · α) = unif (V h) :=
  law_of_surjective (AddMonoidHom.mk' (alongLines p · α) fun _ _ => funext fun _ => by simp [alongLines, parity, sum_add_distrib])
    fun w => ⟨fun t _ a _ => if a = 0 then w t else 0, funext fun t => show (∑ a : Fin K, if a = 0 then w t else 0) = _ by simp⟩

/-- **Lemma 9.4(b).** Errors are rare, for every wiring. -/
theorem generator_errs [NeZero K] (p : Wiring m v K) (α : Grid h m) :
    ((unif (GridCoins W m v K)).pr fun s => generator W p s α ≠ W.Dec (alongLines p s.1 α)) ≤ 1 / 2 ^ q := by
  have settles := W.settles
  rwa [← law_pair_unif (law_alongLines p α) fun _ => law_apply (K := fun _ : Grid h m => W.Coin) α] at settles

theorem hasCirc_parity (σ : Secrets v K) (α : V m) : HasCirc (fun p : Wiring m v K => parity σ p α) (K * (2 ^ v * (v + 2) + 1)) := by
  simpa [parity] using HasCirc.sum univ (f := fun a (p : Wiring m v K) => σ a (p a α)) fun a _ =>
    (HasCirc.table (σ a)).comp_proj (f := fun p : Wiring m v K => p a α) (by fun_prop)

/-- **Lemma 9.4(a).** With one wiring, and independent coins for every row, the matrix is pseudorandom. The loss is a power of any
number Z that bounds all the sizes. -/
theorem generator_pseudorandom {R : Type} [Fintype R] {S S' Z : ℕ} {ε : ℝ} (hard : ParitiesHard m v K b S ε) (hε : 0 ≤ ε) (large : 64 ≤ Z)
    (points : Fintype.card (Grid h m) ≤ Z) (rows : Fintype.card R ≤ Z) (hh : h ≤ Z) (hK : K ≤ Z) (hv : 2 ^ v ≤ Z)
    (size : Z ^ 15 * (S' + 1) ≤ S) :
    Pseudorandom S' ((Z ^ 3 : ℕ) * ε) fun ω : Wiring m v K × (R → GridCoins W m v K) =>
      (ω.1, fun x : Grid h m × R => generator W ω.1 (ω.2 x.2) x.1) := by
  have : v ≤ Z := v.lt_two_pow_self.le.trans hv
  have entries : Fintype.card (Grid h m × R) ≤ Z ^ 2 := by rw [Fintype.card_prod, sq]; exact Nat.mul_le_mul points rows
  have circuit (σ : Secrets v K) (α : V m) : HasCirc (fun p : Wiring m v K => parity σ p α) (Z ^ 4) :=
    (hasCirc_parity σ α).mono (by monomial_bound large)
  have distinct (t : Fin h) : Injective fun x : Grid h m × R => ((update x.1 t 0, x.2), x.1 t) := fun x y same => by
    simp only [Prod.mk.injEq] at same
    refine Prod.ext ?_ same.1.2
    simpa using congrArg₂ (update · t ·) same.1.1 same.2
  have lines (t : Fin h) := hidden_copies (Λ := fun p σ => parity σ p) (S' := S' + Z ^ 7 + Z ^ 10) hard circuit (distinct t)
    (le_trans (by monomial_bound large) size)
  have tosses := W.hides (S' := S') (S₁ := Z ^ 6) (Pub := Wiring m v K) (Secret := Grid h m × R → Secrets v K) (I := Grid h m × R)
    (fun t p σ x => parity (σ (update x.1 t 0, x.2)) p (x.1 t))
    (fun t σ => (HasCirc.pi_const fun x : Grid h m × R => circuit (σ (update x.1 t 0, x.2)) (x.1 t)).mono (by monomial_bound large)) lines
    (Nat.add_le_add (Nat.add_le_add_left (by monomial_bound large) _) (by monomial_bound large))
  let byRow : Wiring m v K × (R → GridCoins W m v K) ≃ Wiring m v K × (Fin h → Grid h m × R → Secrets v K) × (Grid h m × R → W.Coin) :=
    ⟨fun ω => (ω.1, fun t x => (ω.2 x.2).1 t x.1, fun x => (ω.2 x.2).2 x.1),
      fun ω => (ω.1, fun r => (fun t α => ω.2.1 t (α, r), fun α => ω.2.2 (α, r))), fun _ => rfl, fun _ => rfl⟩
  have regrouped := tosses.comp_key (law_bijective byRow.bijective)
  simp only [byRow, Equiv.coe_fn_mk] at regrouped
  unfold generator alongLines
  refine regrouped.mono le_rfl ?_
  rw [← mul_assoc, ← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by monomial_bound large)) hε

end NearLinearGoldreich.Rounds
