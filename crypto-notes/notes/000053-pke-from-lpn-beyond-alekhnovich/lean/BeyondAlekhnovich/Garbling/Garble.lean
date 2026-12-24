import BeyondAlekhnovich.Garbling.Pads
import BeyondAlekhnovich.Garbling.Circular
import BeyondAlekhnovich.Garbling.Coefficients
import BeyondAlekhnovich.Garbling.Reduction

/-!
# Garbling (Lemma 10.3)

The output of the reduction looks like `(T, T(s) + E + τ K)` with independent `T`, `s` and `E`. It also hides the bit
`τ`. For a uniform `K` this says that `T(s) + E` looks uniform.

One lemma serves for every use of garbling, because a long public list can be put into the list of a gate pad, or into
the noise of an input pad.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity Cryptography Filter Shared

instance polyCard_wires {a b : ℕ} : PolyCard fun n => Fin (n ^ a + n ^ b) :=
  .fin ((PolyBounded.id.pow a).add (PolyBounded.id.pow b))

namespace Garbling
open PadData (view)

/-- Once all the input pads are fixed, the message is an affine function of the key. -/
theorem message_affine {I κ : Type} [Fintype I] (τ : F2) (ψ : I × F2 → κ → F2) :
    ∃ f : Pairs I (Output I κ), ∀ c, message τ c (fun v => ψ (v, c v)) = combine f.1 c + f.2 := by
  classical
  refine ⟨(fun v o => o.elim 0 fun p => if v = p.1 then ψ (p.1, p.2.1) p.2.2 else 0,
    fun o => o.elim τ fun p => (p.2.1 + 1) * ψ (p.1, p.2.1) p.2.2), fun c => funext ?_⟩
  rintro (_ | ⟨v, β, i⟩)
  · simp [message, combine, Finset.sum_apply]
  · have : (c v + β + 1) * ψ (v, c v) i = (c v + β + 1) * ψ (v, β) i := by
      rw [← F2.ite_eq]
      split_ifs with h <;> simp [h]
    exact this.trans (by simp [combine, Finset.sum_apply, add_mul, add_assoc])

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module F2 (V n)] [∀ n, Bits (V n)] [∀ n, Finite (V n)]
  [hV : PolySpace V]
  {V₁ V₂ : ℕ → Type} [∀ n, AddCommGroup (V₁ n)] [∀ n, Module F2 (V₁ n)] [∀ n, AddCommGroup (V₂ n)] [∀ n, Module F2 (V₂ n)]
  {κ κ' : ℕ → Type} [∀ n, Fintype (κ n)] [∀ n, Fintype (κ' n)] {σ e : ℕ} {B : ∀ n, V₁ n →ₗ[F2] V₂ n →ₗ[F2] V n}

/-- The pads are pseudorandom, and the circuits are as in Lemma 10.2. -/
structure Sound (S : ∀ n, Parts (n ^ σ) (n ^ e) (κ n) (κ' n) (B n)) : Prop where
  input : LooksUniformGiven fun n => (S n).input.map view
  gate : LooksUniformGiven fun n => (S n).gate
  factors : ∀ᶠ n in atTop, ∀ y ∈ (S n).gate.support, ∃ ψ, y.2 = combine y.1 ψ + B n ((S n).factors y).1 ((S n).factors y).2
  ordered : ∀ n c m, ∀ g ∈ ((S n).encrypt c m).support, ReadsEarlier g
  runs : ∀ᶠ n in atTop, ∀ c m, ∀ g ∈ ((S n).encrypt c m).support, ∃ z, IsRun g c m z
  circular : ∃ dummy, ∀ f : ∀ n, Pairs (Fin (n ^ σ)) (Output (Fin (n ^ σ)) (κ n)),
    Indistinguishable (fun n => (unif (Str (n ^ σ))).bind fun c => (S n).encrypt c (combine (f n).1 c + (f n).2)) dummy

namespace Sound
variable [PolyCard κ] [PolyCard κ'] {S : ∀ n, Parts (n ^ σ) (n ^ e) (κ n) (κ' n) (B n)}

/-- **Step 3.** The list looks like `garbledList`, even to someone who knows everything that the noise depends on. -/
theorem list_indist (h : Sound S) (K : ∀ n, V n) (c : ∀ n, Str (n ^ σ))
    {g : ∀ n, AndCircuit (Fin (n ^ σ)) (n ^ e) (Output (Fin (n ^ σ)) (κ n))} (ordered : ∀ n, ReadsEarlier (g n))
    (selected : ∀ n, Fin (n ^ σ) → PadData (κ n) (V n)) (z : ∀ n, Wire (Fin (n ^ σ)) (n ^ e) → F2)
    (R : ∀ n, Fin (n ^ e) → V₁ n × V₂ n) :
    Indistinguishable (fun n => (S n).listGiven (K n) (c n) (g n) (selected n) (z n) (R n))
      fun n => garbledList (n ^ σ + n ^ e) (n ^ e) ((S n).gate.map Prod.fst) := by
  have spread := coefficients_look_uniform (I := fun n => Fin (n ^ σ)) (Γ := fun n => Fin (n ^ e))
    (input := fun n => (S n).input) (list := fun _ x => (view x).1) (out := fun _ x => (view x).2) h.input h.gate
    (fun n => fromLists (g n) (K n) (c n) fun v => view (selected n v))
    (fun n => have := hV.linear n; fromLists_affine _ _ _ _) (fun _ w => w.val)
    (fun n y => fromGates (B n) (g n) (fun w => (S n).factors (y w)) (R n - shift (g n) (fun w => (S n).factors (y w)) (z n)))
    fun n y y' w same => Finset.sum_congr rfl fun w' _ => by
      by_cases later : w.val < w'.val
      · simp only [Pi.sub_apply, shift, same w' later]
      · simp only [ordered n w' w (Nat.le_of_not_lt later), zero_smul]
  have assembled := spread.map (f := fun _ => assemble) (polySize_of_affine fun _ => assemble_affine)
  refine (Indistinguishable.of_eq fun n => ?_).trans (assembled.trans (.of_eq fun _ => map_assemble _))
  simp only [Parts.listGiven, Parts.list, Parts.garble, form_coefficient, Law.bind_map, Law.map_map]

variable [∀ n, Finite (V₁ n)] [∀ n, Finite (V₂ n)]

/-- **Step 1.** The output of the reduction does not reveal `τ`. -/
theorem hides_bit (h : Sound S) (K : ∀ n, V n) :
    Indistinguishable (fun n => (S n).experiment (K n) 0) fun n => (S n).experiment (K n) 1 := by
  have := hV.linear
  obtain ⟨dummy, circular⟩ := h.circular
  unfold Parts.experiment
  refine Indistinguishable.bind _ fun x _ => ?_
  have circuit (τ : F2) : Indistinguishable
      (fun n => (unif (Str (n ^ σ))).bind fun c => (S n).encrypt c (message τ c fun v => (x n (v, c v)).2.1)) dummy := by
    choose f hf using fun n => message_affine τ fun p => (x n p).2.1
    exact (Indistinguishable.of_eq fun n => Law.bind_congr _ fun c => congrArg _ (hf n c)).trans (circular f)
  exact ((circuit 0).trans (circuit 1).symm).bind_map (fun n => (S n).coins)
    (f := fun n g => (S n).output (K n) 0 g (fun v => x n (v, 0)) fun v => x n (v, 1))
    fun _ => polySize_of_affine fun n => (S n).output_affine _ _ _ _ _

/-- **Steps 2 and 3.** The output of the reduction looks like `(T, T(s) + E + τ K)` with independent `T`, `s` and
`E`. -/
theorem experiment_indist (h : Sound S) (K : ∀ n, V n) (τ : F2) :
    Indistinguishable (fun n => (S n).experiment (K n) τ) fun n =>
      noisy (garbledList (n ^ σ + n ^ e) (n ^ e) ((S n).gate.map Prod.fst))
        ((n ^ σ • (S n).input.map (·.2.2) + n ^ e • law fun p : V₁ n × V₂ n => B n p.1 p.2).map (· + τ • K n)) := by
  simp only [Parts.experiment_eq]
  refine Indistinguishable.trans (ν := fun n => (unif (Str (n ^ σ))).bind fun c =>
    ((S n).input.iid (Fin (n ^ σ))).bind fun selected =>
      ((S n).encrypt c (message τ c fun v => (selected v).2.1)).bind fun _ => (unif (Fin (n ^ e) → V₁ n × V₂ n)).bind fun R =>
        noisy (garbledList (n ^ σ + n ^ e) (n ^ e) ((S n).gate.map Prod.fst))
          (Law.pure (∑ v, (selected v).2.2 + ∑ w, B n (R w).1 (R w).2 + τ • K n))) ?_ (.of_eq fun n => ?_)
  · refine .bind _ fun c _ => .bind _ fun selected _ => .bind _ fun g hg => ?_
    obtain ⟨z, run⟩ := Filter.skolem.1 (h.runs.mono fun n runs => runs _ _ _ (hg n))
    exact (Indistinguishable.of_eventuallyEq ((run.and h.factors).mono fun n h => (S n).output_eq (K n) h.1 h.2)).trans
      (.bind _ fun R _ => indist_noisy_lists (h.list_indist K c (fun n => h.ordered n _ _ _ (hg n)) selected z R) _)
  · have copies (k : ℕ) (ν : Law (V n)) : k • ν = (ν.iid (Fin k)).map fun x => ∑ i, x i := by
      rw [← card_smul_law, Fintype.card_fin]
    simp only [Law.bind_const, bind_noisy]
    refine congrArg _ (Law.ext' fun φ => ?_)
    simp only [copies, Law.iid, Law.pi_map, ← law_pi_eq_pi, Law.ex_bind, Law.ex_map, Law.ex_pure, ex_add_law, ex_law]

theorem hides (h : Sound S) : Hides (fun n => garbledList (n ^ σ + n ^ e) (n ^ e) ((S n).gate.map Prod.fst))
    fun n => n ^ σ • (S n).input.map (·.2.2) + n ^ e • law fun p : V₁ n × V₂ n => B n p.1 p.2 :=
  Hides.of_shifts fun K => by
    simpa only [zero_smul, add_zero, one_smul, Law.map_id] using
      ((h.experiment_indist K 0).symm.trans (h.hides_bit K)).trans (h.experiment_indist K 1)

end Sound
end Garbling

/-- **Garbling makes the noise independent.** Suppose that there are input pads with a secret of `n ^ k` bits, and gate
pads `(G, G(ψ) + B(P, Q))` of any polynomial length, where `B` is bilinear. Then the sum of the noises of `n ^ σ` input
pads and of `n ^ (k + O(1))` values of `B` at uniform points hides a uniform secret, for an independent list. -/
theorem garbling (hard : Assumption) : ∃ σ c : ℕ, ∀ (k : ℕ) {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module F2 (V n)]
    [∀ n, Bits (V n)] [∀ n, Finite (V n)] [PolySpace V] {V₁ V₂ : ℕ → Type} [∀ n, AddCommGroup (V₁ n)] [∀ n, Module F2 (V₁ n)]
    [∀ n, Finite (V₁ n)] [∀ n, AddCommGroup (V₂ n)] [∀ n, Module F2 (V₂ n)] [∀ n, Finite (V₂ n)] {κ : ℕ → Type}
    [∀ n, Fintype (κ n)] [PolyCard κ] (B : ∀ n, V₁ n →ₗ[F2] V₂ n →ₗ[F2] V n) {noise : ∀ n, Law (V n)}
    {gate : ∀ n, Law ((κ n → V n) × V n)}, HasPad (· ^ k) noise → LooksUniformGiven gate →
    (∀ᶠ n in atTop, ∀ x ∈ (gate n).support, ∃ ψ P Q, x.2 = combine x.1 ψ + B n P Q) →
    Hides (fun n => garbledList (n ^ σ + n ^ (k + c)) (n ^ (k + c)) ((gate n).map Prod.fst))
      fun n => n ^ σ • noise n + n ^ (k + c) • law fun p : V₁ n × V₂ n => B n p.1 p.2 := by
  obtain ⟨σ, -, circuits⟩ := circular_security hard
  refine ⟨σ, σ + 3, ?_⟩
  rintro k V _ _ _ _ _ V₁ V₂ _ _ _ _ _ _ κ _ _ B noise gate ⟨input, marginal, hinput⟩ hgate form
  obtain ⟨encrypt, dummy, ordered, runs, circular⟩ := circuits (fun n => Garbling.Output (Fin (n ^ σ)) (Fin (n ^ k)))
    (· ^ (k + (σ + 3))) (PolyBounded.id.pow _) (by
      filter_upwards [eventually_ge_atTop 3] with n hn
      have pos : 0 < n ^ σ * n ^ k := by positivity
      simp only [Garbling.Output, Fintype.card_option, Fintype.card_prod, Fintype.card_fin, ZMod.card]
      calc _ ≤ n * (n * (n * (n ^ σ * n ^ k))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by nlinarith))
        _ = _ := by ring)
  obtain ⟨factors, hfactors⟩ := (Filter.skolem (P := fun n (f : (κ n → V n) × V n → V₁ n × V₂ n) =>
    ∀ y ∈ (gate n).support, ∃ ψ, y.2 = combine y.1 ψ + B n (f y).1 (f y).2)).1 (form.mono fun n form => by
      choose! ψ P Q h using form
      exact ⟨fun y => (P y, Q y), fun y hy => ⟨_, h y hy⟩⟩)
  obtain rfl := funext marginal
  exact Garbling.Sound.hides (B := B) (S := fun n => ⟨input n, gate n, factors n, encrypt n⟩)
    ⟨hinput, hgate, hfactors, ordered, runs, dummy, circular⟩

end BeyondAlekhnovich
