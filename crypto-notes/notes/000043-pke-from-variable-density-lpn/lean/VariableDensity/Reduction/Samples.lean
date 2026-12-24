import Shared.Complexity.Math.Counting
import Shared.Cryptography.Indist
import Shared.Cryptography.Noise.Rates
import Shared.Probability.Part

/-!
# Noisy samples, and procedures that use them

The function `F`, its masks and LPN are all families of functions whose noisy samples look uniform. The reduction passes from
one such family to the next. This file has the general rules for doing so.
-/

noncomputable section
namespace VariableDensity
open Complexity Cryptography Finset

variable {K K' X X' Z W Ω ι ι' : Type} {S S' c : ℕ} {ε ε' : ℝ} {χ χ' : Law F2}

/-! ## Procedures -/

section
variable [Bits Z] [Bits W]

/-- `P μ` is the output of a random circuit with `c` gates on `c` independent samples from `μ`. The circuit may be drawn from
any distribution, which must not depend on `μ`. -/
def FromSamples (P : Law Z → Law W) (c : ℕ) : Prop :=
  ∃ circuit : Law {φ : (Fin c → Z) → W // HasCirc φ c}, ∀ μ, P μ = circuit.bind fun φ => (μ.iid (Fin c)).map φ.1

namespace FromSamples

/-- The samples may be indexed by any small set. -/
theorem intro [Fintype ι] {P : Law Z → Law W} (coins : Law Ω) (φ : Ω → (ι → Z) → W) (few : Fintype.card ι ≤ c)
    (small : ∀ ω, HasCirc (φ ω) c) (eq : ∀ μ, P μ = coins.bind fun ω => (μ.iid ι).map (φ ω)) : FromSamples P c := by
  obtain ⟨place⟩ : Nonempty (ι ↪ Fin c) := Function.Embedding.nonempty_of_card_le (by simpa using few)
  refine ⟨coins.map fun ω => ⟨fun z => φ ω fun i => z (place i), (small ω).comp_proj (by fun_prop)⟩, fun μ => ?_⟩
  rw [eq, Law.iid, ← Law.pi_map_comp (fun _ : Fin c => μ) place.injective]
  rfl

theorem of_circuit [Fintype ι] {φ : (ι → Z) → W} (few : Fintype.card ι ≤ c) (small : HasCirc φ c) :
    FromSamples (fun μ => (μ.iid ι).map φ) c :=
  intro (.pure ()) (fun _ => φ) few (fun _ => small) fun _ => rfl

/-- A procedure may begin with random choices of its own. -/
theorem coins (ρ : Law Ω) {P : Ω → Law Z → Law W} (h : ∀ ω, FromSamples (P ω) c) :
    FromSamples (fun μ => ρ.bind fun ω => P ω μ) c := by
  choose circuit eq using h
  exact ⟨ρ.bind circuit, fun μ => ρ.bind_congr fun ω => eq ω μ⟩

/-- Independent procedures use separate samples. -/
theorem pi [Fintype ι] {P : ι → Law Z → Law W} (h : ∀ i, FromSamples (P i) c) :
    FromSamples (fun μ => Law.pi fun i => P i μ) (Fintype.card ι * c) := by
  choose circuit eq using h
  refine intro (ι := ι × Fin c) (Law.pi circuit) (fun φ z i => (φ i).1 fun j => z (i, j)) (by simp)
    (fun φ => .pi_const fun i => (φ i).2.comp_proj (by fun_prop)) fun μ => ?_
  simp only [eq, Law.pi_bind, Law.pi_map, Law.iid, Law.pi_uncurry, Law.map_map]

end FromSamples
end

/-! ## Noise

A noise bit is drawn from a law `χ`, and its rate is `χ.mass 1`. -/

/-- The sum of `u` independent noise bits. -/
def noiseSum (χ : Law F2) (u : ℕ) : Law F2 := (χ.iid (Fin u)).map fun e => ∑ i, e i

theorem noiseSum_rate (χ : Law F2) (u : ℕ) : (noiseSum χ u).mass 1 ≤ u * χ.mass 1 :=
  calc _ ≤ (χ.iid (Fin u)).pr fun e => ∃ i, e i = 1 := (χ.iid (Fin u)).pr_mono fun e (odd : ∑ i, e i = 1) =>
        (exists_ne_zero_of_sum_ne_zero (ne_zero_of_eq_one odd)).imp fun _ h => F2.eq_one_of_ne_zero h.2
    _ ≤ Fintype.card (Fin u) * χ.mass 1 :=
        Law.pr_exists_le_card_mul_const _ fun i => (Law.pr_pi_apply (fun _ => χ) i (· = 1)).le
    _ = _ := by rw [Fintype.card_fin]

theorem iid_map_sum [Finite ι] (χ : Law F2) (T : Finset ι) : ((χ.iid ι).map fun e => ∑ i ∈ T, e i) = noiseSum χ #T := by
  rw [noiseSum, Law.iid, Law.iid,
    ← Law.pi_map_comp (fun _ : ι => χ) (Subtype.val_injective.comp T.equivFin.symm.injective), Law.map_map]
  exact Law.map_congr _ fun e => (sum_coe_sort T e).symm.trans (Equiv.sum_comp T.equivFin.symm fun i => e i).symm

/-- Some of a list of independent bits may be drawn separately. They are the bits `i` with `p i`, and `number` numbers
them. -/
theorem pi_ite [Finite ι] [Finite ι'] (p : ι → Prop) [DecidablePred p] (number : ι → ι') (place : ι' → ι)
    (number_place : ∀ j, number (place j) = j) (place_number : ∀ i, p i → place (number i) = i) (χ : Law F2)
    (μ : ι → Law F2) : (Law.pi fun i => if p i then χ else μ i) =
      (χ.iid ι').bind fun e => (Law.pi μ).map fun z i => if p i then e (number i) else z i :=
  calc _ = Law.pi fun i => χ.bind fun e => (μ i).map fun z => if p i then e else z :=
        congrArg Law.pi (funext fun i => by split_ifs <;> simp)
    _ = _ := by
      rw [Law.iid, ← Law.pi_map_comp (fun _ : ι => χ) (Function.LeftInverse.injective number_place)]
      simp only [Law.pi_bind, Law.pi_map, Law.map_bind]
      exact Law.bind_congr _ fun e => Law.map_congr _ fun z => funext fun i => by
        split_ifs with h
        exacts [by rw [place_number i h], rfl]

/-! ## Noisy samples -/

variable [Finite X] [Nonempty X] [Finite X'] [Nonempty X']

/-- A uniform input `x` with the label `f x + e`, for a fresh noise bit `e`. -/
def sample (f : X → F2) (χ : Law F2) : Law (X × F2) := (unif X).bind fun x => χ.map fun e => (x, f x + e)

/-- With uniform noise, the label is a fresh uniform bit. -/
theorem sample_unif (f : X → F2) : sample f (unif F2) = unif _ := by
  rw [unif_prod]
  exact (unif X).bind_congr fun x => law_comp (law_add_left (f x)) (x, ·)

theorem sample_iid (f : X → F2) (χ : Law F2) (ι : Type) [Finite ι] :
    (sample f χ).iid ι = (unif (ι → X)).bind fun x => (χ.iid ι).map fun e i => (x i, f (x i) + e i) := by
  simp only [sample, unif_fun, Law.iid, Law.pi_bind, Law.pi_map]

variable [Bits X] [Bits X']

/-- For one key drawn from `keys`, circuits of size `S` distinguish up to `S` samples of `f`, with noise drawn from `χ`, from
uniform pairs with advantage at most `ε`. -/
def LooksRandom (keys : Law K) (f : K → X → F2) (χ : Law F2) (S : ℕ) (ε : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι], Fintype.card ι ≤ S → (keys.bind fun k => (sample (f k) χ).iid ι) ≈[S, ε] (unif _).iid ι

namespace LooksRandom
variable {keys : Law K} {f : K → X → F2}

theorem mono (h : LooksRandom keys f χ S ε) (size : S' ≤ S) (error : ε ≤ ε') : LooksRandom keys f χ S' ε' :=
  fun ι _ few => (h ι (few.trans size)).mono size error

theorem nonneg (h : LooksRandom keys f χ S ε) : 0 ≤ ε := (h (Fin 0) (by simp)).nonneg

/-- A procedure cannot tell whether it is given samples or uniform pairs. -/
theorem indist [Bits W] {P : Law (X × F2) → Law W} (h : LooksRandom keys f χ S ε) (cheap : FromSamples P c)
    (size : S' + c ≤ S) : (keys.bind fun k => P (sample (f k) χ)) ≈[S', ε] P (unif _) := by
  obtain ⟨circuit, eq⟩ := cheap
  simp only [eq]
  rw [keys.bind_comm circuit]
  exact .bind circuit fun φ => (h (Fin c) (by rw [Fintype.card_fin]; omega)).map φ.2 size

/-- The new key may depend on random choices of the reduction. -/
theorem average {f' : K' → X → F2} (coins : Law Ω) (key : K → Ω → K')
    (h : ∀ ω, LooksRandom keys (fun k => f' (key k ω)) χ S ε) :
    LooksRandom (keys.bind fun k => coins.map (key k)) f' χ S ε := fun ι _ few => by
  have mixed := Indist.bind coins fun ω => h ω ι few
  rwa [Law.bind_const, coins.bind_comm keys] at mixed

/-- Rewiring the input of each sample and adding a bit to its label costs no gates, and turns uniform pairs into uniform
pairs. -/
theorem rewire {f' : K → X' → F2} (h : LooksRandom keys f χ S ε) (coins : Law Ω) (input : Ω → X → X') (shift : Ω → F2)
    (wires : ∀ ω, IsProj (input ω))
    (eq : ∀ k, (coins.bind fun ω => (sample (f k) χ).map fun z => (input ω z.1, z.2 + shift ω)) = sample (f' k) χ') :
    LooksRandom keys f' χ' S ε := fun ι _ few => by
  have inputs : (coins.bind fun ω => law (input ω)) = unif X' := by
    simpa [sample, Law.bind_pure_comp] using congrArg (Law.map · Prod.fst) (eq keys.nonempty.some)
  have uniform : (coins.bind fun ω => (unif (X × F2)).map fun z => (input ω z.1, z.2 + shift ω)) = unif _ := by
    rw [unif_prod, unif_prod, ← inputs]
    exact coins.bind_congr fun ω => (unif X).bind_congr fun x => law_comp (law_add_right (shift ω)) (input ω x, ·)
  simp only [← eq, ← uniform, Law.iid, Law.pi_bind, Law.pi_map]
  rw [keys.bind_comm]
  refine .bind _ fun ω => (h ι few).map_shift (f := fun z i => (input (ω i) (z i).1, (z i).2 + shift (ω i))) ?_
  exact .pi fun i => .prodMk ((wires (ω i)).comp (by fun_prop)).isShift (by fun_prop)

/-- The reduction can add noise. -/
theorem more_noise (h : LooksRandom keys f χ S ε) {η : ℝ} (low : χ.mass 1 ≤ η) (half : η ≤ 1 / 2) :
    LooksRandom keys f (bernoulliBit η) S ε := by
  obtain ⟨extra, total⟩ := Noise.exists_extra_noise low half
  rw [← show χ = bernoulliBit (χ.mass 1) from χ.map_eq_bernoulliBit id] at total
  refine h.rewire extra (fun _ x => x) (fun d => d) (fun _ => .id) fun k => ?_
  simp only [sample, ← total, Law.bind_map, Law.map_map, add_assoc]
  exact Law.bind_comm _ _ _

/-- To a sum of terms, the reduction can add terms of its own, on new inputs. -/
theorem more_terms {A V : Type} [Fintype ι] [Fintype ι'] [Bits V] [Finite V] [Nonempty V] (term : A → V → F2)
    (key : K → ι → A) (h : LooksRandom keys (fun k (x : ι → V) => ∑ i, term (key k i) (x i)) χ S ε) (e : ι ↪ ι')
    (own : ι' → A) :
    LooksRandom keys (fun k (x : ι' → V) => ∑ j, term (Function.extend e (key k) own j) (x j)) χ S ε := by
  classical
  refine h.rewire (unif (ι' → V)) (fun z x => Function.extend e x z) (fun z => ∑ j ∈ (univ.map e)ᶜ, term (own j) (z j))
    (fun z => .extend e .id (.const z)) fun k => ?_
  have label (x z) : ∑ j, term (Function.extend e (key k) own j) (Function.extend e x z j) =
      ∑ i, term (key k i) (x i) + ∑ j ∈ (univ.map e)ᶜ, term (own j) (z j) :=
    sum_eq_sum_range_add e (by simp [e.injective]) fun j outside => by simp only [Function.extend_apply' _ _ _ outside]
  conv_rhs => rw [sample, ← law_extend (Ω := V) e.injective, law_prod]
  simp only [sample, Law.bind_bind, law_bind, Law.bind_map, Law.map_map, label]
  exact Law.bind_congr _ fun z => Law.bind_congr _ fun x => χ.map_congr fun d => by rw [add_right_comm]

end LooksRandom
end VariableDensity
