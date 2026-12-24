import WorstCaseLpn.HardMatrix.Basic
import Shared.Cryptography.Spaces

/-! # Pseudorandom bits with public recipes

Every string on the way from the seed to the masks is of one kind. Its bits look uniform, although each has a public recipe
that, with rare errors, computes it from the seed. Three steps lead from one such string to the next.

* `rightSides`: use the string as the secret of a hard matrix. The right sides look uniform once noise is added.
* `encrypt`: use noisy right sides to encrypt a fresh string, with repetition.
* `absorb`: if the noise is low, count it among the errors.

The chain of seeds alternates the first step with the second, and Section 9.1 alternates it with the third. So the hybrid
arguments of Lemmas 8.2(a) and 9.1(a) are made here, one step at a time. -/

noncomputable section
namespace WorstCaseLpn
open Complexity Cryptography

variable {X X' W D D' J : Type} [Bits X] [Bits X'] [Bits D] [Bits D'] [Fintype J]

/-- Some experiment draws a secret seed `w`, a public string `χ`, and for each `j` a bit `θ j` with a public recipe `d j`.
The recipe gives the bit, as `eval χ w (d j)`, except with probability `δ`. With noise of bias `β` added, the bits look
uniform to attackers who see `χ` and the recipes. The bias 1 means that no noise is needed. -/
def Generates (eval : X → W → D → F2) (J : Type) [Fintype J] (β : ℝ) (S : ℕ) (ε δ : ℝ) : Prop :=
  ∃ (Ω : Type) (draw : Law Ω) (w : Ω → W) (χ : Ω → X) (d : Ω → J → D) (θ : Ω → J → F2) (ideal : Law (X × (J → D))),
    (∀ j, (draw.pr fun ω => eval (χ ω) (w ω) (d ω j) ≠ θ ω j) ≤ δ) ∧
    (draw.bind fun ω => (noise J β).map fun e => ((χ ω, d ω), θ ω + e)) ≈[S, ε] ideal.prod (unif (J → F2))

variable {eval : X → W → D → F2} {k l n R S S' cost : ℕ} {β ε ε' δ δ' : ℝ}

theorem Generates.mono (h : Generates eval J β S ε δ) (weaker : ε ≤ ε') (more : δ ≤ δ') : Generates eval J β S ε' δ' :=
  let ⟨Ω, draw, w, χ, d, θ, ideal, rare, uniform⟩ := h
  ⟨Ω, draw, w, χ, d, θ, ideal, fun j => (rare j).trans more, uniform.mono le_rfl weaker⟩

/-- A circuit may rewrite the public data, if every recipe keeps its meaning. -/
theorem Generates.translate {eval' : X' → W → D' → F2} (h : Generates eval J β (S + cost) ε δ)
    (f : X × (J → D) → X' × (J → D')) (small : HasCirc f cost)
    (same : ∀ p w j, eval' (f p).1 w ((f p).2 j) = eval p.1 w (p.2 j)) : Generates eval' J β S ε δ := by
  obtain ⟨Ω, draw, w, χ, d, θ, ideal, rare, uniform⟩ := h
  have rewritten := uniform.map (s' := S) ((small.comp_proj IsProj.id.fst).prodMk (IsProj.id.snd.hasCirc (s := 0))) le_rfl
  exact ⟨Ω, draw, w, fun ω => (f (χ ω, d ω)).1, fun ω => (f (χ ω, d ω)).2, θ, ideal.map f,
    by simpa only [same] using rare, rewritten⟩

/-! ## Right sides -/

/-- Enough gates to compute `m` sums of `n` bits, and to look up `k` out of `n` recipes of `l` bits for each sum. -/
def lookupCost (k n m l : ℕ) : ℕ := m * (n + 1) + m * (k * (n * (Nat.clog 2 n + 2 * l)))

private theorem hasCirc_sums (A : J → Fin k → Fin n) (e : J → F2) (l : ℕ) :
    HasCirc (fun x => parities A x + e) (lookupCost k n (Fintype.card J) l) :=
  have affine : IsAffine fun x => parities A x + e := by unfold parities; fun_prop
  affine.hasCirc.mono (by simp only [lookupCost, len_fun, len_F2, mul_one, Fintype.card_fin]; omega)

private theorem hasCirc_lookups (χ : X) (d : Fin n → D) (short : len D ≤ l) :
    HasCirc (fun A : J → Fin k → Fin n => (χ, fun j t => d (A j t))) (lookupCost k n (Fintype.card J) l) := by
  have row (j : J) : HasCirc (fun (A : J → Fin k → Fin n) t => d (A j t)) (k * (n * (Nat.clog 2 n + 2 * l))) :=
    (HasCirc.pi_const fun t => (HasCirc.table d).comp_proj (f := fun A : J → Fin k → Fin n => A j t) (by fun_prop)).mono
      (by simp only [Fintype.card_fin, len_fin]; gcongr)
  exact (IsProj.const χ).hasCirc.prodMk (.pi_const row)

/-- The recipe for a row consists of the recipes for its `k` positions. -/
theorem Generates.rightSides (h : Generates eval (Fin n) 1 S' ε δ) (hard : HardMatrix k n J β S' ε') (short : len D ≤ l)
    (paid : S + lookupCost k n (Fintype.card J) l ≤ S') :
    Generates (fun χ w (d : Fin k → D) => ∑ t, eval χ w (d t)) J β S (ε + ε') (k * δ) := by
  obtain ⟨Ω, draw, w, χ, d, θ, ideal, rare, uniform⟩ := h
  obtain ⟨𝒜, hard⟩ := hard
  refine ⟨_ × Ω, 𝒜.prod draw, fun p => w p.2, fun p => χ p.2, fun p j t => d p.2 (p.1 j t), fun p => parities p.1 (θ p.2),
    ideal.bind fun p => 𝒜.map fun A => (p.1, fun j t => p.2 (A j t)), fun j => ?_, ?_⟩
  · -- A sum is wrong only if one of its terms is.
    rw [Law.pr_prod]
    refine Law.ex_le_const _ fun A => le_trans (Law.pr_mono _ fun ω wrong => ?_)
      ((draw.pr_exists_le_card_mul_const fun t => rare (A j t)).trans_eq (by rw [Fintype.card_fin]))
    exact not_forall.1 fun right => wrong (Finset.sum_congr rfl fun t _ => right t)
  -- With the matrix and the noise fixed, replace the old bits by a uniform secret.
  have secret := Indist.bind 𝒜 fun A => Indist.bind (noise J β) fun e =>
    uniform.map (s' := S) (f := fun p => ((p.1.1, fun j t => p.1.2 (A j t)), parities A p.2 + e))
      (.prodMk (IsProj.hasCirc (s := 0) (by fun_prop)) ((hasCirc_sums A e l).comp_proj IsProj.id.snd)) (by omega)
  -- With the old recipes fixed, replace the noisy right sides by uniform bits.
  have sides := Indist.bind ideal fun p =>
    Indist.map (s' := S) hard (f := fun q => ((p.1, fun j t => p.2 (q.1 j t)), q.2))
      (((hasCirc_lookups (J := J) (k := k) p.1 p.2 short).comp_proj IsProj.id.fst).prodMk (IsProj.id.snd.hasCirc (s := 0)))
      (by omega)
  refine Indist.trans ((congrArg₂ (Indist S ε) (Law.ext' fun F => ?_) (Law.ext' fun F => ?_)).mp secret) sides
  · simp only [noise_one, Law.ex_bind, Law.ex_map, Law.ex_prod, Law.ex_pure, add_zero, Law.ex_comm (noise J β)]
  · simp only [Law.ex_bind, Law.ex_map, Law.ex_prod, Law.ex_comm (noise J β), Law.ex_comm 𝒜 ideal]

/-! ## Two ways to get rid of the noise -/

private theorem pr_prod_le_add {A B : Type} {μ : Law A} {ν : Law B} {E : A × B → Prop} {F : A → Prop} {G : B → Prop}
    (hF : μ.pr F ≤ δ) (hG : ν.pr G ≤ δ') (causes : ∀ a b, ¬F a → ¬G b → ¬E (a, b)) : (μ.prod ν).pr E ≤ δ + δ' := by
  rw [← μ.prod_map_fst ν, Law.pr_map] at hF
  rw [← μ.prod_map_snd ν, Law.pr_map] at hG
  exact (Law.pr_le_add _ fun p => by have := causes p.1 p.2; tauto).trans (add_le_add hF hG)

/-- **Encryption with repetition.** The recipe for a fresh bit has `R` ciphertexts, each with the recipe for its pad. -/
theorem Generates.encrypt (h : Generates eval (J × Fin R) β S ε δ) (β0 : 0 ≤ β) (β1 : β ≤ 1) :
    Generates (fun χ w (d : Fin R → F2 × D) => majority fun t => (d t).1 + eval χ w (d t).2) J 1 S ε
      (R * δ + Real.exp (-(β ^ 2 * R / 2))) := by
  obtain ⟨Ω, draw, w, χ, d, θ, ideal, rare, uniform⟩ := h
  let recipes (pads : J × Fin R → D) (ciphertexts : J × Fin R → F2) (j : J) (t : Fin R) := (ciphertexts (j, t), pads (j, t))
  refine ⟨(J → F2) × Ω × (J × Fin R → F2), (unif _).prod (draw.prod (noise _ β)), fun (_, ω, _) => w ω, fun (_, ω, _) => χ ω,
    fun (z, ω, e) => recipes (d ω) (θ ω + e + z ∘ Prod.fst), Prod.fst,
    ideal.bind fun p => law fun y => (p.1, recipes p.2 y), fun j => ?_, ?_⟩
  · -- Decryption fails only if the recipe for a pad fails, or if the noise wins the vote.
    have pads := draw.pr_exists_le_card_mul_const fun t => rare (j, t)
    have vote := pr_not_minority (K := Fin R) β0 β1
    rw [← noise_comp (Prod.mk_right_injective j), Law.pr_map] at vote
    rw [Fintype.card_fin] at pads vote
    rw [Law.pr_prod]
    refine Law.ex_le_const _ fun z => pr_prod_le_add pads vote fun ω e right few => ?_
    simp only [not_exists, not_not] at right few ⊢
    refine Eq.trans (congrArg majority (funext fun t => ?_)) (few.majority_eq (z j))
    simp only [recipes, right]
    exact (by decide : ∀ pad flip b : F2, pad + flip + b + pad = b + flip) _ _ _
  -- Uniform pads would hide the fresh string `z` perfectly.
  have shifted := Indist.bind (unif (J → F2)) fun z =>
    uniform.map_shift (f := fun p => ((p.1.1, recipes p.1.2 (p.2 + z ∘ Prod.fst)), z))
      (by simp only [recipes, Pi.add_apply]; fun_prop)
  refine (congrArg₂ (Indist S ε) (Law.ext' fun F => ?_) (Law.ext' fun F => ?_)).mp shifted
  · simp only [noise_one, Law.ex_bind, Law.ex_map, Law.ex_prod, Law.ex_pure, add_zero]
  · refine Eq.trans ?_ (Law.ex_prod' _ _ F).symm
    exact (unif (J → F2)).ex_congr fun z => ideal.ex_congr fun p =>
      ex_unif_comp (law_add_right (z ∘ Prod.fst)) fun y => F ((p.1, recipes p.2 y), z)

/-- **Low noise.** The noise can be added to the bits once and for all. It then makes the recipes err. -/
theorem Generates.absorb (h : Generates eval J β S ε δ) (β0 : 0 ≤ β) (β1 : β ≤ 1) :
    Generates eval J 1 S ε (δ + (1 - β) / 2) := by
  obtain ⟨Ω, draw, w, χ, d, θ, ideal, rare, uniform⟩ := h
  refine ⟨Ω × (J → F2), draw.prod (noise J β), fun p => w p.1, fun p => χ p.1, fun p => d p.1, fun p => θ p.1 + p.2, ideal,
    fun j => pr_prod_le_add (rare j) (pr_noise_ne_zero β0 β1 j).le fun ω e right clean => ?_, ?_⟩
  · simpa only [Pi.add_apply, not_not.1 clean, add_zero] using right
  · simp only [noise_one, Law.map_pure, add_zero]
    exact uniform

end WorstCaseLpn
