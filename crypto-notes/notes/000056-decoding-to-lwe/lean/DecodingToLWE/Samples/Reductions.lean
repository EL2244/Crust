import DecodingToLWE.Attackers.Basic
import DecodingToLWE.Samples.Bounds
import DecodingToLWE.Samples.Laws

/-! # Reductions that treat one sample at a time

The reductions to a uniform secret, to another modulus and to rounding all draw some common randomness, and then transform each
sample by a small circuit with fresh coins. Both kinds of randomness are advice, so they may have any distribution. This file
checks once that such a reduction preserves hardness, and what is left for each step is to compute the law of a single sample. -/

noncomputable section
namespace DecodingToLWE
open Complexity Cryptography Matrix
variable {q q' n n' K : ℕ} [NeZero q] [NeZero q'] {L L' Γ Ω : Type} [Bits L] [Bits L']

/-- With up to `K` samples, it is `K`-hard to tell samples for a secret from unrelated ones. -/
def Attackers.CannotLearn (𝒜 : Attackers) (secret : Law (Fin n → ZMod q)) (label : ZMod q → Law L) (K : ℕ) : Prop :=
  ∀ m ≤ K, 𝒜.Indist (secret.bind fun x => systemOf m (realSample label x)) (systemOf m (unrelatedSample n label)) K (1 / K)

/-- Apply the map `f i` to row `i` of a system. -/
def mapRows {m : ℕ} (f : Fin m → Sample q n L → Sample q' n' L') (s : Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → L)) :=
  asSystem fun i => f i (s.1 i, s.2 i)

theorem hasCirc_mapRows {m s : ℕ} {f : Fin m → Sample q n L → Sample q' n' L'} (h : ∀ i, HasCirc (f i) s) :
    HasCirc (mapRows f) (Fintype.card (Fin m) * s) := by
  have arrange : IsProj (asSystem : (Fin m → Sample q' n' L') → _) :=
    IsProj.prodMk (β := Fin m → Fin n' → ZMod q') (.pi fun i => (IsProj.apply i).fst) (.pi fun i => (IsProj.apply i).snd)
  have row (i : Fin m) : IsProj fun s : (Fin m → Fin n → ZMod q) × (Fin m → L) => (s.1 i, s.2 i) :=
    ((IsProj.apply i).comp IsProj.id.fst).prodMk ((IsProj.apply i).comp IsProj.id.snd)
  exact arrange.comp_circ (.pi_const fun i => (h i).comp_proj (row i))

omit [NeZero q] [NeZero q'] [Bits L] [Bits L'] in
theorem systemOf_mapRows (m : ℕ) (coins : Law Ω) (f : Ω → Sample q n L → Sample q' n' L') (μ : Law (Sample q n L)) :
    ((coins.iid (Fin m)).bind fun ω => (systemOf m μ).map (mapRows fun i => f (ω i))) =
      systemOf m (μ.bind fun s => coins.map (f · s)) := by
  simp only [systemOf, Law.iid, Law.pi_bind, Law.pi_map]
  exact Law.bind_comm (coins.iid (Fin m)) (μ.iid (Fin m)) fun ω v => .pure (asSystem fun i => f (ω i) (v i))

/-- Independent LWE samples are the noisy equations of the shared library. -/
theorem real_system (secret : Law (Fin n → ZMod q)) (ψ : Law (ZMod q)) (m : ℕ) :
    (secret.bind fun x => systemOf m (realSample (plusError ψ) x)) =
      (⟨unif _, secret, ψ.iid (Fin m)⟩ : NoisyEquations _ _ _).sample := by
  simp only [realSample, systemOf_labelled, plusError, Law.pi_map]
  rw [Law.bind_comm]
  rfl

theorem unrelated_system (ψ : Law (ZMod q)) (m n : ℕ) :
    systemOf m (unrelatedSample n (plusError ψ)) = (unif _).prod (unif _) := by
  rw [unrelatedSample, systemOf_labelled, unif_bind_plusError, unif_fun (Fin m) (ZMod q)]
  rfl

namespace Attackers.CannotLearn
variable {𝒜 : Attackers} {secret : Law (Fin n → ZMod q)} {secret' : Law (Fin n' → ZMod q')} {label : ZMod q → Law L}
  {label' : ZMod q' → Law L'}

/-- **A reduction, sample by sample.** It draws `γ` once and `ω` for each sample, and applies `f γ ω`. This turns samples for
the secret `x` into samples for `newSecret γ x`, and unrelated samples into unrelated ones. -/
theorem reduce (h : 𝒜.CannotLearn secret label (K ^ 50)) (bounds : Bounds K q' n') (short : len L' ≤ K)
    (setup : Law Γ) (coins : Law Ω) (f : Γ → Ω → Sample q n L → Sample q' n' L')
    (newSecret : Γ → (Fin n → ZMod q) → Fin n' → ZMod q')
    (efficient : ∀ γ ω, HasCirc (f γ ω) (K ^ 20))
    (secrets : Close (1 / (K ^ 4 : ℕ)) (setup.bind fun γ => secret.map (newSecret γ)) secret')
    (real : ∀ γ, ∀ x ∈ secret.support, Close (1 / (K ^ 4 : ℕ))
      ((realSample label x).bind fun s => coins.map (f γ · s)) (realSample label' (newSecret γ x)))
    (unrelated : ∀ γ, Close (1 / (K ^ 4 : ℕ))
      ((unrelatedSample n label).bind fun s => coins.map (f γ · s)) (unrelatedSample n' label')) :
    𝒜.CannotLearn secret' label' K := fun m hm => by
  have ⟨two, _, _, _⟩ := bounds
  have mapped (γ : Γ) :
      𝒜.Indist (secret.bind fun x => systemOf m ((realSample label x).bind fun s => coins.map (f γ · s)))
        (systemOf m ((unrelatedSample n label).bind fun s => coins.map (f γ · s))) K (1 / (K ^ 50 : ℕ)) := by
    refine (Attackers.Indist.bind (coins.iid (Fin m)) fun ω => (h m (by poly)).map
      (hasCirc_mapRows fun i => efficient γ (ω i)) ?_).congr ?_ (systemOf_mapRows ..)
    · simp only [len_prod, len_matrix, len_fun, len_zmod]; poly
    · simp only [Law.bind_map secret]
      rw [Law.bind_comm]
      exact secret.bind_congr fun x => systemOf_mapRows ..
  have left := (Close.bind setup fun γ => .bind_support secret fun x hx => ((real γ x hx).iid (Fin m)).map asSystem).trans
    (secrets.bind_left fun x => systemOf m (realSample label' x))
  have right := Close.bind setup fun γ => ((unrelated γ).iid (Fin m)).map asSystem
  rw [Law.bind_const] at right
  refine ((Attackers.Indist.bind setup mapped).close left right).mono le_rfl ?_
  -- The statistical errors of all samples together are still small.
  have tiny : (1 / (K ^ 50 : ℕ) : ℝ) ≤ 1 / (K ^ 4 : ℕ) := one_div_nat_le (by positivity) (by poly)
  have total := mul_one_div_nat_le (F := 2 * m + 2) (S := K) (T := K ^ 4) (by omega) (by poly)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at total
  rw [Fintype.card_fin]
  linarith

/-- A reduction that changes only the vectors. It keeps them uniform, and keeps each label right for the new secret. -/
theorem keep_labels {label' : ZMod q' → Law L} (h : 𝒜.CannotLearn secret label (K ^ 50)) (bounds : Bounds K q' n')
    (short : len L ≤ K) (setup : Law Γ) (coins : Law Ω) (g : Γ → Ω → (Fin n → ZMod q) → Fin n' → ZMod q')
    (newSecret : Γ → (Fin n → ZMod q) → Fin n' → ZMod q')
    (efficient : ∀ γ ω, HasCirc (g γ ω) (K ^ 20))
    (secrets : Close (1 / (K ^ 4 : ℕ)) (setup.bind fun γ => secret.map (newSecret γ)) secret')
    (uniform : ∀ γ, ((unif _).bind fun a => coins.map (g γ · a)) = unif _)
    (right : ∀ γ ω a, ∀ x ∈ secret.support, label' (g γ ω a ⬝ᵥ newSecret γ x) = label (a ⬝ᵥ x))
    (unrelated : (unif _).bind label' = (unif _).bind label) : 𝒜.CannotLearn secret' label' K := by
  have law (γ : Γ) {old : _ → Law L} {new : _ → Law L} (same : ∀ ω a, new (g γ ω a) = old a) :
      ((labelled old).bind fun s => coins.map fun ω => (g γ ω s.1, s.2)) = labelled new := Law.ext' fun F => by
    rw [labelled, labelled, ← uniform γ]
    simp only [Law.ex_bind, Law.ex_map, same]
    exact Law.ex_congr _ fun a => Law.ex_comm ..
  exact h.reduce bounds short setup coins (fun γ ω s => (g γ ω s.1, s.2)) newSecret
    (fun γ ω => ((efficient γ ω).comp_proj IsProj.id.fst).prodMk (IsProj.id.snd.hasCirc (s := 0))) secrets
    (fun γ x hx => .of_eq (law γ fun ω a => right γ ω a x hx) (by positivity))
    fun γ => .of_eq (law γ fun _ _ => unrelated) (by positivity)

/-- **A uniform secret** (Section 3, step 4). Draw a uniform `x₀` and add `A x₀` to the right-hand side. -/
theorem uniform_secret {ψ : Law (ZMod q)} (h : 𝒜.CannotLearn secret (plusError ψ) (K ^ 50)) (bounds : Bounds K q n) :
    𝒜.CannotLearn (unif (Fin n → ZMod q)) (plusError ψ) K := by
  refine h.reduce bounds (bounds.len_le le_rfl) (unif (Fin n → ZMod q)) (.pure ()) (fun x₀ _ s => (s.1, s.1 ⬝ᵥ x₀ + s.2))
    (· + ·) (fun x₀ _ => ?efficient) (.of_eq (Law.ext' fun F => ?secrets) (by positivity))
    (fun x₀ x _ => .of_eq (Law.ext' fun F => ?real) (by positivity))
    fun x₀ => .of_eq (Law.ext' fun F => ?unrelated) (by positivity)
  case efficient =>
    have ⟨_, _, _, _⟩ := bounds
    exact ((IsProj.id.fst.hasCirc (s := 0)).prodMk
      (bounds.add (bounds.dot_const IsProj.id.fst x₀) (IsProj.id.snd.hasCirc (s := 0)))).mono (by poly)
  case secrets =>
    exact ((unif _).ex_comm secret fun x₀ x => F (x₀ + x)).trans <|
      (secret.ex_congr fun x => ex_unif_comp (law_add_right x) F).trans (secret.ex_const _)
  case real => simp only [realSample, labelled, plusError, Law.ex_bind, Law.ex_map, Law.ex_pure, dotProduct_add, add_assoc]
  case unrelated =>
    simp only [unrelatedSample, unif_bind_plusError]
    exact (unif _).ex_congr fun a => ex_unif_comp (law_add_left (a ⬝ᵥ x₀)) fun b => F (a, b)

/-- For LWE this is the hardness that the statements speak of. -/
theorem decisionHard {ψ : Law (ZMod q)} (h : 𝒜.CannotLearn secret (plusError ψ) K) {m : ℕ} (hm : m ≤ K) :
    𝒜.DecisionHard (⟨unif _, secret, ψ.iid (Fin m)⟩ : NoisyEquations _ _ _) K (1 / K) :=
  (h m hm).congr (real_system ..) (unrelated_system ..)

end Attackers.CannotLearn
end DecodingToLWE
