import DecodingToLWE.ShortLists.LowRankNoise

/-! # Uniform matrices with noise of low rank (Corollary 10.3)

Lemma 7.8, with matrices read as vectors, replaces the designed public matrices of Lemma 10.2 by lists of uniform ones. The
uniform combination becomes a sum with one matrix from each list. Such a sum looks uniform, yet whoever knows the summands can
cancel it up to noise of low rank. We call it a *disguise*. -/

noncomputable section
namespace DecodingToLWE.MoreRows
open Classical Matrix
local prefix:max "#" => Fintype.card
variable {R κ ρ u V I J : Type} [CommRing R] [Finite R] [Fintype κ] [Fintype ρ] [Fintype u] [Fintype V] [Fintype I] [Fintype J]
  [Nonempty J] {K a : ℕ}

/-- The objects of Corollary 10.3. The type `I` indexes the lists, and `J` the matrices in a list. -/
structure Disguise (R u ρ V I J : Type) where
  lists : I × J → V → u → R
  choice : I → J
  noise : I → Factors R u ρ V

variable (I J) in
/-- They are independent, and all but the noise is uniform. -/
def Disguise.law (𝓛 : Law (Factors R u ρ V)) : Law (Disguise R u ρ V I J) := do
  let choice ← unif (I → J)
  let noise ← iid 𝓛 I
  let lists ← unif (I × J → V → u → R)
  pure ⟨lists, choice, noise⟩

/-- The lists F, and the sum Y of one matrix and one product L R for each list. -/
def Disguise.visible (d : Disguise R u ρ V I J) : (I × J → V → u → R) × (V → u → R) :=
  (d.lists, ∑ i, (d.lists (i, d.choice i) + (d.noise i).column))

variable [Nonempty I] [Subroutines] [Arith (gates (K ^ 4)) R]

/-- Lemma 7.8, with all sizes bounded by powers of `K`. It is used here and once more in Lemma 10.6. -/
theorem noisySum_hard {C G : Type} [Layout C] [AddCommGroup G] [Finite G] [Layout G] {𝒞 : Law C} {Θ : C → (κ → R) →+ G}
    {φ : I → C → Law G} (codewords : ∀ i, ProgramHard (noisyCodeword 𝒞 Θ (φ i)).adv (K ^ (a + 100)))
    (sums : ProgramHard (subsetSumIn (κ → R) I J).adv (K ^ (a + 100))) (two : 2 ≤ K) (hκ : #κ ≤ K ^ 10) (hI : #I ≤ K)
    (hJ : #J ≤ K) (hC : cells C ≤ K ^ 50) (hG : Adds G (gates (K ^ 4)) (K ^ 50))
    (hΘ : Fn (gates (K ^ 4)) (fun p : C × (κ → R) => Θ p.1 p.2) (K ^ 50)) (hφ : ∀ i, Prog (gates (K ^ 4)) (φ i) (K ^ 50)) :
    ProgramHard (noisySum 𝒞 J φ).adv (K ^ a) := by
  refine .ofFrom (L := K ^ (a + 100)) (uniform_columns _ C G _ I J 𝒞 Θ φ _ hG ((Adds.vec _ R κ).le (by poly)) hΘ hφ hC)
    (fun | some i => codewords i | none => sums) (by poly) (by poly)
    (le_trans ?_ (mul_inv_le_inv (F := 2 * #J * #I + 1) (L := K ^ (a + 100)) (by positivity) (by poly)))
  generalize ((K ^ (a + 100) : ℕ) : ℝ)⁻¹ = ε
  simp [add_mul, mul_assoc]

/-- **Corollary 10.3.** A disguise is pseudorandom, if sparse subset sum is hard with one row for each of the designed
matrices. -/
theorem Disguise.pseudorandom {𝒢 : Law (κ → V → u → R)} {𝓛 : Law (Factors R u ρ V)}
    (designed : ProgramHard (lowRankProblem 𝒢 𝓛).adv (K ^ (a + 200)))
    (long : ProgramHard (subsetSumIn (κ → R) I J).adv (K ^ (a + 200))) (two : 2 ≤ K) (hκ : #κ ≤ K) (hu : #u ≤ K) (hV : #V ≤ K)
    (hI : #I ≤ K) (hJ : #J ≤ K) : (visible <$> Disguise.law I J 𝓛) ≈[K ^ a] unif _ := by
  have entrywise : Fn (gates (K ^ 4)) (fun (p : (κ → V → u → R) × (κ → R)) z i => ∑ v, p.2 v * p.1 v z i) (K ^ 50) := by
    wire; sized
  have sum := noisySum_hard (a := a + 100) (fun _ : I => designed) long two (by poly) hI hJ (by sized)
    (((Adds.vec _ R u).array V).le (by poly)) (entrywise.congr fun p => by ext z i; simp [combine_apply]) fun _ => by wire; sized
  refine ((Alike.of_hard (a + 100) sum).bind (fun x => pure x.2) (by wire; sized)).hard (fun F => ?_) fun F => ?_
  all_goals simp only [noisySum, givenColumns, Disguise.law, pi_map, ex_bind, ex_map, ex_pure, ex_const, ex_unif_pair]
  exact (ex_comm _ _ _).trans (ex_congr fun _ => ex_comm _ _ _)

end DecodingToLWE.MoreRows
