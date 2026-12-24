import MinRankToLPN.Garbling.Parts
import MinRankToLPN.Garbling.Block.Exact
import MinRankToLPN.Garbling.Block.Encrypting

/-!
# The merged tensor (Steps 1 to 3 of Proposition 11.5)

Each table encrypts the cross terms of the earlier ones, and all are spread over the positions and added up. The tables share their
secrets, so the sum is again one pseudorandom tensor, and its contractions are sums of only `H` products.
-/

noncomputable section
namespace MinRankToLPN.Pads
open Complexity PlainMinRank

variable {K I B S : Type} [Field K] [Algebra F2 K] [Fintype I] [Fintype B] [Fintype S] {g r D m pads H : ℕ} [NeZero m]

/-- The entries at a position are told apart by a part of the first column index, so only the first factor is a vector. -/
def column (u : Fin (g + 1)) (a : B) (x : Fin m) : B × Fin m := (a, if u = 0 then x else 0)

/-- A tensor with such column indices, read as one with vector entries. -/
def vectorTensor : ((Fin (g + 1) → I) → Cell g (B × Fin m) S → K) →+ (Fin (g + 1) → I) → Cell g B S → Fin m → K :=
  .mk' (fun T i c x => T i (fun u => column u (c.1 u) x, c.2)) fun _ _ => rfl

/-- The factors, read in the same way. -/
def vectorFactor (A : Fin pads → Fin (g + 1) → Fin r → B × Fin m → Option S → I → K) (u : Fin (g + 1)) (i : I) :
    Fin pads → Fin r → B → S → Fin m → K := fun j ι a ℓ x => A j u ι (column u a x) (some ℓ) i

variable (L : Layout (Fin r) B S g D pads H)

/-- The tensor of cross terms that the `j`-th table encrypts. -/
def crossTensor (A : Fin pads → Fin (g + 1) → Fin r → B × Fin m → Option S → I → K) (j : Fin pads) (i : Fin (g + 1) → I) :
    Cell g B S → Fin m → K := L.cross 0 (fun u => vectorFactor A u (i u)) j

/-- Spreads one tensor for each pad over the positions. -/
def spreadAll : (Fin pads → (Fin (g + 1) → I) → Cell g B S → Fin m → K) →+ (Fin (g + 1) → I) → Word K D m :=
  .mk' (fun t i => ∑ j, L.spread j (t j i)) fun t t' => funext fun i => by
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]

/-- The paper's `B₀`. -/
def mergedTensor (T : Fin pads → Table K g r I (B × Fin m) (Option S)) : (Fin (g + 1) → I) → Word K D m :=
  spreadAll L fun j => vectorTensor (T j).tensor + crossTensor L (fun j => (T j).factor) j

/-- The factors, contracted with a secret. -/
def contractedFactor (T : Fin pads → Table K g r I (B × Fin m) (Option S)) (y : Fin (g + 1) → I → K) (u : Fin (g + 1)) :
    Fin pads → Fin r → B → S → Fin m → K := fun j ι a ℓ x => ∑ i, y u i • (T j).factor u ι (column u a x) (some ℓ) i

/-- The cross terms are multilinear in the factors. -/
theorem contract_crossTensor (T : Fin pads → Table K g r I (B × Fin m) (Option S)) (y : Fin (g + 1) → I → K) (j c) :
    (contract y fun i => crossTensor L (fun j => (T j).factor) j i c) = L.cross 0 (contractedFactor T y) j c := by
  refine (contract_sum y _).trans (Finset.sum_congr rfl fun w _ => (contract_smul y _ _).trans (congrArg _ ?_))
  refine (contract_prod y fun u i => L.entry 0 (vectorFactor (fun j => (T j).factor) u i) (w u)).trans
    (Finset.prod_congr rfl fun u _ => funext fun x => ?_)
  rcases w u with _ | e
  · simp [Layout.entry]
  · rcases h : Function.partialInv L.padding e.2.1 with _ | p <;>
      simp [Layout.entry, h, Finset.sum_apply, contractedFactor, vectorFactor]

/-- **Step 2.** With a secret on which the tables have no remainder, the merged tensor contracts to `H` products. -/
theorem contract_mergedTensor {T : Fin pads → Table K g r I (B × Fin m) (Option S)} {y : Fin (g + 1) → I → K}
    (products : ∀ j a ℓ, contract y ((T j).tensor · (a, ℓ)) =
      ℓ.elim 0 fun ℓ => ∑ ι, ∏ u, ∑ i, y u i • (T j).factor u ι (a u) (some ℓ) i) :
    contract y (mergedTensor L T) = ∑ h, ∏ u, L.factor (contractedFactor T y u) h u := by
  have noise (j c) : (contract y fun i => vectorTensor (T j).tensor i c) = productNoise (fun u => contractedFactor T y u j) c := by
    refine funext fun x => (contract_apply ..).trans ((products j _ _).trans ?_)
    rcases c with ⟨a, _ | ℓ⟩
    · rfl
    · simp only [productNoise, Option.elim, Finset.sum_apply, Finset.prod_apply, contractedFactor]
  funext ω
  have identity := L.identity 0 (contractedFactor T y) ω
  simp only [Pi.zero_apply, zero_add] at identity
  simp only [Finset.sum_apply, Finset.prod_apply]
  rw [← identity, contract_apply]
  simp only [mergedTensor, spreadAll, AddMonoidHom.mk'_apply, Finset.sum_apply, Layout.spread_apply, Pi.add_apply, contract_sum,
    contract_smul, contract_add, noise, contract_crossTensor]

/-- **Step 3.** The merged tensor is pseudorandom: pass to independent tables, and replace them from the last to the first. -/
theorem mergedTensor_pseudorandom [Finite K] {𝒟 : Tests} {ε : ℝ} {real : Law (Fin pads → Table K g r I (B × Fin m) (Option S))}
    {ideal : Law (Table K g r I (B × Fin m) (Option S))} (pseudorandom : 𝒟.Near ε (ideal.map Table.tensor) (unif _))
    (independent : 𝒟.Near ε (real.map fun T => (crossTensor L fun j => (T j).factor, fun j => (T j).tensor))
      ((ideal.iid _).map fun T => (crossTensor L fun j => (T j).factor, fun j => (T j).tensor))) :
    𝒟.Near (ε + pads * ε) (real.map (mergedTensor L)) (unif _) := by
  have pad := (Tests.pseudorandom_unit_iff.2 pseudorandom).image vectorTensor fun T =>
    ⟨fun i c => T i (fun u => (c.1 u).1, c.2) (c.1 0).2, by funext i c x; simp [vectorTensor, column]⟩
  have encrypted := encrypt_earlier pad (fun j => j) (fun T => crossTensor L fun j => (T j).factor) fun j T T' same =>
    funext fun i => L.cross_congr 0 fun u j' lt => by unfold vectorFactor; simp only [same j' lt]
  have onto : Function.Surjective (spreadAll (K := K) (I := I) (m := m) L) := fun Z => by
    choose t ht using fun i => L.covers (Z i)
    exact ⟨fun j i => t i j, funext ht⟩
  have first := independent.map (fun p => spreadAll L fun j => vectorTensor (p.2 j) + p.1 j)
  have second := encrypted.near_unif.map (spreadAll L) ((AffineIn.refl _).additive _ (map_add _))
  rw [Fintype.card_fin] at second
  exact first.trans (second.congr rfl (law_of_surjective _ onto))

end MinRankToLPN.Pads
