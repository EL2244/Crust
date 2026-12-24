import ThreeXors.AnyPredicate.NoisyParities.NoisySamplesAndSteps
import ThreeXors.Background.Circuits.AffineMapsOfGroups
import ThreeXors.Background.RandomizedEncodings.PolynomialTimeLocalEncoding

/-! # Keeping only some of the samples

Pseudorandom noisy samples stay pseudorandom, with the same size and advantage, when only some of them are kept
(`cutSt`).

This belongs to step 1 of the plan in `NoisySamplesAndSteps`. The main theorem does not need it. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace NoisyParity
open Pke Finset Pke.Keys Pke.WeakPrfs.Lin Classical

/-- The samples that an injection e selects are pseudorandom. The public string may be cut down too, by a projection g
that keeps it uniform and still determines their positions. -/
theorem noisySamplesPseudorandom_restrict {k u : ℕ} {W W' I I' : Type} [Bits W] [Finite W] [Nonempty W] [Bits W']
    [Finite W'] [Nonempty W'] [Finite I] [Finite I'] {P : V k → F2} {a b s : ℕ} {ε : ℝ} {place : W → I → Fin k → V u}
    {place' : W' → I' → Fin k → V u} {e : I' → I} (he : Function.Injective e) {g : W → W'} (hg : IsProj g)
    (lg : law g = unif W') (hp : ∀ w i, place' (g w) i = place w (e i)) (h : NoisySamplesPseudorandom P a b place s ε) :
    NoisySamplesPseudorandom P a b place' s ε := by
  -- Dropping samples is a projection, and maps uniform strings to uniform strings.
  have l1 : (law fun q : W × (I → F2) => ((g q.1, fun i : I' => q.2 (e i)) : W' × (I' → F2))) = unif _ :=
    law_pair_unif (X := g) (Y := fun _ (y : I → F2) (i : I') => y (e i)) lg fun _ => law_restrict he
  have b1 := Pseudorandom.map_proj h (f := fun q : W × (I → F2) => ((g q.1, fun i : I' => q.2 (e i)) : W' × (I' → F2)))
    (by fun_prop) l1
  -- The coins of the samples that are kept are uniform too.
  have l : (law fun ω : W × (V u → F2) × (I → Fin (b + 1)) =>
      ((g ω.1, ω.2.1, fun i => ω.2.2 (e i)) : W' × (V u → F2) × (I' → Fin (b + 1)))) = unif _ :=
    law_pair_unif (X := g)
      (Y := fun _ (q : (V u → F2) × (I → Fin (b + 1))) =>
        ((q.1, fun i => q.2 (e i)) : (V u → F2) × (I' → Fin (b + 1)))) lg fun _ =>
      law_pair_unif (X := fun a : V u → F2 => a) (Y := fun _ (y : I → Fin (b + 1)) (i : I') => y (e i)) law_id
        fun _ => law_restrict he
  unfold NoisySamplesPseudorandom Pseudorandom
  rw [← law_comp l]
  have hp' (w : W) : place' (g w) = fun i => place w (e i) := funext (hp w)
  simp only [hp']
  exact b1

/-- The distinguisher ignores the other samples. -/
theorem cutSt : FewerSamplesStayPseudorandom := by
  refine ⟨fun k P a b u I I' _ _ s ε le h => ?_, fun k P a b u m m' s c ε le h => ?_⟩
  -- On a uniform hypergraph, drop the hyperedges along with their samples.
  · obtain ⟨e⟩ : Nonempty (I' ↪ I) := Function.Embedding.nonempty_of_card_le le
    exact noisySamplesPseudorandom_restrict e.injective (g := fun (w : I → Fin k → V u) (i : I') => w (e i))
      (by fun_prop) (law_restrict e.injective) (fun _ _ => rfl) h
  -- Otherwise keep the public string, and the samples whose addresses end in zeros.
  · obtain ⟨W, i1, i2, i3, place, circ, secure⟩ := h
    let e : V m' → V m := fun x => Function.extend (Fin.castLE le) x 0
    have he : Function.Injective e := Function.extend_injective (Fin.castLE_injective le) _
    exact ⟨W, i1, i2, i3, fun w i => place w (e i),
      IsProj.comp_circ (g := fun (q : V m → Fin k → V u) (i : V m') => q (e i)) (by fun_prop) circ,
      noisySamplesPseudorandom_restrict he (g := fun w : W => w) IsProj.id law_id (fun _ _ => rfl) secure⟩

end NoisyParity
