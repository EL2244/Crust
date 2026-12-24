import MinRankToLPN.Garbling.Bits
import MinRankToLPN.Definitions.Merger

/-!
# Encrypting the cross terms

The merging identity is used twice, for the gates and for the inputs. Here it is put in the form that both need, with the products of
a pad indexed by any small enough type. The hybrid argument is also the same in both cases: a pad encrypts something that depends only
on earlier pads, so the pads can be replaced from the last to the first.
-/

noncomputable section
namespace MinRankToLPN.Pads
open Complexity PlainMinRank
open Function (partialInv)

/-- A list indexed by `P` is extended with blanks to the length `r`, along an embedding. This does not change its sum. -/
theorem sum_partialInv {P V : Type} [Fintype P] [AddCommMonoid V] {r : ℕ} (π : P ↪ Fin r) (f : Option P → V) (blank : f none = 0) :
    ∑ ι, f (partialInv π ι) = ∑ p, f (some p) :=
  .symm <| Fintype.sum_of_injective π π.injective _ _ (fun _ h => (congrArg f (dite_eq_right h)).trans blank)
    fun p => congrArg f (Function.partialInv_left π.injective p).symm

/-- A cell of a pad: a column index for each factor, and a slice. -/
abbrev Cell (g : ℕ) (B S : Type) : Type := (Fin (g + 1) → B) × Option S

variable {P B S R V : Type} [Fintype P] [CommRing R] {g D pads H : ℕ}

/-- A sum of products on each slice but `none`, in which the `u`-th factor reads only the `u`-th column index. -/
def productNoise (α : Fin (g + 1) → P → B → S → R) (c : Cell g B S) : R := c.2.elim 0 fun ℓ => ∑ p, ∏ u, α u p (c.1 u) ℓ

variable [Fintype B] [Fintype S] [Algebra F2 R] [AddCommGroup V] [Module F2 V]

variable (g P B S D pads H) in
/-- A merger that has room for products indexed by `P`. -/
structure Layout where
  r : ℕ
  merger : Merger (g + 1) r B S D pads H
  padding : P ↪ Fin r

namespace Layout
variable (L : Layout P B S g D pads H)

/-- The entries of one factor, named as the merger names them. -/
def entry (α₀ : R) (α : Fin pads → P → B → S → R) (e : Entry pads L.r B S) : R :=
  e.elim α₀ fun e => (partialInv L.padding e.2.1).elim 0 fun p => α e.1 p e.2.2.1 e.2.2.2

/-- Spreads a table of the `j`-th pad over the positions. -/
def spread (j : Fin pads) : (Cell g B S → V) →+ Fin D → V :=
  .mk' (fun t ω => ∑ c, L.merger.spread j ω c • t c) fun t t' => funext fun ω => by
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]

theorem spread_apply (j : Fin pads) (t : Cell g B S → V) (ω : Fin D) : L.spread j t ω = ∑ c, L.merger.spread j ω c • t c := rfl

/-- The table of cross terms that the `j`-th pad encrypts. -/
def cross (α₀ : Fin (g + 1) → R) (α : Fin (g + 1) → Fin pads → P → B → S → R) (j : Fin pads) (c : Cell g B S) : R :=
  ∑ w, L.merger.cross j c w • ∏ u, L.entry (α₀ u) (α u) (w u)

/-- The `u`-th factor of the `h`-th merged product, without its constant. -/
def factor (α : Fin pads → P → B → S → R) (h : Fin H) (u : Fin (g + 1)) (ω : Fin D) : R :=
  ∑ e, L.merger.merged h u ω e • L.entry 0 α (some e)

/-- The cross terms and the noise of the pads add up to `H` products. -/
theorem identity (α₀ : Fin (g + 1) → R) (α : Fin (g + 1) → Fin pads → P → B → S → R) (ω : Fin D) :
    ∑ j, L.spread j (fun c => productNoise (fun u => α u j) c + L.cross α₀ α j c) ω =
      ∑ h, ∏ u, (α₀ u + L.factor (α u) h u ω) := by
  have noise (j c) : productNoise (fun u => α u j) c = padNoise (fun u => L.entry (α₀ u) (α u)) j c :=
    congrArg (c.2.elim 0) <| funext fun ℓ =>
      (sum_partialInv L.padding (fun p => ∏ u, p.elim 0 fun p => α u j p (c.1 u) ℓ) (Finset.prod_eq_zero (Finset.mem_univ 0) rfl)).symm
  simp only [noise]
  exact L.merger.identity R (fun u => L.entry (α₀ u) (α u)) ω

/-- What a pad encrypts depends only on the earlier pads. -/
theorem cross_congr (α₀ : Fin (g + 1) → R) {α α' : Fin (g + 1) → Fin pads → P → B → S → R} {j : Fin pads}
    (same : ∀ u, ∀ j' < j, α u j' = α' u j') : L.cross α₀ α j = L.cross α₀ α' j := by
  refine funext fun c => Finset.sum_congr rfl fun w _ => ?_
  by_cases zero : L.merger.cross j c w = 0
  · simp only [zero, zero_smul]
  refine congrArg _ (Finset.prod_congr rfl fun u _ => ?_)
  rcases h : w u with _ | e
  · rfl
  · simp only [entry, Option.elim, same u e.1 (L.merger.earlier j c w zero u e h)]

theorem isBit_factor {α : Fin pads → P → B → S → R} (bits : ∀ j p a ℓ, IsBit (α j p a ℓ)) (h u ω) : IsBit (L.factor α h u ω) := by
  refine IsBit.sum_smul _ fun e => ?_
  change IsBit ((partialInv L.padding e.2.1).elim 0 _)
  cases partialInv L.padding e.2.1
  exacts [.inl rfl, bits _ _ _ _]

/-- Every vector is a sum of spread tables. -/
theorem covers (v : Fin D → V) : ∃ t : Fin pads → Cell g B S → V, ∑ j, L.spread j (t j) = v := by
  obtain ⟨t, one⟩ := L.merger.covers
  refine ⟨fun j c => ∑ ω, t j c ω • v ω, funext fun ω => ?_⟩
  calc _ = ∑ ω', (∑ j, L.merger.spread j * t j) ω ω' • v ω' := by
        simp only [Matrix.sum_apply, Finset.sum_apply, spread_apply, Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, smul_smul]
        exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
    _ = _ := by simp [one, Matrix.one_apply]

end Layout

/-- **The hybrid argument of Section 4.2.** Independent pads stay pseudorandom if each encrypts a function of the pads below it. -/
theorem encrypt_earlier {ι Ω A V : Type} [Fintype ι] [AddCommGroup A] [AddCommGroup V] [Finite V] {𝒟 : Tests} {ε : ℝ}
    {μ : Law Ω} {σ : Ω → A} {Y : Ω → V} (pad : 𝒟.Pseudorandom ε μ σ Y) (level : ι → Fin pads) (X : (ι → Ω) → ι → V)
    (earlier : ∀ i ξ ξ', (∀ j, level j < level i → ξ j = ξ' j) → X ξ i = X ξ' i) :
    𝒟.Pseudorandom (Fintype.card ι * ε) (μ.iid ι) (fun ξ i => σ (ξ i)) fun ξ i => Y (ξ i) + X ξ i := by
  classical
  refine .chain (fun i => pads - level i) fun i => .fix_others i fun ξ _ => ?_
  have same (ω) {j} (h : level j ≤ level i) : X (Function.update ξ i ω) j = X ξ j :=
    earlier j _ _ fun j' lt => Function.update_of_ne (by rintro rfl; exact absurd h (not_le.2 lt)) _ _
  refine pad.add (fun _ => X ξ i) (fun ω => by simp only [Function.update_self, same ω le_rfl]) (.const _)
    (.pair (.pi fun j => ?_) (.pi fun j => .ite _ (fun h => ?_) fun _ => .const 0))
  · by_cases e : j = i
    · exact (AffineIn.refl σ).congr fun ω => by simp [e]
    · exact (AffineIn.const (σ (ξ j))).congr fun ω => by simp [e]
  · have le : level j ≤ level i := by have := (level j).2; have := (level i).2; have := h.2; exact Fin.le_def.2 (by omega)
    exact (AffineIn.const (Y (ξ j) + X ξ j)).congr fun ω => by simp only [Function.update_of_ne h.1, same ω le]

end MinRankToLPN.Pads
