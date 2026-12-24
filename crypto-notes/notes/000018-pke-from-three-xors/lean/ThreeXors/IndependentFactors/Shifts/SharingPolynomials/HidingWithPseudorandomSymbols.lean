import ThreeXors.IndependentFactors.Share.ComposingWithInnerSharing
import ThreeXors.IndependentFactors.Shifts.RepeatedOpening.PointwiseEvaluation
import ThreeXors.IndependentFactors.Shifts.SharingPolynomials.SplitMasksAndSharings

/-! # Symbols whose values only look uniform

Corollary 23.36. The symbols of a sharing will be roots of a forest, whose values are pseudorandom. The sharing still
hides the shared factors, since a hybrid argument replaces these values by uniform tables one at a time
(`Maps.hides_values`). -/

noncomputable section

namespace Pke.IndependentFactors.Sharing

open Pke.Keys MvPolynomial Classical

/-- Forming the aggregates commutes with evaluation, and with any other map of rings. -/
theorem map_post {O Kd R R' : Type} [CommRing R] [CommRing R'] [Fintype O] (φ : R →+* R') (a b z : O → R)
    (m p : O → Kd → R) (l : Option Kd) : φ (post a b z m p l) =
      post (φ ∘ a) (φ ∘ b) (φ ∘ z) (fun o l => φ (m o l)) (fun o l => φ (p o l)) l := by
  cases l <;> simp [post]

variable {X Cl O I I' Sy J Cp Kd Pc : Type} [DecidableEq X] {Z : Sharing X Cl O I I' Sy J Cp Kd Pc}

omit [DecidableEq X] in
/-- The factors stay in their spaces when the shares of one side are replaced by 0. -/
theorem Fits.onSide {U : O → J → Fin 2 → Table X} (h : Z.Fits U) (side : O → J → F2) (t : O → F2) :
    Z.Fits fun o => onSide (side o) (t o) (U o) := fun o j => by
  simp only [IndependentFactors.onSide]
  split_ifs
  exacts [h o j, ⟨zero_mem _, zero_mem _⟩]

variable [Fintype X] [Fintype O] [Fintype Sy] [Fintype J] [Fintype Kd] {s : ℕ} {ε : ℝ} (M : Z.Maps s ε) (t : O → F2)

/-- The real view in (Share hiding): the aggregates and the shares of the sides `t`, for the data `a` and `b`, the keys
`k` and the values `w` of the symbols. -/
noncomputable def Maps.view (a b : O → Table X) (k : ∀ o, M.K o) (w : O × Sy → Table X) :
    (Option Kd → Table X) × (O → J → Fin 2 → Table X) :=
  (post a b (fun o => eval (fun ν => w (o, ν)) (M.pad o (k o))) (fun o l => eval (fun ν => w (o, ν)) (M.mul o (k o) l))
    fun o l => eval (fun ν => w (o, ν)) (M.mask o (k o) l),
  fun o => onSide (Z.side o) (t o) fun j => ![eval (fun ν => w (o, ν)) (M.fst o (k o) j), M.snd o (k o) j])

/-- The view is a 1-local function of the value of each symbol (Lemma 23.2(g)), so a hybrid loses nothing in size. -/
theorem Maps.isShift_view (a b : O → Table X) (k : ∀ o, M.K o) (w : O × Sy → Table X) (i : O × Sy) :
    IsShift fun v => M.view t a b k (Function.update w i v) := by
  have named (w : O × Sy → Table X) (o) (f : Poly X Sy) :
      eval (fun ν => w (o, ν)) f = eval w (rename (o, ·) f) := (eval_rename ..).symm
  simp only [view, named]
  refine .prodMk (.pi fun l => ?_) (.pi fun o => .pi fun j => .ite _ (.pi fun e => ?_) (.const _))
  · simpa only [map_post, Function.comp_def, eval_C] using isShift_eval_update w i (post (fun o => C (a o))
      (fun o => C (b o)) (fun o => rename (o, ·) (M.pad o (k o))) (fun o l => rename (o, ·) (M.mul o (k o) l))
      (fun o l => rename (o, ·) (M.mask o (k o) l)) l)
  · fin_cases e
    exacts [isShift_eval_update w i _, .const (M.snd o (k o) j)]

/-- Corollary 23.36: (Share hiding) holds if the values of the symbols are independent and look uniform, with a further
loss of `η` for each symbol. -/
theorem Maps.hides_values : ∃ (Ξ : Type) (_ : Finite Ξ) (_ : Nonempty Ξ) (U : Ξ → O → J → Fin 2 → Table X),
    (∀ ξ, Z.Fits (U ξ)) ∧ ∀ a b : O → Table X, (∀ o, a o ∈ ⨆ i, Bl (Z.α o i)) → (∀ o, b o ∈ ⨆ j, Bl (Z.β o j)) →
      ∀ {Ω : O × Sy → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] {v : ∀ i, Ω i → Table X} {η : ℝ},
        (∀ i, law (v i) ≈[s, η] law fun u : Bl ((Z.sym i.1).win i.2) => (u : Table X)) →
        (law fun ω : (∀ o, M.K o) × ∀ i, Ω i => M.view t a b ω.1 fun i => v i (ω.2 i))
          ≈[s, Fintype.card (O × Sy) * η + ε]
          law fun q : (∀ l, Z.space l) × Ξ => (fun l => (q.1 l : Table X), U q.2) := by
  obtain ⟨Ξ, _, _, U, hU, hides⟩ := M.hides t
  refine ⟨Ξ, ‹_›, ‹_›, _, fun ξ => (hU ξ).onSide Z.side t, fun a b ha hb Ω _ _ v η hv => .trans
    (ν := law fun ω : (∀ o, M.K o) × ∀ i : O × Sy, Bl ((Z.sym i.1).win i.2) => M.view t a b ω.1 fun i => ω.2 i)
    (.law_prod fun k => by simpa using Indist.pi_shift hv (M.isShift_view t a b k)) ?_⟩
  let e : (∀ o, M.K o × ∀ ν, Bl ((Z.sym o).win ν)) ≃ (∀ o, M.K o) × ∀ i : O × Sy, Bl ((Z.sym i.1).win i.2) :=
    ⟨fun ω => (fun o => (ω o).1, fun i => (ω i.1).2 i.2), fun ω o => (ω.1 o, fun ν => ω.2 (o, ν)),
      fun _ => rfl, fun _ => rfl⟩
  rw [← law_equiv e]
  exact hides a b ha hb

end Pke.IndependentFactors.Sharing
