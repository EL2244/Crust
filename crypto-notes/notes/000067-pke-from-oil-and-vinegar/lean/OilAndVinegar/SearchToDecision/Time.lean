import OilAndVinegar.SearchToDecision.Solver
import Shared.Complexity.PolyTime

/-!
# The parts of the solver take polynomial time

They are all made of matrix operations. In the library's calculus, `PTime e f` says that `f p` can be computed in
polynomial time from the code `e p` of a parameter `p`.
-/

noncomputable section
namespace OilAndVinegar.Search
open Complexity Matrix

-- Samples and coins are long tuples of matrices, so their instances are large.
set_option synthInstance.maxSize 2000

variable {F α : Type} [Field F] [Fintype F] [Coded F] {e : α → Tree} {n o K v s t k : α → ℕ} {σ : F} (type : FormType)

@[local ptime] theorem ptime_bar {S : α → Type} [∀ p, Fintype (S p)] [∀ p, Coded (S p)] {L : ∀ p, Matrix (S p) (S p) F}
    (hS : Listed e S) (hL : PTime e L) : PTime e fun p => bar σ (L p) := by
  polytime

/-! ## One call -/

section Identities
variable {x : ∀ p, Input F (Fin (s p)) (Fin (t p))} {κ : ∀ p, Key F (Fin (s p)) (Fin (t p))}

@[local ptime] theorem ptime_restrict {J : ∀ p, Matrix (Fin (s p)) (Fin (n p)) F} (hs : PTime e s) (hn : PTime e n)
    (ht : PTime e t) (hJ : PTime e J) (hx : PTime e x) : PTime e fun p => restrict (J p) (x p) := by
  polytime

theorem ptime_embed {N : ∀ p, Matrix (Fin (v p)) (Fin (s p)) F} {r : ∀ p, Input F (Fin (s p + v p)) (Fin (t p))}
    (hs : PTime e s) (hv : PTime e v) (ht : PTime e t) (hN : PTime e N) (hx : PTime e x) (hr : PTime e r) :
    PTime e fun p => embed (N p) (x p) (r p) := by
  have split : PTime e fun p (i : Fin (s p + v p)) => finSumFinEquiv.symm i := by polytime
  have keep : PTime e fun p (i : Fin (s p)) => i := by polytime
  have : PTime e fun p => graph (N p) := .submatrix (by polytime) split keep
  have : PTime e fun p => beside 1 (0 : Matrix (Fin (s p)) (Fin (v p)) F) := .submatrix (by polytime) keep split
  polytime

theorem ptime_shift (σ : F) (hs : PTime e s) (ht : PTime e t) (hκ : PTime e κ) (hx : PTime e x) :
    PTime e fun p => shift σ (κ p) (x p) := by
  polytime

theorem ptime_correction (σ : F) (hs : PTime e s) (ht : PTime e t) (hκ : PTime e κ) (hx : PTime e x) :
    PTime e fun p => correction σ (κ p) (x p) := by
  polytime

end Identities

theorem ptime_refresh (σ : F) {samples : ∀ p, Samples F (n p) (t p) (k p)}
    {coins : ∀ p, RefreshCoins F (n p) (v p) (t p) (k p)} (hn : PTime e n) (hv : PTime e v) (ht : PTime e t)
    (hk : PTime e k) (h_samples : PTime e samples) (h_coins : PTime e coins) :
    PTime e fun p => refresh σ (samples p) (coins p) := by
  have side := hn.addNat hv
  have key := h_coins.snd.fst
  have embedded :=
    ptime_embed hn.weaken hv.weaken ht.weaken h_coins.fst.weaken h_samples.unlam.fst h_coins.snd.snd.unlam
  have input := ptime_shift σ side.weaken ht.weaken key.weaken embedded
  have output :=
    PTime.add (by polytime) h_samples.unlam.snd (ptime_correction σ side.weaken ht.weaken key.weaken embedded)
  have sample := input.pair output
  exact .lam (.fin hk) sample

theorem ptime_applyGuess {i : ∀ p, Fin (t p)} {a : ∀ p, Fin (n p)} {h : α → F} {R : ∀ p, Masks F (t p) (k p)}
    {samples : ∀ p, Samples F (n p) (t p) (k p)} (hn : PTime e n) (ht : PTime e t) (hk : PTime e k) (hi : PTime e i)
    (ha : PTime e a) (hh : PTime e h) (hR : PTime e R) (h_samples : PTime e samples) :
    PTime e fun p => applyGuess (i p) (a p) (h p) (R p) (samples p) := by
  unfold applyGuess
  polytime

/-! ## Samples from the forms -/

/-- A layout is written as its row and its two tables. -/
instance {o K t k : ℕ} : Coded (Layout o K t k) :=
  .comap (fun layout => (layout.row, layout.form, layout.place)) fun ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ same => by
    cases same
    rfl

@[ptime] theorem Layout.bounded (ho : PTime e o) (hK : PTime e K) (ht : PTime e t) (hk : PTime e k) :
    Bounded e fun p => Layout (o p) (K p) (t p) (k p) :=
  Bounded.of_codes (φ := fun _ layout => (layout.row, layout.form, layout.place)) (by polytime) fun _ _ => rfl

variable {layout : ∀ p, Layout (o p) (K p) (t p) (k p)} {π : ∀ p, Matrix (Fin (o p)) (Fin (n p)) F}

theorem Layout.ptime_fields (h : PTime e layout) :
    PTime e fun p => ((layout p).row, (layout p).form, (layout p).place) := h

@[local ptime] theorem ptime_liftForm {M : ∀ p, Matrix (Fin (n p)) (Fin (n p)) F} {r : ∀ p, Lifted F (n p) (o p)}
    (hn : PTime e n) (ho : PTime e o) (hπ : PTime e π) (hM : PTime e M) (hr : PTime e r) :
    PTime e fun p => liftForm type (π p) (M p) (r p) := by
  cases type <;> simp only [liftForm, FormType.half] <;> polytime

section OneSample
variable {i : ∀ p, Fin (t p)} {place : ∀ p, Fin (t p) ⊕ Fin (t p) → Fin (o p)} {Λ : ∀ p, Bool → Lifted F (n p) (o p)}

theorem ptime_inputOf (σ : F) (hn : PTime e n) (ho : PTime e o) (ht : PTime e t) (hi : PTime e i)
    (h_place : PTime e place) (hΛ : PTime e Λ) : PTime e fun p => inputOf σ (i p) (place p) (Λ p) := by
  polytime

theorem ptime_outputOf (σ : F) (hn : PTime e n) (ho : PTime e o) (ht : PTime e t) (hi : PTime e i)
    (h_place : PTime e place) (hΛ : PTime e Λ) : PTime e fun p => outputOf σ (i p) (place p) (Λ p) := by
  polytime

end OneSample

variable {M : ∀ p, Fin (K p) → Matrix (Fin (n p)) (Fin (n p)) F}

theorem ptime_samplesOfForms {z : ∀ p, Fin (o p)} {r : ∀ p, Fin (K p) → Lifted F (n p) (o p)} (hn : PTime e n)
    (ho : PTime e o) (ht : PTime e t) (hk : PTime e k) (hπ : PTime e π) (h_layout : PTime e layout) (hz : PTime e z)
    (hM : PTime e M) (hr : PTime e r) : PTime e fun p => samplesOfForms type (π p) (layout p) (z p) (M p) (r p) := by
  have fields := Layout.ptime_fields h_layout
  have row : PTime e fun p => (layout p).row := fields.fst
  have form : PTime e fun p => (layout p).form := fields.snd.fst
  have place : PTime e fun p => (layout p).place (z p) := .app (fun p => (layout p).place) z fields.snd.snd hz
  have lifts : PTime e fun p u w =>
      liftForm type (π p) (M p ((layout p).form (u, w))) (r p ((layout p).form (u, w))) := by
    polytime
  have input := ptime_inputOf (type.sign : F) hn.weaken ho.weaken ht.weaken row.weaken place.weaken lifts.unlam
  have output := ptime_outputOf (type.sign : F) hn.weaken ho.weaken ht.weaken row.weaken place.weaken lifts.unlam
  have sample := input.pair output
  exact .lam (.fin hk) sample

/-! ## Checking a solution -/

@[ptime] theorem pdec_isSolution {B : ∀ p, Fin (o p) → Fin (n p) → F} (ho : PTime e o) (hK : PTime e K) (hM : PTime e M)
    (hB : PTime e B) : PDec e fun p => IsSolution (M p) (B p) := by
  simp only [IsSolution, vanishesOn_span_iff]
  polytime

end OilAndVinegar.Search
