import SixRounds.Six.Simulator
import SixRounds.Simulators.Loops

/-!
# The running time: reading a table

The closure rules, the checks and the equations are each found by running through the tuples of at most six entries.
-/

noncomputable section
namespace SixRounds.Six
open Cryptography Complexity

universe u
variable {α : Type u} {e : α → Tree} {K W : α → Type} [∀ a, Coded (K a)] [∀ a, Coded (W a)] {M : α → ℕ} {j : α → ℕ}

/-! ## Sides -/

instance {K V : Type} [Coded K] [Coded V] : Coded (Side K V) :=
  .comap (fun s => (s.forward, s.key, s.outer, s.inner)) fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by cases h; rfl

section
variable {s : ∀ a, Side (K a) (W a)}

theorem ptime_sideFields (h : PTime e s) : PTime e fun a => ((s a).forward, (s a).key, (s a).outer, (s a).inner) := h
@[ptime] theorem ptime_forward (h : PTime e s) : PTime e fun a => (s a).forward := (ptime_sideFields h).fst
@[ptime] theorem ptime_key (h : PTime e s) : PTime e fun a => (s a).key := (ptime_sideFields h).snd.fst
@[ptime] theorem ptime_outer (h : PTime e s) : PTime e fun a => (s a).outer := (ptime_sideFields h).snd.snd.fst
@[ptime] theorem ptime_inner (h : PTime e s) : PTime e fun a => (s a).inner := (ptime_sideFields h).snd.snd.snd
@[ptime] theorem ptime_side {d : α → Bool} {k : ∀ a, K a} {x y : ∀ a, W a} (hd : PTime e d) (hk : PTime e k)
    (hx : PTime e x) (hy : PTime e y) : PTime e fun a => Side.mk (d a) (k a) (x a) (y a) := hd.pair (hk.pair (hx.pair hy))

@[ptime] theorem ptime_query (h : PTime e s) : PTime e fun a => (s a).query := by
  unfold Side.query
  ptime

@[ptime] theorem ptime_opposite {y : ∀ a, W a × W a} (h : PTime e s) (hy : PTime e y) :
    PTime e fun a => (s a).opposite (y a) := by
  unfold Side.opposite Side.ofQuery
  ptime

end

/-! ## Tables -/

@[ptime] theorem ptime_nthRound {d : α → Bool} (hd : PTime e d) (hj : PTime e j) : PTime e fun a => nthRound (d a) (j a) := by
  unfold nthRound Fin.ofNat
  ptime

section
variable {T : ∀ a, Table (K a) (W a)}

@[ptime] theorem pdec_defined {p : ∀ a, Point (K a) (W a)} (hT : PTime e T) (hp : PTime e p) :
    PDec e fun a => Defined (T a) (p a) := by
  unfold Defined
  ptime

@[ptime] theorem ptime_frames (hT : PTime e T) : PTime e fun a => frames (T a) := by
  unfold frames
  ptime

variable [∀ a, DecidableEq (K a)]

@[ptime] theorem ptime_row {d : α → Bool} {k : ∀ a, K a} (hT : PTime e T) (hd : PTime e d) (hk : PTime e k) (hj : PTime e j) :
    PTime e fun a => row (T a) (d a) (k a) (j a) := by
  unfold row Point.input
  ptime

end

/-! ## The three searches through a table -/

/-- Two nested loops are one loop over pairs. -/
theorem flatMap_flatMap {A B C : Type} (l : List A) (l' : List B) (f : A → B → List C) :
    (l.flatMap fun a => l'.flatMap (f a)) = (l.product l').flatMap fun p => f p.1 p.2 := by
  simp [List.product, List.flatMap_assoc, List.flatMap_map]

@[ptime] theorem ptime_product {l : ∀ a, List (K a)} {l' : ∀ a, List (W a)} (h : PTime e l) (h' : PTime e l') :
    PTime e fun a => (l a).product (l' a) := by
  unfold List.product
  ptime

theorem padd_formal [∀ a, AddCommGroup (W a)] (hW : PAdd e W) (hM : PTime e M) : PAdd e fun a => Formal (W a) (M a) := by
  ptime

@[ptime] theorem pdec_isConcrete {f : ∀ a, Formal (W a) (M a)} (h : PTime e f) : PDec e fun a => (f a).IsConcrete := by
  have := h.snd.listed
  exact .eq h.snd (by ptime)

variable [∀ a, DecidableEq (K a)] [∀ a, DecidableEq (W a)] [∀ a, AddCommGroup (W a)] {T : ∀ a, Table (K a) (Formal (W a) (M a))}

@[ptime] theorem ptime_required (hW : PAdd e W) (hM : PTime e M) (hT : PTime e T) : PTime e fun a => required (T a) := by
  have add := padd_formal hW hM
  simp only [required, flatMap_flatMap]
  ptime

@[ptime] theorem ptime_checks (hW : PAdd e W) (hM : PTime e M) (hT : PTime e T) : PTime e fun a => checks (T a) := by
  have add := padd_formal hW hM
  simp only [checks, flatMap_flatMap]
  ptime

set_option synthInstance.maxSize 2048 in
@[ptime] theorem ptime_equations (hW : PAdd e W) (hM : PTime e M) (hT : PTime e T) : PTime e fun a => equations (T a) := by
  have add := padd_formal hW hM
  simp only [equations, flatMap_flatMap]
  ptime

end SixRounds.Six
