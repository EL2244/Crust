import NashFromLpn.Boxes.Hybrid
import Shared.Complexity.PolyTime.Calculus.Matrix
import Shared.Cryptography.Spaces

/-!
# The boxes are made and opened in polynomial time

`PTime e f` says that `f a` is computed in polynomial time from the code `e a`. The tactic `ptime` proves this by following the
definition of `f`.
-/

noncomputable section
set_option synthInstance.maxSize 4096
namespace NashFromLpn
open Complexity Cryptography PathHiding

variable {α : Type} {e : α → Tree} {N d : α → ℕ} {G : ∀ a, Generator (N a)}

/-! ## The program -/

@[local ptime] theorem ptime_attempt {p : α → List F2} {w : ∀ a, Str (d a)} (hp : PTime e p) (hw : PTime e w) :
    PTime e fun a => attempt (p a) (w a) := by
  have := PTime.of_listed_fin hw.listed
  unfold attempt register
  ptime

@[local ptime] theorem Lock.ptime_keys {j : ∀ a, Str (d a)} {locked : α → F2} {k k' : ∀ a, Str (N a)} (hG : PTime e G)
    (hj : PTime e j) (hlocked : PTime e locked) (hk : PTime e k) (hk' : PTime e k') :
    PTime e fun a => keys (G a) (j a) (locked a) (k a) (k' a) := by
  have := PTime.of_listed_fin hj.listed
  have := PTime.of_listed_fin hk.listed
  unfold keys test tree
  ptime

private theorem computed_pull {α' : Type} {e' : α' → Tree} {X Out : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Out a)]
    {E : ∀ a, Encoding (X a) (Out a) (d a)} (h : Encoding.Computed e E) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    Encoding.Computed e' fun a => E (φ a) :=
  ⟨h.coins.pull φ hφ, h.length.pull φ hφ, h.enc.pull _ (hφ.ext_map _), h.read.pull _ (hφ.ext_map _)⟩

theorem Spare.ptime_publish {X Out : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Out a)] {D : α → ℕ}
    {E : ∀ a, SimEncoding (State (N a) (D a) (X a) (Out a)) (Out a) (D a)} (hE : Encoding.Computed e fun a => (E a).toEncoding)
    (hD : PTime e D) : PTime (ext e fun a => X a × Coins (E a)) fun p => publish (E p.1) p.2.1 p.2.2 := by
  have encode := hE.enc
  unfold publish
  ptime

variable (hN : PTime e N) (hG : PTime e G)
include hN hG

@[local ptime] theorem ptime_level {i : α → ℕ} {k k' : ∀ a, Str (N a)} (hi : PTime e i) (hk : PTime e k) (hk' : PTime e k') :
    PTime e fun a => level (G a) (i a) (k a) (k' a) := by
  unfold level Weldable.intact Lock.start Lock.reading register
  ptime

theorem Lock.computed (hd : PTime e d) : TreeProgram.Computed e fun a => Lock.program (G a) (d a) := by
  unfold program test tree
  constructor <;> ptime

theorem boxProgram_computed : TreeProgram.Computed e fun a => boxProgram (G a) := by
  obtain ⟨next, out⟩ := Lock.computed (d := fun a => 3 * N a) hN hG (by ptime)
  unfold boxProgram Weldable.program Weldable.intact
  constructor <;> ptime

theorem Spare.computed {X : α → Type} [∀ a, Coded (X a)] {D : α → ℕ} {P : ∀ a, TreeProgram (X a) (F2 × Str (d a))}
    (hP : TreeProgram.Computed e P) (hd : PTime e d) (hD : PTime e D) :
    TreeProgram.Computed e fun a => Spare.program (G a) (P a) (D a) := by
  obtain ⟨next, out⟩ := hP
  unfold program tree
  constructor <;> ptime

/-! ## Publishing the boxes, and trying a guess -/

variable {E : ∀ a, BoxEncoding (N a)} (hE : Encoding.Computed e fun a => (E a).toEncoding)
include hE

omit hG in
theorem psample_publishAll {x : ∀ a, ℕ → BoxState (N a)} (hx : PTime (ext e fun a => Fin (3 * N a + 1)) fun p => x p.1 p.2) :
    PSample e fun a => publishAll (E a) (x a) := by
  have coins : PTime e fun a => (E a).coins := hE.coins
  have publish := Spare.ptime_publish (D := fun a => 2 * (3 * N a)) (E := E) hE (by ptime)
  exact .law (X := fun a => Fin (3 * N a + 1) → Spare.Coins (E a)) (by ptime) (by ptime)

theorem psample_published : PSample e fun a => published (G a) (E a) := by
  simp only [published, levelKeys, law_bind]
  exact .bind (by ptime) (psample_publishAll hN.weaken (computed_pull hE _ ptree_ext) (by ptime))

omit hG in
theorem ptime_boxesOf : PTime (ext (ext e fun a => Programs (E a)) fun p => List F2 × Str (3 * N p.1)) fun q =>
    boxesOf (E q.1.1) q.1.2 q.2.1 q.2.2 := by
  obtain ⟨-, length, -, read⟩ := hE
  unfold boxesOf
  ptime

end NashFromLpn
