import PathHiding.Definitions.Scheme
import PathHiding.Trees.Keys
import PathHiding.Trees.Renaming

/-! # The programs Start and Step run in time polynomial in the generator -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace PathHiding
open Complexity Cryptography

/-- The three generators of the scheme, all stretched from one. -/
def Generators.of {N : ℕ} (G : Generator N) : Generators N := ⟨expand G _, expand G _, expand G _⟩

variable {α : Type} {e : α → Tree} {N i : α → ℕ} {G : ∀ a, Generator (N a)} {x : ∀ a, Secret (N a)} {y : ∀ a, Blocks (N a)}
  {k k' : ∀ a, Str (N a)}

@[ptime] theorem ptime_stepDepth (hN : PTime e N) (hi : PTime e i) : PTime e fun a => stepDepth (N a) (i a) := by
  unfold stepDepth
  ptime

@[ptime] theorem ptime_concat (hN : PTime e N) (hy : PTime e y) (hi : PTime e i) : PTime e fun a => concat (y a) (i a) := by
  unfold concat
  ptime

@[ptime] theorem ptime_overlap (hN : PTime e N) (hx : PTime e x) (hy : PTime e y) (hi : PTime e i) :
    PTime e fun a => overlap (x a) (y a) (i a) := by
  unfold overlap toLeaf word
  ptime

namespace Generators
variable (hN : PTime e N) (hG : PTime e G)
include hN hG

@[ptime] theorem ptime_children {b : α → F2} (hk : PTime e k) (hb : PTime e b) :
    PTime e fun a => (of (G a)).children (k a) (b a) := by
  unfold of
  ptime

@[ptime] theorem ptime_leaf (hk : PTime e k) : PTime e fun a => (of (G a)).leaf (k a) := ptime_expand hG (by ptime) hk

@[ptime] theorem ptime_mask (hk : PTime e k) : PTime e fun a => (of (G a)).mask (k a) := ptime_expand hG (by ptime) hk

@[ptime] theorem ptime_walk {p : α → List F2} (hk : PTime e k) (hp : PTime e p) :
    PTime e fun a => (of (G a)).tree.walk (k a) (p a) := by
  unfold TreeProgram.walk tree
  ptime

@[ptime] theorem ptime_tag (hi : PTime e i) (hk : PTime e k) : PTime e fun a => (of (G a)).tag (i a) (k a) := by
  unfold tag
  ptime

@[ptime] theorem ptime_link {i : ∀ a, Fin (3 * N a)} (hi : PTime e i) (hk : PTime e k) (hk' : PTime e k') :
    PTime e fun a => (of (G a)).link (i a) (k a) (k' a) := by
  unfold link block
  ptime

@[ptime] theorem ptime_stepRoot {k : ∀ a, Keys (N a)} {i : ∀ a, Fin (3 * N a)} (hk : PTime e k) (hi : PTime e i) :
    PTime e fun a => (of (G a)).stepRoot (k a) (i a) := by
  unfold stepRoot of
  ptime

@[ptime] theorem ptime_firstTag {k : ∀ a, Keys (N a)} {t : ∀ a, Tag (N a)} (hk : PTime e k) (ht : PTime e t)
    (hx : PTime e x) : PTime e fun a => (of (G a)).firstTag (k a) (t a) (x a) := by
  unfold firstTag TreeProgram.value TreeProgram.walk step
  ptime

theorem step_computed {i : ∀ a, Fin (3 * N a)} (hi : PTime e i) : TreeProgram.Computed e fun a => (of (G a)).step (i a) := by
  unfold step
  constructor <;> ptime

theorem start_computed : TreeProgram.Computed e fun a => (of (G a)).start := by
  unfold start dotProduct
  constructor <;> ptime

end Generators
end PathHiding
