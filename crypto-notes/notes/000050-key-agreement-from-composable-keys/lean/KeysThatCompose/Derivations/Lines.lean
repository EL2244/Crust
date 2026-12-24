import KeysThatCompose.Background.Groups

/-!
# Literals, lines, and holding a line (Sections 7.1 and 8.1)

A group `G` acts on points, and `x` is a public point. A literal claims that two encryptions of `x` look alike under
random masks from a subgroup. A line combines literals by a linear scheme for sharing a bit. Conjunctions, disjunctions
and thresholds are all such schemes.
-/

noncomputable section
namespace KeysThatCompose.Derivations
open Complexity

variable {G X V : Type} [Group G] [MulAction G X]

/-! ## Masks -/

/-- A uniform element of a subgroup. -/
def uniformIn [Finite G] (H : Subgroup G) : Law G := law fun h : H => (h : G)

@[simp] theorem mem_support_uniformIn [Finite G] {H : Subgroup G} {g : G} : g ∈ (uniformIn H).support ↔ g ∈ H := by
  simp [uniformIn]

/-- A fresh mask wipes out an earlier one. This is another way to say that masks are uniform on a subgroup. -/
def IsMask (mask : Law G) : Prop := ∀ g ∈ mask.support, mask.map (· * g) = mask

theorem isMask_uniformIn [Finite G] (H : Subgroup G) : IsMask (uniformIn H) := fun g hg =>
  law_comp (law_mul_right (⟨g, mem_support_uniformIn.1 hg⟩ : H)) fun h : H => (h : G)

/-- The point `y` is `x` under some mask. -/
def Masked (mask : Law G) (x y : X) : Prop := ∃ h ∈ mask.support, y = h • x

namespace IsMask
variable {mask : Law G} {x y z : X}

/-- Under a fresh mask, a masked copy cannot be told from the original. -/
theorem remask (h : IsMask mask) (copy : Masked mask x y) : mask.map (· • y) = mask.map (· • x) := by
  obtain ⟨g, hg, rfl⟩ := copy
  conv_rhs => rw [← h g hg]
  simp only [Law.map_map, mul_smul]

theorem masked_iff (h : IsMask mask) (copy : Masked mask x y) : Masked mask y z ↔ Masked mask x z := by
  have outcome (x : X) : Masked mask x z ↔ z ∈ (mask.map (· • x)).support := by
    simp only [Masked, Law.mem_support_map, eq_comm]
  rw [outcome, outcome, h.remask copy]

theorem masked_self (h : IsMask mask) (x : X) : Masked mask x x := by
  obtain ⟨g, hg⟩ := mask.support_nonempty
  obtain ⟨k, hk, eq⟩ := Law.mem_support_map.1 ((h g hg).symm ▸ hg)
  exact ⟨k, hk, by rw [mul_right_cancel (eq.trans (one_mul g).symm), one_smul]⟩

end IsMask

/-! ## Literals -/

/-- The paper's literal (H; z₀, z₁). All that the parties need of the subgroup is to draw masks from it. -/
structure Literal (G : Type) where
  mask : Law G
  side : F2 → G

def Literal.of [Finite G] (H : Subgroup G) (z₀ z₁ : G) : Literal G := ⟨uniformIn H, fun b => if b = 0 then z₀ else z₁⟩

/-- The point `y` is a masked copy of side `b`. -/
def Literal.HasType (P : Literal G) (x y : X) (b : F2) : Prop := Masked P.mask (P.side b • x) y

/-- A pair of points *holds* a literal with value `v` if it consists of the two sides, masked, and exchanged if `v = 1`.
Bob may hold a literal without knowing the value. -/
def Literal.HeldBy (P : Literal G) (x : X) (pair : F2 → X) (v : F2) : Prop := ∀ j, P.HasType x (pair j) (v + j)

theorem IsMask.heldBy_sides {P : Literal G} (h : IsMask P.mask) (x : X) : P.HeldBy x (fun j => P.side j • x) 0 :=
  fun j => by simpa only [Literal.HasType, zero_add] using h.masked_self _

/-- The two sides are the same, so the literal is held with either value. Such a literal marks a share that is only
there for bookkeeping. -/
def Literal.Trivial (P : Literal G) : Prop := P.side 0 = P.side 1

theorem Literal.Trivial.heldBy {P : Literal G} (trivial : P.Trivial) {x : X} {pair : F2 → X} {v : F2}
    (h : P.HeldBy x pair v) (v' : F2) : P.HeldBy x pair v' := by
  have same (b : F2) : P.side b = P.side 1 := by rcases F2.eq_zero_or_one b with rfl | rfl; exacts [trivial, rfl]
  intro j
  simpa only [HasType, same (_ + _)] using h j

/-! ## Lines -/

/-- A linear scheme for sharing a bit: the space of all pairs (secret, shares). -/
abbrev Scheme (V : Type) : Type := Submodule F2 (F2 × (V → F2))

/-- A scheme whose shares are labeled by literals. It is true if some sharing of 1 is supported on true literals, which
is to say that the other shares reveal nothing about the secret. -/
structure Line (V G : Type) where
  label : V → Literal G
  scheme : Scheme V

/-- A pair of points for each share. -/
abbrev Holding (V X : Type) : Type := V → F2 → X

/-- The points hold the literals with values that are a sharing of `s`. -/
def Line.HeldBy (A : Line V G) (x : X) (held : Holding V X) (s : F2) : Prop :=
  ∃ c, (s, c) ∈ A.scheme ∧ ∀ i, (A.label i).HeldBy x (held i) (c i)

/-- A non-interactive rule: by himself, Bob turns a holding of `A` into a holding of `B` with the same value. -/
structure Line.Yields (A B : Line V G) (x : X) (f : Holding V X → Holding V X) : Prop where
  masks : ∀ i, IsMask (B.label i).mask
  held : ∀ {held s}, A.HeldBy x held s → B.HeldBy x (f held) s

end KeysThatCompose.Derivations
