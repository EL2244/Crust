import Superlinear.Networks.Basic
import Superlinear.Sums.Easy
import Superlinear.Halving.Powers

/-! # The four steps of a stage

    bundled sum → static network → network of small total load → static network of large degree → bundled sum

The paper turns an object of each kind into a few objects of the next kind, and keeps count of their number, their
errors and their auxiliary bits. Here `Easy` keeps that count, in one number that we call the *cost*. So each step is
stated backwards: if all objects of the next kind are easy, then so are all objects of this kind, at a somewhat higher
cost. The first three steps are unconditional. The last one needs cheap translations.

Bundled sums, which are defined at the end of `Networks/Basic.lean`, take the place of the static networks of degree 128
with which the paper's stages begin and end. This file only states the steps. `Halving/Stage.lean` puts them
together. -/

noncomputable section
namespace Superlinear
open Complexity Finset Translations

/-! ## What stays fixed during a stage -/

theorem Budget.Allows.fewer {t : Budget} {k k' : ℕ} (h : t.Allows (Word k)) (le : k' ≤ k := by omega) :
    t.Allows (Word k') := by
  simp only [Budget.Allows, card_word] at h ⊢
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ (two_pow_le le)) (two_pow_le le)).trans h

/-- One unit of bookkeeping pays for the counters of `2 ^ dim` sites, and also for one gate at each node, if a site
has `nodes` nodes. The second condition is the paper's (Node count). -/
structure Budget.Affords (t : Budget) (dim nodes : ℕ) : Prop where
  sites : t.Allows (Word dim)
  nodes : nodes * 2 ^ dim ≤ t.unit

/-- The counterpart of the paper's reference parameters. The stage began with bundles of `2 ^ h` bits, whose tables
read `r` bits of the data. Its tensors will have fewer than `2 ^ (3 * h)` binary digits, and a counter is long enough
to add up this number over all nodes. -/
structure Frame where
  budget : Budget
  (h r : ℕ)
  r_pos : 0 < r
  counters : budget.unit * 2 ^ (3 * h) ≤ 2 ^ budget.w

/-! ## Three kinds of objects

All of them have `2 ^ dim` sites, and the numbers of bundles and nodes are those of one site. The number `tame` is the
constant in the bounds that do not matter. It may depend on the number of saving steps, but not on the network. -/

/-- All bundled sums of this size are easy. A bundle has `thickness` bits, and its table also reads `reads` bits of the
data. The number `bundles` bounds the bundles that have a table, and also the size of the circuit, whose gates and
variables make thick wires too. -/
def Budget.BundlesAreEasy (t : Budget) (dim bundles thickness reads cost : ℕ) : Prop :=
  ∀ (Δ : Type) [Bits Δ] (A : Translations (Word dim) Δ) (F : Δ → ℝ),
    IsBundledSum A thickness bundles reads F → Easy t A cost (fun _ => True) F

/-- All networks of this size are easy, if every wire always has `load` bits. -/
def Frame.StaticAreEasy (f : Frame) (dim nodes degree load tame cost : ℕ) : Prop :=
  ∀ (Δ : Type) [Bits Δ] (A : Translations (Word dim) Δ) (N : Network (Word dim) Δ),
    Fintype.card N.Node ≤ nodes → N.DegreeAtMost degree → N.IsStatic load → N.Tame (2 ^ f.h) f.r tame →
    Easy f.budget A cost (fun _ => True) (N.contraction A)

/-- All networks of this size, with at most `load` bits on a wire, are easy on the data for which they are *light*: all
wires at all sites together have at most `total` bits. -/
def Frame.LightAreEasy (f : Frame) (dim nodes degree load total tame cost : ℕ) : Prop :=
  ∀ (Δ : Type) [Bits Δ] (A : Translations (Word dim) Δ) (N : Network (Word dim) Δ),
    Fintype.card N.Node ≤ nodes → N.DegreeAtMost degree → (∀ e δ, N.load e δ ≤ load) → N.Tame (2 ^ f.h) f.r tame →
    Easy f.budget A cost (fun δ => N.totalLoad A δ ≤ total) (N.contraction A)

/-! ## The steps -/

/-- **Section 10.** A bundled sum is a static network of bounded degree, with at most eight nodes for each bundle. -/
def BundlesAreNetworks : Prop :=
  ∀ (f : Frame) (k n g : ℕ), 0 < n →
    f.StaticAreEasy (dim := k) (nodes := 8 * n) (degree := 128) (load := 2 ^ f.h) (tame := 128) (cost := g) →
    f.budget.BundlesAreEasy (dim := k) (bundles := n) (thickness := 2 ^ f.h) (reads := f.r) (cost := g)

/-- **Section 11, as it is used in Step 1 of Lemma 15.1.** Saving steps bring the total load down to the number of all
nodes times the load of a wire, divided by any given `2 ^ s`.

The price is that `2 ^ a` sites become one, and that the degree rises to a number `2 ^ d` that may be doubly exponential
in `s`. But there are correspondingly few nodes. Neither the number of nodes times the degree nor the load of a wire
grows by more than a fixed power `2 ^ (M * s)` of the saving. -/
def CrossingsSaveBits : Prop :=
  ∃ M, ∀ s > 0, ∃ a c d, d ≤ 2 ^ (M * s) ∧ ∀ (f : Frame) (k n g : ℕ), c ≤ f.h → f.budget.Affords (k + a) n →
    f.LightAreEasy (dim := k) (nodes := 2 ^ (M * s) * (2 ^ a * n) / 2 ^ d) (degree := 2 ^ d)
      (load := 2 ^ (M * s) * 2 ^ f.h) (total := n * 2 ^ (k + a) * 2 ^ f.h / 2 ^ s) (tame := c) (cost := g) →
    f.StaticAreEasy (dim := k + a) (nodes := n) (degree := 128) (load := 2 ^ f.h) (tame := 128) (cost := c * (g + f.h))

/-- **Section 12.** A node with `2 ^ d` wires of at most `y` bits has room for `2 ^ d * y` bits. Suppose that the total
load would fill only `n` of the `2 ^ i * n` nodes at each site. Then it can be moved to `(i + 1) * n` nodes with
`2 ^ c₀` times as much room, and spread evenly over their wires.

The new degree `2 ^ v` may be any number that is large enough, and the new load `u` is correspondingly small. -/
def LoadsCanBeBalanced : Prop :=
  ∃ c₀, ∀ i d v c, 2 ^ (c₀ * (i + 1)) * (d + 1) ≤ v → ∃ c', ∀ (f : Frame) (k n y u g : ℕ),
    0 < u → u ≤ 2 ^ f.h → 2 ^ c₀ * (2 ^ d * y) ≤ 2 ^ v * u → 4 * 2 ^ k ≤ n → f.budget.Affords k n →
    f.StaticAreEasy (dim := k) (nodes := (i + 1) * n) (degree := 2 ^ v) (load := u) (tame := c') (cost := g) →
    f.LightAreEasy (dim := k) (nodes := 2 ^ i * n) (degree := 2 ^ d) (load := y) (total := n * 2 ^ k * (2 ^ d * y))
      (tame := c) (cost := g + c')

/-- **Section 13.** A static network of degree `2 ^ v` becomes a bundled sum with `2 ^ j` times as many bits as its
nodes have room for. For this `2 ^ v` sites become one, and their copies of a wire become one bundle.

The hypotheses follow Lemma 13.1: the bundles were thick, there are many nodes, the numbers are short, the bookkeeping
can afford the nodes, and an error that is exponentially small in the number of bits is accurate enough. The last one
takes the place of (Few auxiliary bits). Our `v` is the paper's `3v`. -/
def DegreeCanBeRestored (v j : ℕ) : Prop :=
  ∃ c₀, ∀ (f : Frame) (k m u c g : ℕ), c ≤ f.h → c₀ + u + k ≤ m → j + v + u ≤ 3 * f.h →
    f.budget.Affords (k + v) (2 ^ m) → f.budget.accuracy ≤ 2 ^ (m + v + (v + u + k)) →
    f.budget.BundlesAreEasy (dim := k) (bundles := 2 ^ (j + (m + v))) (thickness := 2 ^ (v + u))
      (reads := c * f.r + 3 * f.h) (cost := g) →
    f.StaticAreEasy (dim := k + v) (nodes := 2 ^ m) (degree := 2 ^ v) (load := 2 ^ u) (tame := c)
      (cost := g + c₀ * (f.h + 1))

/-! ## Smaller objects are easy too -/

variable {t : Budget} {f : Frame} {k k' m m' n n' l r r' D T T' c g g' : ℕ}

theorem Budget.Affords.fewer (h : t.Affords k (2 ^ m)) (sites : k' ≤ k := by omega)
    (nodes : m' + k' ≤ m + k := by omega) : t.Affords k' (2 ^ m') :=
  ⟨h.sites.fewer sites, le_trans (by compare_exponents) h.nodes⟩

theorem Budget.BundlesAreEasy.mono (easy : t.BundlesAreEasy k n l r g) (bundles : n' ≤ n) (reads : r' ≤ r)
    (cost : g ≤ g') : t.BundlesAreEasy k n' l r' g' :=
  fun Δ _ A F bundled => (easy Δ A F (bundled.mono bundles reads)).mono cost

theorem Frame.StaticAreEasy.mono (easy : f.StaticAreEasy k n D l c g) (nodes : n' ≤ n) :
    f.StaticAreEasy k n' D l c g :=
  fun Δ _ A N few => easy Δ A N (few.trans nodes)

theorem Frame.LightAreEasy.mono (easy : f.LightAreEasy k n D l T c g) (nodes : n' ≤ n) (total : T' ≤ T)
    (cost : g ≤ g') : f.LightAreEasy k n' D l T' c g' :=
  fun Δ _ A N few degree loads tame =>
    (easy Δ A N (few.trans nodes) degree loads tame).weaken cost fun _ light => ⟨light.trans total, rfl⟩

end Superlinear
