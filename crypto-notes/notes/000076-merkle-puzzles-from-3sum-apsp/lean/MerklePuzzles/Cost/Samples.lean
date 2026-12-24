import MerklePuzzles.Cost.Search
import Shared.Probability.Basic

/-!
# Randomized maps of cost `n ^ (a + o(1))`

Fair coins cannot give an exactly uniform residue modulo an odd prime. So the model only has to come within a negligible
distance of each distribution. The mathematics can then use exact distributions throughout.
-/

noncomputable section
namespace MerklePuzzles

variable [Scale] [Model] {I J X Y Z : ℕ → Type} [∀ N, Stored (X N)] [∀ N, Stored (Y N)] [∀ N, Stored (Z N)]
  {a b c s t : ℝ}

/-- A fast map of the input and of fair coins has, up to a negligible distance, the distribution `f`. -/
structure Samples (a : ℝ) (f : ∀ N, X N → Law (Y N)) : Prop where
  sampler : ∃ (r : ℕ → ℕ) (g : ∀ N, X N × (Fin (r N) → Bool) → Y N) (ε : ℕ → ℝ),
    Param r ∧ Grows r a ∧ Fast a g ∧ Negligible ε ∧ ∀ N x, Close (ε N) (f N x) (law fun coins => g N (x, coins))
  input : Sized X a

theorem Sized.coins (r : ℕ → ℕ) [Param r] [Grows r a] : Sized (fun N => Fin (r N) → Bool) a := .infer

theorem Fast.samples {f : ∀ N, X N → Y N} (h : Fast a f) : Samples a fun N x => Law.pure (f N x) :=
  have := h.input
  have := h.nonneg
  ⟨⟨fun _ => 0, fun N p => f N p.1, _, inferInstance, .infer, h.comp .of_local, .zero, fun N x E => by simp [law]⟩,
    h.input⟩

namespace Samples
variable {f : ∀ N, X N → Law (Y N)}

theorem output (h : Samples a f) : Sized Y a := let ⟨_, _, _, _, _, fast, _⟩ := h.sampler; fast.output

theorem nonneg (h : Samples a f) : 0 ≤ a := h.input.nonneg

theorem mono (h : Samples a f) (le : a ≤ b := by exponents) : Samples b f :=
  let ⟨r, g, ε, param, grows, fast, rest⟩ := h.sampler
  ⟨⟨r, g, ε, param, grows.mono le, fast.mono le, rest⟩, h.input.mono le⟩

theorem of_eq {f' : ∀ N, X N → Law (Y N)} (h : Samples a f) (eq : ∀ N x, f N x = f' N x) : Samples a f' := by
  rwa [show f = f' from funext fun N => funext (eq N)] at h

/-- Draw from `f`, and go on with the input and the result. -/
protected theorem bind {k : ∀ N, X N → Y N → Law (Z N)} (hf : Samples a f)
    (hk : Samples a fun N (p : X N × Y N) => k N p.1 p.2) : Samples a fun N x => (f N x).bind (k N x) := by
  obtain ⟨r, g, ε, _, _, fast, small, close⟩ := hf.sampler
  obtain ⟨r', g', ε', _, _, fast', small', close'⟩ := hk.sampler
  have grows : Grows (fun N => r N + r' N) a := .infer
  have input := hf.input.prod (Sized.coins fun N => r N + r' N)
  have early := fast.comp (Local.fast (f := fun N (p : X N × (Fin (r N + r' N) → Bool)) =>
    (p.1, fun i : Fin (r N) => p.2 ⟨i, by omega⟩)) (by locality) input fast.input)
  have late := fast'.comp (early.step (hZ := fast'.input)
    (fun N p y => ((p.1, y), fun i : Fin (r' N) => p.2 ⟨r N + i, by omega⟩)) (le := le_rfl))
  refine ⟨⟨_, _, _, inferInstance, grows, late, small.add small', fun N x => ?_⟩, hf.input⟩
  convert (close N x).bind_bind fun y => close' N (x, y) using 1
  refine Law.ext' fun φ => ?_
  exact (ex_unif_equiv ((Equiv.arrowCongr finSumFinEquiv.symm (.refl Bool)).trans (Equiv.sumArrowEquivProdArrow ..))
    fun p => φ (g' N ((x, g N (x, p.1)), p.2))).trans (ex_unif_pair _)

/-- Prepare the input by a fast map. -/
theorem comp {u : ∀ N, Z N → X N} (h : Samples a f) (hu : Fast a u) : Samples a fun N z => f N (u N z) := by
  obtain ⟨r, g, ε, param, grows, fast, small, close⟩ := h.sampler
  have input := hu.input.prod (Sized.coins r)
  exact ⟨⟨r, _, ε, param, grows,
    fast.comp ((hu.comp (Local.id.fst.fast input hu.input)).pair (Local.id.snd.fast input (.coins r))), small,
    fun N z => close N (u N z)⟩, hu.input⟩

/-- Apply a fast map to the input and the result. -/
protected theorem map {g : ∀ N, X N → Y N → Z N} (hf : Samples a f) (hg : Fast a fun N (p : X N × Y N) => g N p.1 p.2) :
    Samples a fun N x => (f N x).map (g N x) := hf.bind (k := fun N x y => .pure (g N x y)) hg.samples

/-- Follow `f` by a local step, which sees both the input and the result. -/
theorem step (hf : Samples a f) (g : ∀ N, X N → Y N → Z N) [hZ : Sized Z t]
    (h : Local fun N (p : X N × Y N) => g N p.1 p.2 := by locality) (le : t ≤ a := by exponents) :
    Samples a fun N x => (f N x).map (g N x) := hf.map (h.fast (hf.input.prod hf.output) (hZ.mono le))

variable [∀ N, Stored (J N)] [∀ N, Numbered (J N)] [Index J] [∀ N, Finite (J N)]

/-- Independent calls. Their costs add up, and so do their distances. -/
theorem batch [j : Count J c] (h : Samples b f) :
    Samples (c + b) fun N (x : J N → X N) => Law.pi fun j => f N (x j) := by
  obtain ⟨r, g, ε, _, _, fast, small, close⟩ := h.sampler
  have := h.input
  have deal : Fast (c + b) fun N (p : (J N → X N) × (Fin (count (J N × Fin (r N))) → Bool)) (j : J N) =>
    (p.1 j, fun i : Fin (r N) => p.2 (number (j, i))) := .of_local
  refine ⟨⟨_, _, _, inferInstance, .infer, deal.each fast, small.mul j.grows.poly, fun N x => ?_⟩, .infer⟩
  have : Fintype (J N) := Fintype.ofFinite _
  have all := Close.pi fun j => close N (x j)
  rw [Finset.sum_const, Finset.card_univ, card_eq_count, nsmul_eq_mul, ← law_pi_eq_pi] at all
  convert all using 1
  exact Law.ext' fun φ => ex_unif_equiv ((Equiv.arrowCongr number.symm (.refl Bool)).trans (Equiv.curry ..))
    fun coins : J N → Fin (r N) → Bool => φ fun j => g N (x j, coins j)

/-- Call `f` on every entry of a table, with fresh coins each time. -/
theorem each {u : ∀ N, Z N → J N → X N} [Count J c] (hu : Fast a u) (h : Samples b f) (le : c + b ≤ a := by exponents) :
    Samples a fun N z => Law.pi fun j => f N (u N z j) := ((h.batch (J := J)).mono le).comp hu

end Samples

end MerklePuzzles
