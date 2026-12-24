import PlantedClique.Key.Sizes
import PlantedClique.Parameters.Large

/-!
# The patterns that the parties use (Construction 12.3)

A run may take `r` rounds, and the security parameter λ is called `n`. It is not the paper's n, which is `Params.n`. For
each number of nodes the parties take the largest parameters with m ≤ λ. If these are admissible, and a run fits in `r`
rounds, they use every pattern on that many nodes.

Our parameters are sparser than the paper's, since ℓ is a power of two. From one choice to the next, `m` is squared. So
the largest choice is the one with √λ < m ≤ λ, and we do without the paper's m = Ω(λ).
-/

noncomputable section

namespace PlantedClique

open Complexity Filter

/-- **Step 2 of Construction 12.3.** A pattern that the parties use, together with its parameters. -/
structure UsedPattern (r n : ℕ) : Type where
  /-- Admissible parameters. -/
  params : Params
  /-- Any pattern on their nodes. -/
  pattern : Pattern params.v
  /-- A run has at most `r` rounds. -/
  rounds_le : params.R ≤ r
  /-- The parties can afford a polynomial in `m`. -/
  m_le : params.m ≤ n
  /-- A polynomial bound on Eve is also a polynomial in `m`. -/
  lt_m_sq : n < params.m ^ 2

/-! ## Every pattern is used in the end -/

/-- Doubling ℓ squares `m`. So from any parameters with `m ≤ N` we reach some with `m ≤ N < m²`, for the same nodes. -/
theorem Params.exists_largest (L₀ : Params) {N : ℕ} (le : L₀.m ≤ N) :
    ∃ L : Params, L.v = L₀.v ∧ L.m ≤ N ∧ N < L.m ^ 2 := by
  have grows (L : Params) : L.m < L.m ^ 2 := by nlinarith only [L.le_ℓ.trans L.ℓ_le_m]
  induction N, le using Nat.le_induction with
  | base => exact ⟨L₀, rfl, le_rfl, grows L₀⟩
  | succ N _ ih =>
    obtain ⟨L, same, low, high⟩ := ih
    by_cases still : N + 1 < L.m ^ 2
    · exact ⟨L, same, by omega, still⟩
    let next : Params := ⟨L.v, L.b + 1, L.nodes, L.admissible.trans (Nat.pow_le_pow_right two_pos L.b.le_succ)⟩
    have square : next.m = L.m ^ 2 := by simp only [m, n, ℓ, p, next, ← pow_mul]; exact congrArg (2 ^ ·) (by ring)
    exact ⟨next, same, by omega, by have := grows next; omega⟩

namespace UsedPattern

/-- Suppose that, for all large parameters, some pattern on the nodes 0, ..., v has the property `P`. Then for a large
enough `r` and all large `n`, so does one of the patterns that are used. -/
theorem eventually_exists {v : ℕ} (nodes : 1 ≤ v) {P : ∀ L : Params, Pattern L.v → Prop}
    (h : ∀ᶠ L in Params.large, L.v = v → ∃ H, P L H) :
    ∃ r₀, ∀ᶠ n in atTop, ∀ r ≥ r₀, ∃ H : UsedPattern r n, P H.params H.pattern := by
  obtain ⟨least, h⟩ := eventually_atTop.1 (eventually_comap.1 h)
  -- The numbers `p` and `R` depend only on `v`, so we can read them off any admissible parameters.
  let L₀ : Params := ⟨v, _, nodes, Nat.lt_two_pow_self.le⟩
  refine ⟨L₀.R, ?_⟩
  filter_upwards [eventually_ge_atTop L₀.m, eventually_ge_atTop ((least ^ L₀.p) ^ 2)] with n affordable beyond r enough
  obtain ⟨L, same, low, high⟩ := L₀.exists_largest affordable
  have factors : L.p = L₀.p := by simp only [Params.p, same]
  have rounds : L.R ≤ r := by simpa only [Params.R_def, factors] using enough
  have large : least ≤ L.n := le_of_not_gt fun small => high.not_ge <|
    calc L.m ^ 2 ≤ (least ^ L₀.p) ^ 2 := by rw [Params.m, factors]; gcongr
      _ ≤ n := beyond
  obtain ⟨H, good⟩ := h _ large L rfl same
  exact ⟨⟨L, H, rounds, low, high⟩, good⟩

/-! ## The parties can list them -/

/-- What a machine writes down: the parameters and the pattern. -/
def toPair {r n : ℕ} (H : UsedPattern r n) : Σ L : Params.UpTo n, Pattern L.val.v := ⟨⟨H.params, H.m_le⟩, H.pattern⟩

theorem toPair_injective {r n : ℕ} : Function.Injective (toPair (r := r) (n := n)) := by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl

instance {r n : ℕ} : Coded (UsedPattern r n) := .comap toPair toPair_injective

instance {r n : ℕ} : Fintype (UsedPattern r n) := .ofInjective toPair toPair_injective

variable {α : Type} {e : α → Tree} {r n : α → ℕ} {H : ∀ a, UsedPattern (r a) (n a)}

@[ptime] theorem ptime_params (hH : PTime e H) : PTime e fun a => (H a).params := PTree.fst hH

@[ptime] theorem ptime_pattern (hH : PTime e H) : PTime e fun a => (H a).pattern := PTree.snd hH

/-- The parties go through all parameters with `m ≤ n` and all patterns for them, and test the other two conditions. -/
theorem listed (hr : PTime e r) (hn : PTime e n) : Listed e fun a => UsedPattern (r a) (n a) := by
  have pairs : Listed e fun a => Σ L : Params.UpTo (n a), Pattern L.val.v :=
    (Params.listed hn).sigma (δ := fun _ L => Pattern L.val.v) (Pattern.listed (by ptime))
  let Kept (a : α) := {c : Σ L : Params.UpTo (n a), Pattern L.val.v // c.1.val.R ≤ r a ∧ n a < c.1.val.m ^ 2}
  let used (a : α) : Kept a → UsedPattern (r a) (n a) | ⟨⟨⟨L, le⟩, H⟩, kept⟩ => ⟨L, H, kept.1, le, kept.2⟩
  exact .of_surjective (f := used) (.subtype pairs (by ptime)) PTree.self.snd
    fun _ H => ⟨⟨H.toPair, H.rounds_le, H.lt_m_sq⟩, rfl⟩

end UsedPattern

end PlantedClique
