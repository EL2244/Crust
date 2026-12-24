import EarlyWarning.Background.Divergence
import EarlyWarning.Background.RandomLists
import Shared.Probability.Divergence.Information
import Shared.Probability.Entropy.Shearer

/-!
# Shearer's inequality for lists (Lemma 6.1)

If a set of lists is closed under reordering, then the entries of a uniform element of it are exchangeable. So the first `b` of its
`R` entries have at least a fraction `b / R` of the total entropy, and at most this fraction of the divergence from the uniform
distribution.
-/

noncomputable section
namespace EarlyWarning.Tests
open Real

variable {Ω : Type} {S : Set (List Ω)}

/-- The set is closed under reordering a list. -/
def Reorderable (S : Set (List Ω)) : Prop := ∀ x ∈ S, ∀ y : List Ω, y.Perm x → y ∈ S

/-- The lists that complete `x` to a list in `S`. -/
def completions (S : Set (List Ω)) (x : List Ω) : Set (List Ω) := Language.leftQuotient S x

@[simp] theorem mem_completions {x z : List Ω} : z ∈ completions S x ↔ x ++ z ∈ S := Iff.rfl

theorem Reorderable.completions (h : Reorderable S) (x : List Ω) : Reorderable (completions S x) :=
  fun _ hz _ perm => h _ hz _ (perm.append_left x)

theorem _root_.EarlyWarning.DownwardClosed.reorderable (h : DownwardClosed S) : Reorderable S :=
  fun x hx y perm => h x hx y (.inl perm)

theorem _root_.EarlyWarning.DownwardClosed.mem_of_append (h : DownwardClosed S) {x z : List Ω} (hz : x ++ z ∈ S) : x ∈ S :=
  h _ hz x (.inr (List.sublist_append_left x z))

/-! ## Densities -/

variable [Finite Ω] [Nonempty Ω]

theorem density_nonneg (S : Set (List Ω)) (v : ℕ) : 0 ≤ density S v := Law.pr_nonneg _ _

theorem density_le_one (S : Set (List Ω)) (v : ℕ) : density S v ≤ 1 := Law.pr_le_one _ _

theorem density_add (S : Set (List Ω)) (b m : ℕ) :
    density S (b + m) = (randomList Ω b).ex fun z => density (completions S z) m := by
  rw [density, randomList_add]
  rfl

theorem _root_.EarlyWarning.DownwardClosed.mem_of_density_pos (h : DownwardClosed S) {x : List Ω} {m : ℕ}
    (pos : 0 < density (completions S x) m) : x ∈ S :=
  (Law.exists_of_pr_pos _ pos).elim fun _ hz => h.mem_of_append hz

/-- The set has density `2 ^ (-rate S R * R)` among the lists of `R` errors. This is the paper's `σ / R`. -/
def rate (S : Set (List Ω)) (R : ℕ) : ℝ := -logb 2 (density S R) / R

/-! ## A uniform element of the set -/

variable {R b m : ℕ}

/-- The entries of a uniform list of `R` errors in `S`. -/
def uniformIn (S : Set (List Ω)) (R : ℕ) : Law (Fin R → Ω) := (unif _).cond (List.ofFn · ∈ S)

theorem Reorderable.exchangeable (h : Reorderable S) (σ : Equiv.Perm (Fin R)) : (uniformIn S R).map (· ∘ σ) = uniformIn S R := by
  have same (x : Fin R → Ω) : List.ofFn (x ∘ σ) ∈ S ↔ List.ofFn x ∈ S :=
    ⟨fun hx => h _ hx _ (σ.ofFn_comp_perm x).symm, fun hx => h _ hx _ (σ.ofFn_comp_perm x)⟩
  simpa only [uniformIn, same, unif_map, law_bijective σ.bijective.comp_right] using
    ((unif (Fin R → Ω)).cond_map (· ∘ σ) (List.ofFn · ∈ S)).symm

/-- The first `b` entries of a uniform list in `S` are `z` with a probability proportional to the density of the completions of `z`. -/
theorem uniformIn_map_first (pos : 0 < density S (b + m)) : (uniformIn S (b + m)).map (· ∘ Fin.castAddEmb m) =
    weighted (unif _) (fun z => density_nonneg (completions S (List.ofFn z)) m) (pos.trans_eq (density_add S b m)) := by
  classical
  refine Law.ext' fun φ => ?_
  rw [Law.ex_map, uniformIn, Law.ex_cond (E := (List.ofFn · ∈ S)) pos, ex_weighted]
  refine congrArg₂ (· / ·) ?_ (density_add S b m)
  rw [← ex_unif_equiv (Fin.appendEquiv b m), ex_unif_pair]
  simp [Fin.appendEquiv, Function.comp_def, Law.ex_ite, density, randomList]

/-- Any `b` out of `R` exchangeable entries have at most a fraction `b / R` of the divergence from the uniform distribution. -/
theorem klDiv_le_share {ι κ : Type} [Fintype ι] [Fintype κ] {μ : Law (ι → Ω)} (h : ∀ σ : Equiv.Perm ι, μ.map (· ∘ σ) = μ) (f : κ ↪ ι) :
    Fintype.card ι * klDiv (μ.map (· ∘ f)) (unif _) ≤ Fintype.card κ * klDiv μ (unif _) := by
  classical
  have := Fintype.ofFinite Ω
  have share : Fintype.card κ * μ.entropy ≤ Fintype.card ι * (μ.map (· ∘ f)).entropy := by
    rw [← Finset.card_univ, ← Finset.card_map f]
    refine (μ.han_exchangeable (fun i x => x i) h _).trans ?_
    gcongr
    refine μ.entropy_map_mono _ _ fun x _ y _ same => funext fun ⟨i, hi⟩ => ?_
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
    exact congrFun same j
  simp only [klDiv_unif, Fintype.card_fun, Nat.cast_pow, logb_pow]
  linear_combination log 2 * share

/-- **Lemma 6.1.** The divergence of the first `b` entries from the uniform distribution is at most `σ b / R`, where `R = b + m`. -/
theorem shearer (h : Reorderable S) (long : 0 < b + m) (pos : 0 < density S (b + m)) :
    divergence (randomList Ω b) (fun z => density (completions S z) m) ≤ rate S (b + m) * b := by
  have share := klDiv_le_share h.exchangeable (Fin.castAddEmb (n := b) m)
  rw [uniformIn_map_first pos, show klDiv (uniformIn S (b + m)) (unif _) = -log (density S (b + m)) from klDiv_cond_self pos,
    Fintype.card_fin, Fintype.card_fin, ← le_div_iff₀' (Nat.cast_pos.2 long)] at share
  refine (divergence_eq_klDiv (unif (Fin b → Ω)) _ _).trans_le ((div_le_div_of_nonneg_right share log_two_pos.le).trans_eq ?_)
  rw [rate, logb]
  ring

end EarlyWarning.Tests
