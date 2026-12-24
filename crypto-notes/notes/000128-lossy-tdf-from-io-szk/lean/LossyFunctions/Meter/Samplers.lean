import LossyFunctions.Hybrids.Observers
import Shared.Cryptography.Sampling

/-!
# Sampling circuits

A sampling circuit may fail. Only the probabilities of its outputs will matter, so it is described by these.
-/

noncomputable section
namespace LossyFunctions.Meter
open Complexity Cryptography Filter Function Regime

theorem pr_fail {Ω Y : Type} [Fintype Y] (μ : Law Ω) (X : Ω → Option Y) :
    (μ.pr fun ω => X ω = none) = 1 - ∑ y, μ.pr fun ω => X ω = some y := by
  have := (μ.map X).sum_pr
  rw [Fintype.sum_option] at this
  exact eq_sub_of_add_eq this

variable [Regime] {s t : Scale} {K K' Y Ω : Index → Type} [∀ i, Bits (K i)] [∀ i, Bits (K' i)] [∀ i, Bits (Y i)]
  [∀ i, Bits (Ω i)] [∀ i, Coins (Ω i)] {μ ν ξ : ∀ i, K i → Y i → ℝ} {P : Index → ℕ}

/-- Given the key `k` and fair coins, a small circuit outputs each `y` with probability `μ k y`, and otherwise fails. -/
def Samples (s : Scale) (μ : ∀ i, K i → Y i → ℝ) : Prop :=
  ∃ (Ω : Index → Type) (_ : ∀ i, Bits (Ω i)) (_ : ∀ i, Coins (Ω i)) (X : ∀ i, K i → Ω i → Option (Y i)),
    Small₂ s X ∧ ∀* i, ∀ k y, ((unif (Ω i)).pr fun ω => X i k ω = some y) = μ i k y

/-- The same without a key. -/
abbrev Sampled (s : Scale) (μ : ∀ i, Y i → ℝ) : Prop := Samples s fun i (_ : Unit) => μ i

namespace Samples

theorem of_small (X : ∀ i, K i → Ω i → Option (Y i)) (hX : Small₂ s X)
    (h : ∀* i, ∀ k y, ((unif (Ω i)).pr fun ω => X i k ω = some y) = μ i k y) : Samples s μ := ⟨Ω, _, ‹_›, X, hX, h⟩

theorem short (h : Samples s μ) : Short s fun i => K i × Y i := by
  obtain ⟨_, _, _, _, _, -⟩ := h
  small

theorem congr' (h : Samples s μ) (e : ∀* i, ∀ k y, ν i k y = μ i k y) : Samples s ν := by
  obtain ⟨Ω, _, _, X, hX, h⟩ := h
  exact of_small X hX ((h.and e).mono fun i h k y => by rw [h.1, h.2])

theorem congr (h : Samples s μ) (e : ∀ i k y, ν i k y = μ i k y) : Samples s ν := h.congr' (.of_forall e)

theorem comp (h : Samples s μ) (f : ∀ i, K' i → K i) (hf : Small s f) : Samples s fun i k => μ i (f i k) := by
  obtain ⟨Ω, _, _, X, hX, h⟩ := h
  exact of_small (fun i k ω => X i (f i k) ω) (by small) (h.mono fun _ h _ => h _)

theorem fix (h : Samples s μ) (k : ∀ i, K i) : Sampled s fun i => μ i (k i) :=
  h.comp (fun i (_ : Unit) => k i) (by small [h.short])

theorem keyed {μ : ∀ i, Y i → ℝ} (h : Sampled s μ) (hK : Short s K) : Samples s fun i (_ : K i) => μ i :=
  comp h (fun _ _ => ()) (by small)

theorem mem_unit (h : Samples s μ) : ∀* i, ∀ k y, 0 ≤ μ i k y ∧ μ i k y ≤ 1 := by
  obtain ⟨Ω, _, _, X, -, h⟩ := h
  exact h.mono fun i h k y => h k y ▸ ⟨Law.pr_nonneg _ _, Law.pr_le_one _ _⟩

theorem sum_le_one [∀ i, Fintype (Y i)] (h : Samples s μ) : ∀* i, ∀ k, ∑ y, μ i k y ≤ 1 := by
  obtain ⟨Ω, _, _, X, -, h⟩ := h
  refine h.mono fun i h k => ?_
  have := pr_fail (unif (Ω i)) (X i k)
  simp only [h] at this
  linarith [(unif (Ω i)).pr_nonneg fun ω => X i k ω = none]

/-- A fair coin chooses between two samplers. -/
theorem half (h : Samples s μ) (h' : Samples s ν) : Samples s fun i k y => (μ i k y + ν i k y) / 2 := by
  obtain ⟨⟨Ω, _, _, X, hX, h⟩, Ω', _, _, X', hX', h'⟩ := And.intro h h'
  refine of_small (fun i k (ω : Bool × Ω i × Ω' i) => if ω.1 then X' i k ω.2.2 else X i k ω.2.1) (by small) ?_
  filter_upwards [h, h'] with i h h' k y
  rw [pr_unif_prod, ex_unif_bool, ← h, ← h', ← pr_unif_fst (Ξ := Ω' i) fun ω => X i k ω = some y,
    ← pr_unif_snd (Ξ := Ω i) fun ω => X' i k ω = some y]
  rfl

theorem zero (h : Short s fun i => K i × Y i) : Samples s fun i (_ : K i) (_ : Y i) => (0 : ℝ) :=
  of_small (fun _ _ (_ : Unit) => none) (by small) (by simp)

theorem quarter (h : Samples s μ) (h' : Samples s ν) (h'' : Samples s ξ) :
    Samples s fun i k y => (μ i k y + ν i k y + ξ i k y) / 4 :=
  ((h.half h').half (h''.half (zero h.short))).congr fun _ _ _ => by ring

theorem add_div_four (h : Samples s μ) (h' : Samples s ν) : Samples s fun i k y => (μ i k y + ν i k y) / 4 :=
  (h.quarter h' (zero h.short)).congr (by simp)

theorem div_four (h : Samples s μ) : Samples s fun i k y => μ i k y / 4 :=
  (h.add_div_four (zero h.short)).congr (by simp)

/-- The output `y` is kept with probability `w k y / 2 ^ P`. -/
theorem thin [∀ i, Data (Y i)] (h : Samples s μ) (w : ∀ i, K i → Y i → ℕ)
    (hw : SmallNat s fun i (p : K i × Y i) => w i p.1 p.2)
    (hP : Poly s P) (le : ∀* i, ∀ k y, w i k y ≤ 2 ^ P i) : Samples s fun i k y => μ i k y * (w i k y / 2 ^ P i) := by
  obtain ⟨Ω, _, _, X, hX, h⟩ := h
  refine of_small
    (fun i k (ω : Ω i × Str (P i)) => (X i k ω.1).elim none fun y => if num ω.2 < w i k y then some y else none)
    (by small) ?_
  filter_upwards [h, le] with i h le k y
  rw [← h, ← pr_num_below (le k y), ← Law.pr_prod_and, unif_prod_unif]
  refine Law.pr_congr _ fun ω => ?_
  rcases X i k ω.1 with _ | y'
  · simp
  · by_cases e : y' = y <;> simp [e]

theorem scale [∀ i, Data (Y i)] (h : Samples s μ) (w : Index → ℕ) (hP : Poly s P) (le : ∀* i, w i ≤ 2 ^ P i) :
    Samples s fun i k y => μ i k y * (w i / 2 ^ P i) :=
  h.thin (fun i _ _ => w i) (.const w h.short ⟨P, hP, le⟩) hP (le.mono fun _ le _ _ => le)

/-- The sampler is run only if a random test succeeds. -/
theorem guard (h : Samples s μ) (p : ∀ i, K i → Ω i → Prop) (hp : Small₂ s p) :
    Samples s fun i k y => μ i k y * (unif (Ω i)).pr (p i k) := by
  classical
  obtain ⟨Ω', _, _, X, hX, h⟩ := h
  refine of_small (fun i k (ω : Ω' i × Ω i) => if p i k ω.2 then X i k ω.1 else none) (by small)
    (h.mono fun i h k y => ?_)
  rw [← h, ← Law.pr_prod_and, unif_prod_unif]
  exact Law.pr_congr _ fun ω => by by_cases e : p i k ω.2 <;> simp [e]

variable [∀ i, Data (Y i)] [∀ i, DecidableEq (Y i)]

theorem swap (h : Samples s μ) (a b : ∀ i, Y i) : Samples s fun i k y => μ i k (Equiv.swap (a i) (b i) y) := by
  obtain ⟨Ω, _, _, X, hX, h⟩ := h
  refine of_small (fun i k ω => (X i k ω).map fun y => Equiv.swap (a i) (b i) y) (by small) (h.mono fun i h k y => ?_)
  rw [← h]
  exact Law.pr_congr _ fun ω => by cases X i k ω <;> simp [Equiv.swap_apply_eq_iff]

omit [∀ i, Data (Y i)] in
theorem point (hY : Short s Y) (a : ∀ i, Y i) : Sampled s fun i y => if y = a i then 1 else 0 :=
  of_small (fun i _ (_ : Unit) => some (a i)) (by small) (.of_forall fun i _ y => by
    by_cases e : y = a i <;> simp [e, @eq_comm _ (a i)])

omit [∀ i, Data (Y i)] [∀ i, DecidableEq (Y i)] in
/-- All samplers can be put in one format, with `t` coins and `t` gates. -/
theorem exists_standard (h : Samples s μ) (st : s ≪ t) : ∃ X : ∀ i, K i → Str (t i) → Option (Y i), Small₂ t X ∧
    ∀* i, ∀ k, HasCirc (X i k) (t i) ∧ ∀ y, ((unif (Str (t i))).pr fun ω => X i k ω = some y) = μ i k y := by
  obtain ⟨Ω, _, _, X, hX, h⟩ := h
  let coins (i) (x : Str (t i)) : Ω i := ofStr (fit _ x)
  have wires (i) : IsProj (coins i) := isProj_ofStr.comp isProj_resize
  have uniform : ∀* i, law (coins i) = unif (Ω i) :=
    (hX.dom.right.poly.le st).mono fun i le => (law_comp (law_fit le) ofStr).trans law_ofStr
  clear_value coins
  have := Small.of_isProj (s := t) wires (by small) (by small)
  obtain ⟨p, hp, circuit⟩ := hX.circuit
  refine ⟨fun i k x => X i k (coins i x), by small, ?_⟩
  filter_upwards [h, uniform, circuit, hp.le st] with i h uniform circuit le k
  exact ⟨(circuit.comp_proj (.prodMk (.const k) (wires i))).mono le,
    fun y => (pr_unif_comp uniform fun ω => X i k ω = some y).trans (h k y)⟩

end Samples

end LossyFunctions.Meter
