import LogDepthKeys.Classes.Definitions
import Shared.Complexity.Math.F2
import Shared.Complexity.Circuit.Bool
import Shared.Complexity.Boolean.Depth

/-!
# The depth of one quantity in others

A quantity is a bit that depends on some state `x`, such as the coins of an execution. Sums, products and majorities of
`2 ^ k` quantities add `O(k)` to the depth.
-/

noncomputable section

namespace LogDepthKeys

open Complexity Finset

variable {X X' ι κ : Type} {S S' : Set (X → F2)} {d e k : ℕ} {f g : X → F2}

/-- `HasDepth S d f`: a formula of depth at most `d` computes `f` from the quantities in `S`. -/
inductive HasDepth (S : Set (X → F2)) : ℕ → (X → F2) → Prop
  | input {d : ℕ} {f : X → F2} : f ∈ S → HasDepth S d f
  | const {d : ℕ} (c : F2) : HasDepth S d fun _ => c
  | gate {d : ℕ} {f g : X → F2} (op : F2 → F2 → F2) :
      HasDepth S d f → HasDepth S d g → HasDepth S (d + 1) fun x => op (f x) (g x)

/-- The bits of a string that depends on the state. -/
def bitsOf (t : X → ι → F2) : Set (X → F2) := Set.range fun i x => t x i

theorem mem_bitsOf (t : X → ι → F2) (i : ι) : (fun x => t x i) ∈ bitsOf t := ⟨i, rfl⟩

/-- The input bits, when the state is a string. -/
abbrev coords (ι : Type) : Set ((ι → F2) → F2) := bitsOf fun x => x

namespace HasDepth

theorem bit (t : X → ι → F2) (i : ι) : HasDepth (bitsOf t) d fun x => t x i := .input ⟨i, rfl⟩

theorem coord (i : ι) : HasDepth (coords ι) d fun x => x i := .input ⟨i, rfl⟩

theorem mono (h : HasDepth S d f) (hde : d ≤ e) : HasDepth S e f := by
  induction h generalizing e with
  | input hf => exact .input hf
  | const c => exact .const c
  | gate op _ _ ihf ihg =>
    obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    exact .gate op (ihf (by omega)) (ihg (by omega))

theorem congr (h : HasDepth S d f) (e : ∀ x, g x = f x) : HasDepth S d g := (funext e : g = f) ▸ h

/-- Depths add when formulas are substituted for the inputs of a formula. -/
theorem subst {T : Set (X' → F2)} (h : HasDepth S d f) (π : X' → X) (hS : ∀ w ∈ S, HasDepth T e fun x => w (π x)) :
    HasDepth T (e + d) fun x => f (π x) := by
  induction h with
  | input hf => exact (hS _ hf).mono (by omega)
  | const c => exact .const c
  | gate op _ _ ihf ihg => exact .gate op ihf ihg

theorem trans (h : HasDepth S d f) (hS : ∀ w ∈ S, HasDepth S' e w) : HasDepth S' (e + d) f := h.subst id hS

/-- A change of the state. -/
theorem comap {T : Set (X' → F2)} (h : HasDepth S d f) (π : X' → X) (hS : ∀ w ∈ S, (fun x => w (π x)) ∈ T) :
    HasDepth T d fun x => f (π x) :=
  (h.subst (e := 0) π fun w hw => .input (hS w hw)).mono (by omega)

theorem of_subset (h : HasDepth S d f) (hS : S ⊆ S') : HasDepth S' d f := h.comap id hS

/-- A function of a string, applied to quantities. -/
theorem apply {F : (ι → F2) → F2} (h : HasDepth (coords ι) d F) {a : X → ι → F2}
    (ha : ∀ i, HasDepth S e fun x => a x i) : HasDepth S (e + d) fun x => F (a x) :=
  h.subst a (Set.forall_mem_range.2 ha)

theorem add (hf : HasDepth S d f) (hg : HasDepth S d g) : HasDepth S (d + 1) fun x => f x + g x := .gate _ hf hg

theorem mul (hf : HasDepth S d f) (hg : HasDepth S d g) : HasDepth S (d + 1) fun x => f x * g x := .gate _ hf hg

theorem const_mul (c : F2) (hf : HasDepth S d f) : HasDepth S d fun x => c * f x := by
  rcases F2.eq_zero_or_one c with rfl | rfl
  · exact (const 0).congr fun _ => zero_mul _
  · exact hf.congr fun _ => one_mul _

/-- A balanced tree of gates. -/
theorem of_halves [DecidableEq ι] (F : Finset ι → X → F2) (op : F2 → F2 → F2)
    (split : ∀ s t, t ⊆ s → ∀ x, op (F (s \ t) x) (F t x) = F s x) (empty : HasDepth S d (F ∅)) {s : Finset ι}
    (hs : #s ≤ 2 ^ k) (single : ∀ i ∈ s, HasDepth S d (F {i})) : HasDepth S (d + k) (F s) := by
  induction k generalizing s with
  | zero =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact empty
    · obtain ⟨i, rfl⟩ := card_eq_one.1 (le_antisymm hs hne.card_pos)
      exact single i (by simp)
  | succ k ih =>
    obtain ⟨t, hts, ht⟩ := exists_subset_card_eq (min_le_left #s (2 ^ k))
    have := card_sdiff_add_card_eq_card hts
    exact (gate op (ih (s := s \ t) (by omega) fun i hi => single i (sdiff_subset hi))
      (ih (s := t) (by omega) fun i hi => single i (hts hi))).congr fun x => (split s t hts x).symm

theorem sum {s : Finset ι} {f : ι → X → F2} (hs : #s ≤ 2 ^ k) (h : ∀ i ∈ s, HasDepth S d (f i)) :
    HasDepth S (d + k) fun x => ∑ i ∈ s, f i x := by
  classical
  exact of_halves (fun s x => ∑ i ∈ s, f i x) (· + ·) (fun _ _ h _ => sum_sdiff h) (const 0) hs (by simpa using h)

theorem prod {s : Finset ι} {f : ι → X → F2} (hs : #s ≤ 2 ^ k) (h : ∀ i ∈ s, HasDepth S d (f i)) :
    HasDepth S (d + k) fun x => ∏ i ∈ s, f i x := by
  classical
  exact of_halves (fun s x => ∏ i ∈ s, f i x) (· * ·) (fun _ _ h _ => prod_sdiff h) (const 1) hs (by simpa using h)

theorem sum_univ [Fintype ι] {f : ι → X → F2} (hι : Fintype.card ι ≤ 2 ^ k) (h : ∀ i, HasDepth S d (f i)) :
    HasDepth S (d + k) fun x => ∑ i, f i x := sum hι fun i _ => h i

/-- A fixed linear form in `2 ^ k` quantities. -/
theorem linear [Fintype ι] (L : (ι → F2) →ₗ[F2] F2) (hι : Fintype.card ι ≤ 2 ^ k) {a : X → ι → F2}
    (ha : ∀ i, HasDepth S d fun x => a x i) : HasDepth S (d + k) fun x => L (a x) := by
  classical
  exact (sum_univ hι fun i => (ha i).const_mul _).congr fun x =>
    (L.pi_apply_eq_sum_univ (a x)).trans (sum_congr rfl fun _ _ => mul_comm _ _)

/-- A circuit of the shared library, applied to quantities. -/
theorem of_inSizeDepth {F : (ι → Bool) → Bool} {s : ℕ} (h : InSizeDepth .binary F s d) {a : X → ι → F2}
    (ha : ∀ i, HasDepth S e fun x => a x i) : HasDepth S (e + d) fun x => F2.ofBool (F fun i => F2.toBool (a x i)) :=
  h.binary_induction (P := fun d F => HasDepth S (e + d) fun x => F2.ofBool (F fun i => F2.toBool (a x i)))
    (fun _ i => ((ha i).mono (by omega)).congr (by simp)) (fun _ _ => const _)
    fun _ op _ _ hu hv => (gate (fun a b => F2.ofBool (op (F2.toBool a) (F2.toBool b))) hu hv).congr (by simp)

/-- Any function of the number of ones among `2 ^ k` quantities. -/
theorem symmetric [Fintype ι] (φ : ℕ → F2) (hι : Fintype.card ι ≤ 2 ^ k) {a : X → ι → F2}
    (ha : ∀ i, HasDepth S d fun x => a x i) : HasDepth S (d + (10 * k + 4)) fun x => φ #{i | a x i = 1} := by
  obtain ⟨_, h⟩ := InDepth.symmetric hι fun n => F2.toBool (φ n)
  exact (of_inSizeDepth h ha).congr (by simp)

protected theorem majority [Fintype ι] (hι : Fintype.card ι ≤ 2 ^ k) {a : X → ι → F2}
    (ha : ∀ i, HasDepth S d fun x => a x i) : HasDepth S (d + (10 * k + 4)) fun x => majority (a x) :=
  symmetric (fun n => if Fintype.card ι < 2 * n then 1 else 0) hι ha

end HasDepth

theorem Protocol.DepthAtMost.mono {P : Protocol} {d d' : ℝ} (h : P.DepthAtMost d) (hd : d ≤ d') : P.DepthAtMost d' :=
  h.imp fun _ h => ⟨h.1, fun w => (h.2 w).trans hd⟩

theorem majority_eq_of_card_lt [Fintype ι] {x : ι → F2} {b : F2} (h : Fintype.card ι < 2 * #{i | x i = b}) :
    majority x = b := by
  by_contra wrong
  have := card_le_of_majority_ne wrong
  have := (card_filter_add_card_filter_not (x · = b)).trans card_univ
  omega

end LogDepthKeys
