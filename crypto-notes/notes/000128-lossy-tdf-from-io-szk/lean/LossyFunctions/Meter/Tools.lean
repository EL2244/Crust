import LossyFunctions.Hybrids.Observers
import LossyFunctions.Sorting.Numbering
import Shared.Cryptography.Definitions.Encodings

/-!
# General facts about small circuits and errors

Short tables, disjoint unions, the hybrid argument over the elements of a type, and rare events.
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter Function Regime

section
variable {α β : Type} [Bits α] [Bits β]

instance Data.either [Data α] [Data β] : Data (α ⊕ β) :=
  ⟨⟨fun x y h => by
    have : (x.getLeft?, x.getRight?) = (y.getLeft?, y.getRight?) := Faithful.inj h
    cases x <;> cases y <;> simp_all⟩, inferInstance⟩

@[simp] theorem len_either : len (α ⊕ β) = 1 + len α + (1 + len β) := by
  rw [← len_option, ← len_option, ← len_prod]; rfl

theorem Coins.card_eq [Coins α] [Fintype α] : Fintype.card α = 2 ^ len α := by
  classical
  rw [Fintype.card_of_bijective (f := bits) ⟨Faithful.inj, Coins.surjective⟩]
  simp [card_idx]

end

variable [Regime] {s : Scale} {N : Index → ℕ}

/-! ## Rare events -/

section
variable {X : Index → Type} {φ : ∀ i, X i → ℝ}

/-- Markov's inequality. -/
theorem Near.markov {μ : ∀ i, Law (X i)} (h : (fun i => (μ i).ex (φ i)) ~[s] fun _ => 0) (nonneg : ∀ i x, 0 ≤ φ i x)
    (N : Index → ℕ) (hN : Exp s N) {bad : ∀ i, X i → Prop} (large : ∀ i x, bad i x → 1 ≤ N i * φ i x) :
    (fun i => (μ i).pr (bad i)) ~[s] fun _ => 0 := by
  refine h.of_le_mul hN (.of_forall fun i => ?_)
  rw [sub_zero, sub_zero, abs_of_nonneg (Law.pr_nonneg _ _), abs_of_nonneg ((μ i).ex_nonneg _ (nonneg i)),
    ← Law.ex_const_mul]
  exact Law.pr_le_ex _ (fun x => mul_nonneg (Nat.cast_nonneg _) (nonneg i x)) (large i)

/-- The mean of a bounded quantity that is `c` outside a rare event. -/
theorem Near.ex_const_unless (μ : ∀ i, Law (X i)) {c : Index → ℝ} (bad : ∀ i, X i → Prop)
    (rare : (fun i => (μ i).pr (bad i)) ~[s] fun _ => 0) (hN : Poly ⊤ N) (bound : ∀* i, ∀ x, |φ i x| ≤ N i)
    (h : ∀ x : ∀ i, X i, (∀* i, ¬ bad i (x i)) → (fun i => φ i (x i)) ~[s] c) : (fun i => (μ i).ex (φ i)) ~[s] c := by
  have nonempty (i) := (μ i).nonempty
  obtain ⟨x, good⟩ := (Filter.skolem (P := fun i x => ¬ bad i x)).1 <| (rare _ (.const 2)).mono fun i le => by
    rw [sub_zero, Nat.cast_ofNat] at le
    obtain ⟨x, -, hx⟩ := (μ i).exists_not_of_pr_lt_one (E := bad i) (by linarith [le_abs_self ((μ i).pr (bad i))])
    exact ⟨x, hx⟩
  refine (ex_unless μ (ψ := fun i _ => φ i (x i)) bad rare (.of_poly (hN.add hN)) (bound.mono fun i bound y => ?_)
    fun y _ hy => (h y hy).trans (h x good).symm).trans (by simpa using h x good)
  push_cast
  exact (_root_.abs_sub _ _).trans (add_le_add (bound _) (bound _))

end

/-! ## Small circuits -/

variable {K X Y : Index → Type} [∀ i, Bits (K i)] [∀ i, Bits (X i)] [∀ i, Bits (Y i)]

/-- A fixed table of polynomially many numbers. -/
theorem SmallNat.of_few [∀ i, Data (X i)] (hX : Short s X) (few : Poly s fun i => Nat.card (X i)) {f : ∀ i, X i → ℕ}
    (hN : Exp s N) (le : ∀* i, ∀ x, f i x ≤ N i) : SmallNat s f := by
  obtain ⟨b, hb, bound⟩ := hN.add (.const 1)
  exact ⟨b, (le.and bound).mono fun i h x => (Nat.lt_succ_of_le (h.1 x)).trans_le h.2,
    (Small.id hX).table (fun i x => Complexity.bin (b i) (f i x)) few (.tuple hb .const)⟩

@[small_rule] theorem Short.either (hX : Short s X) (hY : Short s Y) : Short s fun i => X i ⊕ Y i :=
  ⟨(hX.option.prod hY.option).poly⟩

@[small_rule] theorem Small.inl {f : ∀ i, K i → X i} (hY : Short s Y) (hf : Small s f) :
    Small s fun i x => (.inl (f i x) : X i ⊕ Y i) :=
  have : Small s fun i x => (Option.some (f i x), (none : Option (Y i))) := by small
  ⟨hf.dom, hf.cod.either hY, this.circuit⟩

@[small_rule] theorem Small.inr {f : ∀ i, K i → Y i} (hX : Short s X) (hf : Small s f) :
    Small s fun i x => (.inr (f i x) : X i ⊕ Y i) :=
  have : Small s fun i x => ((none : Option (X i)), Option.some (f i x)) := by small
  ⟨hf.dom, hX.either hf.cod, this.circuit⟩

/-! ## One element at a time -/

/-- The hybrid argument over the elements of `X`. The set of those that have had their turn is given by a threshold, so
a small circuit recognizes it. -/
theorem Near.one_by_one [∀ i, Data (X i)] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (hX : Short s X)
    (H : ∀ i, Finset (X i) → ℝ)
    (step : ∀ S : ∀ i, Finset (X i), (Small s fun i x => x ∈ S i) → ∀ x : ∀ i, X i, (∀* i, x i ∉ S i) →
      (fun i => H i (S i)) ~[s] fun i => H i (insert (x i) (S i))) :
    (fun i => H i ∅) ~[s] fun i => H i Finset.univ := by
  obtain ⟨key, hkey, injective, bound⟩ := hX.exists_key
  let upTo (i) (θ : ℕ) : Finset (X i) := Finset.univ.filter fun x => key i x < θ
  have mem (i θ x) : x ∈ upTo i θ ↔ key i x < θ := by simp [upTo]
  refine (chain (m := fun i => 2 ^ len (X i)) (fun i θ => H i (upTo i θ)) (by small) fun θ _ => ?_).congr
    (fun i => by simp [upTo]) fun i => by simp [upTo, bound]
  rcases large.em fun i => ∃ x, key i x = θ i with found | none
  · obtain ⟨a, spec⟩ := Filter.skolem.1 found
    have isSmall : Small s fun i x => key i x < θ i := by small
    refine (step (fun i => upTo i (θ i)) (isSmall.congr fun i x => propext (mem ..)) a
      (spec.mono fun i h => by rw [mem]; omega)).trans (of_eventuallyEq ?_)
    filter_upwards [spec] with i spec
    refine congrArg _ (Finset.ext fun x => ?_)
    rw [Finset.mem_insert, mem, mem, ← (injective i).eq_iff, spec]
    omega
  · refine of_eventuallyEq (none.mono fun i h => congrArg _ (Finset.ext fun x => ?_))
    have := not_exists.1 h x
    rw [mem, mem]
    omega

end LossyFunctions
