import Shared.Cryptography.ZeroKnowledge.Circuits
import Shared.Probability.Entropy.Mixtures

/-! # Sums of entropies

Entropies add when experiments are run side by side. So a sum of polynomially many entropies of samplable laws, with any
signs, is the difference of just two, and a problem that can be decided from an estimate of such a sum reduces to Entropy
Difference (`PEntropy.reducesTo`). Conditional entropies, mutual informations and probabilities are all sums of this kind. -/

noncomputable section
namespace Cryptography
open Complexity

universe u v

/-- The real number `q a` is the difference between the entropies of two laws that can be sampled in polynomial time from
the code `e a`. -/
def PEntropy {α : Type u} (e : α → Tree) (q : α → ℝ) : Prop :=
  ∃ μ ν : α → Law Tree, PSample e μ ∧ PSample e ν ∧ ∀ a, q a = (μ a).entropy - (ν a).entropy

theorem entropy_unif_F2 : (unif F2).entropy = 1 := by
  rw [Law.entropy_unif, ZMod.card]
  exact_mod_cast Real.logb_self_eq_one one_lt_two

namespace PEntropy

section Rules
variable {α : Type u} {α' : Type v} {e : α → Tree} {e' : α' → Tree} {q q' : α → ℝ} {n : α → ℕ} {Ω X Y ι : α → Type}
  [∀ a, Coded (Ω a)] [∀ a, Coded (X a)] [∀ a, Coded (Y a)] [∀ a, Coded (ι a)] {μ : ∀ a, Law (Ω a)}

/-- The two laws may be on any types. -/
theorem intro {ν : ∀ a, Law (X a)} (hμ : PSample e μ) (hν : PSample e ν) (eq : ∀ a, q a = (μ a).entropy - (ν a).entropy) :
    PEntropy e q :=
  ⟨_, _, hμ.map (f := fun _ ω => enc ω) (PTime.var (ι := Ω)), hν.map (f := fun _ x => enc x) (PTime.var (ι := X)), fun a => by
    rw [eq, (μ a).entropy_map_of_injective enc_injective, (ν a).entropy_map_of_injective enc_injective]⟩

theorem congr (h : PEntropy e q) (eq : ∀ a, q' a = q a) : PEntropy e q' := (funext eq : q' = q) ▸ h

theorem pull (h : PEntropy e q) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : PEntropy e' fun a => q (φ a) :=
  let ⟨_, _, hμ, hν, eq⟩ := h
  ⟨_, _, hμ.pull φ hφ, hν.pull φ hφ, fun a => eq (φ a)⟩

theorem entropy (h : PSample e μ) : PEntropy e fun a => (μ a).entropy :=
  intro h (.pure (.const ())) fun a => by simp

protected theorem neg (h : PEntropy e q) : PEntropy e fun a => -q a :=
  let ⟨μ, ν, hμ, hν, eq⟩ := h
  ⟨ν, μ, hν, hμ, fun a => by simp [eq]⟩

protected theorem add (h : PEntropy e q) (h' : PEntropy e q') : PEntropy e fun a => q a + q' a := by
  obtain ⟨μ, ν, hμ, hν, eq⟩ := h
  obtain ⟨μ', ν', hμ', hν', eq'⟩ := h'
  refine intro (hμ.prod hμ') (hν.prod hν') fun a => ?_
  rw [eq, eq', Law.entropy_prod, Law.entropy_prod]
  ring

protected theorem sub (h : PEntropy e q) (h' : PEntropy e q') : PEntropy e fun a => q a - q' a :=
  (h.add h'.neg).congr fun _ => sub_eq_add_neg ..

protected theorem sum [∀ a, Fintype (ι a)] {q : ∀ a, ι a → ℝ} (hι : Listed e ι) (h : PEntropy (ext e ι) fun p => q p.1 p.2) :
    PEntropy e fun a => ∑ i, q a i := by
  obtain ⟨μ, ν, hμ, hν, eq⟩ := h
  refine intro (PSample.pi (f := fun a i => μ ⟨a, i⟩) hι hμ) (PSample.pi (f := fun a i => ν ⟨a, i⟩) hι hν) fun a => ?_
  rw [Law.entropy_pi, Law.entropy_pi, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => eq ⟨a, i⟩

theorem sum_range {q : α → ℕ → ℝ} (hn : PTime e n) (h : PEntropy (ext e fun _ => ℕ) fun p => q p.1 p.2) :
    PEntropy e fun a => ∑ i ∈ Finset.range (n a), q a i :=
  (PEntropy.sum (q := fun a (i : Fin (n a)) => q a i) (.fin hn)
    (h.pull (fun p : Σ a, Fin (n a) => ⟨p.1, p.2⟩) PTree.self)).congr fun a => (Fin.sum_univ_eq_sum_range (q a) _).symm

theorem nat_mul (hn : PTime e n) (h : PEntropy e q) : PEntropy e fun a => n a * q a :=
  (sum_range (q := fun a _ => q a) hn (h.pull _ ptree_ext)).congr fun a => by simp

protected theorem natCast (hn : PTime e n) : PEntropy e fun a => n a :=
  (nat_mul hn (entropy (.unif (.const F2)))).congr fun a => by rw [entropy_unif_F2, mul_one]

protected theorem intCast (z : ℤ) : PEntropy e fun _ => z :=
  ((PEntropy.natCast (.const z.toNat)).sub (.natCast (.const (-z).toNat))).congr fun _ => by
    have parts := congrArg (Int.cast (R := ℝ)) (Int.toNat_sub_toNat_neg z)
    rwa [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, eq_comm] at parts

protected theorem ite {c : α → Prop} [DecidablePred c] (hc : PDec e c) (h : PEntropy e q) (h' : PEntropy e q') :
    PEntropy e fun a => if c a then q a else q' a :=
  (h'.add (nat_mul (.ite hc (.const 1) (.const 0)) (h.sub h'))).congr fun a => by split_ifs <;> simp

theorem condEntropy {f : ∀ a, Ω a → X a} {g : ∀ a, Ω a → Y a} (h : PSample e μ) (hf : PTime (ext e Ω) fun p => f p.1 p.2)
    (hg : PTime (ext e Ω) fun p => g p.1 p.2) : PEntropy e fun a => (μ a).condEntropy (f a) (g a) :=
  (entropy (h.map (f := fun a ω => (f a ω, g a ω)) (hf.pair hg))).sub (entropy (h.map hg))

theorem mutualInfo {f : ∀ a, Ω a → X a} {g : ∀ a, Ω a → Y a} (h : PSample e μ) (hf : PTime (ext e Ω) fun p => f p.1 p.2)
    (hg : PTime (ext e Ω) fun p => g p.1 p.2) : PEntropy e fun a => (μ a).mutualInfo (f a) (g a) :=
  (entropy (h.map hf)).sub (condEntropy h hf hg)

/-- The probability of an event is the entropy that is gained by tossing one more coin whenever it occurs. -/
theorem pr {E : ∀ a, Ω a → Prop} (h : PSample e μ) (hE : PDec (ext e Ω) fun p => E p.1 p.2) :
    PEntropy e fun a => (μ a).pr (E a) := by
  classical
  have more : PSample e fun a => (μ a).bind fun ω => (if E a ω then unif F2 else .pure 0).map (ω, ·) :=
    h.bind ((PSample.ite hE (.unif (.const F2)) (.pure (.const 0))).map (f := fun p b => (p.2, b))
      (PTime.var.weaken.pair .var))
  refine intro more h fun a => ?_
  rw [Law.entropy_bind_pair, add_sub_cancel_left, Law.pr_eq]
  exact (μ a).ex_congr fun ω => by split_ifs <;> simp [entropy_unif_F2]

end Rules

variable {α : Type} [Coded α] {A : PromiseProblem α} {q : α → ℝ}

/-- A sum of entropies that is at least 1 on yes-instances and at most -1 on no-instances gives a reduction to Entropy
Difference. It may be wrong on the finitely many instances shorter than `n₀`, whose answers are looked up. -/
theorem reducesTo_of_unit_gap (h : PEntropy enc q) (n₀ : ℕ) (yes : ∀ x ∈ A.yes, n₀ ≤ codeLength x → 1 ≤ q x)
    (no : ∀ x ∈ A.no, n₀ ≤ codeLength x → q x ≤ -1) : A.ReducesTo entropyDifference := by
  classical
  have finite : {x : α | codeLength x < n₀}.Finite := (List.finite_length_lt Bool n₀).preimage encode_injective.injOn
  obtain ⟨table, mem⟩ : ∃ table : List α, ∀ x, x ∈ table ↔ codeLength x < n₀ ∧ x ∈ A.yes :=
    ⟨sorted (finite.toFinset.filter (· ∈ A.yes)), by simp⟩
  obtain ⟨μ, ν, hμ, hν, eq⟩ := PEntropy.ite (c := fun x : α => n₀ ≤ codeLength x) (by ptime) h
    (.ite (c := (· ∈ table)) (.memList .self (.const table)) (.intCast 1) (.intCast (-1)))
  obtain ⟨C, hC, -, gap⟩ := hμ.exists_circuitPair hν
  refine ⟨C, hC.polyTime, fun x hx => show 1 ≤ (C x).entropyGap from ?_, fun x hx => show (C x).entropyGap ≤ -1 from ?_⟩ <;>
    simp only [gap, ← eq] <;> by_cases long : n₀ ≤ codeLength x
  · simpa [long] using yes x hx long
  · simp [long, (mem x).2 ⟨not_le.1 long, hx⟩]
  · simpa [long] using no x hx long
  · simp [long, show x ∉ table from fun h => A.disjoint x ((mem x).1 h).2 hx]

/-- Any two constant thresholds will do, since the sum can be scaled and shifted. -/
theorem reducesTo_of_long (h : PEntropy enc q) {low high : ℝ} (gap : low < high) (n₀ : ℕ)
    (yes : ∀ x ∈ A.yes, n₀ ≤ codeLength x → high ≤ q x) (no : ∀ x ∈ A.no, n₀ ≤ codeLength x → q x ≤ low) :
    A.ReducesTo entropyDifference := by
  obtain ⟨N, wide⟩ := exists_nat_ge (3 / (high - low))
  rw [div_le_iff₀ (sub_pos.2 gap)] at wide
  have scale {s t : ℝ} (le : s ≤ t) : N * s ≤ N * t := mul_le_mul_of_nonneg_left le N.cast_nonneg
  refine ((nat_mul (.const N) h).sub (.intCast (⌈N * low⌉ + 1))).reducesTo_of_unit_gap n₀ (fun x hx long => ?_)
    fun x hx long => ?_ <;> push_cast
  · linarith [scale (yes x hx long), Int.ceil_lt_add_one (N * low)]
  · linarith [scale (no x hx long), Int.le_ceil (N * low)]

/-- A problem that is decided by comparing a sum of entropies with two constants reduces to Entropy Difference. -/
theorem reducesTo (h : PEntropy enc q) {low high : ℝ} (gap : low < high) (yes : ∀ x ∈ A.yes, high ≤ q x)
    (no : ∀ x ∈ A.no, q x ≤ low) : A.ReducesTo entropyDifference :=
  h.reducesTo_of_long gap 0 (fun x hx _ => yes x hx) fun x hx _ => no x hx

theorem entropyGap {α : Type u} {e : α → Tree} {C : α → CircuitPair} (h : PTime e C) :
    PEntropy e fun a => (C a).entropyGap :=
  (entropy (CircuitPair.psample_output h (.const 0))).sub (entropy (CircuitPair.psample_output h (.const 1)))

end PEntropy
end Cryptography
