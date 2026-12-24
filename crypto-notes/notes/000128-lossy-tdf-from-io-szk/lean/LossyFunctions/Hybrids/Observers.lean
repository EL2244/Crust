import LossyFunctions.Hybrids.Attackers

/-!
# Observers of a truth table

Once a program is obfuscated, the probability that an attacker accepts it depends only on its truth table. It is also
something that a reduction can estimate, given the keys from which the program is built. An *observer* is any real
function of truth tables with this second property. The hybrid arguments of the paper are all about observers, and their
steps in which "the function is unchanged" are equalities.
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter Function Regime

theorem pr_num_below {b a : ℕ} (h : a ≤ 2 ^ b) : ((unif (Str b)).pr fun r => num r < a) = a / 2 ^ b := by
  have count : (Finset.univ.filter fun r : Str b => num r < a).card = a :=
    (Finset.card_equiv (binEquiv b).symm (by simp [binEquiv])).trans (Fin.card_filter_val_lt.trans (min_eq_right h))
  simpa [count] using pr_unif_mem (Finset.univ.filter fun r : Str b => num r < a)

variable [Regime] [Attackers] {s t : Scale} {K X Y R : Index → Type} [∀ i, Bits (K i)] [∀ i, Bits (X i)] [∀ i, Bits (Y i)]
  [∀ i, Bits (R i)] {φ ψ : ∀ i, X i → ℝ} {m : Index → ℕ}

/-- An attacker can estimate `φ x` by sampling: it is the mean of a feasible experiment whose outcome is an integer of
polynomial size. -/
def Estimable (s : Scale) (φ : ∀ i, X i → ℝ) : Prop :=
  ∃ (b c : Index → ℕ) (A : ∀ i, X i → Law (Str (b i))), Feasible A ∧ (Poly ⊤ fun i => 2 ^ b i) ∧ Poly ⊤ c ∧
    ∀ x : ∀ i, X i, (fun i => φ i (x i)) ~[s] fun i => (A i (x i)).ex (fun y => num y) - c i

/-- `F` can be estimated on any table that a small circuit computes from a given key. -/
def Observer (s : Scale) (F : ∀ i, (X i → Y i) → ℝ) : Prop :=
  ∀ {K : Index → Type} [∀ i, Bits (K i)] [∀ i, Data (K i)] (g : ∀ i, K i → X i → Y i), Small₂ s g →
    Estimable s fun i k => F i (g i k)

namespace Estimable

theorem mono (h : Estimable t φ) (le : s ≤ t) : Estimable s φ :=
  let ⟨b, c, A, hA, hb, hc, near⟩ := h
  ⟨b, c, A, hA, hb, hc, fun x => (near x).mono le⟩

theorem of_near (h : Estimable s φ) (e : ∀ x : ∀ i, X i, (fun i => ψ i (x i)) ~[s] fun i => φ i (x i)) : Estimable s ψ :=
  let ⟨b, c, A, hA, hb, hc, near⟩ := h
  ⟨b, c, A, hA, hb, hc, fun x => (e x).trans (near x)⟩

theorem congr (h : Estimable s φ) (e : ∀ i x, ψ i x = φ i x) : Estimable s ψ := h.of_near fun _ => .of_eq fun _ => e _ _

theorem dom (h : Estimable s φ) : Short ⊤ X := let ⟨_, _, _, hA, _⟩ := h; hA.dom

theorem bounded [∀ i, Nonempty (X i)] (h : Estimable s φ) : ∃ B, Poly ⊤ B ∧ ∀* i, ∀ x, |φ i x| ≤ B i := by
  obtain ⟨b, c, A, -, hb, hc, near⟩ := h
  refine ⟨fun i => 2 ^ b i + c i + 1, (hb.add hc).add (.const 1), ?_⟩
  refine (uniformly (P := fun _ _ => True) (Q := fun i x => |φ i x| ≤ (2 ^ b i + c i + 1 : ℕ)) fun x _ => ?_).mono
    fun _ h x => h x trivial
  filter_upwards [near x _ (.const 1)] with i h
  have low := (A i (x i)).ex_nonneg (fun y => num y) fun _ => Nat.cast_nonneg _
  have high := (A i (x i)).ex_le_const (φ := fun y => num y) (c := 2 ^ b i) fun y => by exact_mod_cast (num_lt y).le
  have := Nat.cast_nonneg (α := ℝ) (c i)
  rw [Nat.cast_one, one_mul, abs_le] at h
  push_cast
  exact abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩

variable [∀ i, Data (K i)] [∀ i, Data (X i)] [∀ i, Data (Y i)] [∀ i, Coins (R i)]

/-- The outcome of the experiment may be of any type, as long as a small circuit turns it into a number. -/
theorem of_experiment {A : ∀ i, X i → Law (Y i)} (hA : Feasible A) (f : ∀ i, Y i → ℕ) (hf : SmallNat ⊤ f) (m c : Index → ℕ)
    (hm : Poly ⊤ m) (hc : Poly ⊤ c) (le : ∀* i, ∀ y, f i y ≤ m i) :
    Estimable s fun i x => (A i x).ex (fun y => f i y) - c i := by
  obtain ⟨b, hb, lt, -⟩ := hm.exists_digits
  have : Poly ⊤ b := hb.of_le (.of_forall fun _ => Nat.lt_two_pow_self.le)
  refine ⟨b, c, _, hA.map (f := fun i _ y => bin (b i) (f i y)) (by small [hA.dom]), hb, hc, fun x => .of_eventuallyEq ?_⟩
  filter_upwards [le] with i le
  simp only [Law.ex_map, fun y => num_bin (show f i y < 2 ^ b i by have := le y; have := lt i; omega)]

theorem nat {f : ∀ i, X i → ℕ} (hf : SmallNat ⊤ f) (hm : Poly ⊤ m) (le : ∀* i, ∀ x, f i x ≤ m i) :
    Estimable s fun i x => f i x :=
  (of_experiment (Small.id hf.dom).feasible f hf m _ hm (.const 0) le).congr (by simp)

theorem indicator {p : ∀ i, X i → Prop} {dec : ∀ i x, Decidable (p i x)} (hp : Small ⊤ p) :
    Estimable s fun i x => if p i x then 1 else 0 :=
  (nat (f := fun i x => if p i x then 1 else 0) (by small) (.const 1) (.of_forall fun _ _ => by split_ifs <;> simp)).congr (by simp)

theorem comp (h : Estimable s φ) (f : ∀ i, K i → X i) (hf : Small ⊤ f) : Estimable s fun i k => φ i (f i k) :=
  let ⟨b, c, _, hA, hb, hc, near⟩ := h
  ⟨b, c, _, hA.comp hf, hb, hc, fun _ => near _⟩

/-- The mean over the outcome of a feasible experiment. -/
theorem ex {A : ∀ i, X i → Law (Y i)} {φ : ∀ i, X i → Y i → ℝ} (hA : Feasible A)
    (h : Estimable s fun i (p : X i × Y i) => φ i p.1 p.2) : Estimable s fun i x => (A i x).ex (φ i x) := by
  obtain ⟨b, c, B, hB, hb, hc, near⟩ := h
  exact ⟨b, c, _, Attackers.bind hA hB, hb, hc, fun x =>
    (Near.ex (fun i => A i (x i)) (φ := fun i => φ i (x i)) (ψ := fun i y => (B i (x i, y)).ex (fun z => num z) - c i)
      fun y => near fun i => (x i, y i)).congr (fun _ => rfl) (by simp [Law.ex_sub])⟩

theorem pr {A : ∀ i, X i → Law (Y i)} {E : ∀ i, X i → Y i → Prop} (hA : Feasible A) (hE : Small₂ ⊤ E) :
    Estimable s fun i x => (A i x).pr (E i x) :=
  ex (φ := fun i x y => @ite ℝ (E i x y) (Classical.propDecidable _) 1 0) hA
    (indicator (dec := fun _ _ => Classical.propDecidable _) hE)

/-- The mean over fair coins. -/
theorem average {φ : ∀ i, X i → R i → ℝ} (h : Estimable s fun i (p : X i × R i) => φ i p.1 p.2) :
    Estimable s fun i x => (unif (R i)).ex (φ i x) :=
  (ex (Small.feasible_law (f := fun i (_ : X i) (r : R i) => r) (by small [h.dom])) h).congr (by simp)

theorem sub (h : Estimable s φ) (h' : Estimable s ψ) : Estimable s fun i x => φ i x - ψ i x := by
  obtain ⟨⟨b, c, A, hA, hb, hc, near⟩, b', c', A', hA', hb', hc', near'⟩ := And.intro h h'
  have lengths := hA.dom.prod (hA.cod.prod hA'.cod)
  have both : Feasible fun i x => (A i x).bind fun y => (A' i x).map fun y' => (y, y') :=
    hA.bind ((hA'.comp (f := fun i (p : X i × Str (b i)) => p.1) (by small)).map (f := fun _ p y' => (p.2, y')) (by small))
  refine (of_experiment both (fun i y => num y.1 + c' i + (2 ^ b' i - num y.2)) (by small) _ _ ((hb.add hc').add hb')
    (hc.add hb') (.of_forall fun i y => by have := num_lt y.1; have := num_lt y.2; omega)).of_near fun x =>
      ((near x).sub (near' x)).congr (fun _ => rfl) fun i => ?_
  simp only [Law.ex_bind, Law.ex_map, Nat.cast_add, Nat.cast_sub (num_lt _).le, Law.ex_add, Law.ex_sub, Law.ex_const]
  ring

theorem nat_mul (h : Estimable s φ) (hm : Poly ⊤ m) : Estimable s fun i x => m i * φ i x := by
  obtain ⟨b, c, A, hA, hb, hc, near⟩ := h
  refine (of_experiment hA (fun i y => m i * num y) (by small [hA.cod]) _ _ (hm.mul hb) (hm.mul hc)
    (.of_forall fun i y => Nat.mul_le_mul_left _ (num_lt y).le)).of_near fun x =>
      ((near x).nat_mul (.of_poly hm)).congr (fun _ => rfl) fun i => ?_
  simp only [Nat.cast_mul, Law.ex_const_mul, mul_sub]

end Estimable

/-- Indistinguishable distributions give the same mean to whatever can be estimated. -/
theorem Hidden.ex [∀ i, Data (X i)] {μ ν : ∀ i, Law (X i)} (h : Hidden s μ ν) (hφ : Estimable s φ) :
    (fun i => (μ i).ex (φ i)) ~[s] fun i => (ν i).ex (φ i) := by
  obtain ⟨b, c, A, hA, hb, -, near⟩ := hφ
  have test : Feasible fun i x => (A i x).bind fun y => law fun r : Str (b i) => decide (num r < num y) :=
    hA.bind (Small.feasible_law (by small [hA.dom, hA.cod]))
  have mean (ρ : ∀ i, Law (X i)) := Near.ex (s := s) ρ (φ := φ) (ψ := fun i x => (A i x).ex (fun y => num y) - c i) near
  refine (mean μ).trans (.trans (((h _ test).nat_mul (.of_poly hb)).of_sub_eq (.of_forall fun i => ?_)) (mean ν).symm)
  simp only [Law.pr_bind, pr_law, decide_eq_true_eq, pr_num_below (num_lt _).le, Law.ex_div_const, Law.ex_sub, Law.ex_const]
  push_cast
  field_simp
  ring

theorem Observer.mono {F : ∀ i, (X i → Y i) → ℝ} (h : Observer t F) (le : s ≤ t) : Observer s F :=
  fun g hg => (h g (Small.mono hg le)).mono le

end LossyFunctions
