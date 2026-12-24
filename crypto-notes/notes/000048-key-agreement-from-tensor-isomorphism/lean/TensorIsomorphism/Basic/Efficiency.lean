import Shared.Complexity.PolyTime
import Shared.Cryptography.Approximate.Permutations
import Shared.Cryptography.Basic
import Shared.Cryptography.Definitions.Encodings
import Shared.Probability.Sampling
import TensorIsomorphism.Definitions.Ladder

/-!
# Polynomial time in the library's calculus

Running times are proved with the tactic `polytime`, which follows the shape of a function. It works with the library's
predicates `PTime` (a value can be computed), `PApprox` (a law can be sampled), `Bounded` (values are short) and
`PBound` (a number is polynomial). This file adds a few rules, and translates between these predicates and the notions
of the statements.
-/

noncomputable section
namespace TensorIsomorphism
open Complexity Cryptography Filter

variable {α β : Type} {e : α → Tree} {X : α → Type} [∀ a, Coded (X a)] {μ : ∀ a, Law (X a)}

/-! ## Sampling -/

/-- A limit of laws that can be sampled can be sampled. -/
theorem pApprox_of_close {ν : ∀ p : Σ _ : α, ℕ, Law (X p.1)} (h : PApprox (ext e fun _ => ℕ) ν)
    (close : ∀ a k, Close (1 / 2 ^ k) (ν ⟨a, k⟩) (μ a)) : PApprox e μ := by
  have next : PTime (ext e fun _ => ℕ) fun p => p.2 + 1 := by ptime
  obtain ⟨σ, hσ, near⟩ := (h.pull (e' := ext e fun _ => ℕ) (fun p => ⟨p.1, p.2 + 1⟩)
    (PTree.node ptree_ext next)).exists_sample next
  refine ⟨σ, hσ, fun p => ((near p).trans (close p.1 (p.2 + 1))).mono (le_of_eq ?_)⟩
  rw [pow_succ, ← div_div, add_halves]

/-- Rejection sampling. -/
theorem pApprox_cond {E : ∀ a, X a → Prop} {x : ∀ a, X a} (h : PApprox e μ) (test : PDec (ext e X) fun p => E p.1 p.2)
    (hx : PTime e x) (likely : ∀ a, 1 / 4 ≤ (μ a).pr (E a)) : PApprox e fun a => (μ a).cond (E a) := by
  classical
  refine pApprox_of_close
    (ν := fun p => ((μ p.1).iid (Fin (3 * p.2))).map fun s => ((List.ofFn s).find? (E p.1 ·)).getD (x p.1))
    (by polytime) fun a k => ((μ a).close_iid_find? (E a) (3 * k) (x a)).mono ?_
  have nonneg := sub_nonneg.2 ((μ a).pr_le_one (E a))
  rw [pow_mul, ← one_div_pow]
  refine pow_le_pow_left₀ (pow_nonneg nonneg 3) ?_ k
  exact (pow_le_pow_left₀ nonneg (show _ ≤ 3 / 4 by linarith [likely a]) 3).trans (by norm_num)

open Classical in
/-- An element as a unit, or `1` if it is not invertible. -/
def toUnit {M : Type} [Monoid M] (x : M) : Mˣ := if h : IsUnit x then h.unit else 1

theorem val_toUnit {M : Type} [Monoid M] {x : M} (h : IsUnit x) : (toUnit x).val = x := by simp [toUnit, h]

theorem ptime_toUnit [∀ a, Monoid (X a)] {x : ∀ a, X a} (hx : PTime e x) (test : PDec e fun a => IsUnit (x a))
    (one : PTime e fun a => (1 : X a)) : PTime e fun a => toUnit (x a) := by
  classical
  exact show PTime e fun a => (toUnit (x a)).val from
    (PTime.ite test hx one).congr fun a => by by_cases h : IsUnit (x a) <;> simp [toUnit, h]

/-- A uniform unit can be drawn if a quarter of the elements are units. -/
theorem pUniform_units [∀ a, Monoid (X a)] [∀ a, Finite (X a)] (h : PUniform e X)
    (test : PDec (ext e X) fun p => IsUnit p.2) (one : PTime e fun a => (1 : X a))
    (likely : ∀ a, 1 / 4 ≤ (unif (X a)).pr IsUnit) : PUniform e fun a => (X a)ˣ := by
  refine ⟨inferInstance, inferInstance, ((pApprox_cond (E := fun _ => IsUnit) (.unif h) test one likely).map
    (f := fun _ => toUnit) (ptime_toUnit .var test one.weaken)).congr fun a => ?_⟩
  have : Nonempty {x : X a // IsUnit x} := ⟨⟨1, isUnit_one⟩⟩
  rw [unif_cond_eq_law, law_map, eq_comm]
  refine law_bijective ⟨fun x y eq => Subtype.ext ?_, fun u => ⟨⟨u.val, u.isUnit⟩, Units.ext (val_toUnit u.isUnit)⟩⟩
  simpa only [val_toUnit x.2, val_toUnit y.2] using congrArg Units.val eq

theorem pUniform_fin {n : α → ℕ} (hn : PTime e n) (pos : ∀ a, 0 < n a) : PUniform e fun a => Fin (n a) := by
  have pred : PTime e fun a => n a - 1 := by ptime
  obtain ⟨m, rfl⟩ : ∃ m : α → ℕ, n = fun a => m a + 1 :=
    ⟨fun a => n a - 1, funext fun a => (Nat.sub_add_cancel (pos a)).symm⟩
  exact .fin (n := m) pred

/-- A uniform element of a type can be drawn if all its elements can be listed. -/
theorem pUniform_of_listed [∀ a, Fintype (X a)] [∀ a, Nonempty (X a)] (h : Listed e X) : PUniform e X := by
  obtain ⟨number, -, element⟩ := h.exists_equivFin
  have nonempty (a) : Nonempty (Fin (Fintype.card (X a))) := ⟨⟨0, Fintype.card_pos⟩⟩
  exact ⟨inferInstance, inferInstance, (PApprox.law (f := fun a => (number a).symm)
    (pUniform_fin (PTime.fintypeCard h) fun _ => Fintype.card_pos) element.unlam).congr
      fun a => (law_bijective (number a).symm.bijective).symm⟩

/-! ## Default values -/

@[ptime] theorem ptime_default_prod {Y : α → Type} [∀ a, Coded (Y a)] [∀ a, Inhabited (X a)] [∀ a, Inhabited (Y a)]
    (hX : PTime e fun a => (default : X a)) (hY : PTime e fun a => (default : Y a)) :
    PTime e fun a => (default : X a × Y a) :=
  hX.pair hY

@[ptime] theorem ptime_default_pi [∀ a, Finite (X a)] {Y : ∀ a, X a → Type} [∀ a x, Coded (Y a x)]
    [∀ a x, Inhabited (Y a x)] (hX : Listed e X) (hY : PTime (ext e X) fun p => (default : Y p.1 p.2)) :
    PTime e fun a => (default : ∀ x, Y a x) :=
  .lam hX hY

/-! ## Circuits -/

/-- An algorithm with a short seed gives circuits of polynomial size, with the seed wired in. -/
theorem hasCirc_seeded {Seed Y : α → Type} [∀ a, Coded (Seed a)] [∀ a, Bits (X a)] [∀ a, Coded (Idx (X a))]
    [∀ a, Coded (Y a)] [∀ a, Bits (Y a)] [∀ a, Coded (Idx (Y a))] (f : ∀ a, Seed a → X a → Y a)
    (time : PTime (ext (ext e Seed) fun p => X p.1) fun p => f p.1.1 p.1.2 p.2) (seeds : Bounded e Seed)
    (hX : PSpace e X) (hY : PSpace e Y) : ∃ size, PBound e size ∧ ∀ a seed, HasCirc (f a seed) (size a) := by
  obtain ⟨s, hs, circuit⟩ := PTime.hasCirc (f := fun p : Σ a, Seed a => f p.1 p.2) time (hX.pull _ ptree_ext)
    (hY.pull _ ptree_ext)
  obtain ⟨size, small, le⟩ := hs.exists_forall_le seeds
  exact ⟨size, small, fun a seed => (circuit ⟨a, seed⟩).mono (le _)⟩

/-! ## The notions of the statements -/

variable [Coded α] [Coded β]

theorem nearlySamplable_iff : NearlySamplable μ ↔ PApprox enc μ where
  mp := fun ⟨ν, hν, close⟩ => ⟨fun p => ν (p.1, p.2),
    (samplable_iff.1 hν).pull (fun p : Σ _ : α, ℕ => (p.1, p.2)) PTree.self, fun p => close p.1 p.2⟩
  mpr := fun ⟨ν, hν, close⟩ => ⟨fun p => ν ⟨p.1, p.2⟩,
    samplable_iff.2 (hν.pull (fun p : α × ℕ => ⟨p.1, p.2⟩) PTree.self), fun a k => close ⟨a, k⟩⟩

theorem short_iff : Short X ↔ Bounded enc X := by
  simp only [Short, codeLength_eq]
  exact ⟨fun ⟨c, h⟩ => ⟨_, ⟨c, fun _ => le_rfl⟩, h⟩, fun ⟨_, ⟨c, hc⟩, h⟩ => ⟨c, fun a x => (h a x).trans (hc a)⟩⟩

theorem polyDecidable_of_pdec {test : (Σ a, X a) → Prop} (h : PDec (ext enc X) test) : PolyDecidable {p | test p} :=
  PDec.polyDecidable h

/-- Proves any of the notions of efficiency in the statements by `polytime`. -/
macro "efficiently" : tactic => `(tactic|
  (with_reducible first
    | refine nearlySamplable_iff.2 ?_ | refine short_iff.2 ?_ | refine efficient_iff.2 ?_
    | refine polyDecidable_of_pdec ?_ | skip) <;>
  (try dsimp only [Function.uncurry]) <;> polytime)

namespace Written
variable {Y ι : α → Type} [∀ a, Bits (X a)] [∀ a, Coded (Y a)] [∀ a, Bits (Y a)] [∀ a, Coded (ι a)] [∀ a, Finite (ι a)]

theorem comp (h : Written X) (φ : β → α) (hφ : PTime enc φ) : Written fun b => X (φ b) :=
  let ⟨_, h⟩ := h
  ⟨inferInstance, h.pull φ hφ⟩

theorem const (Z : Type) [Finite Z] [Bits Z] [Faithful Z] [Coded Z] [Coded (Idx Z)] : Written fun _ : α => Z :=
  ⟨inferInstance, .const Z⟩

theorem prod (h : Written X) (h' : Written Y) : Written fun a => X a × Y a :=
  let ⟨_, h⟩ := h
  let ⟨_, h'⟩ := h'
  ⟨inferInstance, h.prod h'⟩

theorem option (h : Written X) : Written fun a => Option (X a) :=
  let ⟨_, h⟩ := h
  ⟨inferInstance, pspace_option h⟩

theorem pi {Z : ∀ a, ι a → Type} [∀ a i, Coded (Z a i)] [∀ a i, Bits (Z a i)] (hι : Listed enc ι)
    (h : Written fun p : Σ a, ι a => Z p.1 p.2) : Written fun a => ∀ i, Z a i :=
  let ⟨codes, h⟩ := h
  letI positions (a i) : Coded (Idx (Z a i)) := codes ⟨a, i⟩
  ⟨inferInstance, .pi hι h⟩

theorem arrow (hι : Listed enc ι) (h : Written X) : Written fun a => ι a → X a :=
  pi (Z := fun a _ => X a) hι (h.comp _ PTree.self.fst)

/-- A type that takes both its code and its bits from another. -/
theorem comap {Z : α → Type} (h : Written X) (φ : ∀ a, Z a → X a) (injective : ∀ a, (φ a).Injective) :
    @Written α _ Z (fun a => .comap (φ a) (injective a)) fun a => bitsOfInjective (φ a) (injective a) :=
  letI coded (a) : Coded (Z a) := .comap (φ a) (injective a)
  letI bits (a) : Bits (Z a) := bitsOfInjective (φ a) (injective a)
  let ⟨codes, h⟩ := h
  letI positions (a) : Coded (Idx (Z a)) := codes a
  ⟨codes, h.idx, PTime.pull h.read (fun p : Σ a, Z a × Idx (X a) => ⟨p.1, φ p.1 p.2.1, p.2.2⟩) PTree.self,
    PTime.pull h.write (fun p : Σ a, Z a => ⟨p.1, φ p.1 p.2⟩) PTree.self⟩

theorem pbound_len (h : Written X) : PBound enc fun a => len (X a) :=
  let ⟨_, h⟩ := h
  (PTime.len h.idx).pbound

end Written

/-! ## Explicit polynomials -/

/-- The code of a parameter `a` has length polynomial in `size a`. -/
def Measures (size : α → ℕ) : Prop := PBound (fun a => enc (size a)) fun a => (enc a).size

theorem measures_nat : Measures fun n : ℕ => n := PBound.size

theorem Measures.prod {s : α → ℕ} {t : β → ℕ} (hs : Measures s) (ht : Measures t) :
    Measures fun p : α × β => s p.1 + t p.2 :=
  ((hs.pull_of_size Prod.fst (PBound.size.of_le fun p => by simp only [size_enc_nat]; omega)).add
    (ht.pull_of_size Prod.snd (PBound.size.of_le fun p => by simp only [size_enc_nat]; omega))).add (.const 1)

/-- A polynomial bound is at most any large power of a measure of the parameters. -/
theorem Measures.le_pow {size w : α → ℕ} (h : Measures size) (hw : PBound enc w) :
    ∀ᶠ c in atTop, ∀ a s, 2 ≤ s → size a ≤ s → w a ≤ s ^ c := by
  let I := {p : α × ℕ // 2 ≤ p.2 ∧ size p.1 ≤ p.2}
  have bound : PBound (fun p : I => enc p.1.2) fun p => w p.1.1 :=
    hw.pull_of_size _ (PBound.pull_of_size h (fun p : I => p.1.1)
      (PBound.size.of_le fun p => by have := p.2.2; simp only [size_enc_nat]; omega))
  obtain ⟨c, hc⟩ := bound.exists_le_pow fun p => p.2.1
  filter_upwards [eventually_ge_atTop c] with d le a s two large
  exact (hc ⟨(a, s), two, large⟩).trans (Nat.pow_le_pow_right (Nat.zero_lt_two.trans_le two) le)

/-- A reduction may add a polynomial to the size, add a negligible amount to the advantage, and multiply that by a
polynomial. -/
theorem polynomially_of_loss {P Q : ℕ → ℕ → ℝ → Prop} {W loss : ℕ → ℕ} {δ : ℕ → ℝ} (h : Polynomially P)
    (hP : Monotonic P) (hQ : Monotonic Q) (hW : PBound enc W) (hloss : PBound enc loss) (hδ : Negligible δ)
    (reduces : ∀ᶠ n in atTop, ∀ S ε, 0 ≤ ε → P n (S + W n) ε → Q n S (loss n * (ε + δ n))) : Polynomially Q := by
  refine (h.and hδ.polynomially).of_reduces (.linear (hP.and (monotonic_le δ)) hQ (polyBounded_of_pbound (.const 1))
    (polyBounded_of_pbound hW) (polyBounded_of_pbound (hloss.mul (.const 2))) ?_)
  filter_upwards [reduces] with n reduces S ε pos ⟨hard, small⟩
  refine hQ (reduces S ε pos.le (by rwa [one_mul] at hard)) le_rfl ?_
  rw [Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by push_cast; linarith) (Nat.cast_nonneg _)

end TensorIsomorphism
