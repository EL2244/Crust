import Mathlib
import ThreeXors.Definitions
import BlockCiphers.SchemeSecurity.Background.Translation.RationalExponents
import BlockCiphers.SchemeSecurity.HintProblem.UniversalFormula
import BlockCiphers.ShortWitnesses.Summation.HardnessOfSummingPolynomials
import ThreeXors.Background.Translation.SumsProgramsAndCircuits
import ThreeXors.Pads.Splitting.ProductsOfComputedFactors

/-! Hardness of parity satisfiability (`ParitySatHard`) gives hard sums (`sumsHard'`). A sum of products of blind
tables can be padded with further terms and factors (`form_pad`). Other lemmas identify two formulations of weak-PRF security for functions
over F2, and concern the growth of integer roots and of sublinear sequences. -/

open scoped Classical

namespace ThreeXors

/-- q uniform points with their values under a uniform key are indistinguishable at size S from q uniform points
with q uniform bits. -/
def WeakSecure {κ π : Nat} (f : Bits (Fin (κ + π)) → Fin 2) (q S : Nat) : Prop :=
  Indistinguishable (κ := Fin q × Fin π ⊕ Fin q)
    (pairs (bits κ) (tuples (bits π) q)) (fun (k, r) => Sum.elim (fun (i, j) => r i j) fun i => f (append k (r i)))
    (pairs (tuples (bits π) q) (bits q)) (fun (r, z) => Sum.elim (fun (i, j) => r i j) z) S

end ThreeXors

noncomputable section
namespace Pke.IndependentFactors
open Filter Notions
variable {σ γ : ℝ}
/-- Both the size and the degree of the universal formula are polynomial. -/
theorem sumsHard' (h : ParitySatHard σ) : Kdm.SumsHard σ := by
  obtain ⟨d, h⟩ := h
  have log : Polylog Nat.log2 := UpExp.id.polylog_log2
  refine ⟨fun v => 3 * (d * v.log2) + (2 + (v.log2 + 1)),
    ((Polylog.const 3).mul ((Polylog.const d).mul log)).add ((Polylog.const 2).add (log.add (.const 1))),
    h.mono fun v hard easy => hard (exists_circuit_parity easy ?_)⟩
  rw [pow_add, pow_mul 2 3, pow_add]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4 Nat.lt_log2_self)

end Pke.IndependentFactors

namespace ThreeXors.Split
open ThreeXors ThreeXors.Bridge Filter Pke Pke.Keys

theorem weak_iff {κ π q S : Nat} {f : V (κ + π) → F2} :
    WeakSecure f q S ↔ BiasedNoise.WeakPRF (fun k x => f (Fin.append k x)) q S (1 / S) := by
  refine (ind_iff ((full_bits κ).pairs ((full_bits π).tuples q)) (((full_bits π).tuples q).pairs (full_bits q))).trans
    ⟨fun h => ?_, fun h => ?_⟩
  · have := Indist.map_proj h (f := fun y : Fin q × Fin π ⊕ Fin q → F2 =>
      ((fun i j => y (.inl (i, j)) : Fin q → V π), (fun i => y (.inr i) : V q))) (by fun_prop)
    simp only [append_eq] at this
    exact this
  · have := Indist.map_proj h (f := fun (y : (Fin q → V π) × V q) =>
      (Sum.elim (fun p => y.1 p.1 p.2) y.2 : Fin q × Fin π ⊕ Fin q → F2)) (by fun_prop)
    simp only [append_eq]
    exact this

/-- The greatest `u` that satisfies `u ^ (c + 1) ≤ n ^ c`. -/
def root (c n : Nat) : Nat := Nat.nthRoot (c + 1) (n ^ c)
theorem le_root {u c n : Nat} : u ≤ root c n ↔ u ^ (c + 1) ≤ n ^ c := Nat.le_nthRoot_iff c.succ_ne_zero
theorem up_root (c : Nat) : UpExp (root c) ((c : ℝ) * 1 / (c + 1 : ℕ)) := (UpExp.id.pow c).nthRoot c.succ_pos
theorem low_root (c : Nat) : LowExp (root c) ((c : ℝ) * 1 / (c + 1 : ℕ)) := (LowExp.id.pow c).nthRoot c.succ_pos
theorem root_lt (c : Nat) : (c : ℝ) * 1 / (c + 1 : ℕ) < 1 := by
  rw [div_lt_one (Nat.cast_pos.2 c.succ_pos)]; push_cast; linarith

/-- Sequences of sublinear growth. -/
def Sub (w : ℕ → ℕ) : Prop := ∃ α < 1, UpExp w α
theorem Sub.add {w w' : ℕ → ℕ} : Sub w → Sub w' → Sub fun n => w n + w' n
  | ⟨_, h, u⟩, ⟨_, h', u'⟩ => ⟨_, max_lt h h', u.add_max u'⟩
theorem form_pad {X Y I I' P P' : Type} [Fintype X] [Pke.Bits Y] [Fintype I] [Fintype I'] [Fintype P] [Fintype P'] [Nonempty P]
    {f : Y → Keys.Table X} {Z : P' → Finset X} {S : ℕ} (e : P ↪ P') (ι : I ↪ I')
    (h : Forehead.HasForm f (fun v => Z (e v)) I S) : Forehead.HasForm f Z I' S := by
  classical
  obtain ⟨h, mem, circ, eq⟩ := h
  let g (i : I') (v : P') : Y → Keys.Table X := Function.extend ι (fun i => Function.extend e (h i) (fun _ _ => 1) v)
    (fun _ _ => 0) i
  have cases (Q : P' → (Y → Keys.Table X) → Prop) (h0 : ∀ v, Q v fun _ => 0) (h1 : ∀ v, Q v fun _ => 1)
      (hh : ∀ i v, Q (e v) (h i v)) (i v) : Q v (g i v) := by
    by_cases hi : ∃ a, ι a = i
    · obtain ⟨a, rfl⟩ := hi
      by_cases hv : ∃ b, e b = v
      · obtain ⟨b, rfl⟩ := hv
        simpa only [g, ι.injective.extend_apply, e.injective.extend_apply] using hh a b
      · simpa only [g, ι.injective.extend_apply, Function.extend_apply' _ _ _ hv] using h1 v
    · simpa only [g, Function.extend_apply' _ _ _ hi] using h0 v
  refine ⟨g, cases (fun v t => ∀ y, t y ∈ Bl (Z v)) (fun _ _ => Submodule.zero_mem _) (fun _ _ => one_mem_Bl) mem,
    cases (fun _ t => HasCirc t S) (fun _ => (IsProj.const _).hasCirc) (fun _ => (IsProj.const _).hasCirc) circ,
    fun y => (eq y).trans ?_⟩
  refine Fintype.sum_of_injective _ ι.injective _ _ (fun i hi => ?_) fun i => ?_
  · exact Finset.prod_eq_zero (Finset.mem_univ (e (Classical.arbitrary P)))
      (by simp only [g, Function.extend_apply' _ _ _ hi])
  · refine Fintype.prod_of_injective _ e.injective _ _ (fun v hv => ?_) fun v => ?_
    · simp only [g, ι.injective.extend_apply, Function.extend_apply' _ _ _ hv]
    · simp only [g, ι.injective.extend_apply, e.injective.extend_apply]

theorem append_inj {n : Nat} : Function.Injective fun p : V n × V n => (Fin.append p.1 p.2 : V (n + n)) :=
  (Fin.appendEquiv n n).injective

variable {a b : Nat}

theorem one_lt (hb : 0 < b) (h : b < a) : (1 : ℝ) < (a : ℝ) / b := by
  have := frac_lt (a' := 1) (b' := 1) hb (by decide) (by omega : 1 * b < a * 1)
  simpa using this

end ThreeXors.Split
