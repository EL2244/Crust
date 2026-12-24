import Shared.Quantum.Algorithms.Realization
import Shared.Quantum.Definitions.QueryCost
import Shared.Probability.Product

/-! # Composing query algorithms

Algorithms can use coins, process their outputs, and run one after another, each chosen by the output of the last. Their
queries add up. -/

noncomputable section
namespace Shared.Quantum
open Matrix Finset
variable {K J Q R ι κ α β : Type} [Fintype Q] [Fintype R] [Fintype ι] [Fintype κ] {O : K → Op Q} {p : K → Law α} {q r : ℕ}

/-! ## With all measurements deferred -/

/-- Exactly `q` queries prepare a state whose measurement gives the distribution `p k`. -/
def Prepares (O : K → Op Q) (p : K → Law α) (q : ℕ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (_ : Nonempty κ) (ψ : K → Ket κ) (out : κ → α),
    Converts O q (fun _ => ket ()) ψ ∧ ∀ k F, (p k).ex F = ∑ z, ‖ψ k z‖ ^ 2 * F (out z)

theorem Converts.prepares [Nonempty κ] {φ : Ket ι} {ψ : K → Ket κ} (h : Converts O q (fun _ => φ) ψ) (hφ : IsState φ)
    (hψ : ∀ k, IsState (ψ k)) (out : κ → α) : Prepares O (fun k => (hψ k).law.map out) q :=
  ⟨κ, inferInstance, inferInstance, ψ, out,
    h.congr (fun _ _ => (isState_ket ()).braket_self.trans hφ.braket_self.symm) fun _ _ => rfl, fun _ _ => rfl⟩

theorem Prepares.const (μ : Law α) : Prepares O (fun _ => μ) 0 := by
  obtain ⟨κ, _, w, out, nonneg, total, e⟩ := μ.isAverage
  have sq (z : κ) : ‖((√(w z) : ℝ) : ℂ)‖ ^ 2 = w z := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (nonneg z)]
  have state : IsState fun z => ((√(w z) : ℝ) : ℂ) := (sum_congr rfl fun z _ => sq z).trans total
  exact ⟨κ, inferInstance, state.nonempty, fun _ z => ((√(w z) : ℝ) : ℂ), out,
    .of_braket_eq fun _ _ => (isState_ket ()).braket_self.trans state.braket_self.symm, fun _ F => by simp only [sq, e]⟩

theorem Prepares.bind {f : K → α → Law β} (h : Prepares O p q) (h' : ∀ a, Prepares O (fun k => f k a) r) :
    Prepares O (fun k => (p k).bind (f k)) (q + r) := by
  obtain ⟨κ, _, ⟨z⟩, ψ, out, first, e⟩ := h
  choose μ _ nonempty χ out' second e' using h'
  refine ⟨Σ z, μ (out z), inferInstance, ⟨⟨z, (nonempty _).some⟩⟩, fun k y => ψ k y.1 * χ (out y.1) k y.2,
    fun y => out' (out y.1) y.2, first.trans ?_, fun k F => ?_⟩
  · refine .of_parts (fun z => (second (out z)).smul fun k => ψ k z) (fun k l => sum_congr rfl fun z _ => ?_)
      fun k l => Fintype.sum_sigma _
    rw [braket_smul_left, braket_smul_right, (isState_ket ()).braket_self, mul_one, Pi.star_apply]
  · simp only [Law.ex_bind, e, e', Fintype.sum_sigma, norm_mul, mul_pow, mul_sum, mul_assoc]

variable [DecidableEq Q] [DecidableEq R]

/-- Further queries can be made, and their answers ignored. -/
theorem Prepares.mono [Nonempty Q] (hO : ∀ k, IsUnitary (O k)) (h : Prepares O p q) (hqr : q ≤ r) : Prepares O p r := by
  have waste := (Converts.query O fun _ => uniformKet Q).prepares isState_uniformKet
    (fun k => (hO k).isState_mulVec isState_uniformKet) id
  induction hqr with
  | refl => exact h
  | step _ ih => simpa only [Law.bind_const, Nat.one_add] using waste.bind (f := fun k _ => p k) fun _ => ih

theorem Prepares.exists_algorithm [Nonempty Q] (h : Prepares O p q) :
    ∃ A : QueryAlgorithm Q α, A.queries = q ∧ ∀ k E, A.prob (O k) E = (p k).pr E := by
  obtain ⟨κ, _, _, ψ, out, h, e⟩ := h
  obtain ⟨A, hA, e'⟩ := h.exists_algorithm (isState_ket ()) out
  exact ⟨A, hA, fun k E => by simp [e', Law.pr, e, outcomeProb]⟩

theorem Prepares.hasQueryAlgorithm [Nonempty Q] (h : Prepares O p q) : HasQueryAlgorithm O p q :=
  h.exists_algorithm.imp fun _ h => ⟨h.1.le, h.2⟩

/-! ## Algorithms -/

theorem QueryAlgorithm.nonempty_register (A : QueryAlgorithm Q α) : Nonempty Q := A.start_isState.nonempty.map Prod.fst

theorem QueryAlgorithm.hasQueryAlgorithm (A : QueryAlgorithm Q α) (hO : ∀ k, IsUnitary (O k)) :
    HasQueryAlgorithm O (fun k => A.law (O k) (hO k)) A.queries := ⟨A, le_rfl, fun k E => (A.pr_law (hO k) E).symm⟩

/-- Prepare a state, measure it, and output a function of the outcome. -/
theorem Converts.hasQueryAlgorithm [Nonempty Q] [Nonempty κ] {φ : Ket ι} {ψ : K → Ket κ} (h : Converts O q (fun _ => φ) ψ)
    (hφ : IsState φ) (hψ : ∀ k, IsState (ψ k)) (out : κ → α) : HasQueryAlgorithm O (fun k => (hψ k).law.map out) q :=
  (h.prepares hφ hψ out).hasQueryAlgorithm

namespace HasQueryAlgorithm

theorem nonempty_register (h : HasQueryAlgorithm O p q) : Nonempty Q := h.elim fun A _ => A.nonempty_register

theorem mono (h : HasQueryAlgorithm O p q) (hqr : q ≤ r) : HasQueryAlgorithm O p r := h.imp fun _ h => ⟨h.1.trans hqr, h.2⟩

theorem congr {p' : K → Law α} (h : HasQueryAlgorithm O p q) (e : ∀ k, p k = p' k) : HasQueryAlgorithm O p' q := funext e ▸ h

/-- The family of oracles may be restricted or renamed. -/
theorem comp (h : HasQueryAlgorithm O p q) (f : J → K) : HasQueryAlgorithm (fun j => O (f j)) (fun j => p (f j)) q :=
  h.imp fun _ h => ⟨h.1, fun _ => h.2 _⟩

theorem prepares (hO : ∀ k, IsUnitary (O k)) (h : HasQueryAlgorithm O p q) : Prepares O p q := by
  obtain ⟨A, hA, e⟩ := h
  have := A.nonempty_register
  have := A.start_isState.nonempty
  obtain rfl : (fun k => A.law (O k) (hO k)) = p := funext fun k => Law.ext_pr fun _ => (A.pr_law _ _).trans (e k _)
  exact ((A.converts O A.queries).prepares A.start_isState (fun k => A.state_isState (hO k) _) A.output).mono hO hA

/-- An algorithm can be padded to make exactly `q` queries. -/
theorem exists_queries_eq (hO : ∀ k, IsUnitary (O k)) (h : HasQueryAlgorithm O p q) :
    ∃ A : QueryAlgorithm Q α, A.queries = q ∧ ∀ k E, A.prob (O k) E = (p k).pr E :=
  have := h.nonempty_register
  (h.prepares hO).exists_algorithm

/-- Coins are free. -/
theorem const [Nonempty Q] (μ : Law α) : HasQueryAlgorithm O (fun _ => μ) q := (Prepares.const μ).hasQueryAlgorithm.mono q.zero_le

theorem map (h : HasQueryAlgorithm O p q) (g : α → β) : HasQueryAlgorithm O (fun k => (p k).map g) q :=
  h.elim fun A h => ⟨{ A with output := fun z => g (A.output z) }, h.1, fun k E => h.2 k fun a => E (g a)⟩

/-- Run one algorithm, and then another that depends on its output. -/
theorem bind {f : K → α → Law β} (hO : ∀ k, IsUnitary (O k)) (h : HasQueryAlgorithm O p q)
    (h' : ∀ a, HasQueryAlgorithm O (fun k => f k a) r) : HasQueryAlgorithm O (fun k => (p k).bind (f k)) (q + r) :=
  have := h.nonempty_register
  ((h.prepares hO).bind fun a => (h' a).prepares hO).hasQueryAlgorithm

/-- A random choice of algorithm. -/
theorem mix {f : K → α → Law β} (hO : ∀ k, IsUnitary (O k)) (μ : Law α)
    (h : ∀ a ∈ μ.support, HasQueryAlgorithm O (fun k => f k a) q) : HasQueryAlgorithm O (fun k => μ.bind (f k)) q := by
  classical
  obtain ⟨a₀, h₀⟩ := μ.support_nonempty
  have := (h a₀ h₀).nonempty_register
  have all := (const (q := 0) μ).bind hO (f := fun k a => f k (if a ∈ μ.support then a else a₀))
    fun a => h _ (by split_ifs <;> assumption)
  exact (all.mono (zero_add q).le).congr fun k => Law.ext' fun F => by
    rw [Law.ex_bind, Law.ex_bind, μ.ex_eq_sum_support, μ.ex_eq_sum_support]
    exact sum_congr rfl fun a ha => by rw [ite_eq_left ha]

theorem prod {p' : K → Law β} (hO : ∀ k, IsUnitary (O k)) (h : HasQueryAlgorithm O p q) (h' : HasQueryAlgorithm O p' r) :
    HasQueryAlgorithm O (fun k => (p k).prod (p' k)) (q + r) := h.bind hO fun a => h'.map fun b => (a, b)

/-- Independent runs of `n` algorithms. -/
theorem pi [Nonempty Q] (hO : ∀ k, IsUnitary (O k)) : ∀ {n : ℕ} {p : K → Fin n → Law α},
    (∀ i, HasQueryAlgorithm O (fun k => p k i) q) → HasQueryAlgorithm O (fun k => Law.pi (p k)) (n * q)
  | 0, _, _ => (const (Law.pure Fin.elim0)).congr fun _ => Subsingleton.elim _ _
  | n + 1, p, h => by
    have rest := pi hO (p := fun k (i : Fin n) => p k i.succ) fun i => h i.succ
    have all := (h 0).bind hO fun a => rest.map (Fin.cons (α := fun _ => α) a)
    exact (all.mono (le_of_eq (by ring))).congr fun k => (Law.pi_finCons (p k)).symm

theorem iid (hO : ∀ k, IsUnitary (O k)) (h : HasQueryAlgorithm O p q) (n : ℕ) :
    HasQueryAlgorithm O (fun k => (p k).iid (Fin n)) (n * q) :=
  have := h.nonempty_register
  pi hO fun _ => h

/-- Each query to `O` is replaced by `c` queries to `P`. -/
theorem substitute [Nonempty R] {P : K → Op R} {c : ℕ} (h : HasQueryAlgorithm O p q) (hO : QueryImplements P O c) :
    HasQueryAlgorithm P p (c * q) := by
  obtain ⟨A, hA, e⟩ := h
  obtain ⟨B, hB, e'⟩ := A.exists_substitute hO
  exact ⟨B, hB.trans_le (Nat.mul_le_mul_left c hA), fun k E => (e' k E).trans (e k E)⟩

end HasQueryAlgorithm

end Shared.Quantum
