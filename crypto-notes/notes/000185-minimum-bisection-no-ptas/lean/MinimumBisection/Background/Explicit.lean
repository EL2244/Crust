import Shared.Complexity.PolyTime.Binary.Int
import Shared.Complexity.PolyTime.Search.Numbering
import Shared.Probability.Basic

/-!
# Explicit distributions

The reduction describes its equations as the outcomes of a random experiment. It is deterministic because it can list
all the outcomes in polynomial time.
-/

noncomputable section

namespace MinimumBisection

open Complexity

variable {I : Type} [Coded I] {β γ ι : I → Type} [∀ a, Coded (β a)] [∀ a, Coded (γ a)] [∀ a, Coded (ι a)]

/-- **Definition 6.1.** A deterministic polynomial-time algorithm maps the input to a nonempty multiset on which the
distribution is uniform. -/
def Explicit (μ : ∀ a, Law (β a)) : Prop :=
  ∃ (N : I → ℕ) (f : ∀ a, Fin (N a + 1) → β a), PolyTime f ∧ ∀ a, μ a = law (f a)

namespace Explicit

variable {μ : ∀ a, Law (β a)} {ν : ∀ a, Law (γ a)}

theorem congr {μ' : ∀ a, Law (β a)} (h : Explicit μ) (eq : ∀ a, μ a = μ' a) : Explicit μ' := funext eq ▸ h

theorem map (h : Explicit μ) (φ : ∀ a, β a → γ a) (hφ : PTime (ext enc β) fun p => φ p.1 p.2) :
    Explicit fun a => (μ a).map (φ a) := by
  obtain ⟨N, f, hf, eq⟩ := h
  exact ⟨N, fun a i => φ a (f a i), (PTime.lam hf.ptime.listed (hφ.substAlong _ ptree_ext hf.ptime.unlam)).polyTime,
    fun a => by simp [eq]⟩

protected theorem unif [∀ a, Finite (ι a)] [∀ a, Nonempty (ι a)] (h : Listed enc ι) : Explicit fun a => unif (ι a) := by
  have size : Listed enc fun a => Fin (Nat.card (ι a) - 1 + 1) := by ptime
  obtain ⟨φ, hφ⟩ := size.exists_equiv h fun a => by rw [Nat.card_fin, Nat.sub_add_cancel Nat.card_pos]
  exact ⟨_, fun a i => φ a i, hφ.polyTime, fun a => (law_bijective (φ a).bijective).symm⟩

/-- A uniform element of a fixed finite set. -/
theorem const (K : Type) [Coded K] [Finite K] [Nonempty K] : Explicit fun _ : I => unif K := .unif (.const K)

theorem prod (hμ : Explicit μ) (hν : Explicit ν) : Explicit fun a => (μ a).prod (ν a) := by
  obtain ⟨M, f, hf, eq⟩ := hμ
  obtain ⟨N, g, hg, eq'⟩ := hν
  have hf := hf.ptime
  have hg := hg.ptime
  exact ((Explicit.unif (hf.listed.prod hg.listed)).map (fun a p => (f a p.1, g a p.2)) (by ptime)).congr fun a => by
    rw [eq, eq', ← law_pair, unif_map]

theorem pi {n : ℕ} {μ : Fin n → ∀ a, Law (β a)} (h : ∀ i, Explicit (μ i)) : Explicit fun a => Law.pi (μ · a) := by
  induction n with
  | zero =>
    exact ((const Unit).map (fun a _ => (![] : Fin 0 → β a)) (by ptime)).congr fun a => by
      rw [Law.pi_of_isEmpty _ ![], Law.map_const]
  | succ n ih =>
    exact (((h 0).prod (ih fun i => h i.succ)).map (fun a p => (Fin.cons p.1 p.2 : Fin (n + 1) → β a))
      (by ptime)).congr fun a => (Law.pi_finCons (μ · a)).symm

/-- A mixture of a constant number of explicit distributions is explicit: sample from all of them, and then pick one. -/
theorem mixture {K : Type} [Finite K] [Nonempty K] {μ : K → ∀ a, Law (β a)} (h : ∀ t, Explicit (μ t)) :
    Explicit fun a => (unif K).bind (μ · a) := by
  let φ := (Finite.equivFin K).symm
  have : Nonempty (Fin (Nat.card K)) := φ.nonempty
  refine (((const (Fin (Nat.card K))).prod (pi fun i => h (φ i))).map (fun _ p => p.2 p.1) (by ptime)).congr fun a => ?_
  ext ψ
  simp only [Law.ex_map, Law.ex_prod, Law.ex_bind]
  rw [← ex_unif_equiv φ]
  exact Law.ex_congr _ fun i => Law.ex_pi_apply (fun i => μ (φ i) a) i ψ

/-- A set that carries an explicit distribution of full support can be listed. -/
theorem listed [∀ a, Finite (β a)] (h : Explicit μ) (full : ∀ a x, x ∈ (μ a).support) : Listed enc β := by
  obtain ⟨N, f, hf, eq⟩ := h
  exact hf.ptime.listed.of_surjective hf.ptime.unlam fun a x => mem_support_law.1 (eq a ▸ full a x)

end Explicit

end MinimumBisection
