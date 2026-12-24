import NoAdvice.Method.Clock
import Foundations.PolyTime.Search.Draw
import Foundations.PolyTime.Bits.Spanned
import Foundations.Prob.Part

/-! # What an algorithm can draw

Every experiment in the proof is a function of uniform coins from some finite set. `Coins e Ω` says that an algorithm
can draw such coins from fair bits, to any precision that it is given in unary. The tactic `ptime` proves it for
products, tables and subspaces. -/

open scoped Classical

noncomputable section
namespace NoAdvice
open Pke Unif

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {Ω Ω' ι : α → Type} [∀ a, Coded (Ω a)]
  [∀ a, Finite (Ω a)] [∀ a, Coded (Ω' a)] [∀ a, Finite (Ω' a)] [∀ a, Coded (ι a)] [∀ a, Finite (ι a)]

/-- Nearly uniform elements of `Ω a` can be drawn in polynomial time. -/
def Coins (e : α → Unif.Tree) (Ω : α → Type) [∀ a, Coded (Ω a)] [∀ a, Finite (Ω a)] : Prop :=
  Drawable (ext e fun _ => ℕ) fun p => Ω p.1

/-- A lower bound on the probability of each point is one on every mean. -/
theorem mul_ex_unif_le {Ω : Type} [Finite Ω] [Nonempty Ω] {μ : Law Ω} {c : ℝ}
    (h : ∀ ω, c / Nat.card Ω ≤ μ.pr (· = ω)) {φ : Ω → ℝ} (pos : ∀ ω, 0 ≤ φ ω) : c * (unif Ω).ex φ ≤ μ.ex φ := by
  have := Fintype.ofFinite Ω
  rw [Law.ex_eq_sum, μ.ex_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ => ?_
  rw [pr_unif_eq, ← mul_assoc, mul_one_div, ← Nat.card_eq_fintype_card]
  exact mul_le_mul_of_nonneg_right (h ω) (pos ω)

namespace Coins

theorem drawable_pull (h : Coins e Ω) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    Drawable e' fun a => Ω (φ a) := by
  intro R hR
  obtain ⟨I, _, _, d, hI, hd, share⟩ := h (·.2) .var
  have hψ : PTree e' fun a => ext e (fun _ => ℕ) ⟨φ a, R a⟩ := hφ.node hR
  exact ⟨fun a => I ⟨φ a, R a⟩, inferInstance, inferInstance, fun a => d ⟨φ a, R a⟩, hI.pull _ hψ,
    hd.pull _ (hψ.ext_map fun p => I p → F2), fun a => share ⟨φ a, R a⟩⟩

theorem drawable (h : Coins e Ω) : Drawable e Ω := h.drawable_pull id .self

theorem pull (h : Coins e Ω) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : Coins e' fun a => Ω (φ a) :=
  h.drawable_pull (fun p : Σ _ : α', ℕ => φ p.1) (hφ.pull _ ptree_ext)

theorem weaken {κ : α → Type} [∀ a, Coded (κ a)] (h : Coins e Ω) : Coins (ext e κ) fun p => Ω p.1 :=
  h.pull _ ptree_ext

theorem restrict {c : α → Prop} (h : Coins e Ω) : Coins (sub e c) fun p => Ω p.1 := h.pull _ ptree_sub

theorem of_listed [∀ a, Nonempty (Ω a)] (h : Listed e Ω) : Coins e Ω := (h.pull _ ptree_ext).drawable

theorem const (Ω : Type) [Coded Ω] [Finite Ω] [Nonempty Ω] : Coins e fun _ => Ω := .of_listed (.const Ω)

@[ptime] theorem fin {n : α → ℕ} [∀ a, Nonempty (Fin (n a))] (hn : PTime e n) : Coins e fun a => Fin (n a) :=
  .of_listed (.fin hn)

@[ptime] theorem prod (h : Coins e Ω) (h' : Coins e Ω') : Coins e fun a => Ω a × Ω' a := Drawable.prod h h'

@[ptime] theorem pi {δ : ∀ a, ι a → Type} [∀ a i, Coded (δ a i)] [∀ a i, Finite (δ a i)] (h : Listed e ι)
    (h' : Coins (ext e ι) fun p => δ p.1 p.2) : Coins e fun a => ∀ i, δ a i :=
  Drawable.pi (h.pull _ ptree_ext) (h'.drawable_pull _ (PTree.ext_map ptree_ext ι))

/-- Coins may be computed from other coins. -/
theorem map [∀ a, Nonempty (Ω a)] [∀ a, Nonempty (Ω' a)] (h : Coins e Ω) (f : ∀ a, Ω a → Ω' a)
    (hf : PTime (ext e Ω) fun p => f p.1 p.2) (uniform : ∀ a, law (f a) = unif (Ω' a)) : Coins e Ω' := by
  classical
  intro R hR
  obtain ⟨I, _, _, d, hI, hd, share⟩ := h R hR
  refine ⟨I, inferInstance, inferInstance, fun p y => f p.1 (d p y), hI,
    hf.substAlong (fun q : Σ p, I p → F2 => q.1.1) (ptree_ext.pull _ ptree_ext) hd, fun p ω => ?_⟩
  have le := mul_ex_unif_le (μ := law (d p)) (share p) (φ := fun x => if f p.1 x = ω then 1 else 0)
    fun x => by split_ifs <;> norm_num
  have := Fintype.ofFinite (Ω' p.1)
  rwa [← Law.pr_eq, ← Law.pr_eq, pr_eq_of_unif (uniform p.1), mul_one_div, ← Nat.card_eq_fintype_card] at le

/-- The coins are drawn from a string of fair bits, and every mean keeps all but a fraction 1/(R + 1) of its value. -/
theorem exists_bits [∀ a, Nonempty (Ω a)] (h : Coins e Ω) {R : α → ℕ} (hR : PTime e R) :
    ∃ (r : α → ℕ) (d : ∀ a, V (r a) → Ω a), PTime e r ∧ PTime (ext e fun a => V (r a)) (fun p => d p.1 p.2) ∧
      ∀ a (φ : Ω a → ℝ), (∀ ω, 0 ≤ φ ω) →
        (1 - 1 / (R a + 1)) * (unif (Ω a)).ex φ ≤ (unif (V (r a))).ex fun y => φ (d a y) := by
  obtain ⟨I, _, _, d, hI, hd, share⟩ := h.drawable R hR
  obtain ⟨σ, hσ, -⟩ := hI.exists_equivFin
  refine ⟨fun a => Fintype.card (I a), fun a y => d a fun i => y (σ a i), by ptime, ?_, fun a φ pos => ?_⟩
  · have := hσ.unlam
    ptime
  · have le := mul_ex_unif_le (μ := law (d a)) (share a) pos
    rwa [← law_comp (law_restrict (σ a).injective)] at le

/-- Whatever can be drawn has a code of polynomial size. -/
theorem bounded (h : Coins e Ω) : Bounded e Ω := by
  classical
  obtain ⟨I, _, _, d, hI, hd, share⟩ := h.drawable _ (.const 1)
  obtain ⟨b, hb, le⟩ := PBound.exists_forall_le hd.size (by ptime)
  refine ⟨b, hb, fun a ω => ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y, d a y = ω := by
    by_contra none
    have : Nonempty (Ω a) := ⟨ω⟩
    have pos : (0 : ℝ) < (1 - 1 / ((1 : ℕ) + 1)) / Nat.card (Ω a) :=
      div_pos (by norm_num) (Nat.cast_pos.2 Nat.card_pos)
    have := pos.trans_le (share a ω)
    simp [Law.pr_eq, not_exists.1 none] at this
  exact le ⟨a, y⟩

/-- A uniform element of a subspace is a random sum of its generators. -/
@[ptime] theorem subspace {W : α → Type} [∀ a, AddCommGroup (W a)] [∀ a, Module F2 (W a)] [∀ a, Coded (W a)]
    [∀ a, Finite (W a)] {U : ∀ a, Submodule F2 (W a)} (hU : USpan e U) (hW : PAdd e W) : Coins e fun a => U a := by
  obtain ⟨l, hl, span⟩ := hU
  have mem (a) (i : Fin (l a).length) : (l a)[i.1] ∈ U a := span a ▸ Submodule.subset_span (List.getElem_mem _)
  let f (a) : V (l a).length →+ U a :=
    (Fintype.linearCombination F2 fun i => (⟨_, mem a i⟩ : U a)).toAddMonoidHom
  have value (a c) : (f a c).1 = ∑ i, c i • (l a)[i.1] := Submodule.coe_sum ..
  refine Coins.map (Ω := fun a => V (l a).length) (by ptime) (fun a => f a) ?_
    fun a => law_of_surjective (f a) ?_
  · have time : PTime (ext e fun a => V (l a).length) fun p =>
        ∑ i : Fin (l p.1).length, if p.2 i = 1 then (l p.1)[i.1] else 0 := by ptime
    refine PTime.subtypeMk (time.congr fun p => (value ..).trans (Finset.sum_congr rfl fun i _ => ?_))
    rcases F2.eq_zero_or_one (p.2 i) with h | h <;> simp [h]
  · rintro ⟨x, hx⟩
    have entries : {y | y ∈ l a} ⊆ Set.range fun i : Fin (l a).length => (l a)[i.1] := fun y (hy : y ∈ l a) => by
      obtain ⟨i, hi, eq⟩ := List.getElem_of_mem hy
      exact ⟨⟨i, hi⟩, eq⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F2).1 (Submodule.span_mono entries ((span a).ge hx))
    exact ⟨c, Subtype.ext ((value a c).trans hc)⟩

end Coins
end NoAdvice
