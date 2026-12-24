import StateRestoration
import FormSplitting
/-! Runs that are cut short. -/
open Finset Polynomial
namespace AesProofSig
open AesBytes

section cut
variable {S L P ι X Rw Y Dd I : Type} [Field S] [Fintype S] [Field L] [Fintype L] [Algebra S L] [DecidableEq P]
  [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Rw] [DecidableEq Rw] [Fintype Y] [Fintype Dd] [DecidableEq Dd]
  [Fintype I] [DecidableEq I] {κ a m q n1 n2 η l : ℕ}
lemma Cg.trans' {s t} (h : s ≤ t) {k k' k'' : Coins S L P X Rw Dd κ a m n1 n2 η l} (x : Cg t k k') (y : Cg s k' k'') : Cg s k k'' :=
  ⟨x.Γ.trans y.Γ, fun e => ⟨(x.τ (by omega)).1.trans (y.τ e).1, (x.τ (by omega)).2.trans (y.τ e).2⟩,
    fun e => (x.r (by omega)).trans (y.r e), fun i e => (x.c i (by omega)).trans (y.c i e),
    fun e => (x.χ (by omega)).trans (y.χ e), fun i e => (x.δ1 i (by omega)).trans (y.δ1 i e),
    fun e => ⟨(x.θ (by omega)).1.trans (y.θ e).1, (x.θ (by omega)).2.trans (y.θ e).2⟩,
    fun i e => (x.δ2 i (by omega)).trans (y.δ2 i e), fun i e => (x.ρ i (by omega)).trans (y.ρ i e),
    fun e => (x.J (by omega)).trans (y.J e)⟩
/-- A run cut after message t does not depend on how the coins are extended: if k agrees up to there
with what a causal extension gives on v, then v agrees with the extension's run up to message t. -/
theorem Lay.cut_ext (z : Lay S L ι X Rw Y Dd (I → S) κ a m q n1 n2) (x : P → S) (N N') (j0 : Cube κ)
    (coins : Sent S L Rw Dd κ a m q n1 n2 η l j0 → Coins S L P X Rw Dd κ a m n1 n2 η l)
    (hc : ∀ t v v', Ag t v v' → Cg t (coins v) (coins v')) (T k v v') (hv : z.sent k x N N' j0 T = v)
    (hv' : z.sent (coins v') x N N' j0 T = v') (t) (h : Cg t k (coins v)) : ∀ s ≤ t + 1, Ag s v v'
  | 0, _ => by constructor <;> intros <;> omega
  | s + 1, hs => by
    have := z.causal x N N' j0 s _ _ (Cg.trans' (by omega) h (hc s _ _ (cut_ext z x N N' j0 coins hc T k v v' hv hv' t h s (by omega)))) T
    rwa [hv, hv'] at this
/-- Any function of a uniform run (a cut, an abort) is that function of uniform bytes, and the bound
holds given it. -/
theorem cut_bound {A V Z C : Type*} [Fintype A] [Fintype V] (run : A → V) (col : A → C) (cut : V → Z) (w : Z) (c : C) (e : ℚ)
    (h : ∀ v, cut v = w → pr (fun T => run T = v ∧ col T = c) ≤ 1 / Fintype.card V * e) :
    pr (fun T => cut (run T) = w ∧ col T = c) ≤ pr (fun v => cut v = w) * e := by
  classical
  refine (pr_mono fun T hT => ⟨run T, mem_filter.2 ⟨mem_univ _, hT.1⟩, rfl, hT.2⟩).trans
    ((pr_union (univ.filter fun v => cut v = w) _ fun v hv => h v (mem_filter.1 hv).2).trans (le_of_eq ?_))
  rw [pr_eq_sum, sum_boole]; ring
end cut
end AesProofSig
#print axioms AesProofSig.Lay.cut_ext
#print axioms AesProofSig.cut_bound
