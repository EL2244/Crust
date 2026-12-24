import ThreeXors.Pads.TwoPartDecomposition.FunctionsOfView
import Foundations.Bits.Strings
import NearLinearGoldreich.Update

/-! # Digests that stand in for a string

A point consists of an input p and a tuple y of blocks. Player i sees everything but block i, and the referee sees the
blocks and a digest ζ p y. The digest *stands in* for a string x p if every function of that string and the blocks is a
function of the referee plus functions of the players. The one fact that we need is substitution (`StandsIn.team`). -/
noncomputable section
namespace NearLinearGoldreich.Referee
open Finset Function Pke Pke.NormalForm

variable {P P' ι κ Z α Ω S : Type} [DecidableEq ι] [DecidableEq κ] {f : ℕ}

/-- The sums of functions that single players know. -/
def players (P ι : Type) [DecidableEq ι] (f : ℕ) : Submodule F2 (P × (ι → V f) → F2) :=
  ⨆ i, Via fun ω : P × (ι → V f) => (ω.1, update ω.2 i 0)

/-- The digest ζ stands in for the string x. -/
def StandsIn (ζ : P → (ι → V f) → Z) (x : P → α) : Prop :=
  Via (fun ω : P × (ι → V f) => (x ω.1, ω.2)) ≤ Via (fun ω : P × (ι → V f) => (ζ ω.1 ω.2, ω.2)) ⊔ players P ι f

variable [Fintype ι] {ζ : P → (ι → V f) → Z} {x : P → α}

theorem standsIn_iff : StandsIn ζ x ↔ ∀ Φ : α → (ι → V f) → F2,
    ∃ (referee : Z → (ι → V f) → F2) (player : ι → P → (ι → V f) → F2),
      ∀ p y, Φ (x p) y = referee (ζ p y) y + ∑ i, player i p (update y i 0) := by
  constructor
  · intro h Φ
    obtain ⟨r, hr, s, hs, eq⟩ := Submodule.mem_sup.1
      (@h (fun ω => Φ (x ω.1) ω.2) fun ω ω' e => congrArg (fun q : α × (ι → V f) => Φ q.1 q.2) e)
    obtain ⟨ψ, hψ, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ s).1 hs
    rw [Finsupp.sum_fintype _ _ fun _ => rfl] at eq
    obtain ⟨R, hR⟩ := Via.exists_eq hr
    choose Ψ hΨ using fun i => Via.exists_eq (hψ i)
    refine ⟨fun z y => R (z, y), fun i p y => Ψ i (p, y), fun p y => (congrFun eq (p, y)).symm.trans ?_⟩
    rw [Pi.add_apply, Finset.sum_apply, hR]
    exact congrArg _ (sum_congr rfl fun i _ => hΨ i _)
  · intro h g hg
    obtain ⟨Φ, hΦ⟩ := Via.exists_eq hg
    obtain ⟨R, Ψ, eq⟩ := h fun a y => Φ (a, y)
    have : g = (fun ω : P × (ι → V f) => R (ζ ω.1 ω.2) ω.2) + ∑ i, fun ω : P × (ι → V f) => Ψ i ω.1 (update ω.2 i 0) :=
      funext fun ω => by rw [hΦ, Pi.add_apply, Finset.sum_apply]; exact eq _ _
    rw [this]
    exact Submodule.add_mem_sup (fun ω ω' e => congrArg (fun q : Z × (ι → V f) => R q.1 q.2) e) (sum_mem fun i _ =>
      Submodule.mem_iSup_of_mem i fun ω ω' e => congrArg (fun q : P × (ι → V f) => Ψ i q.1 q.2) e)

/-- **Substitution.** The digest is formed with a team e of the blocks. Its input p and a further argument s may depend
on all the other blocks. -/
theorem StandsIn.team (h : StandsIn ζ x) {e : ι → κ} (he : Injective e) (p : P' × (κ → V f) → P) (s : P' × (κ → V f) → S)
    (outside : ∀ ω ω', ω.1 = ω'.1 → (∀ k, (∀ i, k ≠ e i) → ω.2 k = ω'.2 k) → p ω = p ω' ∧ s ω = s ω') :
    Via (fun ω => (x (p ω), s ω, ω.2)) ≤ Via (fun ω => (ζ (p ω) fun i => ω.2 (e i), s ω, ω.2)) ⊔ players P' κ f := by
  classical
  intro g hg
  let others (ω : P' × (κ → V f)) (k : {k // ∀ i, k ≠ e i}) : V f := ω.2 k
  obtain ⟨Φ, hΦ⟩ := Via.exists_eq (v := fun ω => (x (p ω), (fun i => ω.2 (e i)), s ω, others ω)) (f := g) fun ω ω' eq => by
    simp only [Prod.mk.injEq] at eq
    refine hg ω ω' (Prod.ext eq.1 (Prod.ext eq.2.2.1 (funext fun k => ?_)))
    by_cases hk : ∃ i, k = e i
    · obtain ⟨i, rfl⟩ := hk
      exact congrFun eq.2.1 i
    · exact congrFun eq.2.2.2 ⟨k, fun i hi => hk ⟨i, hi⟩⟩
  choose R Ψ split using fun t => standsIn_iff.1 h fun a y => Φ (a, y, t)
  have : g = (fun ω => R (s ω, others ω) (ζ (p ω) fun i => ω.2 (e i)) fun i => ω.2 (e i)) +
      ∑ i, fun ω => Ψ (s ω, others ω) i (p ω) (update (fun i => ω.2 (e i)) i 0) :=
    funext fun ω => by rw [hΦ, Pi.add_apply, Finset.sum_apply]; exact split _ _ _
  rw [this]
  refine Submodule.add_mem_sup (fun ω ω' eq => ?_) (sum_mem fun i _ => Submodule.mem_iSup_of_mem (e i) fun ω ω' eq => ?_)
  · simp only [Prod.mk.injEq] at eq
    beta_reduce
    rw [eq.1]
    simp only [others, eq.2.1, eq.2.2]
  · simp only [Prod.mk.injEq, update_eq_update] at eq
    obtain ⟨hp, hs⟩ := outside ω ω' eq.1 fun k hk => eq.2 k (hk i)
    have ho : others ω = others ω' := funext fun k => eq.2 k (k.2 i)
    have hy : update (fun i => ω.2 (e i)) i 0 = update (fun i => ω'.2 (e i)) i 0 :=
      update_eq_update.2 fun j ne => eq.2 _ (he.ne ne)
    beta_reduce
    rw [hp, hs, ho, hy]

end NearLinearGoldreich.Referee
