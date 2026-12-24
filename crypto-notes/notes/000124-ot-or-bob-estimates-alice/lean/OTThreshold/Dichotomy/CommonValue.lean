import OTThreshold.Headline

/-! # Values that both parties can compute

Each party runs a PPT algorithm on its own view, and the two results are nearly always equal. A list of such values is again
one. -/

noncomputable section
namespace OTThreshold
open Complexity Cryptography

variable {A B Z Z' ι : Type} [Coded A] [Coded B] [Coded Z] [Coded Z'] [Coded ι] {I J : Set ℕ} {δ ε : ℝ}
  {μ : ℕ → Law (A × B)}

/-- A fixed number of PPT algorithms can be run side by side. -/
theorem ppt_sideBySide [Finite ι] [Nonempty ι] {F : ι → ℕ → A → Law Z} (h : ∀ i, PPT (F i)) :
    PPT fun κ v => Law.pi fun i => F i κ v := by
  classical
  have chosen (l : List ι) : ∃ G : ℕ → A × ι → Law Z, PPT G ∧ ∀ i ∈ l, ∀ κ v, F i κ v = G κ (v, i) := by
    induction l with
    | nil => exact ⟨fun κ p => F (Classical.arbitrary ι) κ p.1, by efficient [(h (Classical.arbitrary ι)).call], nofun⟩
    | cons j l ih =>
      obtain ⟨G, hG, same⟩ := ih
      refine ⟨fun κ p => if p.2 = j then F j κ p.1 else G κ p, by efficient [(h j).call, hG.call], fun i mem κ v => ?_⟩
      by_cases eq : i = j
      · simp [eq]
      · simp [eq, same i ((List.mem_cons.1 mem).resolve_left eq)]
  obtain ⟨G, hG, same⟩ := chosen (allOf ι)
  simp only [fun i => same i (mem_allOf i)]
  efficient [hG.call]

/-- A value in `Z` that each party computes from its own view. On `J`, the two copies differ with probability at most `δ`. -/
structure CommonValue (J : Set ℕ) (δ : ℝ) (μ : ℕ → Law (A × B)) (Z : Type) [Coded Z] where
  alice : ℕ → A → Law Z
  bob : ℕ → B → Law Z
  ppt_alice : PPT alice
  ppt_bob : PPT bob
  agree : ∀ κ ∈ J, (bothRun (μ κ) (alice κ) (bob κ)).pr (fun z => z.1 ≠ z.2) ≤ δ

namespace CommonValue

def mono (c : CommonValue I δ μ Z) (sub : J ⊆ I) (le : δ ≤ ε) : CommonValue J ε μ Z :=
  { c with agree := fun κ hκ => (c.agree κ (sub hκ)).trans le }

/-- A common value does not depend on which party is named first. -/
def unswap (c : CommonValue J δ (swapped μ) Z) : CommonValue J δ μ Z where
  alice := c.bob
  bob := c.alice
  ppt_alice := c.ppt_bob
  ppt_bob := c.ppt_alice
  agree κ hκ := le_trans ((μ κ).ex_mono fun v => le_of_eq <| (Law.pr_prod' (c.bob κ v.1) (c.alice κ v.2) _).trans <|
    (c.alice κ v.2).ex_congr fun _ => (c.bob κ v.1).pr_congr fun _ => ne_comm) (c.agree κ hκ)

def map [Finite Z] (c : CommonValue J δ μ Z) (table : Z → Z') : CommonValue J δ μ Z' where
  alice κ v := (c.alice κ v).map table
  bob κ v := (c.bob κ v).map table
  ppt_alice := by efficient [c.ppt_alice.call, ptime_table table]
  ppt_bob := by efficient [c.ppt_bob.call, ptime_table table]
  agree κ hκ := ((bothRun (μ κ) (c.alice κ) (c.bob κ)).pr_mono (E := fun z => table z.1 ≠ table z.2)
    fun _ => mt (congrArg table)).trans (c.agree κ hκ)

/-- The list of several common values, computed with independent coins. -/
def pi [Fintype ι] [Nonempty ι] (c : ι → CommonValue J δ μ Z) : CommonValue J (Fintype.card ι * δ) μ (ι → Z) where
  alice κ v := .pi fun i => (c i).alice κ v
  bob κ v := .pi fun i => (c i).bob κ v
  ppt_alice := ppt_sideBySide fun i => (c i).ppt_alice
  ppt_bob := ppt_sideBySide fun i => (c i).ppt_bob
  agree κ hκ := by
    refine (Law.pr_mono _ fun _ => Function.ne_iff.1).trans (Law.pr_exists_le_card_mul_const _ fun i => ?_)
    refine le_of_eq_of_le ((μ κ).ex_congr fun v => ?_) ((c i).agree κ hκ)
    exact congrArg₂ (fun a b : Law Z => (a.prod b).pr fun z => z.1 ≠ z.2)
      (Law.pi_map_apply (fun i => (c i).alice κ v.1) i) (Law.pi_map_apply (fun i => (c i).bob κ v.2) i)

end CommonValue
end OTThreshold
