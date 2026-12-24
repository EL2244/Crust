import Foundations.PolyTime.Machine.Symbols

/-! The stack symbols of a Turing machine remain in a set containing every symbol that the machine can push. -/

noncomputable section

namespace Pke.Unif

open Crypto.Complexity Turing TM2 Function

variable {K : Type} {Γ : K → Type} {Λ σ : Type}

/-- Every symbol on every stack belongs to `G`. -/
def StacksIn (G : Set (Σ k, Γ k)) (S : ∀ k, List (Γ k)) : Prop := ∀ k, ∀ b ∈ S k, ⟨k, b⟩ ∈ G

variable {G : Set (Σ k, Γ k)} {M : Λ → Stmt Γ Λ σ} [DecidableEq K]

theorem StacksIn.update {S : ∀ k, List (Γ k)} (h : StacksIn G S) {k : K} {l : List (Γ k)}
    (hl : ∀ b ∈ l, ⟨k, b⟩ ∈ G) : StacksIn G (update S k l) := fun j => by
  by_cases e : j = k
  · subst e; simpa using hl
  · simpa [e] using h j

theorem StacksIn.stepAux {q : Stmt Γ Λ σ} (hq : pushed q ⊆ G) {S : ∀ k, List (Γ k)} (h : StacksIn G S) (v : σ) :
    StacksIn G (stepAux q v S).stk := by
  induction q generalizing v S with
  | push k f q ih =>
    exact ih (Set.union_subset_iff.1 hq).2 (h.update (List.forall_mem_cons.2 ⟨hq (.inl ⟨v, rfl⟩), h k⟩)) v
  | peek _ _ _ ih | load _ _ ih => exact ih hq h _
  | pop k _ _ ih => exact ih hq (h.update fun b hb => h k b (List.mem_of_mem_tail hb)) _
  | branch f _ _ ih ih' =>
    rw [TM2.stepAux]
    cases f v
    exacts [ih' (Set.union_subset_iff.1 hq).2 h v, ih (Set.union_subset_iff.1 hq).1 h v]
  | goto | halt => exact h

theorem StacksIn.next (hM : ∀ l, pushed (M l) ⊆ G) {c : Cfg Γ Λ σ} (h : StacksIn G c.stk) :
    StacksIn G (next M c).stk := by
  obtain ⟨_ | l, v, S⟩ := c
  exacts [h, h.stepAux (hM l) v]

end Pke.Unif
