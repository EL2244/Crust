import Vrf.Math.Ideal.Coefficient
import Vrf.Ring.Statement.Ascon
/-! # Weak PRF: the two worlds, and the ratio at a good transcript -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Finset Vrf.Ideal
open scoped ENNReal

section
variable {W : Ideal.World} {A V : Type} {U : ℕ}
/-- The answers of the oracles and of the members. -/
def answers (ω : W.Ω) (f : Fin U × A → V) : (z : W.Z ⊕ Fin U × A) → Two W.R (fun _ => V) z
  | .inl z => W.g ω z | .inr p => f p
theorem fixed_withValues {α : Type} (ω : W.Ω) (f : Fin U × A → V) (D : Prog (W.Z ⊕ Fin U × A) (Two W.R fun _ => V) α) :
    fixed (W.g ω) (withValues f D) = fixed (answers ω f) D := by
  unfold withValues
  induction D with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => cases z <;> exact ih _
end

/-- Entries that are new on both sides cost a permutation no more than they cost a table. -/
theorem perm_entries {B ι : Type} [Fintype B] (S : Set (B × B)) (u v : ι → B) (E : Finset ι) (hu : Set.InjOn u E)
    (hv : Set.InjOn v E) (hS : ∀ p ∈ E, ∀ e ∈ S, e.1 ≠ u p ∧ e.2 ≠ v p) :
    (Fintype.card B : ℝ≥0∞)⁻¹ ^ E.card * mean (unif (Equiv.Perm B)) (fun P => ind (Holds S P)) ≤
      mean (unif (Equiv.Perm B)) fun P => ind (Holds S P ∧ ∀ p ∈ E, P (u p) = v p) := by
  induction E using Finset.induction generalizing S with
  | empty => simp
  | insert p E hp ih =>
    rw [coe_insert] at hu hv
    have a₁ := (Set.injOn_insert (by simpa using hp)).1 hu
    have a₂ := (Set.injOn_insert (by simpa using hp)).1 hv
    have := ih (insert (u p, v p) S) a₁.1 a₂.1 fun p' h' e he => by
      rcases he with rfl | he
      · exact ⟨fun c => a₁.2 ⟨p', h', c.symm⟩, fun c => a₂.2 ⟨p', h', c.symm⟩⟩
      · exact hS p' (mem_insert_of_mem h') e he
    rw [card_insert_of_notMem hp, pow_succ, mul_assoc]
    refine le_trans (mul_le_mul_right (holds_step_le S (fun e he => (hS p (mem_insert_self _ _) e he).1)
      fun e he => (hS p (mem_insert_self _ _) e he).2) _) (this.trans (le_of_eq ?_))
    simp only [holds_insert, forall_mem_insert, and_assoc]

variable {W₀ : Ideal.World} {A B K : Type} [Fintype A] [Fintype B] [AddCommGroup B] [AddCommGroup K] {U : ℕ}
/-- The calls of a distinguisher. -/
abbrev Ask (W₀ : Ideal.World) (A B : Type) [Fintype A] [Fintype B] [AddCommGroup B] (U : ℕ) := (ideal W₀ A B).Z ⊕ Fin U × A
abbrev Tr (W₀ : Ideal.World) (A B : Type) [Fintype A] [Fintype B] [AddCommGroup B] (U : ℕ) :=
  Transcript (Z := Ask W₀ A B U) (Two (ideal W₀ A B).R fun _ => B)
/-- The label that a call hashes or evaluates. -/
def ptLabel : Ask W₀ A B U → Option A | .inl (.inl (.inl a)) => some a | .inr p => some p.2 | _ => none
/-- The member and label that a call evaluates. -/
def ptValue : Ask W₀ A B U → Option (Fin U × A) | .inr p => some p | _ => none
/-- The input of the entry of `P` that a call reads. -/
def ptEntry (P : Equiv.Perm B) : Ask W₀ A B U → Option B
  | .inl (.inl (.inr (.inl x))) => some x | .inl (.inl (.inr (.inr y))) => some (P.symm y) | _ => none
/-- The implied entries differ from each other and from the queried entries, on both sides. -/
def Good (i o : K →+ B) (H : A → B) (k : Fin U → K) (P : Equiv.Perm B) (f : Fin U × A → B) (τ : Tr W₀ A B U) : Prop :=
  Set.InjOn (fun p : Fin U × A => H p.2 + i (k p.1)) (touched ptValue τ) ∧
  Set.InjOn (fun p : Fin U × A => f p - o (k p.1)) (touched ptValue τ) ∧
  ∀ p ∈ touched ptValue τ, ∀ x ∈ touched (ptEntry P) τ, x ≠ H p.2 + i (k p.1) ∧ P x ≠ f p - o (k p.1)

theorem mem_touched {Z A : Type} {R : Z → Type} [Fintype A] {pt : Z → Option A} {τ : Transcript R} {a : A} :
    a ∈ touched pt τ ↔ ∃ e ∈ τ, pt e.1 = some a := by simp only [touched, mem_filter, mem_univ, true_and]

theorem ratio (i o : K →+ B) (H : A → B) (w : W₀.Ω) (k : Fin U → K) (τ : Tr W₀ A B U) :
    mean (unif (Equiv.Perm B)) (fun P => mean (unif (Fin U × A → B)) fun f =>
      ind (Agrees (answers (W := ideal W₀ A B) ((H, P), w) f) τ ∧ Good i o H k P f τ)) ≤
    mean (unif (Equiv.Perm B)) fun P =>
      ind (Agrees (answers (W := ideal W₀ A B) ((H, P), w) fun p => P (H p.2 + i (k p.1)) + o (k p.1)) τ) := by
  by_cases h : ∃ P f, Agrees (answers (W := ideal W₀ A B) ((H, P), w) f) τ ∧ Good i o H k P f τ
  swap
  · push Not at h
    exact le_trans (mean_le _ fun P _ => mean_le _ fun f _ => (ind_neg fun c => h P f c.1 c.2).le) zero_le
  obtain ⟨P₀, f₀, ha, hg⟩ := h
  let S : Set (B × B) := {e | e.1 ∈ touched (ptEntry P₀) τ ∧ e.2 = P₀ e.1}
  refine le_trans ?_ ((perm_entries S _ _ _ hg.1 hg.2.1 fun p hp e he => he.2 ▸ hg.2.2 p hp e.1 he.1).trans ?_)
  · rw [← table_agrees _ f₀, ← mean_mul]
    refine mean_mono _ fun P _ => ?_
    rw [← mean_mul_const]
    refine mean_mono _ fun f _ => ?_
    rw [← ind_and]
    refine ind_mono fun ⟨hb, _⟩ => ⟨fun p hp => ?_, fun e he => ?_⟩
    · obtain ⟨⟨z, r⟩, m, c⟩ := mem_touched.1 hp
      have := (hb _ m).trans (ha _ m).symm
      rcases z with z | p'
      · cases c
      · cases c; exact this
    · obtain ⟨⟨z, r⟩, m, c⟩ := mem_touched.1 he.1
      have := (hb _ m).trans (ha _ m).symm
      rw [he.2]
      rcases z with ((a | x | y) | z) | p' <;> simp only [ptEntry, Option.some.injEq, reduceCtorEq] at c
      · exact c ▸ this
      · rw [← c, Equiv.apply_symm_apply, ← show P.symm y = P₀.symm y from this, Equiv.apply_symm_apply]
  · refine mean_ind_mono _ fun P _ ⟨h1, h2⟩ ⟨z, r⟩ m => Eq.trans ?_ (ha _ m)
    rcases z with ((a | x | y) | z) | p'
    · rfl
    · exact h1 (x, P₀ x) ⟨mem_touched.2 ⟨_, m, rfl⟩, rfl⟩
    · exact P.symm_apply_eq.2 (h1 (P₀.symm y, y) ⟨mem_touched.2 ⟨_, m, rfl⟩, by simp⟩).symm
    · rfl
    · exact (congrArg (· + o (k p'.1)) (h2 p' (mem_touched.2 ⟨_, m, rfl⟩))).trans (sub_add_cancel _ _)

end Vrf.Ring
