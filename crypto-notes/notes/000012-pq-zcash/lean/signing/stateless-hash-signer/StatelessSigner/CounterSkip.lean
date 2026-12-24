import StatelessSigner.SchemeInterface
import StatelessSigner.AbstractForgeryBound
/-! For the scheme: a first stage tries only the counters up to the first windowed one. -/
open Finset BigOperators Classical
namespace HashSigs.Par
theorem find_first {α : Type} (l : List α) (p : α → Bool) :
    (∀ g, l.find? p = some g → ∀ y, l.idxOf y < l.idxOf g → p y = false) ∧
    ∀ p' : α → Bool, (∀ x ∈ l, (∀ y, l.idxOf y < l.idxOf x → p y = false) → p' x = p x) →
      l.find? p' = l.find? p := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have key : p a = false → ∀ x, (∀ y, l.idxOf y < l.idxOf x → p y = false) →
        ∀ y, (a :: l).idxOf y < (a :: l).idxOf x → p y = false := by
      intro ha x h y hy
      by_cases e : a = y
      · exact e ▸ ha
      · by_cases f : a = x
        · simp [f] at hy
        · rw [List.idxOf_cons_ne _ e, List.idxOf_cons_ne _ f] at hy; exact h y (by omega)
    refine ⟨fun g hg => ?_, fun p' h => ?_⟩
    · cases ha : p a <;> simp only [List.find?_cons, ha] at hg
      · exact key ha g (ih.1 g hg)
      · cases hg; simp
    · have := h a (by simp) (by simp)
      cases ha : p a <;> simp only [List.find?_cons, ha, this]
      exact ih.2 p' fun x hx g => h x (List.mem_cons_of_mem _ hx) (key ha x g)
variable {Γ Val Out : Type} (π : Par Γ Val Out Val)
/-- The counter is outside the search, or an earlier counter is windowed. -/
def skipA (V : Addr Γ → Out) : Addr Γ → Prop
  | .dg l α γ => γ ∉ π.search ∨
      ∃ y, π.search.idxOf y < π.search.idxOf γ ∧ π.win (π.dig (V (.dg l α y))) = true
  | _ => False
noncomputable def sub : Addr Γ → ℕ
  | .dg _ _ γ => π.search.idxOf γ
  | _ => 0
theorem rk2_lt {T T' : Addr Γ} (h : π.rk T' < π.rk T) :
    π.rk T' * (π.search.length + 1) + π.sub T' < π.rk T * (π.search.length + 1) + π.sub T := by
  have : π.sub T' ≤ π.search.length := by cases T' <;> simp [sub, List.idxOf_le_length]
  nlinarith [Nat.mul_le_mul_right (π.search.length + 1) (Nat.succ_le_of_lt h), Nat.zero_le (π.sub T)]
variable {π}
noncomputable def skip (W : π.Wide) (z : Γ) : MarkingChances.Skip (ext W z) where
  skip V T := π.skipA (V ∘ π.code) T.1
  rk T := π.rk T.1 * (π.search.length + 1) + π.sub T.1
  rk_kids T T' h := π.rk2_lt ((ext W z).rk_kids T T' h)
  dgt_dep V V' T c p h g := (ext W z).dgt_dep V V' T c p h fun T' _ y => g T' (π.rk2_lt y)
  skip_4 V T h := by
    rcases T with ⟨_ | _ | _ | _ | _ | _, hT⟩ <;> first | exact h.elim | exact ⟨_, _, _, rfl⟩
  skip_dep V V' T h := by
    rcases T with ⟨_ | _ | _ | ⟨l, α, γ⟩ | _ | _, hT⟩ <;> try rfl
    refine propext (or_congr_right (exists_congr fun y => and_congr_right fun g => ?_))
    simp only [Function.comp, π.code_ok (T := .dg l α y) hT]
    rw [h]; simpa [rk, sub] using g
  dgt_skip V V' h := by
    funext s
    rcases s with ⟨⟨l, α, i⟩ | _, hs⟩; swap; · rfl
    show π.dgt (V' ∘ π.code) l α i = π.dgt (V ∘ π.code) l α i
    have e : ∀ γ ∈ π.search, (∀ y, π.search.idxOf y < π.search.idxOf γ →
        π.win (π.dig ((V ∘ π.code) (.dg l α y))) = false) → (V' ∘ π.code) (.dg l α γ) = (V ∘ π.code) (.dg l α γ) := by
      intro γ a b
      apply h; rw [π.code_ok (T := .dg l α γ) ⟨hs.1, hs.2.1⟩]
      rintro (c | ⟨y, c, d⟩)
      · exact c a
      · rw [b y c] at d; cases d
    obtain ⟨a, b⟩ := find_first π.search fun γ => π.win (π.dig ((V ∘ π.code) (.dg l α γ)))
    have g : π.gs (V' ∘ π.code) l α = π.gs (V ∘ π.code) l α := b _ fun x hx f => by rw [e x hx f]
    unfold dgt; rw [g]
    cases k : π.gs (V ∘ π.code) l α with
    | none => rfl
    | some γ => simp only; rw [e γ (List.mem_of_find?_eq_some k) (a γ k)]
end HashSigs.Par
