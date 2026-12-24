import StatelessSigner.CounterSkip
import StatelessSigner.CompressingInterface
/-! Skipped counters for values of several widths. -/
open Finset BigOperators Classical
namespace HashSigs.Par
variable {Γ Val Out Y : Type} (π : Par Γ Val Out Y)
/-- The counter is outside the search, or an earlier counter is windowed. -/
def skipAC (V : Addr Γ → Out) : Addr Γ → Prop
  | .dg l α γ => γ ∉ π.search ∨
      ∃ y, π.search.idxOf y < π.search.idxOf γ ∧ π.win (π.dig (V (.dg l α y))) = true
  | _ => False
noncomputable def subC : Addr Γ → ℕ
  | .dg _ _ γ => π.search.idxOf γ
  | _ => 0
theorem rk2_ltC {T T' : Addr Γ} (h : π.rkC T' < π.rkC T) :
    π.rkC T' * (π.search.length + 1) + π.subC T' < π.rkC T * (π.search.length + 1) + π.subC T := by
  have : π.subC T' ≤ π.search.length := by cases T' <;> simp [subC, List.idxOf_le_length]
  nlinarith [Nat.mul_le_mul_right (π.search.length + 1) (Nat.succ_le_of_lt h), Nat.zero_le (π.subC T)]
variable {π}
noncomputable def skipC (W : π.WideC) (z : Γ) : MarkingChances.Skip (extC W z) where
  skip V T := π.skipAC (V ∘ π.code) T.1
  rk T := π.rkC T.1 * (π.search.length + 1) + π.subC T.1
  rk_kids T T' h := π.rk2_ltC ((extC W z).rk_kids T T' h)
  dgt_dep V V' T c p h g := (extC W z).dgt_dep V V' T c p h fun T' _ y => g T' (π.rk2_ltC y)
  skip_4 V T h := by
    rcases T with ⟨_ | _ | _ | _ | _ | _, hT⟩ <;> first | exact h.elim | exact ⟨_, _, _, rfl⟩
  skip_dep V V' T h := by
    rcases T with ⟨_ | _ | _ | ⟨l, α, γ⟩ | _ | _, hT⟩ <;> try rfl
    refine propext (or_congr_right (exists_congr fun y => and_congr_right fun g => ?_))
    simp only [Function.comp, π.code_ok (T := .dg l α y) hT]
    rw [h]; simpa [rkC, subC] using g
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
