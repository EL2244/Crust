import ThreeXors.IndependentFactors.Share.CountingAggregatesAndRows
import ThreeXors.IndependentFactors.Share.OneStepFromRows
import ThreeXors.IndependentFactors.Share.WindowsOfOneRound

/-! # The sharing is secure

Theorem 20.26(a). Pads and pseudorandom rows realize the whole descent, with shares that do not depend on the data
(`holds_fall`). The proof is by induction on the stages. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Fall

open Pke.Keys

variable {Nd : Type} {C : Codes} {X : Type} [Fintype Nd] [Fintype X] [DecidableEq X] {σ : System Nd C X} (F : Fall σ)

/-- One stage over a secure sharing is secure. The shares of the step read only its right components, and the reset has
made these independent of the data. -/
theorem holds_share {b : ℕ} {P : Pairs X} {nm : F.Name b P → C.Area → C.Chunk} {τ : Share (F.next b P nm)} {Cl : Type}
    [Fintype Cl] (cls : P.O → Cl) {idx idx' size s : ℕ} {ε η δ : ℝ} (pad : F.full.Holds idx' size s ε)
    (law : ∀ D Sg S, Disjoint D Sg → (rows (F.cut b) F.V F.Jx D Sg S).Holds idx s η)
    (few : Fintype.card (F.Row b) + Fintype.card (F.Col b) + 1 ≤ 2 ^ idx) (h : τ.Holds (fun _ _ => True) s δ) :
    (F.share b P nm τ cls).Holds (fun _ _ => True) s (δ + 2 * Fintype.card (F.Comp P) *
      (η + Fintype.card (F.Col b) * ε) + Fintype.card P.A * ε) := by
  -- The row schemes of the stage are secure, since their sets Σ are disjoint from their bases.
  have rows (g : F.Comp P × F2) e : ((F.arrays b P nm).G g e).Holds idx s η := by
    simp only [arrays]
    exact law _ _ _ ((disjoint_base_room g.1 e).mono_right Finset.inter_subset_left)
  -- Work from the inside out: the step, the shrinking of the windows, the exchange of the factors, and the reset.
  have inner : τ.Holds (fun d d' => d.2 = d'.2) s δ := h.mono (fun _ _ _ => trivial) le_rfl le_rfl
  have step := Share.Holds.step (a := F.arrays b P nm) (σ := τ) (fun _ => ()) good rows few pad inner
  have shrink := Share.Holds.ofShrink (P := F.padded b P nm) (α := (F.shrunk b P nm).α) (β := F.right b P nm)
    (σ := Share.step (a := F.arrays b P nm) τ fun _ => ()) step
    (fun _ => Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left) fun _ => subset_rfl
  have := Share.Holds.reset (P := P) (T := F.full) (S := fun i ν => F.named b P nm false 0 (.inl (i, ν))) cls pad
    shrink.flip
  rwa [Fintype.card_congr (show (F.shrunk b P nm).A ≃ F.Comp P from .refl _)] at this

/-- **Theorem 20.26(a).** If the pads have advantage `ε` and the rows of every stage have advantage `η`, then the
descent is secure. Each stage loses at most 3M²(η + ε), where M is the number of words of length `F.width b l`. -/
theorem holds_fall {b l : ℕ} {P : Pairs X} (N : P.Names C.Chunk l) {Cl : Type} [Fintype Cl] (cls : P.O → Cl)
    {idx idx' size s : ℕ} {ε η : ℝ} (hε : 0 ≤ ε) (hη : 0 ≤ η) (pad : F.full.Holds idx' size s ε)
    (law : ∀ b' < b, ∀ D Sg S, Disjoint D Sg → (rows (F.cut b') F.V F.Jx D Sg S).Holds idx s η)
    (few : ∀ b' < b, Fintype.card (F.Row b') + Fintype.card (F.Col b') + 1 ≤ 2 ^ idx) :
    (F.fall b N cls).Holds (fun _ _ => True) s
      (3 * b * (Fintype.card C.Chunk ^ F.width b l) ^ 2 * (η + ε)) := by
  induction b generalizing P l Cl with
  | zero => exact (Share.holds_trivial s).mono (fun _ _ => id) le_rfl (by simp)
  | succ b ih =>
    -- The lower stages are secure, and hence so is this one. It remains to bound the advantage.
    have inner := ih (F.nextNames b N (F.name b N)) (F.nextClass b P)
      (fun b' h => law b' (h.trans b.lt_succ_self)) fun b' h => few b' (h.trans b.lt_succ_self)
    refine (F.holds_share cls pad (law b b.lt_succ_self) (few b b.lt_succ_self) inner).mono (fun _ _ => id) le_rfl ?_
    -- Everything that the stage counts has words, so there are at most M of each.
    have one : 1 ≤ Fintype.card C.Chunk := Fintype.card_pos_iff.2 ⟨F.tag false⟩
    have grow := F.grow_le b l
    have le {n m : ℕ} (h : n ≤ Fintype.card C.Chunk ^ m) (hm : m ≤ F.width (b + 1) l) :
        (n : ℝ) ≤ Fintype.card C.Chunk ^ F.width (b + 1) l := by
      exact_mod_cast h.trans (Nat.pow_le_pow_right one hm)
    unfold Fall.grow at grow
    have hA := le N.left.card_le (by omega)
    have hC := le (F.wordComp N).card_le (by omega)
    have hW := le (F.wordCol b).card_le (by omega)
    have hM := le le_rfl ((Nat.le_add_right ..).trans (F.width_grow b l))
    have h1 := le (m := 0) le_rfl (Nat.zero_le _)
    rw [pow_zero] at h1
    -- Add up the losses.
    push_cast at hM h1 ⊢
    generalize (Fintype.card C.Chunk : ℝ) ^ F.width (b + 1) l = M at *
    have sq : M ≤ M ^ 2 := by nlinarith
    calc _ ≤ 3 * b * M ^ 2 * (η + ε) + 2 * M * (η + M * ε) + M * ε := by gcongr
      _ ≤ 3 * b * M ^ 2 * (η + ε) + 2 * (M ^ 2 * η + M ^ 2 * ε) + M ^ 2 * (η + ε) := by nlinarith
      _ = _ := by ring

end Pke.IndependentFactors.Fall
