import Vrf.Symmetric.Statement.Secrecy
import Vrf.Symmetric.Proof.Rename
import Vrf.Vole.Proof.Val
/-! # Uniqueness for each frame -/
noncomputable section
namespace Vrf.Symmetric
open Classical Vrf.Core Vole
open Common hiding beside right
open Nizk (World own)
variable {G Z W P K α : Type} {RG : G → Type} {V : Z → Type}
theorem noDraw_left {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {p : Prog Q R α} (h : NoDraw p) : NoDraw (left (R' := R') p) :=
  Hop.noDraw_via h fun _ _ => trivial
theorem noDraw_right {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {p : Prog Q' R' α} (h : NoDraw p) : NoDraw (Core.right (R := R) p) :=
  Hop.noDraw_via h fun _ _ => trivial
theorem fixed_true {Q : Type} {R : Q → Type} (g) {p : Prog Q R Prop} (h : NoDraw p) : fixed g p True = ind (val g p) := by
  rw [fixed_eq_val g h, ← mean_ind_true, mean_pure]
theorem noDraw_anyOf {Q : Type} {R : Q → Type} {f : α → Prog Q R Prop} (h : ∀ a, NoDraw (f a)) (l : List α) : NoDraw (anyOf l f) := by
  induction l with
  | nil => trivial
  | cons a l ih => exact noDraw_bind (h a) fun _ => noDraw_bind ih fun _ => trivial
theorem val_anyOf {Q : Type} {R : Q → Type} (g) (f : α → Prog Q R Prop) (l : List α) : val g (anyOf l f) ↔ ∃ a ∈ l, val g (f a) := by
  induction l with
  | nil => simp [anyOf]
  | cons a l ih => simp only [anyOf, List.foldr_cons, val_bind, List.mem_cons, exists_eq_or_imp] at ih ⊢; exact or_congr_right ih
namespace Frame
variable (F : Frame RG V W K) {rel : F.St → W → Prop} (Γ : Nizk.System rel V P K)
theorem noDraw_stmt (pk x y) : NoDraw (F.stmt pk x y) := noDraw_bind (F.plain.1 _) fun _ =>
  noDraw_bind (noDraw_left (F.plain.2.1 ..)) fun _ => noDraw_bind (noDraw_left (F.plain.2.2.1 ..)) fun _ => trivial
/-- The part of the liar after the list. -/
def pick (c₀ : (F.core Γ).Claim) (l : List (F.core Γ).Claim) : World RG V (F.core Γ).Claim := l.foldr (fun c w => do
  let s ← F.stmt c.1 c.2.1 c.2.2.1
  if (← own (Γ.verify s c.2.2.2)) = true ∧ ¬ ∃ w, rel s w then pure c else w) (pure c₀)
def told (c : (F.core Γ).Claim) : World RG V (F.St × P) := do pure (← F.stmt c.1 c.2.1 c.2.2.1, c.2.2.2)
theorem liar_eq (c₀ A) : F.liar Γ c₀ A = A () >>= fun l => F.pick Γ c₀ l >>= F.told Γ := rfl
variable {Γ} (hv : ∀ s π, NoDraw (Γ.verify s π))
/-- The claim passes and has no witness. -/
def Lie (g : (z : G ⊕ Z) → Two RG V z) (c : (F.core Γ).Claim) : Prop := let s := val g (F.stmt c.1 c.2.1 c.2.2.1)
  val g (own (RG := RG) (Γ.verify s c.2.2.2)) = true ∧ ¬ ∃ w, rel s w
theorem lie_pick (g c₀) {l} (h : ∃ c ∈ l, F.Lie (Γ := Γ) g c) : F.Lie g (val g (F.pick Γ c₀ l)) := by
  induction l with
  | nil => simp at h
  | cons c l ih =>
    simp only [pick, List.foldr_cons, val_bind, val_ite]
    split_ifs with e
    · exact e
    · obtain ⟨d, m, u⟩ := h
      rcases List.mem_cons.1 m with rfl | m
      exacts [absurd u e, ih ⟨d, m, u⟩]
include hv
theorem noDraw_pick (c₀ l) : NoDraw (F.pick Γ c₀ l) := by
  induction l with
  | nil => trivial
  | cons c l ih => exact noDraw_bind (F.noDraw_stmt ..) fun _ => noDraw_bind (noDraw_right (hv ..)) fun _ => noDraw_ite trivial ih
theorem noDraw_verify (pk x π) : NoDraw ((F.core Γ).verify pk x π) :=
  noDraw_bind (F.noDraw_stmt ..) fun _ => noDraw_bind (noDraw_right (hv ..)) fun _ => trivial
end Frame

theorem unique : Unique := fun G Z W P K RG V F rel Γ E hE hf hv c₀ A => by
  have := hE.pr_le_add (p := A () >>= fun l => anyOf l fun c => do
      let v ← (F.core Γ).verify c.1 c.2.1 c.2.2; let t ← F.truth.at' c.1 c.2.1; pure (v ≠ none ∧ v ≠ t))
    (q := F.liar Γ c₀ A >>= fun x => own (Γ.verify x.1 x.2) >>= fun ok => pure (ok = true ∧ ¬ ∃ w, rel x.1 w))
    (r := A () >>= fun l => anyOf l fun c => F.twice c.1) le_rfl fun g => ?_
  · exact this.trans_eq (add_zero _)
  simp only [F.liar_eq, LawfulMonad.bind_assoc, Math.fixed_seq (p := A ()), ← mean_ind_true, mean_bind, ENNReal.ofReal_zero, add_zero,
    ← mean_add]
  refine mean_mono _ fun l _ => ?_
  simp only [mean_ind_true]
  rw [fixed_true, fixed_true, fixed_true, val_anyOf, val_anyOf]
  · by_cases a : ∃ c ∈ l, F.Lie (Γ := Γ) g c
    · refine le_add_right ((ind_le_one _).trans (ind_pos ?_).ge)
      simp only [val_bind, Frame.told]; exact F.lie_pick g c₀ a
    refine le_add_left (ind_mono fun ⟨c, m, h⟩ => ⟨c, m, ?_⟩)
    simp only [val_bind, Frame.truth, Frame.twice, val_map] at h ⊢
    by_cases ok : val g (own (RG := RG) (Γ.verify (val g (F.stmt c.1 c.2.1 c.2.2.1)) c.2.2.2)) = true
    swap
    · exact (h.1 (if_neg ok)).elim
    obtain ⟨w, hw⟩ : ∃ w, rel _ w := by_contra fun n => a ⟨c, m, ok, n⟩
    obtain ⟨k, o, y⟩ := hf _ w hw
    simp only [Frame.stmt, val_bind] at o y
    have x : ∃ k, F.opens c.1 (val g (F.read c.1)) k := ⟨k, o⟩
    refine ⟨k, x.choose, fun e => h.2 ?_, o, x.choose_spec⟩
    exact (if_pos ok).trans (.trans (congrArg some (y.trans (congrFun e _))) (Eq.symm (by exact dif_pos x)))
  · exact noDraw_anyOf (fun _ => noDraw_map _ (F.plain.1 _)) _
  · exact noDraw_bind (F.noDraw_pick hv ..) fun _ => noDraw_bind (noDraw_bind (F.noDraw_stmt ..) fun _ => trivial) fun _ =>
      noDraw_bind (noDraw_right (hv ..)) fun _ => trivial
  · exact noDraw_anyOf (fun _ => noDraw_bind (F.noDraw_stmt ..) fun _ => noDraw_bind (noDraw_right (hv ..)) fun _ =>
      noDraw_bind (noDraw_pure _) fun _ => noDraw_bind (F.truth.plain ..) fun _ => noDraw_pure _) _
end Vrf.Symmetric
