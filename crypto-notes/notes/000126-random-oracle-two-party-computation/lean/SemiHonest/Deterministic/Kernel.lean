import SemiHonest.Deterministic.Announcing
import SemiHonest.Deterministic.CutAndPaste
import SemiHonest.Background.Relabel

/-!
# Different outputs come from one function

This is the proof of Corollary 8.21. By cut and paste, two functions that have a secure protocol contain no *OT-core*, the
pattern of four cells from which Kraschewski and Müller-Quade obtain oblivious transfer. They then carry the same information as
one common output, their *kernel*.
-/

noncomputable section
namespace SemiHonest.Deterministic

variable {X Y OA OB : Type} (fA : X → Y → OA) (fB : X → Y → OB)

/-- If each party can change its input without the other noticing, then that stays so when the other has changed its own. -/
def NoCore : Prop := ∀ x x' y y', fA x y = fA x y' → fB x y = fB x' y → fA x' y = fA x' y' ∧ fB x y' = fB x' y'

/-- The inputs of Alice that Bob cannot rule out, and the inputs of Bob that Alice cannot rule out. -/
def kernel (x : X) (y : Y) : Set X × Set Y := ({x' | fB x y = fB x' y}, {y' | fA x y = fA x y'})

variable {fA fB}

theorem NoCore.interchangeable (h : NoCore fA fB) : Interchangeable fA fB (kernel fA fB) (kernel fA fB) where
  alice x y y' :=
    ⟨fun e => Prod.ext (Set.ext fun x' => ⟨fun e' => (h x x' y y' e e').2, fun e' => (h x x' y' y e.symm e').2⟩)
      (by simp only [kernel, e]), fun e => (congrArg (y' ∈ ·.2) e).mpr rfl⟩
  bob x x' y :=
    ⟨fun e => Prod.ext (by simp only [kernel, e])
      (Set.ext fun y' => ⟨fun e' => (h x x' y y' e' e).1, fun e' => (h x' x y y' e' e.symm).1⟩),
      fun e => (congrArg (x' ∈ ·.1) e).mpr rfl⟩

/-- Two functions with a correct and private protocol have no OT-core. -/
theorem noCore_of_protocol (P : Protocol X Y OA OB) {k T : ℕ} {ε : ℝ} (hk : 1 ≤ k) (large : k ^ 2 * (2 * P.messages) ^ 39 ≤ T)
    (small : ε ≤ 1 / 100) (few : P.QueriesAtMost k) (correct : P.Correct .univ fA fB ε)
    (privacy : P.Private .univ fA fB T ε) : NoCore fA fB := by
  intro x x' y y' alice bob
  have : Nonempty X := ⟨x⟩
  have := nonempty_message P
  have := Fintype.ofFinite P.Point
  have one : (1 : ℝ) ≤ P.messages := by exact_mod_cast P.messages_pos
  have two : (2 : ℝ) ≤ 2 * P.messages := by linarith
  have cost : learnerCost k P.messages (1 / 4000) ≤ T :=
    (learnerCost_le two (by linarith) (by norm_num) (by grw [← two]; norm_num)).trans (mod_cast large)
  -- From the cell `e`, the party `i` changes its input to reach `own`, the other party to reach `other`, and both to reach `far`.
  have square (i : Bool) (e own other far : X × Y) (h₁ : SameInput i e other) (h₂ : SameInput (!i) e own)
      (h₃ : SameInput i own far) (h₄ : SameInput (!i) other far) (unseen : value fA fB i e = value fA fB i other)
      (unseen' : value fA fB (!i) e = value fA fB (!i) own) : value fA fB i own = value fA fB i far := by
    have paste := cut_and_paste (few_announcing P few).1 (few_announcing P few).2 hk cost (i := i) (d := ε) (d' := ε)
      (μ₀ := secret P i e) (μ₁ := secret P i own) (ν₀ := secret P (!i) e) (ν₁ := secret P (!i) other)
      (fun g cheap => by
        simpa only [playOn, ← h₁.secret_eq P] using private_playOn privacy trivial trivial h₁ unseen fun _ => cheap)
      (fun g cheap => by
        simpa only [playOn, ← h₂.secret_eq P, ex_play_swap, Bool.not_not]
          using private_playOn privacy trivial trivial h₂ unseen' fun _ => cheap)
      (· = value fA fB i own)
    have before := pr_output_ne_le (e := own) correct i trivial
    have after := pr_output_ne_le (e := far) correct i trivial
    rw [playOn, ← h₂.secret_eq P, Law.pr_not] at before
    rw [playOn, ← h₃.secret_eq P, ← h₄.secret_eq P] at after
    by_contra differ
    have := le_trans (Law.pr_mono _ fun w (same : _ = value fA fB i own) => same.trans_ne differ) after
    linarith
  have alice : value fA fB false (x, y) = value fA fB false (x, y') := congrArg Sum.inl alice
  have bob : value fA fB true (x, y) = value fA fB true (x', y) := congrArg Sum.inr bob
  exact ⟨Sum.inl.inj (square false (x, y) (x', y) (x, y') (x', y') rfl rfl rfl rfl alice bob),
    Sum.inr.inj (square true (x, y) (x, y') (x', y) (x', y') rfl rfl rfl rfl bob alice)⟩

end SemiHonest.Deterministic
