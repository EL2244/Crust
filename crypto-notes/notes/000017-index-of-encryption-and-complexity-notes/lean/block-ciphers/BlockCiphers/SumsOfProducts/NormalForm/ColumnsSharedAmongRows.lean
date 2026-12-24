import BlockCiphers.SumsOfProducts.BilinearMasks.VectorsSharedByPlayers

/-! The hypothesis of the row lemma (`IsSharing`) says that each column's window is spanned by vectors lying in the
lists of all rows of a class, apart from few labels. Hash functions with few collisions group the labels into
super-players, and what the labels share is also shared by the super-players (`shared_le_shared_superPlayer`). -/

open scoped Classical

noncomputable section

namespace Pke.NormalForm

/-- The property that sections supply to the row lemma. `Win j` is the window of column `j`, `Lst w` is the
list of the row `w` (one label per `p`), and `Fib j c` is the window of a fibre (a column with a class
value). For every `p`, the column's window is spanned by vectors of the fibre window that belong to the
lists of all rows of the class, apart from rows whose label `w p` is one of `L₀` values. -/
def IsSharing {M Col Cl S P : Type} [AddCommGroup M] [Module F2 M] (L₀ : ℕ) (Win : Col → Submodule F2 M)
    (cl : Col → (P → S) → Cl) (Lst : (P → S) → Submodule F2 M) (Fib : Col → Cl → Submodule F2 M) : Prop :=
  ∀ j c p, Win j ≤ Shared L₀ fun s => Fib j c ⊓ ⨅ (w : P → S) (_ : cl j w = c) (_ : w p = s), Lst w

theorem IsSharing.lift {M M' Col Cl S P : Type} [AddCommGroup M] [Module F2 M] [AddCommGroup M'] [Module F2 M']
    [Finite S] {L₀ : ℕ} {Win : Col → Submodule F2 M} {cl : Col → (P → S) → Cl} {Lst : (P → S) → Submodule F2 M}
    {Fib : Col → Cl → Submodule F2 M} (h : IsSharing L₀ Win cl Lst Fib)
    {Λ : Submodule F2 M → Submodule F2 M'} (hΛ : IsLift Λ) :
    IsSharing L₀ (fun j => Λ (Win j)) cl (fun w => Λ (Lst w)) fun j c => Λ (Fib j c) := by
  refine fun j c p => (hΛ.shared (h j c p)).trans (Shared.mono le_rfl fun s => le_inf (hΛ.mono inf_le_left) ?_)
  exact le_iInf fun w => le_iInf fun hc => le_iInf fun hs =>
    hΛ.mono (inf_le_of_right_le (iInf_le_of_le w (iInf_le_of_le hc (iInf_le _ hs))))

variable {Ω P S Q V Col Cl : Type} {L₀ Δ : ℕ}

/-- The space held by the super-player `M_q` of label `s₀`, where each label `a` holds `A a`. -/
def superPlayer (L₀ : ℕ) (H : Q → S → V) (A : S → Submodule F2 (Ω → F2)) (s₀ : S) (q : Q) : Submodule F2 (Ω → F2) :=
  Shared L₀ A ⊓ ⨅ (a : S) (_ : a ≠ s₀ ∧ H q a = H q s₀), A a

theorem shared_le_shared_superPlayer [Finite Q] [Finite S] (hL : L₀ < Nat.card S) {H : Q → S → V}
    (hH : ∀ a b, a ≠ b → {q | H q a = H q b}.ncard ≤ Δ) (A : S → Submodule F2 (Ω → F2)) (s₀ : S) :
    Shared L₀ A ≤ Shared (L₀ * Δ) (superPlayer L₀ H A s₀) := by
  have hT (a : S) : {q | a ∈ {a | a ≠ s₀ ∧ H q a = H q s₀}}.ncard ≤ Δ := by
    by_cases ha : a = s₀
    · simp [ha]
    · simpa [ha] using hH a s₀ ha
  exact (Shared.le_shared_inf.trans (Shared.superPlayers (fun _ => inf_le_left) hL _ hT)).trans
    (Shared.mono le_rfl fun _ => inf_le_inf_left _ (iInf₂_mono fun _ _ => inf_le_right))

/-- The intersection of a fibre window with the lists of all rows of the class whose label at `p` is `a`. -/
def labelSpace (cl : Col → (P → S) → Cl) (Lst : (P → S) → Submodule F2 (Ω → F2))
    (Fib : Col → Cl → Submodule F2 (Ω → F2)) (i : Col) (c : Cl) (p : P) (a : S) : Submodule F2 (Ω → F2) :=
  Fib i c ⊓ ⨅ (w : P → S) (_ : cl i w = c) (_ : w p = a), Lst w

variable {Win : Col → Submodule F2 (Ω → F2)} {cl : Col → (P → S) → Cl} {Lst : (P → S) → Submodule F2 (Ω → F2)}
  {Fib : Col → Cl → Submodule F2 (Ω → F2)}

theorem shared_labelSpace_le (hL : L₀ < Nat.card S) (i : Col) (c : Cl) (p : P) :
    Shared L₀ (labelSpace cl Lst Fib i c p) ≤ Fib i c := (Shared.le_iSup hL).trans (iSup_le fun _ => inf_le_left)

theorem superPlayer_labelSpace_le {H : Q → S → V} {i : Col} {w : P → S} {p : P} {s₀ : S} {q : Q} (hne : w p ≠ s₀)
    (heq : H q (w p) = H q s₀) : superPlayer L₀ H (labelSpace cl Lst Fib i (cl i w) p) s₀ q ≤ Lst w :=
  inf_le_of_right_le (iInf₂_le_of_le (w p) ⟨hne, heq⟩ (inf_le_of_right_le (iInf₂_le_of_le w rfl (iInf_le _ rfl))))

end Pke.NormalForm
