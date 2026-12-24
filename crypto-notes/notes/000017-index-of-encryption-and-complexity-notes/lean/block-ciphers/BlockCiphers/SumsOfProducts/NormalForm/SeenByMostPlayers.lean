import BlockCiphers.SumsOfProducts.NormalForm.ComputableCircuitsOnWindows
import Foundations.Math.Triangular
import Foundations.PolyTime.Search.Numbering

/-! `USeenByMost` says that a function is a sum of at most `s` gates, each of which all but at most `d` players can
compute from their own subspaces, with all data computable in polynomial time. Sums of such functions have the same
form, with more gates (`USeenByMost.sum`). -/

open scoped Classical

noncomputable section

namespace Pke.UNormalForm

open Pke.Unif Pke.NormalForm

universe u

/-- Sums of at most `s` computed gates on `V`. Each gate comes with a computed set of at most `d` players who
miss it, and for each player `x` outside that set it is computed as a gate on `U x`. -/
def USeenByMost (D j d : ℕ) {α : Type u} (e : α → Unif.Tree) {Ω Ans X : α → Type} [∀ a, Coded (Ω a)] [∀ a, Coded (Ans a)]
    [∀ a, Finite (Ans a)] [∀ a, Coded (X a)] (m s : α → ℕ) (ans : ∀ a, Ans a → Ω a → F2)
    (V : ∀ a, Submodule F2 (Ω a → F2)) (U : ∀ a, X a → Submodule F2 (Ω a → F2)) (f : ∀ a, Ω a → F2) : Prop :=
  ∃ (G : α → Type) (_ : ∀ a, Coded (G a)) (_ : ∀ a, Fintype (G a)) (c : ∀ a, G a → Ω a → F2)
    (miss : ∀ a, G a → Finset (X a)), Listed e G ∧ (PTime (ext e G) fun p => miss p.1 p.2) ∧
    (∀ a, Fintype.card (G a) ≤ s a ∧ f a = ∑ g, c a g ∧ ∀ g, (miss a g).card ≤ d) ∧
    UGate D j (ext e G) (fun p => m p.1) (fun p => s p.1) (fun p => ans p.1) (fun p => V p.1) (fun p => c p.1 p.2) ∧
    UGate D j (sub (ext e fun a => G a × X a) fun p => p.2.2 ∉ miss p.1 p.2.1) (fun p => m p.1.1) (fun p => s p.1.1)
      (fun p => ans p.1.1) (fun p => U p.1.1 p.1.2.2) fun p => c p.1.1 p.1.2.1

variable {α α' : Type u} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {Ω Ans Ans' ι X : α → Type} [∀ a, Coded (Ω a)]
  [∀ a, Coded (Ans a)] [∀ a, Finite (Ans a)] [∀ a, Coded (Ans' a)] [∀ a, Finite (Ans' a)] [∀ a, Coded (ι a)]
  [∀ a, Coded (X a)] {D D' j d : ℕ} {m m' s s' : α → ℕ} {ans : ∀ a, Ans a → Ω a → F2} {ans' : ∀ a, Ans' a → Ω a → F2}

variable {V M : ∀ a, Submodule F2 (Ω a → F2)} {U U' : ∀ a, X a → Submodule F2 (Ω a → F2)} {f g : ∀ a, Ω a → F2}

theorem USeenByMost.congr (h : USeenByMost D j d e m s ans V U f) (eq : ∀ a, g a = f a) :
    USeenByMost D j d e m s ans V U g := (funext eq : g = f) ▸ h

theorem USeenByMost.pull (h : USeenByMost D j d e m s ans V U f) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    USeenByMost D j d e' (fun a => m (φ a)) (fun a => s (φ a)) (fun a => ans (φ a)) (fun a => V (φ a))
      (fun a => U (φ a)) fun a => f (φ a) := by
  obtain ⟨G, _, _, c, miss, hG, hmiss, hf, hV, hU⟩ := h
  exact ⟨fun a => G (φ a), _, _, fun a => c (φ a), fun a => miss (φ a), hG.pull φ hφ, hmiss.pull _ (hφ.ext_map G),
    fun a => hf (φ a), hV.pull _ (hφ.ext_map G),
    hU⟪fun p => ⟨⟨φ p.1.1, p.1.2⟩, p.2⟩⟫⟩

theorem USeenByMost.mono (h : USeenByMost D j d e m s ans V U f) (hD : D ≤ D') (hm : ∀ a, m a ≤ m' a)
    (hs : ∀ a, s a ≤ s' a) (hU : ∀ a x, U a x ≤ U' a x) : USeenByMost D' j d e m' s' ans V U' f := by
  obtain ⟨G, _, _, c, miss, hG, hmiss, hf, hV, hc⟩ := h
  exact ⟨G, _, _, c, miss, hG, hmiss, fun a => ⟨(hf a).1.trans (hs a), (hf a).2⟩,
    hV.mono hD (fun _ => hm _) (fun _ => hs _) fun _ => le_rfl,
    hc.mono hD (fun _ => hm _) (fun _ => hs _) fun _ => hU _ _⟩

theorem USeenByMost.of_knows (h : USeenByMost D j d e m s ans V U f) (hk : UKnows e ans' ans) :
    USeenByMost D j d e m s ans' V U f := by
  obtain ⟨G, _, _, c, miss, hG, hmiss, hf, hV, hU⟩ := h
  exact ⟨G, _, _, c, miss, hG, hmiss, hf, hV.of_knows (hk.pull _ ptree_ext), hU.of_knows (hk.pull _ (by ptree))⟩

theorem USeenByMost.sum {T : ∀ a, Finset (ι a)} {f : ∀ a, ι a → Ω a → F2} (hT : PTime e T)
    (h : USeenByMost D j d (sub (ext e ι) fun p => p.2 ∈ T p.1) (fun p => m p.1.1) (fun p => s p.1.1)
      (fun p => ans p.1.1) (fun p => V p.1.1) (fun p => U p.1.1) fun p => f p.1.1 p.1.2)
    (hs : ∀ a, (T a).card * s a ≤ s' a) (hs' : ∀ a, s a ≤ s' a) :
    USeenByMost D j d e m s' ans V U fun a => ∑ i ∈ T a, f a i := by
  obtain ⟨G, _, _, c, miss, hG, hmiss, hf, hV, hU⟩ := h
  refine ⟨fun a => Σ i : T a, G ⟨⟨a, i⟩, i.2⟩, inferInstance, inferInstance, fun a g => c _ g.2,
    fun a g => miss _ g.2, by ptime, by ptime, fun a => ⟨?_, ?_, fun g => (hf _).2.2 _⟩,
    .mono hV⟪fun p => ⟨⟨⟨p.1, p.2.1⟩, p.2.1.2⟩, p.2.2⟩⟫ le_rfl (fun _ => le_rfl) (fun _ => hs' _) fun _ => le_rfl,
    .mono hU⟪fun p => ⟨⟨⟨⟨p.1.1, p.1.2.1.1⟩, p.1.2.1.1.2⟩, p.1.2.1.2, p.1.2.2⟩, p.2⟩⟫ le_rfl (fun _ => le_rfl)
      (fun _ => hs' _) fun _ => le_rfl⟩
  · rw [Fintype.card_sigma]
    exact (Finset.sum_le_card_nsmul _ _ (s a) fun i _ => (hf _).1).trans (by simpa using hs a)
  · rw [Fintype.sum_sigma]
    refine (Finset.sum_coe_sort (T a) (f a)).symm.trans ?_
    exact Finset.sum_congr rfl fun i _ => (hf ⟨⟨a, i⟩, i.2⟩).2.1

/-- An XOR of circuits on a subspace held by every player outside a small computed set. -/
theorem UXC.seenByMost (h : UXC D (j + 1) e m s ans M f) {miss : ∀ a, Finset (X a)} (hmiss : PTime e miss)
    (few : ∀ a, (miss a).card ≤ d) (hV : ∀ a, M a ≤ V a) (hU : ∀ a, ∀ x ∉ miss a, M a ≤ U a x) :
    USeenByMost D j d e m s ans V U f := by
  obtain ⟨G, _, _, c, hG, hf, hc⟩ := uxc_succ.1 h
  exact ⟨G, _, _, c, fun a _ => miss a, hG, hmiss.weaken, fun a => ⟨(hf a).1, (hf a).2, fun _ => few a⟩,
    hc.mono le_rfl (fun _ => le_rfl) (fun _ => le_rfl) fun _ => hV _,
    .mono hc⟪fun p => ⟨p.1.1, p.1.2.1⟩⟫ le_rfl (fun _ => le_rfl) (fun _ => le_rfl) fun p => hU _ _ p.2⟩

end Pke.UNormalForm
