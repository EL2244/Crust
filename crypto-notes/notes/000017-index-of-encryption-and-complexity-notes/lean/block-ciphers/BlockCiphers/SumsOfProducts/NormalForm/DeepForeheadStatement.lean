import BlockCiphers.SumsOfProducts.NormalForm.ComputableQuestionsAndSplittings
import BlockCiphers.SumsOfProducts.NormalForm.RunningTimeBudget

/-! `UDeepForehead` states the deep forehead lemma: after few new questions, tuples of XORs of `j`-circuits on a
shared window split among the players, with all data computable in polynomial time. Applied to the inputs of all
gates, it writes XORs of circuits one level higher as sums of the players' parts (`UDeepForehead.splitPieces`). -/

open scoped Classical

noncomputable section

namespace Pke.UNormalForm

open Pke.Unif Pke.NormalForm

universe u

section Window
variable {α α' : Type u} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {K K' At : α → Type} [∀ a, Coded (K a)] [∀ a, Coded (K' a)]
  [∀ a, Coded (At a)]

/-- `V` is a computed window of affine functions on a cube, and it is shared among players whose holdings `U`
are computed. -/
structure UWindow [∀ a, Finite (At a)] [∀ a, Finite (K a)] (e : α → Unif.Tree) (Δ : ℕ)
    (U : ∀ a, K a → Submodule F2 ((At a → F2) → F2)) (V : ∀ a, Submodule F2 ((At a → F2) → F2)) : Prop where
  atoms : Listed e At
  players : Listed e K
  holdings : USpan (ext e K) fun p => U p.1 p.2
  window : USpan e V
  le : ∀ a v, U a v ≤ V a
  deg : ∀ a, V a ≤ degLE _ F2 1
  shared : ∀ a, V a ≤ Shared Δ (U a)

variable [∀ a, Fintype (At a)] [∀ a, Finite (K a)] [∀ a, Finite (K' a)] {Δ d : ℕ}
  {U : ∀ a, K a → Submodule F2 ((At a → F2) → F2)} {V : ∀ a, Submodule F2 ((At a → F2) → F2)}

theorem UWindow.pull (h : UWindow e Δ U V) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    UWindow e' Δ (fun a => U (φ a)) fun a => V (φ a) :=
  ⟨h.atoms.pull φ hφ, h.players.pull φ hφ, h.holdings.pull (fun p : Σ a, K (φ a) => ⟨φ p.1, p.2⟩) (hφ.ext_map K),
    h.window.pull φ hφ, fun _ => h.le _, fun _ => h.deg _, fun _ => h.shared _⟩

/-- Super-players are sets of players `T a k` such that every player lies in at most `d` of the sets. -/
theorem UWindow.superPlayers (h : UWindow e Δ U V) (hΔ : ∀ a, Δ < Nat.card (K a)) (hK' : Listed e K')
    (T : ∀ a, K' a → Set (K a)) (hT : PDec (ext (ext e K') fun p => K p.1) fun p => p.2 ∈ T p.1.1 p.1.2)
    (few : ∀ a v, {k | v ∈ T a k}.ncard ≤ d) :
    UWindow e (Δ * d) (fun a k => V a ⊓ ⨅ v ∈ T a k, U a v) V :=
  let h' := h.pull (fun p : Σ a, K' a => p.1) ptree_ext
  ⟨h.atoms, hK', USpan.inf_biInf (Tests.deg_const h'.atoms 1) h'.players hT h'.window h'.holdings h'.deg
    fun p v => (h'.le p v).trans (h'.deg p), h.window, fun _ _ => inf_le_left, h.deg,
    fun a => (h.shared a).trans (Shared.superPlayers (h.le a) (hΔ a) _ (few a))⟩

end Window

/-- The statement of the deep forehead lemma at scale `t`, where questions, words and splittings are computed. -/
def UDeepForehead (j : ℕ) : Prop :=
  ∀ A Δ D : ℕ, ∃ A' D' t₀ : ℕ, ∀ ⦃α : Type u⦄ (e : α → Unif.Tree) (At K W Ans : α → Type)
    [∀ a, Coded (At a)] [∀ a, Fintype (At a)] [∀ a, Coded (K a)] [∀ a, Fintype (K a)] [∀ a, Coded (W a)]
    [∀ a, Fintype (W a)] [∀ a, Coded (Ans a)] [∀ a, Finite (Ans a)] (t m : α → ℕ)
    (U : ∀ a, K a → Submodule F2 ((At a → F2) → F2)) (V : ∀ a, Submodule F2 ((At a → F2) → F2))
    (ans : ∀ a, Ans a → (At a → F2) → F2),
    UWindow e Δ U V → Listed e W → Listed e Ans → PTime e t → PTime e m → (Budget e fun a => m a * t a) →
    (∀ a, t₀ ≤ t a ∧ t a ≤ Fintype.card (K a) ∧ 1 ≤ m a ∧ m a ≤ t a ^ A ∧ Fintype.card (W a) ≤ t a ^ A ∧
      Fintype.card (At a) ≤ 2 ^ m a) →
    ∀ (ι : α → Type) [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)] (Γ : ∀ a, W a → ι a → (At a → F2) → F2),
    Listed e ι → (∀ a, Fintype.card (ι a) ≤ m a) →
    UXC D j (ext e fun a => W a × ι a) (fun p => m p.1) (fun p => t p.1 ^ A) (fun p => ans p.1) (fun p => V p.1)
      (fun p => Γ p.1 p.2.1 p.2.2) →
    ∃ (New : α → Type) (_ : ∀ a, Coded (New a)) (_ : ∀ a, Fintype (New a)) (q : ∀ a, New a → (At a → F2) → F2),
      UAsks D' j e (fun a => m a * t a) (fun a => t a ^ A') (fun a => m a * t a) (fun a (_ : Unit) => V a) ans q ∧
      ∃ Y : ∀ a, W a → K a → Fin (m a * t a) → (At a → F2) → F2,
        UXC D' j (ext e fun a => W a × K a × Fin (m a * t a)) (fun p => m p.1 * t p.1) (fun p => t p.1 ^ A')
          (fun p => Sum.elim (ans p.1) (q p.1)) (fun p => U p.1 p.2.2.1) (fun p => Y p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        USplits (ext e W) (fun p => Sum.elim (ans p.1) (q p.1)) (fun p => Γ p.1 p.2) fun p => Y p.1 p.2

/-- Computed XORs of `(j + 1)`-circuits can be split, for fixed values of the constants. -/
def USplitPiecesAt (j A Δ D A' D' t₀ : ℕ) : Prop :=
  ∀ ⦃α : Type u⦄ (e : α → Unif.Tree) (At K W Ans : α → Type)
    [∀ a, Coded (At a)] [∀ a, Fintype (At a)] [∀ a, Coded (K a)] [∀ a, Fintype (K a)] [∀ a, Coded (W a)]
    [∀ a, Fintype (W a)] [∀ a, Coded (Ans a)] [∀ a, Finite (Ans a)] (t m : α → ℕ)
    (U : ∀ a, K a → Submodule F2 ((At a → F2) → F2)) (V : ∀ a, Submodule F2 ((At a → F2) → F2))
    (ans : ∀ a, Ans a → (At a → F2) → F2),
    UWindow e Δ U V → Listed e W → Listed e Ans → PTime e t → PTime e m → (Budget e fun a => m a * t a) →
    (∀ a, t₀ ≤ t a ∧ t a ≤ Fintype.card (K a) ∧ 1 ≤ m a ∧ m a ≤ t a ^ A ∧ Fintype.card (W a) ≤ t a ^ A ∧
      Fintype.card (At a) ≤ 2 ^ m a) →
    ∀ σ : ∀ a, W a → (At a → F2) → F2,
    UXC D (j + 1) (ext e W) (fun p => m p.1) (fun p => t p.1 ^ A) (fun p => ans p.1) (fun p => V p.1)
      (fun p => σ p.1 p.2) →
    ∃ (New : α → Type) (_ : ∀ a, Coded (New a)) (_ : ∀ a, Fintype (New a)) (q : ∀ a, New a → (At a → F2) → F2),
      UAsks D' j e (fun a => m a * t a) (fun a => t a ^ A') (fun a => m a * t a) (fun a (_ : Unit) => V a) ans q ∧
      ∃ c : ∀ a, W a → K a → (At a → F2) → F2,
        UXC D' (j + 1) (ext e fun a => W a × K a) (fun p => m p.1 * t p.1) (fun p => t p.1 ^ A')
          (fun p => Sum.elim (ans p.1) (q p.1)) (fun p => U p.1 p.2.2) (fun p => c p.1 p.2.1 p.2.2) ∧
        ∀ a ω, σ a ω = ∑ v, c a ω v

/-- Computed XORs of `(j + 1)`-circuits can be split at scale `t`. -/
def USplitPieces (j : ℕ) : Prop := ∀ A Δ D : ℕ, ∃ A' D' t₀ : ℕ, USplitPiecesAt.{u} j A Δ D A' D' t₀

/-- The deep forehead lemma is applied to split the input words of all the gates. -/
theorem UDeepForehead.splitPieces {j : ℕ} (h : UDeepForehead.{u} j) : USplitPieces.{u} j := by
  intro A Δ D
  obtain ⟨A', D', t₀, h⟩ := h (A + A) Δ D
  refine ⟨A + A', D', max t₀ 1, ?_⟩
  intro α e At K W Ans _ _ _ _ _ _ _ _ t m U V ans win hW hA ht hm bud good σ hσ
  have one (a) : 1 ≤ t a := le_of_max_le_right (good a).1
  have hpow (a) {b c : ℕ} (h : b ≤ c) : t a ^ b ≤ t a ^ c := Nat.pow_le_pow_right (one a) h
  -- the gates `c p g` appearing in the sums, together with their input words `w`, indexed by all gates
  obtain ⟨G, _, _, c, hG, hsum, hc⟩ := uxc_succ.1 hσ
  have gates : Listed e fun a => Σ ω, G ⟨a, ω⟩ := hW.sigma hG
  obtain ⟨w, hw, hc⟩ := (hc.pull _ (ptree_ext_sigma (δ := fun a ω => G ⟨a, ω⟩))).exists_fin (hA.pull _ ptree_ext)
    hm.weaken
  obtain ⟨New, _, _, q, hask, Y, hY, hsplit⟩ := h e At K (fun a => Σ ω, G ⟨a, ω⟩) Ans t m U V ans win gates hA ht hm
    bud (fun a => by
      obtain ⟨h₀, h₁, h₂, h₃, card, rest⟩ := good a
      refine ⟨le_of_max_le_left h₀, h₁, h₂, h₃.trans (hpow a (Nat.le_add_right A A)), ?_, rest⟩
      rw [Fintype.card_sigma, pow_add]
      exact (Finset.sum_le_card_nsmul _ _ _ fun ω _ => (hsum ⟨a, ω⟩).1).trans (Nat.mul_le_mul_right _ card))
    (fun a => Fin (m a)) (fun a z => w ⟨a, z⟩) (.fin hm) (by simp)
    ((hw.pull (fun p : Σ a, (Σ ω, G ⟨a, ω⟩) × Fin (m a) => ⟨⟨p.1, p.2.1⟩, p.2.2⟩)
      ((PTree.self.fst.node PTree.self.snd.fst).node PTree.self.snd.snd)).mono le_rfl (fun _ => le_rfl)
      (fun _ => hpow _ (Nat.le_add_right A A)) fun _ => le_rfl)
  have bd : PBound e fun a => 2 ^ Fintype.card (Fin (m a)) := bud.two_pow fun a => by
    simpa using Nat.le_mul_of_pos_right _ (one a)
  obtain ⟨p, hp, eq⟩ := hsplit.exists_parts (by ptime) (bd.pull _ ptree_ext)
    (hc.of_knows ((UKnows.inl (hA.pull _ ptree_ext)).sumMap (by ptime)))
  refine ⟨New, _, _, q, hask.mono le_rfl (fun _ => le_rfl) (fun a => hpow a (Nat.le_add_left A' A))
    fun _ => le_rfl, fun a ω v => ∑ g, p ⟨a, ω, g⟩ v, ?_, fun a ω => ?_⟩
  · refine uxc_succ.2 ⟨fun x => G ⟨x.1, x.2.1⟩, inferInstance, inferInstance,
      fun x g => p ⟨x.1, x.2.1, g⟩ x.2.2, hG.pull _ (PTree.self.fst.node PTree.self.snd.fst),
      fun x => ⟨(hsum _).1.trans (hpow _ (Nat.le_add_right A A')), rfl⟩, fun x => Fin (m x.1.1 * t x.1.1),
      inferInstance, inferInstance, fun x => Y x.1.1 ⟨x.1.2.1, x.2⟩ x.1.2.2, by ptime, by simp, ?_, ?_⟩
    · refine (hY.pull (fun x : Σ x : Σ x : Σ a, W a × K a, G ⟨x.1, x.2.1⟩, Fin (m x.1.1 * t x.1.1) =>
        ⟨x.1.1.1, ⟨x.1.1.2.1, x.1.2⟩, x.1.1.2.2, x.2⟩) (PTree.self.fst.fst.fst.node
          ((PTree.self.fst.fst.snd.fst.node PTree.self.fst.snd).node
            (PTree.self.fst.fst.snd.snd.node PTree.self.snd)))).mono le_rfl (fun _ => le_rfl) ?_ fun _ => le_rfl
      exact fun _ => hpow _ (Nat.le_add_left A' A)
    · exact hp.pull (fun x : Σ x : Σ a, W a × K a, G ⟨x.1, x.2.1⟩ => ⟨⟨x.1.1, x.1.2.1, x.2⟩, x.1.2.2⟩)
        ((PTree.self.fst.fst.node (PTree.self.fst.snd.fst.node PTree.self.snd)).node PTree.self.fst.snd.snd)
  · rw [Finset.sum_comm]
    exact (hsum ⟨a, ω⟩).2.trans (Finset.sum_congr rfl fun g _ => eq ⟨a, ω, g⟩)

end Pke.UNormalForm
