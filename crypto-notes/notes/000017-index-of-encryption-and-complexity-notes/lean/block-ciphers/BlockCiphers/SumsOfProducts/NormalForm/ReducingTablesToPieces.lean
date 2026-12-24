import BlockCiphers.SumsOfProducts.NormalForm.ComputableQuestionsAndSplittings

/-! Tables reduce to pieces (`UReducesTo`) if at most `n` questions make every entry known up to a sum of pieces,
where the `i`-th piece lies on a window determined by the `i`-th coordinate of the row. The lemma `UReducesTo.cons`
extends such a reduction by one coordinate. -/

open scoped Classical

noncomputable section

namespace Pke.UNormalForm

open Pke.Unif Pke.NormalForm

universe u

variable {α : Type u} {e : α → Unif.Tree} {Ω Ans Row Tb Wn Wn' : α → Type} [∀ a, Coded (Ω a)] [∀ a, Coded (Ans a)]
  [∀ a, Finite (Ans a)] [∀ a, Coded (Row a)] [∀ a, Coded (Tb a)] [∀ a, Coded (Wn a)] [∀ a, Coded (Wn' a)]

/-- At most `n` questions on the windows `Win` make every entry of the tables `σ` known up to a sum of pieces,
where the `i`-th piece lies on a window determined by the `i`-th coordinate of the row. -/
def UReducesTo (D j : ℕ) {H : ℕ} (e : α → Unif.Tree) (m s n : α → ℕ) (Win : ∀ a, Wn a → Submodule F2 (Ω a → F2))
    (Lst : Fin H → ∀ a, Row a → Submodule F2 (Ω a → F2)) (ans : ∀ a, Ans a → Ω a → F2)
    (σ : ∀ a, Tb a → (Fin H → Row a) → Ω a → F2) : Prop :=
  ∃ (New : α → Type) (_ : ∀ a, Coded (New a)) (_ : ∀ a, Fintype (New a)) (q : ∀ a, New a → Ω a → F2),
    UAsks D j e m s n Win ans q ∧ ∃ p : ∀ a, Tb a → (Fin H → Row a) → Fin H → Ω a → F2,
      (∀ i, UXC D j (ext e fun a => Tb a × (Fin H → Row a)) (fun x => m x.1) (fun x => s x.1)
        (fun x => Sum.elim (ans x.1) (q x.1)) (fun x => Lst i x.1 (x.2.2 i)) fun x => p x.1 x.2.1 x.2.2 i) ∧
      UDet (ext e fun a => Tb a × (Fin H → Row a)) (fun x => Sum.elim (ans x.1) (q x.1))
        fun x => σ x.1 x.2.1 x.2.2 + ∑ i, p x.1 x.2.1 x.2.2 i

variable {D D' j H : ℕ} {m m' s s' n n' N : α → ℕ} {Win : ∀ a, Wn a → Submodule F2 (Ω a → F2)}
  {Win' : ∀ a, Wn' a → Submodule F2 (Ω a → F2)} {ans : ∀ a, Ans a → Ω a → F2}

theorem UReducesTo.mono {Lst : Fin H → ∀ a, Row a → Submodule F2 (Ω a → F2)}
    {σ : ∀ a, Tb a → (Fin H → Row a) → Ω a → F2} (h : UReducesTo D j e m s n Win Lst ans σ) (hD : D ≤ D')
    (hm : ∀ a, m a ≤ m' a) (hs : ∀ a, s a ≤ s' a) (hn : ∀ a, n a ≤ n' a) {ρ : ∀ a, Wn a → Wn' a}
    (hρ : PTime (ext e Wn) fun p => ρ p.1 p.2) (hW : ∀ a w, Win a w ≤ Win' a (ρ a w)) :
    UReducesTo D' j e m' s' n' Win' Lst ans σ :=
  let ⟨New, _, _, q, hask, p, hp, hσ⟩ := h
  ⟨New, _, _, q, (hask.mono hD hm hs hn).mono_windows hρ hW, p,
    fun i => (hp i).mono hD (fun _ => hm _) (fun _ => hs _) fun _ => le_rfl, hσ⟩

/-- The pieces of an entry with one additional coordinate, obtained from the pieces of the bits `π`. -/
private theorem add_sum_cons {Ω : Type} {H N : ℕ} (σ : Ω → F2) (χ : Fin N → F2) (π : Fin N → Ω → F2)
    (p : Fin N → Fin H → Ω → F2) :
    σ + ∑ i, (Fin.cons (σ + ∑ x, χ x • π x) fun i => ∑ x, χ x • p x i : Fin (H + 1) → Ω → F2) i =
      ∑ x, χ x • (π x + ∑ i, p x i) := by
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ← add_assoc, ZModModule.add_self, zero_add,
    smul_add, Finset.sum_add_distrib, Finset.smul_sum]
  rw [Finset.sum_comm]

/-- Adding a coordinate: up to a piece on its window, an entry is a combination of bits `π` that are
independent of the first coordinate. -/
theorem UReducesTo.cons [∀ a, Finite (Row a)] {New : α → Type} [∀ a, Coded (New a)] [∀ a, Fintype (New a)]
    {q : ∀ a, New a → Ω a → F2} {Lst : Fin (H + 1) → ∀ a, Row a → Submodule F2 (Ω a → F2)}
    {σ : ∀ a, Tb a → (Fin (H + 1) → Row a) → Ω a → F2} {π : ∀ a, Tb a × Fin (N a) → (Fin H → Row a) → Ω a → F2}
    {χ : ∀ a, Row a → Fin (N a) → F2} (hA : Listed e Ans) (hN : PTime e N) (hχ : PTime e χ)
    (pos : ∀ a, 1 ≤ N a) (hask : UAsks D j e m (fun a => N a * s a) n Win ans q)
    (hσ : UXC D j (ext e fun a => (Tb a × (Fin H → Row a)) × Row a) (fun x => m x.1) (fun x => N x.1 * s x.1)
      (fun x => Sum.elim (ans x.1) (q x.1)) (fun x => Lst 0 x.1 x.2.2)
      fun x => σ x.1 x.2.1.1 (Fin.cons x.2.2 x.2.1.2) + ∑ y, χ x.1 x.2.2 y • π x.1 (x.2.1.1, y) x.2.1.2)
    (hπ : UReducesTo D j e m s n' Win (Fin.tail Lst) (fun a => Sum.elim (ans a) (q a)) π) :
    UReducesTo D j e m (fun a => N a * s a) (fun a => n a + n' a) Win Lst ans σ := by
  obtain ⟨New', _, _, q', hask', p, hp, hπ⟩ := hπ
  have hq := hask.listed
  have hq' := hask'.listed
  have base : PTree (ext e fun a => Tb a × (Fin (H + 1) → Row a)) fun x => e x.1 := ptree_ext
  have known := (UKnows.assoc (w := ans) (w' := q) (w'' := q') hA hq hq').pull _ base
  -- an entry together with an index of the combination yields an entry of `π`
  let ψ (x : Σ x : Σ a, Tb a × (Fin (H + 1) → Row a), Fin (N x.1)) : Σ a, (Tb a × Fin (N a)) × (Fin H → Row a) :=
    ⟨x.1.1, (x.1.2.1, x.2), Fin.tail x.1.2.2⟩
  have hψ : PTree (ext (ext e fun a => Tb a × (Fin (H + 1) → Row a)) fun x => Fin (N x.1))
      fun x => ext e _ (ψ x) := (base.pull _ ptree_ext).node (show PTime _ _ by unfold ψ; ptime)
  have coeff : PTime (ext (ext e fun a => Tb a × (Fin (H + 1) → Row a)) fun x => Fin (N x.1))
      fun x => χ x.1.1 (x.1.2.2 0) x.2 := by ptime
  refine ⟨fun a => New a ⊕ New' a, inferInstance, inferInstance, fun a => Sum.elim (q a) (q' a),
    hask.trans hA (hask'.mono le_rfl (fun _ => le_rfl) (fun a => Nat.le_mul_of_pos_left _ (pos a)) fun _ => le_rfl),
    fun a k τ => Fin.cons (σ a k τ + ∑ y, χ a (τ 0) y • π a (k, y) (Fin.tail τ))
      fun i => ∑ y, χ a (τ 0) y • p a (k, y) (Fin.tail τ) i, Fin.forall_fin_succ.2 ⟨?_, fun i => ?_⟩, ?_⟩
  · refine ((hσ.pull (fun x : Σ a, Tb a × (Fin (H + 1) → Row a) => ⟨x.1, (x.2.1, Fin.tail x.2.2), x.2.2 0⟩)
      (base.node (show PTime _ _ by ptime))).of_knows (known.trans (.inl (by ptime)))).congr fun x => ?_
    simp only [Fin.cons_zero, Fin.cons_self_tail]
  · exact ((UXC.sum_univ (.fin (hN.pull _ base)) (((hp i).pull ψ hψ).smul coeff)).of_knows known).mono le_rfl
      (fun _ => le_rfl) (fun _ => Nat.mul_le_mul_right _ (Fintype.card_fin _).le) fun _ => le_rfl
  · exact ((UDet.sum (.univ (.fin (hN.pull _ base))) ((UDet.fixed coeff).mul (hπ.pull ψ hψ))).of_knows known).congr
      fun x => add_sum_cons ..

end Pke.UNormalForm
