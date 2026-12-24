import BlockCiphers.SumsOfProducts.NormalForm.ComputingWindowFamilies
import BlockCiphers.SumsOfProducts.NormalForm.ConstantsForSections
import BlockCiphers.SumsOfProducts.NormalForm.RunningTimeBudget
import BlockCiphers.SumsOfProducts.NormalForm.SharingWindowsAmongRows

/-! Over a bounded family of windows that is computable in polynomial time (`Computed`), the lists of the rows and
their fiber windows again form such families (`exists_rowFamilies`). The list code and the vectors that span the
spaces of the family are found by exhaustive search. -/

open scoped Classical

noncomputable section

namespace Pke.UNormalForm

open Pke.Unif Pke.NormalForm Finset

universe u

namespace FamilyOn

variable {α : Type u} {e : α → Unif.Tree} {X : α → Type} {l : α → ℕ} {W D : ℕ}

/-- The family that assigns to the symbol `t` the sum of the images of `V t` under the column maps of `u`. -/
def images (𝓕 : FamilyOn X l W) (u : ∀ a, 𝓕.Fr a → Fin (l a) → 𝓕.Sy → Fin D → Fin W → F2) {T : Type} [Coded T]
    [Fintype T] [Nonempty T] (V : T → Submodule F2 (𝓕.Sy → F2)) (z : α → ℕ) : FamilyOn X l W where
  Fr := 𝓕.Fr
  Sy := T
  π := 𝓕.π
  R := 𝓕.R
  U a := ((𝓕.get a).images (u a) V (z a)).U
  z := z

variable [∀ a, Coded (X a)] [∀ a, Fintype (X a)] {𝓕 : FamilyOn X l W}

theorem Computed.images (h : 𝓕.Computed e) {u : ∀ a, 𝓕.Fr a → Fin (l a) → 𝓕.Sy → Fin D → Fin W → F2}
    (hu : PTime (ext e fun a => 𝓕.Fr a × Fin (l a)) fun p => u p.1 p.2.1 p.2.2) {T : Type} [Coded T] [Fintype T]
    [Nonempty T] (V : T → Submodule F2 (𝓕.Sy → F2)) {z : α → ℕ} (hz : PTime e z) : (𝓕.images u V z).Computed e := by
  classical
  have table : PTime (ext e fun a => 𝓕.Fr a × Fin (l a) × T × (Fin W → F2)) fun p => u p.1 p.2.1 p.2.2.1 :=
    hu.pull (fun p : Σ a, 𝓕.Fr a × Fin (l a) × T × (Fin W → F2) => ⟨p.1, p.2.1, p.2.2.1⟩)
      (ptree_ext.node (PTime.var.fst.pair PTime.var.snd.fst))
  have mem := PDec.of_finite (fun x : (𝓕.Sy → Fin D → Fin W → F2) × T × (Fin W → F2) =>
    x.2.2 ∈ Submodule.map₂ (bilinOf (flip x.1)) ⊤ (V x.2.1)) (table.pair PTime.var.snd.snd)
  exact ⟨h.letters, h.places, h.two_pow, h.frames, h.π, h.R, mem, hz⟩

/-- Vectors that span the spaces of the family. -/
theorem Computed.exists_spannedBy (h : 𝓕.Computed e) (hD : ∀ a φ i s, Module.finrank F2 (𝓕.U a φ i s) ≤ D) :
    ∃ u : ∀ a, 𝓕.Fr a → Fin (l a) → 𝓕.Sy → Fin D → Fin W → F2,
      (PTime (ext e fun a => 𝓕.Fr a × Fin (l a)) fun p => u p.1 p.2.1 p.2.2) ∧ ∀ a, (𝓕.get a).SpannedBy (u a) := by
  have hU : PDec (ext (ext (ext e fun a => 𝓕.Fr a × Fin (l a) × 𝓕.Sy) fun _ => Fin D → Fin W → F2) fun _ => Fin W → F2)
      fun p => p.2 ∈ 𝓕.U p.1.1.1 p.1.1.2.1 p.1.1.2.2.1 p.1.1.2.2.2 := by
    have := h.U
    ptime
  obtain ⟨u, hu, span⟩ := PDec.exists_ptime (e := ext e fun a => 𝓕.Fr a × Fin (l a) × 𝓕.Sy)
    (p := fun p (v : Fin D → Fin W → F2) => ∀ f : Fin W → F2, f ∈ 𝓕.U p.1 p.2.1 p.2.2.1 p.2.2.2 →
      ∃ c : Fin D → F2, f = ∑ k, c k • v k) (.const _) (.all (.const _) (hU.imp (by clear hU; ptime)))
    fun p => (SpanLE.of_finrank_le (hD p.1 p.2.1 p.2.2.1 p.2.2.2)).exists_spanning
  refine ⟨fun a φ i s => u ⟨a, φ, i, s⟩, .lam (.const _) ?_, fun a φ i s => span ⟨a, φ, i, s⟩⟩
  exact hu.pull (fun p : Σ _ : Σ a, 𝓕.Fr a × Fin (l a), 𝓕.Sy => ⟨p.1.1, p.1.2.1, p.1.2.2, p.2⟩)
    ((ptree_ext.pull _ ptree_ext).node (PTime.var.fst.weaken.pair (PTime.var.snd.weaken.pair .var)))

end FamilyOn

/-- A search through all tables yields a list code. -/
theorem exists_listCode {α : Type u} {e : α → Unif.Tree} {l n u : α → ℕ} {q β c L : ℕ} (hl : PTime e l) (hn : PTime e n)
    (hu : Budget e u) (le : ∀ a, n a ≤ u a ∧ l a ≤ u a)
    (ex : ∀ a, ∃ code : Fin (n a) → Fin (l a) × Fin β → Fin q,
      ∀ ω : Fin (l a) × Fin β → Option (Fin q), #{s | l a * β < c * #{x | ω x = some (code s x)}} ≤ L) :
    ∃ code : ∀ a, Fin (n a) → Fin (l a) × Fin β → Fin q, PTime e code ∧
      ∀ a (ω : Fin (l a) × Fin β → Option (Fin q)), #{s | l a * β < c * #{x | ω x = some (code a s x)}} ≤ L := by
  have bd (m : α → ℕ) (hm : ∀ a, m a ≤ u a + 1) : PBound e fun a => ((q + 1) ^ (l a * β)) ^ m a := by
    refine hu.pbound ((q + 1) * β) fun a => ?_
    rw [← pow_mul]
    refine (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans ?_
    rw [← pow_mul]
    refine Nat.pow_le_pow_right two_pos ?_
    calc (q + 1) * (l a * β * m a) = (q + 1) * β * (l a * m a) := by ring
      _ ≤ (q + 1) * β * (u a + 1) ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul ((le a).2.trans (u a).le_succ) (hm a))
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (u a).succ_pos (by norm_num))
  have one := bd (fun _ => 1) fun a => Nat.le_add_left 1 _
  have hω : Listed e fun a => Fin (l a) × Fin β → Option (Fin q) :=
    .pi (by ptime) (.const _) (one.of_le fun a => by simp)
  have small (a : α) : q ^ (l a * β) ≤ (q + 1) ^ (l a * β) := Nat.pow_le_pow_left q.le_succ _
  have words : Listed e fun a => Fin (l a) × Fin β → Fin q :=
    .pi (by ptime) (.const _) (one.of_le fun a => by simpa using small a)
  have tables : Listed e fun a => Fin (n a) → Fin (l a) × Fin β → Fin q :=
    .pi (by ptime) (by ptime) ((bd n fun a => (le a).1.trans (u a).le_succ).of_le fun a => by
      simpa using Nat.pow_le_pow_left (small a) _)
  exact PDec.exists_ptime tables (by ptime) ex

/-- Over a computed family, the lists of the rows and their fibre windows again form computed families. -/
theorem exists_rowFamilies {a₀ b : ℕ} (ha : 0 < a₀) (hb : 0 < b) (Λ : ℕ) : ∃ Λ₁ c L₀ : ℕ, ∀ P : ℕ, ∃ Λ₂ w₀ : ℕ,
    ∀ w ≥ w₀, ∀ (D : ℕ) ⦃α : Type u⦄ (e : α → Unif.Tree) (X : α → Type) [∀ a, Coded (X a)] [∀ a, Fintype (X a)]
    (l u n S M : α → ℕ) (𝓕 : FamilyOn X l (w ^ a₀)), 𝓕.Computed e → PTime e n → Budget e u →
    (∀ a, (𝓕.get a).Bounded (S a) ((w ^ a₀) ^ Λ) D (M a) ∧ n a ^ c ≤ (w ^ a₀) ^ l a ∧ n a ≤ u a ∧ 2 ^ l a ≤ u a) →
    ∃ (𝓕' 𝓛 : FamilyOn X l (w ^ a₀)) (N : ℕ)
      (cl : ∀ a, (Fin (l a) → 𝓕.Sy) → (Fin P → Fin (n a)) → Fin (l a) → Fin (N + 1))
      (code : ∀ a, (Fin P → Fin (n a)) → Fin (l a) → 𝓛.Sy)
      (fib : ∀ a, (Fin (l a) → 𝓕.Sy) × (Fin (l a) → Fin (N + 1)) → Fin (l a) → 𝓕'.Sy),
      𝓕'.Computed e ∧ 𝓛.Computed e ∧ PTime e cl ∧ PTime e code ∧ PTime e fib ∧ ∀ a,
        (𝓕'.get a).Bounded (S a) ((w ^ a₀) ^ Λ₁) (D * w) (M a) ∧ 𝓕'.z a = 𝓕.z a ∧
        (𝓛.get a).Bounded (S a) ((w ^ a₀) ^ Λ₂) (D * w) (M a) ∧ b * 𝓛.z a ≤ b * 𝓕.z a + l a ∧
        Fintype.card (Fin (l a) → 𝓕.Sy) * (N + 1) ^ l a ≤ (w ^ a₀) ^ (l a * Λ₁) ∧
        IsSharing L₀ (𝓕.window a) (cl a) (fun s => 𝓛.window a (code a s)) fun j c => 𝓕'.window a (fib a (j, c)) := by
  classical
  obtain ⟨Λ₁, c, L₀, h⟩ := exists_section_listCode ha hb Λ
  refine ⟨Λ₁, c, L₀, fun P => ?_⟩
  obtain ⟨Λ₂, w₀, h⟩ := h P
  refine ⟨Λ₂, w₀, fun w hw D α e X _ _ l u n S M 𝓕 h𝓕 hn hu hyp => ?_⟩
  have hwords := h𝓕.words
  have hl := h𝓕.places
  have hz := h𝓕.z
  have hrows : Listed e fun a => Fin P → Fin (n a) := .piConst _ (.fin hn)
  obtain _ | hα := isEmpty_or_nonempty α
  · exact ⟨𝓕, 𝓕, 0, isEmptyElim, isEmptyElim, isEmptyElim, h𝓕, h𝓕, .of_isEmpty, .of_isEmpty, .of_isEmpty, isEmptyElim⟩
  obtain ⟨q, β, a', N, _, σ, hfib, hlist, hσz, hσD, hcode⟩ := h w hw 𝓕.Sy (hyp hα.some).1.card_sy
  obtain ⟨code, hc, hcode⟩ := exists_listCode hl hn hu
    (fun a => ⟨(hyp a).2.2.1, Nat.lt_two_pow_self.le.trans (hyp a).2.2.2⟩) fun a => hcode (l a) (n a) (hyp a).2.1
  obtain ⟨v, hv, span⟩ := h𝓕.exists_spannedBy fun a => (hyp a).1.finrank_U
  have hclasses := Listed.words (I := Fin (N + 1)) hl h𝓕.two_pow
  have hrow : PTime e fun a => Family.rowWord (P := Fin P) (code a) := by
    unfold Family.rowWord
    ptime
  refine ⟨𝓕.images v (fun t : 𝓕.Sy × Fin (N + 1) => Submodule.span F2 (Set.range
      fun x : Fin P × (Fin β → Option (Fin q)) => σ.z t.1 t.2 x.1 x.2)) 𝓕.z,
    𝓕.images v σ.D fun a => 𝓕.z a + l a / b, N, fun a j s i => σ.cl (j i) (Family.rowWord (code a) s i),
    fun a => Family.rowWord (code a), fun a x i => (x.1 i, x.2 i), h𝓕.images hv _ hz, h𝓕.images hv _ (by ptime),
    ?_, hrow, ?_, fun a => ⟨(hyp a).1.images hfib hσz, rfl, (hyp a).1.images hlist hσD,
      (mul_add b _ _).trans_le (Nat.add_le_add_left (Nat.mul_div_le (l a) b) _), card_words_mul_pow_le hfib _,
      (span a).isSharing σ hb (code a) (hcode a)⟩⟩
  · have hcl : PTime e fun _ => σ.cl := .const _
    ptime
  · show PTime e fun a (x : (Fin (l a) → 𝓕.Sy) × (Fin (l a) → Fin (N + 1))) i => (x.1 i, x.2 i)
    ptime

end Pke.UNormalForm
