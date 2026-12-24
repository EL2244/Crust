import BlockCiphers.SumsOfProducts.NormalForm.LayeredWires
import BlockCiphers.SumsOfProducts.NormalForm.OneLayerOfGates

/-! The invariant `ULayerInv` says that, after questions on few windows of few families, the wires of level at most
`s` are additive over one family of windows. The questions and the families are computable in polynomial time. By
induction, the invariant holds for every number of layers (`uLayerInv`). -/

open scoped Classical

noncomputable section

namespace Pke.UNormalForm

open Pke.Unif Pke.NormalForm

universe u

open Module

/-- The invariant at `s` layers: once computed questions have been asked on few windows of few families, the
wires of level at most `s` are additive over a computed family. -/
def ULayerInv (a₀ ρ H s b : ℕ) : Prop :=
  ∃ Λ : ℕ, ∀ Λt : ℕ, ∃ c w₀ : ℕ, ∀ w ≥ w₀, ∀ μ : ℕ, ∃ D A u₀ : ℕ,
    ∀ ⦃α : Type u⦄ (e : α → Unif.Tree) (X : α → Type) [∀ a, Coded (X a)] [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)]
      (u : α → ℕ), Listed e X → PTime e u → Budget e u → (∀ a, u₀ ≤ u a ∧ u a ≤ Fintype.card (X a)) →
    ∃ (l S : α → ℕ) (𝓕 : FamilyOn X l (w ^ a₀)) (Wn : α → Type) (_ : ∀ a, Coded (Wn a)) (_ : ∀ a, Fintype (Wn a))
      (Win : ∀ a, Wn a → Submodule F2 (X a → F2)),
      𝓕.Computed e ∧
      UWindowsOf (W := w ^ a₀) e (s * (2 * H + 1)) (fun a l' 𝓖 => l a ≤ l' ∧ (w ^ a₀) ^ l' ≤ u a ∧
        𝓖.Bounded (S a) ((w ^ a₀) ^ Λ) (w ^ (s * H)) (2 * Fintype.card (X a)) ∧ b * 𝓖.z ≤ l') Win ∧
      (∀ a, (w ^ a₀) ^ (l a * Λt) ≤ u a ∧ u a ≤ (w ^ a₀) ^ (l a * c) ∧ 2 ^ l a ≤ u a ∧ S a ^ μ ≤ u a ∧
        (𝓕.get a).Bounded (S a) ((w ^ a₀) ^ Λ) (w ^ (s * H)) (2 * Fintype.card (X a)) ∧ b * 𝓕.z a ≤ l a ∧
        Fintype.card (Wn a) ≤ s * ((2 * H + 1) * u a ^ ρ)) ∧
      ∀ ⦃α' : Type u⦄ (e' : α' → Unif.Tree) (φ : α' → α), (PTree e' fun a => e (φ a)) →
      ∀ (At Wi : α' → Type) [∀ a, Coded (At a)] [∀ a, Fintype (At a)] [∀ a, Coded (Wi a)] [∀ a, Fintype (Wi a)]
        (L : ∀ a, Submodule F2 (X (φ a) → F2) → Submodule F2 ((At a → F2) → F2)) (m : α' → ℕ)
        (val : ∀ a, Wi a → (At a → F2) → F2) (lev : ∀ a, Wi a → ℕ),
      UForms e' L → PTime e' m → (Budget e' fun a => m a * u (φ a) ^ ((5 * H + 2) * s)) →
      (∀ a, 1 ≤ m a ∧ m a ≤ u (φ a) ^ (ρ * H) ∧ Fintype.card (Wi a) ≤ u (φ a) ^ (ρ * H) ∧
        Fintype.card (At a) ≤ 2 ^ m a) → UWires e' m L val lev →
      ∃ (New : α' → Type) (_ : ∀ a, Coded (New a)) (_ : ∀ a, Fintype (New a)) (q : ∀ a, New a → (At a → F2) → F2),
        UAsks D (s + 1) e' (fun a => m a * u (φ a) ^ ((5 * H + 2) * s)) (fun a => u (φ a) ^ A)
          (fun a => m a * u (φ a) ^ (ρ + (5 * H + 2) * s)) (fun a x => L a (Win (φ a) x)) noAnswers q ∧
        UAdditive D (s + 1) (sub (ext e' Wi) fun p => lev p.1 p.2 ≤ s)
          (fun p => m p.1.1 * u (φ p.1.1) ^ ((5 * H + 2) * s)) (fun p => u (φ p.1.1) ^ A)
          (fun p c => L p.1.1 (𝓕.window (φ p.1.1) c)) (fun p => q p.1.1) fun p => val p.1.1 p.1.2

/-- The base case: letters are taken as identity gates on blocks of letters. -/
theorem uLayerInv_zero {a₀ : ℕ} (ha : 0 < a₀) (ρ H b : ℕ) : ULayerInv.{u} a₀ ρ H 0 b := by
  refine ⟨1, fun Λt => ⟨2 * (Λt + 1), 2, fun w hw μ => ⟨1, 0, (w ^ a₀) ^ (Λt + 1),
    fun α e X _ _ _ u hX hu _ hle => ?_⟩⟩⟩
  have hW : 1 < w ^ a₀ := Nat.one_lt_pow ha.ne' hw
  obtain ⟨l, hl, hlu⟩ := PTime.exists_pow_le_le_pow (Nat.one_lt_pow (Nat.add_one_ne_zero Λt) hW) hu fun a => (hle a).1
  simp only [← pow_mul (w ^ a₀)] at hlu
  have hlo (a k) (hk : k ≤ Λt + 1) : (w ^ a₀) ^ (l a * k) ≤ u a :=
    (Nat.pow_le_pow_right hW.le (mul_comm (l a) k ▸ Nat.mul_le_mul_right _ hk)).trans (hlu a).1
  have hlo₁ (a) : (w ^ a₀) ^ l a ≤ u a := by simpa using hlo a 1 (by omega)
  obtain ⟨𝓕, h𝓕, c, hc, h⟩ := FamilyOn.exists_blocks hX hl hW fun a => (hlo₁ a).trans (hle a).2
  refine ⟨l, fun _ => 1, 𝓕, fun _ => Empty, inferInstance, inferInstance, fun _ x => x.elim, h𝓕, .empty,
    fun a => ⟨hlo a Λt Λt.le_succ, (hlu a).2.trans_eq (by ring),
      (Nat.pow_le_pow_left hW _).trans (hlo₁ a), ?_, by simpa using (h a).1, by simp [(h a).2.1], by simp⟩,
    fun α' e' φ hφ At Wi _ _ _ _ L m val lev hL _ _ hm hval =>
      ⟨fun _ => Empty, inferInstance, inferInstance, _, .empty, ?_⟩⟩
  · exact (one_pow μ).trans_le ((Nat.pow_pos hW.le).trans_le (hlo₁ a))
  have hl' := hl.pull φ hφ
  have hc' := hc.pull φ hφ
  exact hval.additive_zero (fun a => (hL.isLift a).mono) (ans := noAnswers) (V := fun a => 𝓕.window (φ a))
    (c := fun a o => o.elim (fun _ => Classical.arbitrary _) (c (φ a))) (by ptime) (fun a => (h (φ a)).2.2)
    (m' := fun a => m a * u (φ a) ^ ((5 * H + 2) * 0)) (s := fun a => u (φ a) ^ 0) (fun a => by simpa using (hm a).1)
    fun _ => le_rfl

/-- The induction step, from `s` layers to `s + 1`. -/
theorem ULayerInv.succ {a₀ ρ H s b : ℕ} (hρ : 1 ≤ ρ) (hb : 1 ≤ b) (ha : 8 * ((s + 1) * H + 1) ≤ a₀)
    (h : ULayerInv.{u} a₀ ρ H s (36 * b ^ 2)) : ULayerInv.{u} a₀ ρ H (s + 1) b := by
  obtain ⟨Λ, h⟩ := h
  obtain ⟨Λt, h₁⟩ := exists_layer.{u} (a₀ := a₀) (by omega) hb hρ H Λ
  obtain ⟨c, w₀, h⟩ := h (max Λt 1)
  obtain ⟨Λ', w₁, h₁⟩ := h₁ c
  refine ⟨Λ + Λ', fun Λt' => ⟨2 * max Λt' 1 * c, max (max w₀ w₁) 2, fun w hw μ => ?_⟩⟩
  have hW : 1 ≤ w ^ a₀ := Nat.one_le_pow _ _ (by omega)
  obtain ⟨D, A, u₀, h⟩ := h w (by omega) (2 * μ)
  obtain ⟨D₁, A₁, u₁, h₁⟩ := h₁ (max Λt' 1) (by omega) w (by omega) μ s D (ρ * H + (A + (5 * H + 2) * s))
  refine ⟨max D D₁, max A A₁, max (max u₀ u₁) 3,
    fun α e X _ _ _ u hX hu bu hle => ?_⟩
  have hu₃ (a) : 3 ≤ u a := by have := hle a; omega
  have hu₁ (a) : 1 ≤ u a := le_trans (by decide) (hu₃ a)
  obtain ⟨l, S, 𝓕, Wn, _, _, Win, h𝓕, hWin, hnum, h⟩ := h e X u hX hu bu fun a => by have := hle a; omega
  obtain ⟨l', S', 𝓕', Wn₁, _, _, Win₁, h𝓕', hWin₁, hnum₁, h₁⟩ := h₁ _ (Nat.one_le_pow (s * H) w (by omega))
    e X l u S _ 𝓕 h𝓕 hu bu fun a =>
      let ⟨hlo, hhi, h₂, hS, hB, hz, _⟩ := hnum a
      ⟨by have := hle a; omega, hB, le_trans (by gcongr; omega) hlo, hhi, h₂, hS, hz⟩
  simp only [← pow_add, ← Nat.succ_mul] at hnum₁ hWin₁
  have hl (a) : l' a ≤ l a := (Nat.le_mul_of_pos_left _ (by omega)).trans (hnum₁ a).1
  have hlu (a) : (w ^ a₀) ^ l a ≤ u a :=
    (Nat.pow_le_pow_right hW (Nat.le_mul_of_pos_right _ (by omega))).trans (hnum a).1
  refine ⟨l', fun a => max (S a) (S' a), 𝓕', fun a => Wn a ⊕ Wn₁ a, inferInstance, inferInstance,
    fun a => Sum.elim (Win a) (Win₁ a), h𝓕', Nat.succ_mul s _ ▸ .sum (hWin.mono le_rfl ?_) (hWin₁.mono le_rfl ?_),
    fun a => ?_, fun α' e' φ hφ At Wi _ _ _ _ L m val lev hL hm bm hcard hval => ?_⟩
  · exact fun a _ _ ⟨h₁, h₂, hB, hz⟩ => ⟨(hl a).trans h₁, h₂, hB.mono (le_max_left ..) (by gcongr; omega)
      (by gcongr <;> omega), le_trans (Nat.mul_le_mul_right _ (by nlinarith)) hz⟩
  · rintro a _ _ ⟨rfl, hB, hz⟩
    exact ⟨hl a, hlu a, hB.mono (le_max_left ..) (by gcongr; omega) le_rfl, hz⟩
  · obtain ⟨hlo, hhi, h₂, hS, -, -, hc⟩ := hnum a
    obtain ⟨hl₁, hl₂, hS', hB', hz', hc₁⟩ := hnum₁ a
    obtain ⟨hlo', hhi'⟩ := pow_le_le_pow_of_teams hW hlo hhi hl₁ hl₂
    refine ⟨hlo', hhi', (Nat.pow_le_pow_right two_pos (hl a)).trans h₂, ?_,
      hB'.mono (le_max_right ..) (by gcongr; omega) le_rfl, hz', by rw [Fintype.card_sum, Nat.succ_mul]; omega⟩
    exact max_rec' (· ^ μ ≤ u a) (pow_le_of_pow_le_of_le hS (by omega) (hu₁ a)) hS'
  -- the circuits involved
  have hu' := hu.pull φ hφ
  have hlev := hval.ptime_lev
  have numbers (a) : Nat.card (Fin H → Fin (u (φ a) ^ ρ)) = u (φ a) ^ (ρ * H) := by simp [pow_mul]
  obtain ⟨ψ, T, f, hψ, hT, hTs, hf, hval'⟩ := hval.exists_numbering (ι := fun a => Fin H → Fin (u (φ a) ^ ρ)) hm
    (fun a => (hcard a).1) s (.piConst _ (by ptime))
    fun a => numbers a ▸ (hcard a).2.2.1
  have hm₀ (a) : m a ≤ m a * u (φ a) ^ ((5 * H + 2) * s) := Nat.le_mul_of_pos_right _ (Nat.pow_pos (hu₁ _))
  have hstep (a) : m a * u (φ a) ^ ((5 * H + 2) * s) * u (φ a) ^ (5 * H + 2) =
      m a * u (φ a) ^ ((5 * H + 2) * (s + 1)) := by ring
  have hmono (a) {i j} (h : i ≤ j) : u (φ a) ^ i ≤ u (φ a) ^ j := Nat.pow_le_pow_right (hu₁ _) h
  have hgrow (a) : m a * u (φ a) ^ ((5 * H + 2) * s) ≤ m a * u (φ a) ^ ((5 * H + 2) * (s + 1)) :=
    Nat.mul_le_mul_left _ (hmono a (Nat.mul_le_mul_left _ s.le_succ))
  obtain ⟨New₀, _, _, q₀, hask₀, hadd₀⟩ := h e' φ hφ At Wi L m val lev hL hm (bm.mono hgrow) hcard hval
  obtain ⟨New₁, _, _, q₁, hask₁, hadd₁⟩ := h₁ e' φ hφ At New₀ (fun a => Fin (m a)) L _ q₀
    (fun a k τ => ∑ i ∈ T a k τ, val a i) hL hask₀.listed (.fin hm) (by ptime) (by simpa only [hstep] using bm)
    (fun a => ⟨(hcard a).1.trans (hm₀ a), by rw [pow_add]; exact Nat.mul_le_mul (hcard a).2.1 (hmono a (by omega)),
      by simpa using hm₀ a, (hcard a).2.2.2.trans (Nat.pow_le_pow_right two_pos (hm₀ a))⟩)
    ((UAdditive.sum (by ptime) (hadd₀.pull
      (fun p : {_p : Σ p : Σ a, Fin (m a) × (Fin H → Fin (u (φ a) ^ ρ)), Wi p.1 // _} =>
        ⟨⟨p.1.1.1, p.1.2⟩, hTs _ _ _ _ p.2⟩) (PTree.self.fst.fst.node PTree.self.snd))).mono le_rfl (fun _ => le_rfl)
      fun p => by
        rw [pow_add]
        exact Nat.mul_le_mul ((Finset.card_le_univ _).trans (hcard _).2.2.1) (hmono p.1 (Nat.le_add_right ..)))
    f (hf.of_knows (.inr (by ptime)))
  simp only [hstep] at hask₁ hadd₁
  have hm₁ (a) : 1 ≤ m a * u (φ a) ^ ((5 * H + 2) * (s + 1)) := Nat.mul_pos (hcard a).1 (Nat.pow_pos (hu₁ _))
  have hs (a) : 1 ≤ u (φ a) ^ max A A₁ := Nat.pow_pos (hu₁ _)
  refine ⟨fun a => New₀ a ⊕ New₁ a, inferInstance, inferInstance, fun a => Sum.elim (q₀ a) (q₁ a), ?_, ?_⟩
  · refine (UAsks.trans (.const _)
      (((hask₀.mono (le_max_left _ _) hgrow (fun a => hmono a (le_max_left _ _)) fun _ => le_rfl).mono_level hm₁ hs
        (Nat.le_succ _)).mono_windows (ρ := fun _ => .inl) PTime.var.inl fun _ _ => le_rfl)
      ((((hask₁.mono (le_max_right _ _) (fun _ => le_rfl) (fun a => hmono a (le_max_right _ _))
        fun _ => le_rfl).mono_level hm₁ hs (Nat.le_succ _)).mono_windows (ρ := fun _ => .inr) PTime.var.inr
        fun _ _ => le_rfl).of_knows (.inr hask₀.listed))).mono_count fun a => ?_
    rw [Nat.mul_succ]
    exact questions_succ_le (hu₃ _)
  · exact ((hadd₁.pull (fun p : {_p : Σ a, Wi a // _} => ⟨p.1.1, ψ p.1.1 p.1.2⟩)
      (PTree.self.fst.node hψ.unlam.restrict)).mono (le_max_right _ _) (fun _ => le_rfl)
      fun _ => hmono _ (le_max_right _ _)).congr fun p => hval' _ _ p.2

/-- The invariant is valid for every number of layers. -/
theorem uLayerInv {a₀ ρ H : ℕ} (hρ : 1 ≤ ρ) (s : ℕ) (ha : 8 * (s * H + 1) ≤ a₀) :
    ∀ b, 1 ≤ b → ULayerInv.{u} a₀ ρ H s b := by
  induction s with
  | zero => exact fun b _ => uLayerInv_zero (by omega) ρ H b
  | succ s ih =>
    intro b hb
    have hs : 8 * (s * H + 1) ≤ a₀ := by
      have := Nat.mul_le_mul_right H s.le_succ
      simp only [Nat.succ_eq_add_one] at this
      omega
    exact (ih hs _ (Nat.mul_pos (by decide) (Nat.pow_pos hb))).succ hρ hb ha

end Pke.UNormalForm
