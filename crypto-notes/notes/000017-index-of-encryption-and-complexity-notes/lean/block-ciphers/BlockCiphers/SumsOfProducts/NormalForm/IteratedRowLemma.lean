import BlockCiphers.SumsOfProducts.NormalForm.AdditiveBits
import BlockCiphers.SumsOfProducts.NormalForm.DeepForeheadLemma
import BlockCiphers.SumsOfProducts.NormalForm.LayerSizeEstimates
import BlockCiphers.SumsOfProducts.NormalForm.ListsAndFiberWindows
import BlockCiphers.SumsOfProducts.NormalForm.ReducingTablesToPieces
import BlockCiphers.SumsOfProducts.NormalForm.RowLemmaAtScale
import BlockCiphers.SumsOfProducts.NormalForm.WindowsFromSeveralFamilies

/-! The row lemma is applied in turn to each of the `H` coordinates that number a gate. After few questions, the
entries of tables that are additive over a family of windows are known up to a sum of `H` pieces, each on a window
determined by one coordinate (`exists_coordinates`). -/

open scoped Classical

noncomputable section

namespace Pke.UNormalForm

open Pke.Unif Pke.NormalForm

universe u

open Module

/-- The row lemma, applied along `H` coordinates. -/
theorem exists_coordinates {a₀ b : ℕ} (ha : 0 < a₀) (hb : 0 < b) (ρ H : ℕ) :
    ∀ Λ : ℕ, ∃ Λt : ℕ, ∀ c : ℕ, ∃ Λ' w₀ : ℕ, ∀ j D A : ℕ, ∃ D' A' u₀ : ℕ, ∀ w ≥ w₀, ∀ Dm : ℕ, 1 ≤ Dm →
    ∀ ⦃α : Type u⦄ (e : α → Unif.Tree) (X Row : α → Type) [∀ a, Coded (X a)] [∀ a, Fintype (X a)] [∀ a, Coded (Row a)]
      [∀ a, Fintype (Row a)] (l u S M : α → ℕ) (𝓕 : FamilyOn X l (w ^ a₀)),
    𝓕.Computed e → Listed e Row → PTime e u → Budget e u →
    (∀ a, u₀ ≤ u a ∧ (𝓕.get a).Bounded (S a) ((w ^ a₀) ^ Λ) Dm (M a) ∧ (w ^ a₀) ^ (l a * Λt) ≤ u a ∧
      u a ≤ (w ^ a₀) ^ (l a * c) ∧ 2 ^ l a ≤ u a ∧ Fintype.card (Row a) ≤ u a ^ ρ) →
    ∃ (𝓛 : Fin H → FamilyOn X l (w ^ a₀)) (lab : ∀ i a, Row a → Fin (l a) → (𝓛 i).Sy) (Wn : α → Type)
      (_ : ∀ a, Coded (Wn a)) (_ : ∀ a, Fintype (Wn a)) (Win : ∀ a, Wn a → Submodule F2 (X a → F2)),
      (∀ i, (𝓛 i).Computed e ∧ PTime e (lab i)) ∧
      UWindowsOf (W := w ^ a₀) e (H + 1) (fun a l' 𝓖 => l' = l a ∧
        𝓖.Bounded (S a) ((w ^ a₀) ^ Λt) (Dm * w ^ H) (M a) ∧ 𝓖.z = 𝓕.z a) Win ∧
      (∀ a, (∀ i, ((𝓛 i).get a).Bounded (S a) ((w ^ a₀) ^ Λ') (Dm * w ^ H) (M a) ∧
          b * (𝓛 i).z a ≤ b * 𝓕.z a + l a) ∧ Fintype.card (Wn a) ≤ (H + 1) * u a) ∧
      ∀ ⦃α' : Type u⦄ (e' : α' → Unif.Tree) (φ : α' → α), (PTree e' fun a => e (φ a)) →
      ∀ (At Ans Tb : α' → Type) [∀ a, Coded (At a)] [∀ a, Fintype (At a)] [∀ a, Coded (Ans a)] [∀ a, Finite (Ans a)]
        [∀ a, Coded (Tb a)] [∀ a, Fintype (Tb a)]
        (L : ∀ a, Submodule F2 (X (φ a) → F2) → Submodule F2 ((At a → F2) → F2))
        (m : α' → ℕ) (ans : ∀ a, Ans a → (At a → F2) → F2)
        (σ : ∀ a, Tb a → (Fin H → Row (φ a)) → (At a → F2) → F2),
      UForms e' L → Listed e' Ans → Listed e' Tb → PTime e' m → (Budget e' fun a => m a * u (φ a) ^ (5 * H + 1)) →
      (∀ a, 1 ≤ m a ∧ m a ≤ u (φ a) ^ A ∧ Fintype.card (Tb a) ≤ m a ∧ Fintype.card (At a) ≤ 2 ^ m a) →
      UAdditive D (j + 1) (ext e' fun a => Tb a × (Fin H → Row (φ a))) (fun p => m p.1) (fun p => u (φ p.1) ^ A)
        (fun p c => L p.1 (𝓕.window (φ p.1) c)) (fun p => ans p.1) (fun p => σ p.1 p.2.1 p.2.2) →
      UReducesTo D' (j + 1) e' (fun a => m a * u (φ a) ^ (5 * H)) (fun a => u (φ a) ^ A')
        (fun a => m a * u (φ a) ^ (5 * H + 1)) (fun a x => L a (Win (φ a) x))
        (fun i a τ => L a ((𝓛 i).window (φ a) (lab i (φ a) τ))) ans σ := by
  classical
  induction H with
  | zero =>
    -- base case, no coordinate remains: ask every piece
    refine fun Λ => ⟨Λ, fun c => ⟨0, 1, fun j D A => ⟨D, A, 0, ?_⟩⟩⟩
    intro w hw Dm hDm α e X Row _ _ _ _ l u S M 𝓕 h𝓕 _ _ _ hyp
    have hcard (a) : Fintype.card (Fin (l a) → 𝓕.Sy) ≤ u a := (hyp a).2.1.card_words.trans (hyp a).2.2.1
    refine ⟨nofun, nofun, fun a => Fin (l a) → 𝓕.Sy, inferInstance, inferInstance, 𝓕.window, nofun,
      .all h𝓕 fun a => ⟨rfl, by simpa using (hyp a).2.1, rfl⟩, fun a => ⟨nofun, by simpa using hcard a⟩, ?_⟩
    intro α' e' φ hφ At Ans Tb _ _ _ _ _ _ L m ans σ _ hA hTb _ _ hyp' hσ
    have : IsEmpty (Σ _ : Σ a, Tb a, Fin 0) := ⟨fun p => p.2.elim0⟩
    obtain ⟨q, hask, h⟩ := UAdditive.asks (m := m) (s := fun a => u (φ a) ^ A) (ans := ans)
      (Win := fun a c => L a (𝓕.window (φ a) c)) (f := fun a k => σ a k default) hA hTb
      (h𝓕.words.pull φ hφ)
      (hσ.pull (fun x : Σ a, Tb a => ⟨x.1, x.2, default⟩)
        (ptree_ext.node (PTime.var.pair (.lam (.const _) .of_isEmpty))))
    refine ⟨_, _, _, q, hask.mono le_rfl (by simp) (fun _ => le_rfl)
      fun a => by simpa using Nat.mul_le_mul (hyp' a).2.2.1 (hcard _), fun _ _ _ => nofun, nofun,
      (h.pull (fun x : Σ a, Tb a × (Fin 0 → Row (φ a)) => ⟨x.1, x.2.1⟩)
        (ptree_ext.node PTime.var.fst)).congr fun x => ?_⟩
    simp [Subsingleton.elim x.2.2 default]
  | succ H ih =>
    -- choice of the constants
    intro Λ
    obtain ⟨Λ₁, c₁, L₀, hfam⟩ := exists_rowFamilies.{u} ha hb Λ
    obtain ⟨Λt, ih⟩ := ih Λ₁
    refine ⟨Λ₁ + Λt, fun c => ?_⟩
    obtain ⟨P, hrows⟩ := exists_rows.{u} ρ (c₁ * (c + 1))
    obtain ⟨Λ₂, w₁, hfam⟩ := hfam P
    obtain ⟨Λ', w₂, ih⟩ := ih c
    refine ⟨Λ₂ + Λ', w₁ + w₂ + 1, fun j D A => ?_⟩
    obtain ⟨D₁, A₁, u₁, hrows⟩ := hrows j (uSplitPieces j) D (A + ρ * H) L₀
    obtain ⟨D₂, A₂, u₂, ih⟩ := ih j D₁ (A₁ + (A + 4))
    refine ⟨D₁ + D₂, 4 + (A₁ + A₂), u₁ + u₂ + 2, ?_⟩
    -- the families involved
    intro w hw Dm hDm α e X Row _ _ _ _ l u S M 𝓕 h𝓕 hRow hu hbud hyp
    replace hyp := fun a => hyp a
    simp only [forall_and] at hyp
    obtain ⟨hu₀, hB, hlo, hhi, hlu, cRow⟩ := hyp
    have hu1 (a) : 1 ≤ u a := by have := hu₀ a; omega
    have hw1 : 1 ≤ w := by omega
    have hW : 1 ≤ w ^ a₀ := Nat.one_le_pow _ _ hw1
    have hDw : Dm * w ^ (H + 1) = Dm * w * w ^ H := by ring
    have hDw' : Dm * w ≤ Dm * w * w ^ H := Nat.le_mul_of_pos_right _ (Nat.pow_pos hw1)
    have hDm' : 1 ≤ Dm * w := Nat.mul_pos hDm hw1
    obtain ⟨n, hn, hnu, lab₀, hlab₀, hrows⟩ := hrows e u Row hu hRow fun a => ⟨by have := hu₀ a; omega, cRow a⟩
    have hn' (a) : n a ^ c₁ ≤ (w ^ a₀) ^ l a := by
      rw [← Nat.pow_le_pow_iff_left c.succ_ne_zero, ← pow_mul, ← pow_mul _ (l a)]
      exact (hnu a).1.trans ((hhi a).trans (by gcongr; omega))
    obtain ⟨𝓕', 𝓛₀, N, cl, code, fib, h𝓕', h𝓛₀, hcl, hcode, hfib, hfam⟩ :=
      hfam w (by omega) Dm e X l u n S M 𝓕 h𝓕 hn hbud fun a => ⟨hB a, hn' a, (hnu a).2, hlu a⟩
    simp only [forall_and] at hfam
    obtain ⟨hB', hz', hB₀, hz₀, cFib, hsh⟩ := hfam
    replace cFib (a) : Fintype.card (Fin (l a) → 𝓕.Sy) * Fintype.card (Fin (l a) → Fin (N + 1)) ≤ u a := by
      rw [Fintype.card_fun (β := Fin (N + 1)), Fintype.card_fin, Fintype.card_fin]
      exact (cFib a).trans (le_trans (by gcongr; omega) (hlo a))
    have hCl : Listed e fun a => Fin (l a) → Fin (N + 1) := .words h𝓕.places h𝓕.two_pow
    obtain ⟨𝓛, lab, Wn, _, _, Win, h𝓛, hWin, hsize, ih⟩ :=
      ih w (by omega) (Dm * w) hDm' e X Row l u S M 𝓕' h𝓕' hRow hu hbud fun a =>
        ⟨by have := hu₀ a; omega, hB' a, le_trans (by gcongr; omega) (hlo a), hhi a, hlu a, cRow a⟩
    simp only [hz'] at hsize hWin
    rw [hDw]
    have hFib : USpan (ext e fun a => (Fin (l a) → 𝓕.Sy) × (Fin (l a) → Fin (N + 1)))
        fun p => 𝓕'.window p.1 (fib p.1 p.2) :=
      h𝓕'.window_comp _ ptree_ext hfib.unlam
    have hLst : USpan (ext e fun a => Fin P → Fin (n a)) fun p => 𝓛₀.window p.1 (code p.1 p.2) :=
      h𝓛₀.window_comp _ ptree_ext hcode.unlam
    let 𝓛' : Fin (H + 1) → FamilyOn X l (w ^ a₀) := Fin.cons 𝓛₀ 𝓛
    let lab' : ∀ i a, Row a → Fin (l a) → (𝓛' i).Sy := Fin.cons (fun a τ => code a (lab₀ a τ)) lab
    let Win' (a) := Sum.elim (Win a) fun x => 𝓕'.window a (fib a x)
    refine ⟨𝓛', lab', _, inferInstance, inferInstance, Win',
      Fin.forall_fin_succ.2 ⟨⟨h𝓛₀, show PTime e fun a τ => code a (lab₀ a τ) by ptime⟩, h𝓛⟩,
      (hWin.mono le_rfl fun a _ _ h => ⟨h.1, h.2.1.mono le_rfl (by gcongr; omega) le_rfl, h.2.2⟩).sum
        (.single h𝓕' hfib fun a => ⟨rfl, (hB' a).mono le_rfl (by gcongr; omega) hDw', hz' a⟩),
      fun a => ⟨Fin.forall_fin_succ.2 ⟨⟨(hB₀ a).mono le_rfl (by gcongr; omega) hDw', hz₀ a⟩,
        fun i => ⟨((hsize a).1 i).1.mono le_rfl (by gcongr; omega) le_rfl, ((hsize a).1 i).2⟩⟩, ?_⟩, ?_⟩
    · rw [Fintype.card_sum, Fintype.card_prod]
      exact (Nat.add_le_add (hsize a).2 (cFib a)).trans_eq (by ring)
    -- apply the row lemma to the first coordinate, with one table per value of the remaining coordinates
    intro α' e' φ hφ At Ans Tb _ _ _ _ _ _ L m ans σ hL hAns hTb hm hbud' hyp ⟨g, hg, hσ⟩
    simp only [forall_and] at hyp
    obtain ⟨hm1, hmA, cTb, cAt⟩ := hyp
    have hone (a k) : 1 ≤ u (φ a) ^ k := Nat.pow_pos (hu1 _)
    have hpow (a) {k k'} (h : k ≤ k') : u (φ a) ^ k ≤ u (φ a) ^ k' := Nat.pow_le_pow_right (hu1 _) h
    have hmu (a) {k} (h : k ≠ 0) : m a * u (φ a) ≤ m a * u (φ a) ^ k := Nat.mul_le_mul_left _ (Nat.le_self_pow h _)
    have hm4 (a) {k k'} (h : 4 + k ≤ k') : m a * u (φ a) ^ 4 * u (φ a) ^ k ≤ m a * u (φ a) ^ k' := by
      rw [mul_assoc, ← pow_add]
      exact Nat.mul_le_mul_left _ (hpow a h)
    have cTb' (a) : Fintype.card (Tb a × (Fin H → Row (φ a))) ≤ u (φ a) ^ (A + ρ * H) := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, pow_add, pow_mul]
      exact Nat.mul_le_mul ((cTb a).trans (hmA a)) (Nat.pow_le_pow_left (cRow _) H)
    have hu4 : PTime e' fun a => u (φ a) ^ 4 := (hu.pull φ hφ).powConst 4
    obtain ⟨New, _, _, q, hask, π, fib', χ, hfib', hχ, hπ, hrow⟩ := hrows e' φ hφ At (fun a => Fin (l (φ a)) → 𝓕.Sy)
      (fun a => Fin (l (φ a)) → Fin (N + 1)) (fun a => Tb a × (Fin H → Row (φ a))) Ans m
      (fun a c => L a (𝓕.window (φ a) c)) (fun a => cl (φ a))
      (fun a s => L a (𝓛₀.window (φ a) (code (φ a) s)))
      (fun a x => L a (𝓕'.window (φ a) (fib (φ a) x))) ans
      (fun a k τ => g ⟨a, k.1, Fin.cons τ k.2⟩) hL.atoms (h𝓕.words.pull φ hφ) (hCl.pull φ hφ)
      (hTb.prod ((hRow.pull φ hφ).piConst _)) hAns hm (hbud'.mono fun a => hmu a (by omega))
      (by have := hcl.pull φ hφ; ptime) ((hL.pull _ ptree_ext).uSpan (hLst.pull _ (hφ.ext_map _)))
      ((hL.pull _ ptree_ext).uSpan (hFib.pull _ (hφ.ext_map _)))
      (fun a => ⟨cFib _, hm1 a, (hmA a).trans (hpow a le_self_add), cTb' a, cAt a, fun _ => hL.lift_le a _,
        fun _ => hL.lift_le a _, (hsh _).lift (hL.isLift a)⟩)
      ((hg.pull (fun p : Σ a, (Tb a × (Fin H → Row (φ a))) × Row (φ a) × (Fin (l (φ a)) → 𝓕.Sy) =>
          ⟨⟨p.1, p.2.1.1, Fin.cons p.2.2.1 p.2.1.2⟩, p.2.2.2⟩)
        ((ptree_ext.node (show PTime _ _ by ptime)).node PTime.var.snd.snd)).mono le_rfl (fun _ => le_rfl)
        (fun p => hpow p.1 le_self_add) fun _ => le_rfl)
    -- the remaining coordinates
    have hfibφ := hfib.pull φ hφ
    let π' (a) (k : Tb a × Fin (u (φ a) ^ 4)) (τ) := π a (k.1, τ) k.2
    have hrest := ih e' φ hφ At _ _ L (fun a => m a * u (φ a) ^ 4) (fun a => Sum.elim (ans a) (q a)) π' hL
      (hAns.sum hask.listed) (hTb.prod (.fin hu4))
      (hm.mulNat hu4) (hbud'.mono fun a => hm4 a (by omega))
      (fun a => ⟨Nat.mul_pos (hm1 a) (hone a 4),
        le_trans (by rw [pow_add]; exact Nat.mul_le_mul_right _ (hmA a)) (hpow a (Nat.le_add_left (A + 4) A₁)),
        by simpa using Nat.mul_le_mul_right _ (cTb a),
        (cAt a).trans (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right _ (hone a 4)))⟩)
      (.of_piece (c := fun x => fib (φ x.1) (fib' x.1 x.2.1.2)) (by ptime)
        ((hπ.mono le_rfl (fun x => hmu x.1 four_ne_zero) (fun x => hpow x.1 le_self_add) fun _ => le_rfl).pull
          (fun x : Σ a, (Tb a × Fin (u (φ a) ^ 4)) × (Fin H → Row (φ a)) => ⟨x.1, (x.2.1.1, x.2.2), x.2.1.2⟩)
          (ptree_ext.node (show PTime _ _ by ptime))))
    have hA₁ (a) : u (φ a) ^ A₁ ≤ u (φ a) ^ 4 * u (φ a) ^ (A₁ + A₂) := (hpow a (by omega)).trans_eq (pow_add ..)
    refine UReducesTo.mono (ρ := fun _ => id)
      (Lst := fun i a τ => L a ((𝓛' i).window (φ a) (lab' i (φ a) τ)))
      (UReducesTo.cons (s := fun a => u (φ a) ^ (A₁ + A₂)) (Win := fun a x => L a (Win' (φ a) x)) hAns
        hu4 hχ (fun a => hone a _)
        ((hask.mono le_self_add (fun a => hmu a (by omega)) hA₁ fun _ => le_rfl).mono_windows (ρ := fun _ => .inr)
          PTime.var.inr fun _ _ => le_rfl) ?_
        (hrest.mono (ρ := fun _ => .inl) le_add_self (fun a => hm4 a (k' := 5 * (H + 1)) (by omega))
          (fun a => hpow a le_add_self) (fun _ => le_rfl) PTime.var.inl fun _ _ => le_rfl))
      le_rfl (fun _ => le_rfl) (fun _ => (pow_add ..).ge)
      (fun a => count_succ_le (by have := hu₀ (φ a); omega) H) .var fun _ _ => le_rfl
    exact (hrow.mono le_self_add (fun x => hmu x.1 (by omega)) (fun x => hA₁ x.1) fun _ => le_rfl).congr
      fun x => congrArg (· + _) (hσ ⟨x.1, x.2.1.1, Fin.cons x.2.2 x.2.1.2⟩)

end Pke.UNormalForm
