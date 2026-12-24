import BlockCiphers.SumsOfProducts.NormalForm.RowLemmaSizes
import BlockCiphers.SumsOfProducts.NormalForm.RowLemmaWithParameters
import Foundations.Math.ReedSolomon

/-! The row lemma at scale `u` (`exists_rows`) corrects each row sum by a linear combination of u^4 pieces. Neither
the coefficients nor the fiber of a piece depend on the table. The proof computes, in polynomial time, cells and
labels for the rows and a hash family of Reed–Solomon type. -/

open scoped Classical

noncomputable section

namespace Pke.UNormalForm

open Pke.Unif Pke.NormalForm

universe u

section Codes
variable {α : Type u} {e : α → Unif.Tree} {S : α → Type} [∀ a, Coded (S a)] [∀ a, Fintype (S a)] {v n : α → ℕ}

/-- Existence of computed cells and computed labels. -/
theorem exists_cells {κ r : ℕ} {P : Type} [Coded P] [Finite P] {set : P → Finset (Fin κ)} (hset : ∀ p, (set p).card ≤ r)
    (hS : Listed e S) (hv : PTime e v) (hn : PTime e n)
    (h : ∀ a, 0 < v a ∧ v a ^ r ≤ n a ∧ Fintype.card (S a) ≤ v a ^ κ) :
    ∃ (cell : ∀ a, S a → Fin κ → Fin (v a)) (lab : ∀ a, S a → P → Fin (n a)), PTime e cell ∧ PTime e lab ∧
      ∀ a, Function.Injective (cell a) ∧
        ∀ τ τ₀ p, lab a τ p = lab a τ₀ p ↔ ∀ i : set p, cell a τ i = cell a τ₀ i := by
  obtain ⟨cell, hcell⟩ := hS.exists_embedding (.piConst (Fin κ) (.fin hv))
    fun a => by simpa using (h a).2.2
  obtain ⟨code, hcode⟩ := Listed.exists_embedding (e := ext e fun _ => P) (ι := fun p => set p.2 → Fin (v p.1))
    (.fun_of_card_le (by ptime) (by ptime) fun _ => Finite.card_subtype_le _) (.fin hn.weaken) fun p => by
      simpa using (Nat.pow_le_pow_right (h _).1 (hset p.2)).trans (h _).2.1
  refine ⟨fun a τ => cell a τ, fun a τ p => code ⟨a, p⟩ fun i => cell a τ i, hcell, ?_,
    fun a => ⟨(cell a).injective, fun τ τ₀ p => (code ⟨a, p⟩).injective.eq_iff.trans funext_iff⟩⟩
  have hcell := hcell.unlam
  have hcode := hcode.unlam
  ptime

/-- A computed hash family of Reed–Solomon type. -/
theorem exists_hash {Δ : ℕ} (hS : Listed e S) (hn : PTime e n) (h : ∀ a, 0 < n a ∧ Fintype.card (S a) ≤ n a ^ Δ) :
    ∃ H : ∀ a, Fin (n a) → S a → Fin (2 * n a), PTime e H ∧
      ∀ a s s', s ≠ s' → (Finset.univ.filter fun q => H a q s = H a q s').card < Δ := by
  obtain ⟨p, hp, good⟩ := PDec.exists_ptime_nat (p := fun a p => p.Prime ∧ n a < p) (b := fun a => 2 * n a)
    (by ptime) (by ptime) fun a =>
      let ⟨p, h₁, h₂, h₃⟩ := Nat.exists_prime_lt_and_le_two_mul (n a) (h a).1.ne'
      ⟨p, h₃, h₁, h₂⟩
  have : ∀ a, Fact (p a).Prime := fun a => ⟨(good a).2.1⟩
  have field : Listed e fun a => ZMod (p a) := .zmod hp
  obtain ⟨c, hc⟩ := hS.exists_embedding (field.piConst (Fin Δ)) fun a => by
    simpa using (h a).2.trans (Nat.pow_le_pow_left (good a).2.2.le _)
  obtain ⟨x, hx⟩ := (Listed.fin hn).exists_embedding field fun a => by simpa using (good a).2.2.le
  obtain ⟨y, hy⟩ := field.exists_embedding (.fin (n := fun a => 2 * n a) (by ptime)) fun a => by simpa using (good a).1
  refine ⟨fun a q s => y a (rsEval (c a s) (x a q)), ?_, fun a s s' => card_hash_lt (c a) (x a) (y a)⟩
  have hc := hc.unlam
  have hx := hx.unlam
  have hy := hy.unlam
  unfold rsEval
  ptime

end Codes

/-- The row lemma at scale `u`. Neither the coefficients nor the fibre of a piece depend on the table. -/
theorem exists_rows (ρ c : ℕ) : ∃ P : ℕ, ∀ j, USplitPieces.{u} j → ∀ D A L₀ : ℕ, ∃ D' A' u₀ : ℕ,
    ∀ ⦃α : Type u⦄ (e : α → Unif.Tree) (u : α → ℕ) (Row : α → Type) [∀ a, Coded (Row a)] [∀ a, Fintype (Row a)],
    PTime e u → Listed e Row → (∀ a, u₀ ≤ u a ∧ Fintype.card (Row a) ≤ u a ^ ρ) →
    ∃ n : α → ℕ, PTime e n ∧ (∀ a, n a ^ c ≤ u a ∧ n a ≤ u a) ∧ ∃ lab : ∀ a, Row a → Fin P → Fin (n a), PTime e lab ∧
    ∀ ⦃α' : Type u⦄ (e' : α' → Unif.Tree) (φ : α' → α), (PTree e' fun a => e (φ a)) →
    ∀ (At Col Cl Tb Ans : α' → Type) [∀ a, Coded (At a)] [∀ a, Fintype (At a)] [∀ a, Coded (Col a)]
      [∀ a, Fintype (Col a)] [∀ a, Nonempty (Col a)] [∀ a, Coded (Cl a)] [∀ a, Fintype (Cl a)] [∀ a, Nonempty (Cl a)]
      [∀ a, Coded (Tb a)] [∀ a, Fintype (Tb a)] [∀ a, Coded (Ans a)] [∀ a, Finite (Ans a)] (m : α' → ℕ)
      (Win : ∀ a, Col a → Submodule F2 ((At a → F2) → F2)) (cl : ∀ a, Col a → (Fin P → Fin (n (φ a))) → Cl a)
      (Lst : ∀ a, (Fin P → Fin (n (φ a))) → Submodule F2 ((At a → F2) → F2))
      (Fib : ∀ a, Col a × Cl a → Submodule F2 ((At a → F2) → F2)) (ans : ∀ a, Ans a → (At a → F2) → F2)
      (σ : ∀ a, Tb a → Row (φ a) → Col a → (At a → F2) → F2),
    Listed e' At → Listed e' Col → Listed e' Cl → Listed e' Tb → Listed e' Ans → PTime e' m →
    (Budget e' fun a => m a * u (φ a)) →
    (PTime (ext e' fun a => Col a × (Fin P → Fin (n (φ a)))) fun p => cl p.1 p.2.1 p.2.2) →
    (USpan (ext e' fun a => Fin P → Fin (n (φ a))) fun p => Lst p.1 p.2) →
    (USpan (ext e' fun a => Col a × Cl a) fun p => Fib p.1 p.2) →
    (∀ a, Fintype.card (Col a) * Fintype.card (Cl a) ≤ u (φ a) ∧ 1 ≤ m a ∧ m a ≤ u (φ a) ^ A ∧
      Fintype.card (Tb a) ≤ u (φ a) ^ A ∧ Fintype.card (At a) ≤ 2 ^ m a ∧ (∀ w, Lst a w ≤ degLE _ F2 1) ∧
      (∀ x, Fib a x ≤ degLE _ F2 1) ∧ IsSharing L₀ (Win a) (cl a) (Lst a) fun i c => Fib a (i, c)) →
    UXC D (j + 1) (ext e' fun a => Tb a × Row (φ a) × Col a) (fun p => m p.1) (fun p => u (φ p.1) ^ A)
      (fun p => ans p.1) (fun p => Win p.1 p.2.2.2) (fun p => σ p.1 p.2.1 p.2.2.1 p.2.2.2) →
    ∃ (New : α' → Type) (_ : ∀ a, Coded (New a)) (_ : ∀ a, Fintype (New a)) (q : ∀ a, New a → (At a → F2) → F2),
      UAsks D' (j + 1) e' (fun a => m a * u (φ a)) (fun a => u (φ a) ^ A') (fun a => m a * u (φ a) ^ 4) Fib ans q ∧
      ∃ (π : ∀ a, Tb a → Fin (u (φ a) ^ 4) → (At a → F2) → F2) (fib : ∀ a, Fin (u (φ a) ^ 4) → Col a × Cl a)
        (χ : ∀ a, Row (φ a) → Fin (u (φ a) ^ 4) → F2), PTime e' fib ∧ PTime e' χ ∧
        UXC D' (j + 1) (ext e' fun a => Tb a × Fin (u (φ a) ^ 4)) (fun p => m p.1 * u (φ p.1))
          (fun p => u (φ p.1) ^ A') (fun p => Sum.elim (ans p.1) (q p.1)) (fun p => Fib p.1 (fib p.1 p.2.2))
          (fun p => π p.1 p.2.1 p.2.2) ∧
        UXC D' (j + 1) (ext e' fun a => Tb a × Row (φ a)) (fun p => m p.1 * u (φ p.1)) (fun p => u (φ p.1) ^ A')
          (fun p => Sum.elim (ans p.1) (q p.1)) (fun p => Lst p.1 (lab (φ p.1) p.2.2))
          fun p => ∑ i, σ p.1 p.2.1 p.2.2 i + ∑ x, χ p.1 p.2.2 x • π p.1 p.2.1 x := by
  obtain ⟨κ, P, hκ, set, hset, G, hdeg, hG⟩ := exists_shift_fin (a := 2 * ρ * (c + 1) + 1) (Nat.succ_pos _)
  refine ⟨P, fun j hj D A L₀ => ?_⟩
  obtain ⟨k, b, ν, hk, hscale⟩ := exists_rowScale ρ c P hκ
  obtain ⟨A₁, D', t₀, hsplit⟩ := hj (2 * k * (A + ρ)) (L₀ * ν) D
  obtain ⟨u₀, hu₀⟩ := PTime.exists_root.{u} hk (t₀ + L₀ + 2)
  refine ⟨D', A₁ + (1 + (ρ + (P + (1 + A₁) * P))), u₀, fun α e u Row _ _ hu hRow size => ?_⟩
  obtain ⟨t, ht, root⟩ := hu₀ hu fun a => (size a).1
  have h (a) := hscale (t a) (u a) (by have := (root a).1; omega) (root a).2.1 (root a).2.2
  have hν := ht.powConst ν
  obtain ⟨cell, lab, hcell, hlab, spec⟩ := exists_cells hset hRow (ht.powConst b) hν fun a =>
    ⟨pow_pos (h a).pos b, (h a).cells, (size a).2.trans (h a).rows⟩
  obtain ⟨H, hH, hash⟩ := exists_hash (Δ := ν) (.fin hν) ht fun a => ⟨(h a).pos, by simp⟩
  refine ⟨_, hν, fun a => ⟨(h a).labels_pow, (h a).labels⟩, lab, hlab, ?_⟩
  intro α' e' φ hφ At Col Cl Tb Ans _ _ _ _ _ _ _ _ _ _ _ _ m Win cl Lst Fib ans σ hAt hCol hCl hTb hA hm bd hcl hLst
    hFib good hσ
  have input (a) := rows_input_le (h (φ a)).pos (root _).2.2 (good a).2.2.2.1 (size _).2
  have : ∀ a, NeZero (t a) := fun a => ⟨(h a).pos.ne'⟩
  have hW : USharing L₀ ν e' Win cl Lst Fib fun a => H (φ a) :=
    ⟨hAt, hCol, hCl, .fin (hν.pull φ hφ), hcl, hLst, hFib, hH.pull φ hφ, fun a => (good a).2.2.2.2.2.1,
      fun a => (good a).2.2.2.2.2.2.1, fun a => (good a).2.2.2.2.2.2.2,
      fun a => by simpa using lt_of_lt_of_le (by have := (root (φ a)).1; omega) (h _).le_labels,
      fun a s s' ne => by simpa [Set.ncard_eq_toFinset_card'] using (hash _ s s' ne).le⟩
  have ht' := ht.pull φ hφ
  obtain ⟨New, _, _, q, hask, π, fib, χ, hfib, hχ, hπ, hrow⟩ := hW.exists_rows hsplit hTb hA (by ptime) (by ptime) ht'
    hm (bd.mono fun a => Nat.mul_le_mul_left _ (h _).le)
    (fun a => ⟨by have := (root (φ a)).1; omega, by simp, (good a).2.1, (good a).2.2.1.trans (input a).1,
      (Fintype.card_prod _ _).trans_le (input a).2, (good a).2.2.2.2.1⟩) (fun _ => (h _).pos)
    (hcell.pull φ hφ) (hlab.pull φ hφ) (fun _ => spec _) hdeg hG ((hu.pull φ hφ).powConst 4)
    (fun a => by simpa only [Fintype.card_fin] using (h _).pieces_le (good a).1)
    (hσ.mono le_rfl (fun _ => le_rfl) (fun _ => (input _).1) fun _ => le_rfl)
  simp only [Fintype.card_fin, Fintype.card_prod] at hask hπ hrow
  exact ⟨New, _, _, q, (hask.mono le_rfl (fun _ => Nat.mul_le_mul_left _ (h _).le)
      (fun _ => (h _).question_size_le _) fun a => (h _).questions_le (good a).1 _).mono_level
      (fun a => Nat.mul_pos (good a).2.1 (h _).one_le) (fun _ => Nat.one_le_pow _ _ (h _).one_le) j.le_succ,
    π, fib, χ, hfib, hχ,
    hπ.mono le_rfl (fun _ => (h _).fanIn_le _) (fun _ => (h _).piece_size_le (size _).2 _) fun _ => le_rfl,
    hrow.mono le_rfl (fun _ => (h _).fanIn_le _) (fun p => (h _).row_size_le
      ((Nat.le_mul_of_pos_right _ Fintype.card_pos).trans (good p.1).1) (size _).2 _) fun _ => le_rfl⟩

end Pke.UNormalForm
