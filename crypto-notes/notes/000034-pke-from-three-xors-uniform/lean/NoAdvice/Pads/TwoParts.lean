import NoAdvice.Pads.Chart
import NoAdvice.Objects.Notions
import ThreeXors.AnyPredicate.NoisyParities.CoordinatesAndErrorCounts

/-! # Generators in two parts

Every assumption reaches the pads through a pseudorandom table that is, up to rare errors, the sum of two parts: a sum
of blind products, and a matrix of low rank. Whoever draws the key can compute both parts. Laid out on the cube, such a
table is an array of two sums of products with moving windows, plus sparse errors. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Pke Pke.Keys Unif Finset

/-- Two entries have the same address and differ only in block l. -/
def OffBlock {X Pl : Type} {f : ℕ} (l : Pl) (p p' : X × (Pl → V f)) : Prop := p.1 = p'.1 ∧ ∀ l' ≠ l, p.2 l' = p'.2 l'

/-- Every subcube in the directions G holds at most N ones. -/
def Sparse {Row : Type} {n : ℕ} (G : Finset (Fin n)) (N : ℕ) (T : Row × V n → F2) : Prop :=
  ∀ r (x : V n), #{y : V n | (∀ c ∉ G, y c = x c) ∧ T (r, y) = 1} ≤ N

variable {α : Type} [HasInput α] {e : α → Unif.Tree} {Pl : Type} [Coded Pl] [Fintype Pl] {n N f A₁ A₁' A₂ A₂' z : α → ℕ}

/-- A generator in two parts. An entry of the table F has an address of N bits and a block of f bits for each player.
Tables with independent secrets and a common index are pseudorandom together. Except with probability 2^-z, an entry is
the sum of the 2^A₁ blind products in B and of 2^A₂ terms E C, where E ignores the secret and C the address. -/
def TwoParts (e : α → Unif.Tree) (Pl : Type) [Coded Pl] [Fintype Pl] (N f A₁ A₂ z : α → ℕ) : Prop :=
  ∃ (W S : CoinSpace α) (J : IndexSets α) (F B : ∀ a, W.T a × S.T a → V (N a) × (Pl → V (f a)) → F2)
    (E : ∀ a, W.T a → J.T a → V (N a) × (Pl → V (f a)) → F2) (C : ∀ a, W.T a × S.T a → J.T a → (Pl → V (f a)) → F2),
    Fair e W.T ∧ Fair e S.T ∧ Listed e J.T ∧ (∀ a, Fintype.card (J.T a) ≤ 2 ^ A₂ a) ∧
    PTime (ext e fun a => W.T a × S.T a) (fun p => F p.1 p.2) ∧ PTime (ext e W.T) (fun p => E p.1 p.2) ∧
    PTime (ext e fun a => W.T a × S.T a) (fun p => C p.1 p.2) ∧
    BlindSum (ext e fun a => W.T a × S.T a) (fun _ => OffBlock) (fun p => 2 ^ A₁ p.1) (fun p => B p.1 p.2) ∧
    (∀ O : IndexSets α, Listed e O.T → LooksUniform e
      fun a (ω : W.T a × (O.T a → S.T a)) (p : O.T a × V (N a) × (Pl → V (f a))) => F a (ω.1, ω.2 p.1) p.2) ∧
    ∀ a w x, ((unif (S.T a)).pr fun σ => F a (w, σ) x ≠ B a (w, σ) x + ∑ j, E a w j x * C a (w, σ) j x.2) ≤ 1 / 2 ^ z a

theorem TwoParts.mono (h : TwoParts e Pl N f A₁ A₂ z) (le₁ : ∀ a, A₁ a ≤ A₁' a) (le₂ : ∀ a, A₂ a ≤ A₂' a) :
    TwoParts e Pl N f A₁' A₂' z :=
  let ⟨W, S, J, F, B, E, C, hW, hS, hJ, few, hF, hE, hC, hB, rest⟩ := h
  ⟨W, S, J, F, B, E, C, hW, hS, hJ, fun a => (few a).trans (Nat.pow_le_pow_right two_pos (le₂ a)), hF, hE, hC,
    hB.mono fun _ => Nat.pow_le_pow_right two_pos (le₁ _), rest⟩

/-- A part of a pseudorandom table is pseudorandom. -/
theorem LooksUniform.entries {Ω X X' : α → Type} [∀ a, Finite (Ω a)] [∀ a, Nonempty (Ω a)] [∀ a, Coded (X a)]
    [∀ a, Finite (X a)] [∀ a, Coded (X' a)] [∀ a, Finite (X' a)] {F : ∀ a, Ω a → X a → F2} (h : LooksUniform e F)
    (ψ : ∀ a, X' a → X a) (hψ : PTime e ψ) (inj : ∀ a, Function.Injective (ψ a)) :
    LooksUniform e fun a ω x => F a ω (ψ a x) :=
  have := hψ.listed
  (Secure.map h fun a T x => T (ψ a x)).congr (fun _ => rfl) fun a => (law_restrict (inj a)).symm

/-- The addresses may be shortened. -/
theorem TwoParts.shorter (h : TwoParts e Pl N f A₁ A₂ z) (hN : LogSize e N) (hn : LogSize e n) (hf : LogSize e f)
    (le : ∀ a, n a ≤ N a) : TwoParts e Pl n f A₁ A₂ z := by
  obtain ⟨W, S, J, F, B, E, C, hW, hS, hJ, few, hF, hE, hC, hB, secure, rare⟩ := h
  obtain ⟨pad, hpad⟩ := hn.cube.exists_embedding hN.cube fun a => by simpa using Nat.pow_le_pow_right two_pos (le a)
  have := hn.cube.prod (hf.cube.piConst Pl)
  refine ⟨W, S, J, fun a k x => F a k (pad a x.1, x.2), fun a k x => B a k (pad a x.1, x.2),
    fun a w j x => E a w j (pad a x.1, x.2), C, hW, hS, hJ, few, by ptime, by ptime, hC, ?_, fun O hO => ?_,
    fun a w _ => rare a w _⟩
  · exact hB.comap (fun p (x : V (n p.1) × _) => (pad p.1 x.1, x.2)) (by ptime)
      fun p _ _ _ h => ⟨congrArg (pad p.1) h.1, h.2⟩
  · exact LooksUniform.entries (secure O hO) (fun a (p : O.T a × V (n a) × _) => (p.1, pad a p.2.1, p.2.2)) (by ptime)
      fun a _ _ eq => by simpa [Prod.ext_iff] using eq

/-- **From a matrix to an array** (Proposition 10.4, with errors allowed). The array U is pseudorandom. It is the sum of
products T₁ that are blind to D, products T₂ that are blind to Z, and errors that are nearly always sparse. -/
theorem TwoParts.array [Nonempty Pl] {Row : α → Type} [∀ a, Coded (Row a)] [∀ a, Fintype (Row a)]
    {P P' G : ∀ a, Finset (Fin (n a))} {D : ∀ a, Pl → V (n a) → Finset (Fin (n a))}
    {Z : ∀ a, Fin 2 → V (n a) → Finset (Fin (n a))} {place : ∀ a, Fin (n a) → Fin (f a)}
    (h : TwoParts e Pl n f A₁ A₂ fun a => #(G a) + 1) (hn : LogSize e n) (hf : PTime e f) (hA : LogSize e A₁)
    (hRow : Listed e Row) (hD : PTime e D) (hZ : PTime e Z) (hplace : PTime e place)
    (fits : ∀ a, Chart.Fits (D a) (Z a) (place a) (P a) (P' a) (G a)) :
    ∃ (Ω : CoinSpace α) (U T₁ T₂ : ∀ a, Ω.T a → Row a × V (n a) → F2), Fair e Ω.T ∧
      PTime (ext e Ω.T) (fun p => U p.1 p.2) ∧
      BlindSum (ext e Ω.T) (fun p => Moving (D p.1)) (fun p => 2 ^ A₁ p.1) (fun p => T₁ p.1 p.2) ∧
      BlindSum (ext e Ω.T) (fun p => Moving (Z p.1)) (fun p => 2 ^ A₂ p.1) (fun p => T₂ p.1 p.2) ∧ LooksUniform e U ∧
      ∀ a N, ((unif (Ω.T a)).pr fun ω => ¬Sparse (G a) N fun p => U a ω p + (T₁ a ω p + T₂ a ω p)) ≤
        Fintype.card (Row a × V (n a)) * (1 / 2 ^ N) := by
  classical
  obtain ⟨W, S, J, F, B, E, C, hW, hS, hJ, few, hF, hE, hC, hB, secure, rare⟩ := h
  have ⟨_, _, _, cube⟩ := hn
  have hO := hRow.prod cube
  let entry (a) (x : V (n a)) : V (n a) × (Pl → V (f a)) := (Chart.address (Z a) x, Chart.block (D a) (place a) x)
  let row (a) (p : Row a × V (n a)) : Row a × V (n a) := (p.1, Chart.row (D a) (Z a) p.2)
  have hentry : PTime e entry := by unfold entry Chart.address Chart.block; ptime
  have hrow : PTime e row := by unfold row Chart.row; ptime
  refine ⟨⟨fun a => W.T a × (Row a × V (n a) → S.T a)⟩, fun a ω p => F a (ω.1, ω.2 (row a p)) (entry a p.2),
    fun a ω p => B a (ω.1, ω.2 (row a p)) (entry a p.2),
    fun a ω p => ∑ j, E a ω.1 j (entry a p.2) * C a (ω.1, ω.2 (row a p)) j (entry a p.2).2, hW.prod (.arrow hO hS),
    ?_, ?_, ?_, ?_, fun a N => ?_⟩ <;> dsimp only
  · clear_value entry row
    ptime
  · refine BlindSum.subst (κ := fun p : Σ a, W.T a × (Row a × V (n a) → S.T a) => S.T p.1) (R := fun _ _ => OffBlock)
      (T := fun p σ => B p.1 (p.2.1, σ))
      (hB.pull (fun q : Σ p : Σ a, W.T a × (Row a × V (n a) → S.T a), S.T p.1 => ⟨q.1.1, q.1.2.1, q.2⟩) (by ptree))
      hA.two_pow.weaken id (fun p x => p.2.2 (row p.1 x)) (fun p x => entry p.1 x.2) (by clear_value entry row; ptime)
      (by clear_value entry row; ptime) fun p l x x' same => ?_
    obtain ⟨address, rows, blocks⟩ := (fits p.1).in_block l same.2
    exact ⟨congrArg _ (Prod.ext same.1 rows), address, blocks⟩
  · refine (BlindSum.sum (n := fun _ => 1 * 1)
      (.mul (.of_blind 0 (by clear_value entry row; ptime) fun q x x' same => ?_)
        (.of_blind 1 (by clear_value entry row; ptime) fun q x x' same => ?_)) hJ.weaken hO.weaken).mono
      fun p => by simpa using few p.1
    · obtain ⟨blocks, address, -⟩ := (fits q.1.1).in_window 0 same.2
      simp only [entry, blocks, address rfl]
    · obtain ⟨blocks, -, rows⟩ := (fits q.1.1).in_window 1 same.2
      simp only [entry, row, blocks, rows rfl, same.1]
  · refine LooksUniform.entries (secure ⟨fun a => Row a × V (n a)⟩ hO) (fun a p => (row a p, entry a p.2))
      (by clear_value entry row; dsimp only; ptime) fun a p p' eq => ?_
    simp only [row, entry, Prod.mk.injEq] at eq
    exact Prod.ext eq.1.1 ((fits a).ext eq.2.1 eq.2.2 eq.1.2)
  -- On a subcube, all points have the same entry and different rows, so their errors are independent.
  let cube (x : V (n a)) : Finset (V (n a)) := {y | ∀ c ∉ G a, y c = x c}
  let Errs (w σ x) : Prop := F a (w, σ) x ≠ B a (w, σ) x + ∑ j, E a w j x * C a (w, σ) j x.2
  refine le_trans (Law.pr_mono _ fun ω dense => ?_) (Law.pr_exists_le_card_mul_const (unif _)
    (E := fun (p : Row a × V (n a)) (ω : W.T a × (Row a × V (n a) → S.T a)) =>
      N < #{y ∈ cube p.2 | Errs ω.1 (ω.2 (row a (p.1, y))) (entry a p.2)})
    fun p => (pr_unif_prod _).trans_le (Law.ex_le_const _ fun w => ?_))
  · simp only [Sparse, not_forall, not_le] at dense
    obtain ⟨r, x, many⟩ := dense
    refine ⟨(r, x), many.trans_le (card_le_card fun y mem => ?_)⟩
    obtain ⟨near, one⟩ := (mem_filter.1 mem).2
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, near⟩, ?_⟩
    rw [← show entry a y = entry a x from Prod.ext_iff.2 ((fits a).in_spare near)]
    exact (by decide : ∀ p q : F2, p + q = 1 → p ≠ q) _ _ one
  · refine le_trans
      (Law.pr_mono _ fun ω many => many.trans_le (card_le_card (Finset.filter_congr_decidable ..).ge))
      (NoisyParity.pd_over (cube p.2) (fun y => row a (p.1, y)) (fun x mem y mem' eq => ?_) (Errs w · (entry a p.2))
        (rare a w _) (NoisyParity.pd_cube (G a) p.2) N)
    obtain ⟨address, blocks⟩ := (fits a).in_spare fun c out =>
      ((mem_filter.1 (mem_coe.1 mem)).2 c out).trans ((mem_filter.1 (mem_coe.1 mem')).2 c out).symm
    exact (fits a).ext address blocks (congrArg Prod.snd eq)

end NoAdvice
