import BlockCiphers.SumsOfProducts.NormalForm.ForeheadLemma
import BlockCiphers.SumsOfProducts.NormalForm.RunningTimeBudget
import BlockCiphers.SumsOfProducts.NormalForm.SeenByMostPlayers

/-! Tuples whose entries are sums of gates that most players see split among the players after few questions
(`exists_forehead_gates`). The proof treats each gate as a new coordinate, applies the forehead lemma on the
resulting cube, and substitutes the gates back into the polynomials of constant degree that it gives. -/

open scoped Classical

noncomputable section

namespace Pke.UNormalForm

open Pke.Unif Pke.NormalForm

universe u

/-- A computed polynomial in the coordinates of a cube, in which gates are substituted for the coordinates. -/
theorem UXC.of_poly {α : Type u} {e : α → Unif.Tree} {Ω Ans P I : α → Type} [∀ a, Coded (Ω a)] [∀ a, Coded (Ans a)]
    [∀ a, Finite (Ans a)] [∀ a, Coded (P a)] [∀ a, Fintype (P a)] [∀ a, Coded (I a)] [∀ a, Fintype (I a)]
    {D j k : ℕ} {m s s' : α → ℕ} {ans : ∀ a, Ans a → Ω a → F2} {U : ∀ a, Submodule F2 (Ω a → F2)}
    {f : ∀ a, (P a → F2) → F2} {g : ∀ a, Ω a → F2} (c : ∀ a, P a → Ω a → F2) (ρ : ∀ a, I a → P a)
    (hP : Listed e P) (hI : Listed e I) (hρ : PTime (ext e I) fun p => ρ p.1 p.2) (hs : ∀ a, 1 ≤ s a)
    (hc : UGate D j (ext e I) (fun p => m p.1) (fun p => s p.1) (fun p => ans p.1) (fun p => U p.1)
      fun p => c p.1 (ρ p.1 p.2))
    (hf : PEval e f) (mem : ∀ a, f a ∈ NormalForm.Poly k (Submodule.span F2 (Set.range fun i (z : P a → F2) => z (ρ a i))))
    (hs' : ∀ a, (Fintype.card (I a) + 1) ^ k * s a ≤ s' a) (hg : ∀ a x, g a x = f a fun y => c a y x) :
    UXC D (j + 1) e (fun a => k * m a) s' ans U g := by
  have hM := hI.card_le_const k
  have card (a) : Fintype.card {S : Finset (I a) // S.card ≤ k} ≤ (Fintype.card (I a) + 1) ^ k :=
    card_le_pow_of_injOn Subtype.val Subtype.val_injective.injOn (fun _ _ => Finset.subset_univ _) fun S _ => S.2
  obtain ⟨y, hy, eq⟩ := PEval.exists_coords (v := fun a (S : {S : Finset (I a) // S.card ≤ k}) =>
      ∏ i ∈ S.1, fun z : P a → F2 => z (ρ a i)) (Tests.deg_const hP k) hM
    (by simp only [PEval, Finset.prod_apply]; ptime) hf
    (fun a S => ((DegLE.prod S.1 fun i _ => .apply (ρ a i)).mono (by simpa using S.2)).congr
      fun _ => Finset.prod_apply ..)
    fun a => (poly_span_range ..).le (mem a)
  have gate : UGate D j (ext e fun a => {S : Finset (I a) // S.card ≤ k}) (fun p => k * m p.1) (fun p => s p.1)
      (fun p => ans p.1) (fun p => U p.1) fun p => ∏ i : p.2.1, c p.1 (ρ p.1 i) :=
    .prod_univ (by ptime) (fun p => by simpa using p.2.2) hc⟪fun p => ⟨p.1.1, p.2.1⟩⟫
  refine ((UXC.sum_univ (f := fun a S => y a S • ∏ i : S.1, c a (ρ a i)) hM
    (UXC.smul hy.unlam (.of_gate (fun p => hs p.1) gate))).mono le_rfl (fun _ => le_rfl)
    (fun a => (Nat.mul_le_mul_right _ (card a)).trans (hs' a)) fun _ => le_rfl).congr
    fun a => funext fun x => ?_
  simp only [hg, eq a, Finset.sum_apply, Pi.smul_apply, Finset.prod_apply]
  exact Finset.sum_congr rfl fun S _ => congrArg _ (Finset.prod_coe_sort S.1 fun i => c a (ρ a i) x).symm

/-- The forehead lemma in the case where gates play the role of atoms. -/
theorem exists_forehead_gates (A d : ℕ) : ∃ c A' t₀ : ℕ, ∀ (D j : ℕ) ⦃α : Type u⦄ (e : α → Unif.Tree)
    (Ω X W ι Ans : α → Type) [∀ a, Coded (Ω a)] [∀ a, Coded (X a)] [∀ a, Fintype (X a)] [∀ a, Coded (W a)]
    [∀ a, Fintype (W a)] [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)] [∀ a, Coded (Ans a)] [∀ a, Finite (Ans a)]
    (t lam m : α → ℕ) (ans : ∀ a, Ans a → Ω a → F2) (V : ∀ a, Submodule F2 (Ω a → F2))
    (U : ∀ a, X a → Submodule F2 (Ω a → F2)) (Γ : ∀ a, W a → ι a → Ω a → F2),
    Listed e X → Listed e W → Listed e ι → PTime e t → PTime e lam → (Budget e fun a => lam a * t a) →
    (∀ a, t₀ ≤ t a ∧ t a ≤ Fintype.card (X a) ∧ 1 ≤ lam a ∧ lam a ≤ t a ^ A ∧ Fintype.card (W a) ≤ t a ^ A ∧
      Fintype.card (ι a) ≤ lam a) →
    USeenByMost D j d (ext e fun a => W a × ι a) (fun p => m p.1) (fun p => t p.1 ^ A) (fun p => ans p.1)
      (fun p => V p.1) (fun p => U p.1) (fun p => Γ p.1 p.2.1 p.2.2) →
    ∃ (Ψ : ∀ a, Fin (lam a * t a) → Ω a → F2) (Y : ∀ a, W a → X a → Fin (lam a * t a) → Ω a → F2),
      UXC D (j + 1) (ext e fun a => Fin (lam a * t a)) (fun p => c * m p.1) (fun p => t p.1 ^ A')
        (fun p => ans p.1) (fun p => V p.1) (fun p => Ψ p.1 p.2) ∧
      UXC D (j + 1) (ext e fun a => W a × X a × Fin (lam a * t a)) (fun p => c * m p.1) (fun p => t p.1 ^ A')
        (fun p => ans p.1) (fun p => U p.1 p.2.2.1) (fun p => Y p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      USplits (ext e W) (fun p => Ψ p.1) (fun p => Γ p.1 p.2) fun p => Y p.1 p.2 := by
  classical
  obtain ⟨k, t₀, h⟩ := exists_forehead.{u} A d 1
  obtain ⟨t₁, ht₁⟩ := Filter.eventually_atTop.1 (eventually_mul_pow_le_two_pow_div 1 (3 * A) one_pos)
  refine ⟨k, (3 * A + 1) * k + A, t₀ + t₁ + 2, fun D j α e Ω X W ι Ans _ _ _ _ _ _ _ _ _ t lam m ans V U Γ hX hW hι
    ht hlam bd hle ⟨G, _, _, c, miss, hG, hmiss, hΓ, hV, hU⟩ => ?_⟩
  -- the pool collecting every gate that appears in the words
  let P (a : α) : Type := Σ x : W a × ι a, G ⟨a, x⟩
  have hP : Listed e P := by unfold P; ptime
  have hPt (a : α) : Fintype.card (P a) ≤ t a ^ (3 * A) := by
    obtain ⟨-, -, -, h₁, h₂, h₃⟩ := hle a
    calc _ = ∑ x, Fintype.card (G ⟨a, x⟩) := Fintype.card_sigma
      _ ≤ Fintype.card (W a) * Fintype.card (ι a) * t a ^ A := Fintype.card_prod (W a) (ι a) ▸
        Finset.sum_le_card_nsmul Finset.univ _ _ fun x _ => (hΓ ⟨a, x⟩).1
      _ ≤ t a ^ A * t a ^ A * t a ^ A := by gcongr; exact h₃.trans h₁
      _ = _ := by ring
  have hP₂ (a : α) : Fintype.card (P a) ≤ 2 ^ (lam a * t a) :=
    calc _ ≤ t a ^ (3 * A) := hPt a
      _ ≤ 1 * (t a + 1) ^ (3 * A) := by rw [one_mul]; gcongr; omega
      _ ≤ 2 ^ (t a / 1) := ht₁ _ (by have := (hle a).1; omega)
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by simpa using Nat.le_mul_of_pos_left _ (hle a).2.2.1)
  have hs (a : α) : 1 ≤ t a ^ A := (hle a).2.2.1.trans (hle a).2.2.2.1
  have hcount (a : α) {n : ℕ} (hn : n ≤ t a ^ (3 * A)) : (n + 1) ^ k * t a ^ A ≤ t a ^ ((3 * A + 1) * k + A) := by
    rw [pow_add, pow_mul (t a) (3 * A + 1)]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
      (hn.trans_lt (Nat.pow_lt_pow_succ (by have := (hle a).1; omega))) k)
  -- on the cube of the pool, player `x` holds the coordinate of each gate not missed by `x`
  let Q (a : α) (x : X a) : Type := {g : P a // x ∉ miss ⟨a, g.1⟩ g.2}
  have hQ : Listed (ext e X) fun p => Q p.1 p.2 := by unfold Q; ptime
  obtain ⟨Ψ, Y, hΨ, hY, mem, split⟩ := h e P X W ι t lam
    (fun a x => Submodule.span F2 (Set.range fun (g : Q a x) (z : P a → F2) => z g.1))
    (fun a => Submodule.span F2 (Set.range fun (g : P a) (z : P a → F2) => z g))
    (fun a ω i => ∑ g : G ⟨a, ω, i⟩, fun z => z ⟨(ω, i), g⟩) hP hX hW hι ht hlam (bd.add_two_pow hP₂)
    (USpan.span hQ (by unfold PEval Q; ptime)) (USpan.span hP (by unfold PEval; ptime))
    (by simp only [PEval, Finset.sum_apply]; ptime) fun a => by
      obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩ := hle a
      refine ⟨by omega, h₁, h₂, h₃, h₄, h₅,
        fun x => Submodule.span_mono (Set.range_comp_subset_range Subtype.val fun (g : P a) (z : P a → F2) => z g),
        Submodule.span_le.2 (Set.range_subset_iff.2 DegLE.apply), fun ω i => sum_mem fun g _ => mem_shared ?_⟩
      refine le_trans (Set.ncard_le_ncard (t := ↑(miss ⟨a, ω, i⟩ g)) fun x hx => by_contra fun hx' => hx ?_) ?_
      · exact Submodule.subset_span ⟨⟨⟨(ω, i), g⟩, hx'⟩, rfl⟩
      · exact (Set.ncard_coe_finset _).trans_le ((hΓ _).2.2 g)
  -- substitute the gates for the coordinates
  let c' (a : α) (g : P a) : Ω a → F2 := c ⟨a, g.1⟩ g.2
  refine ⟨fun a i x => Ψ a i fun g => c' a g x, fun a ω v i x => Y a ω v i fun g => c' a g x, ?_, ?_, ?_⟩
  · exact .of_poly (fun p => c' p.1) (fun _ g => g) (by ptime) (by ptime) (by ptime)
      (fun p => hs p.1) hV⟪fun p => ⟨⟨p.1.1, p.2.1⟩, p.2.2⟩⟫ hΨ (fun p => (mem p.1).1 p.2) (fun p => hcount _ (hPt _))
      fun _ _ => rfl
  · exact .of_poly (fun p => c' p.1) (fun p (g : Q p.1 p.2.2.1) => g.1) (by ptime)
      hQ⟪fun p => ⟨p.1, p.2.2.1⟩⟫ (by unfold Q; ptime) (fun p => hs p.1)
      hU⟪fun p => ⟨⟨⟨p.1.1, p.2.1.1⟩, p.2.1.2, p.1.2.2.1⟩, p.2.2⟩⟫ hY (fun p => (mem p.1).2 _ _ _)
      (fun p => hcount _ ((Fintype.card_subtype_le _).trans (hPt _))) fun _ _ => rfl
  · convert split.comp fun p x g => c' p.1 g x using 4 with p i x
    exact (congrFun (hΓ ⟨p.1, p.2, i⟩).2.1 x).trans (by rw [Finset.sum_apply, Finset.sum_apply])

end Pke.UNormalForm
