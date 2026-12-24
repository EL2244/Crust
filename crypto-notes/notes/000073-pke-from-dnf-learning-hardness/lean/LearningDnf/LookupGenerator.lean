import LearningDnf.Background.Basic

/-! # Lookup generators -/

noncomputable section
namespace LearningDnf
open Pke Filter

/-- A lookup generator at level L is a random pair of a key, which consists of pointers, and a table, with any joint
distribution. The output at an address is a sum of products of lookups, and the outputs look uniform given the table. -/
structure LookupGenerator (Address Product Factor Pointer : Type) [Fintype Address] [Fintype Product] [Fintype Factor]
    [Fintype Pointer] (L : ℕ) : Type 1 where
  Ω : Coins
  pointer : Ω → Product → Factor → Pointer
  table : Ω → Address → Product → Factor → Pointer → F2
  random : PseudorandomGiven (2 ^ L) (1 / 2 ^ L) table fun ω a => ∑ i, ∏ k, table ω a i k (pointer ω i k)

/-- There is a lookup generator at level L with 2^A outputs, each a sum of 2^b products of K lookups at pointers of b
bits. -/
def HasLookupGenerator (A K b L : ℕ) : Prop := Nonempty (LookupGenerator (V A) (V b) (Fin K) (V b) L)

/-- For all large b there is a lookup generator of order b at level b^γ. -/
def LookupGenerators (γ : ℝ) : Prop := ∀ᶠ b : ℕ in atTop, HasLookupGenerator ⌊(b : ℝ) ^ γ⌋₊ b b ⌊(b : ℝ) ^ γ⌋₊

private def withUnused {X Y : Type} [Fintype X] [Fintype Y] (h : Fintype.card X ≤ Fintype.card Y) :
    Y ≃ X ⊕ Fin (Fintype.card Y - Fintype.card X) := Fintype.equivOfCardEq (by simp; omega)

private theorem card_strings_le {a b : ℕ} (h : a ≤ b) : Fintype.card (V a) ≤ Fintype.card (V b) := by
  simpa using Nat.pow_le_pow_right two_pos h

/-- We may drop addresses, and add products, factors and pointers that are not used. -/
theorem LookupGenerator.resize {A P F Q A' P' F' Q' : Type} [Fintype A] [Fintype P] [Fintype F] [Fintype Q] [Fintype A']
    [Fintype P'] [Fintype F'] [Fintype Q'] [Nonempty F'] [Nonempty Q'] {L L' : ℕ} (G : LookupGenerator A P F Q L)
    (addresses : Fintype.card A' ≤ Fintype.card A) (products : Fintype.card P ≤ Fintype.card P')
    (factors : Fintype.card F ≤ Fintype.card F') (pointers : Fintype.card Q ≤ Fintype.card Q') (level : L' ≤ L) :
    Nonempty (LookupGenerator A' P' F' Q' L') := by
  obtain ⟨address⟩ := Function.Embedding.nonempty_of_card_le addresses
  let eP := withUnused products
  let eF := withUnused factors
  let eQ := withUnused pointers
  -- An unused product is 0, and an unused factor is 1.
  let grow (S : A → P → F → Q → F2) (a : A') (i : P') (k : F') (q : Q') : F2 :=
    (eP i).elim (fun i => (eF k).elim (fun k => (eQ q).elim (S (address a) i k) fun _ => 0) fun _ => 1) fun _ => 0
  let pointer (ω : G.Ω) (i : P') (k : F') : Q' :=
    (eP i).elim (fun i => (eF k).elim (fun k => eQ.symm (.inl (G.pointer ω i k))) fun _ => Classical.arbitrary _)
      fun _ => Classical.arbitrary _
  have copies : IsProj grow := .pi fun a => .pi fun i => .pi fun k => .pi fun q => by
    cases eP i <;> cases eF k <;> cases eQ q <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  have same (ω a) : ∑ i, ∏ k, grow (G.table ω) a i k (pointer ω i k) =
      ∑ i, ∏ k, G.table ω (address a) i k (G.pointer ω i k) := by
    rw [← eP.symm.sum_comp, Fintype.sum_sum_type, Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin _))), add_zero]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← eF.symm.prod_comp, Fintype.prod_sum_type]
      simp [grow, pointer]
    · intro i _
      simp [grow, Fintype.card_ne_zero]
  have smaller : 2 ^ L' ≤ 2 ^ L := Nat.pow_le_pow_right two_pos level
  have random := (Indist.map_proj G.random (f := fun x => (grow x.1, fun a => x.2 (address a)))
    ((copies.comp IsProj.id.fst).prodMk (by fun_prop))).mono smaller
      (one_div_le_one_div_of_le (a := (2 : ℝ) ^ L') (by positivity) (by exact_mod_cast smaller))
  refine ⟨G.Ω, pointer, fun ω => grow (G.table ω), ?_⟩
  simp only [PseudorandomGiven, same]
  rwa [← law_comp_snd (fun _ : G.Ω => law_restrict (Ω := F2) address.injective)]

theorem HasLookupGenerator.mono {A K b L A' K' b' L' : ℕ} (h : HasLookupGenerator A K b L) (pos : 0 < K') (hA : A' ≤ A)
    (hK : K ≤ K') (hb : b ≤ b') (hL : L' ≤ L) : HasLookupGenerator A' K' b' L' :=
  have : Nonempty (Fin K') := ⟨⟨0, pos⟩⟩
  h.elim fun G => G.resize (card_strings_le hA) (card_strings_le hb) (by simpa using hK) (card_strings_le hb) hL

end LearningDnf
