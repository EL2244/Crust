import ThreeXors.ThinTables.Tables.SumsOfBlindSpaces

/-! # Sampling a thin table from a short string

Lemma 13.14. A sum of few spaces Bl(W) with large windows is the image of a short string under a linear map, and each
entry of the table is a sum of one bit per window (`Spanned.exists_sampler`). Independent uniform elements of several
such spaces are sampled from disjoint pieces of one uniform string (`exists_sampler_pi`). -/

open scoped Classical

noncomputable section

namespace Pke.Keys

variable {X : Type} {S : Sub X} {c c' d : ℕ}

section Places
variable {ι : Type} [Fintype ι] {W : ι → Finset X} {r : ℕ} (e : (Σ i, {a // a ∉ W i} → F2) ≃ Fin r)
include e

/-- The sampler. The string has one bit for each window and each assignment to the coordinates outside it, numbered by
e. The entry at x is the sum, over the windows, of the bit that x selects, and every table of the space arises in this
way. -/
theorem exists_sampler_of_equiv (hS : S = ⨆ i, Bl (W i)) : ∃ f : V r →ₗ[F2] S, Function.Surjective f ∧
    ∀ b x, (f b : Table X) x = ∑ i, b (e ⟨i, fun a => x a⟩) := by
  classical
  subst hS
  let place (x : X → F2) (i : ι) := e ⟨i, fun a => x a⟩
  let T : V _ →ₗ[F2] Table X := .pi fun x => ∑ i, .proj (place x i)
  have value (b x) : T b x = ∑ i, b (place x i) := by simp [T]
  -- The summand for a window reads only the coordinates outside it, so it is blind to the window.
  have mem (b) : T b ∈ ⨆ i, Bl (W i) := by
    rw [show T b = ∑ i, fun x => b (place x i) from funext fun x => by rw [value, Finset.sum_apply]]
    exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i fun x x' h =>
      congrArg (fun y => b (e ⟨i, y⟩)) (funext fun a => h a a.2)
  -- A table that is blind to one window is obtained by listing its values in the bits of that window.
  have onto : ⨆ i, Bl (W i) ≤ T.range := iSup_le fun i f hf => by
    refine ⟨fun k => if (e.symm k).1 = i then f fun a => if h : a ∉ W (e.symm k).1 then (e.symm k).2 ⟨a, h⟩ else 0
      else 0, funext fun x => ?_⟩
    rw [value, Finset.sum_eq_single i (fun j _ hj => by simp [place, hj]) (by simp)]
    simp only [place]
    rw [e.symm_apply_apply, ite_eq_left rfl]
    exact hf _ _ fun a ha => dite_eq_left ha
  exact ⟨T.codRestrict _ mem, fun f => (onto f.2).imp fun b hb => Subtype.ext hb, value⟩

/-- With at most 2^c windows of at least d coordinates each, the string has at most 2^(n + c − d) bits, where n is the
number of coordinates. -/
theorem places_mul_le [Fintype X] (card : Fintype.card ι ≤ 2 ^ c) (large : ∀ i, d ≤ (W i).card) :
    r * 2 ^ d ≤ 2 ^ (c + Fintype.card X) := by
  classical
  rw [← Fintype.card_fin r, ← Fintype.card_congr e, Fintype.card_sigma, Finset.sum_mul, pow_add]
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_).trans (Nat.mul_le_mul_right _ card)
  have := large i
  have := (W i).card_le_univ
  rw [Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl, Fintype.card_coe, ← pow_add]
  exact Nat.pow_le_pow_right two_pos (by omega)

end Places

/-- Lemma 13.14: a sum of at most 2^c spaces with windows of size at least d is the image of a linear map on at most
2^(n + c − d) bits, and each entry costs 2^c gates. -/
theorem Spanned.exists_sampler [Fintype X] (h : Spanned S c (d ≤ ·.card)) :
    ∃ (r : ℕ) (f : V r →ₗ[F2] S), r * 2 ^ d ≤ 2 ^ (c + Fintype.card X) ∧ Function.Surjective f ∧
      ∀ x, HasCirc (fun b => (f b : Table X) x) (2 ^ c) := by
  classical
  obtain ⟨ι, _, W, card, large, eq⟩ := h
  let e := Fintype.equivFin (Σ i, {a // a ∉ W i} → F2)
  obtain ⟨f, onto, value⟩ := exists_sampler_of_equiv e eq
  refine ⟨_, f, places_mul_le e card large, onto, fun x => ?_⟩
  have := HasCirc.sum Finset.univ fun i _ => (IsProj.apply (δ := fun _ => F2) (e ⟨i, fun a => x a⟩)).hasCirc (s := 0)
  exact (this.congr fun b => value b x).mono (by simpa using card)

/-- Samplers that read disjoint pieces of one uniform string give independent uniform elements of their spaces. -/
theorem law_sampler_pi [Finite X] {J : Type} [Finite J] {S : J → Sub X} {r : J → ℕ} {f : ∀ j, V (r j) →ₗ[F2] S j}
    (onto : ∀ j, Function.Surjective (f j)) {n : ℕ} (e : (∀ j, V (r j)) ≃ V n) :
    law (fun b j => f j (e.symm b j)) = unif _ :=
  (law_equiv e.symm fun b j => f j (b j)).trans
    (law_pi_unif fun j => law_of_surjective (f j).toAddMonoidHom (onto j))

/-- A bound on the length of each piece bounds the length of the whole string. -/
theorem len_pi_mul_le {J : Type} [Fintype J] {r : J → ℕ} {k n : ℕ} (short : ∀ j, r j * k ≤ n) :
    len (∀ j, V (r j)) * k ≤ Fintype.card J * n := by
  rw [len_pi, Finset.sum_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun j _ => by simpa using short j

/-- Lemma 13.14 for several spaces at once: one short string gives independent uniform elements of all of them, and each
entry costs 2^c gates. -/
theorem exists_sampler_pi [Fintype X] {J : Type} [Fintype J] {S : J → Sub X} (h : ∀ j, Spanned (S j) c (d ≤ ·.card)) :
    ∃ (r : ℕ) (f : V r → ∀ j, S j), r * 2 ^ d ≤ Fintype.card J * 2 ^ (c + Fintype.card X) ∧ law f = unif _ ∧
      ∀ j x, HasCirc (fun b => (f b j : Table X) x) (2 ^ c) := by
  choose r f short onto circ using fun j => (h j).exists_sampler
  obtain ⟨e, he⟩ := exists_isRenaming (∀ j, V (r j))
  exact ⟨_, fun b j => f j (e.symm b j), len_pi_mul_le short, law_sampler_pi onto e,
    fun j x => (circ j x).comp_proj ((IsProj.apply j).comp he.proj_symm)⟩

end Pke.Keys
