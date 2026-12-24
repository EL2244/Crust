import BeyondAlekhnovich.UniformFactor.ShortNoise
import BeyondAlekhnovich.Garbling.Garble

/-!
# Many copies with the same list (Step 4 of Lemma 12.3)

After garbling, the list is independent of the noise, so it can be used in many samples. We place these one below the
other. Many combinations of one short list then have their columns in a small space, and so they have become thin noise.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity Cryptography Filter Shared

/-- Many samples with the same list, put together by a surjective linear map, are pseudorandom. -/
theorem Hides.stack {κ Z : ℕ → Type} [∀ n, Fintype (κ n)] [PolyCard κ] [∀ n, Fintype (Z n)] [PolyCard Z]
    {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module F2 (V n)] [∀ n, Bits (V n)] [∀ n, Finite (V n)] [hV : PolySpace V]
    {W : ℕ → Type} [∀ n, AddCommGroup (W n)] [∀ n, Module F2 (W n)] [∀ n, Bits (W n)] [∀ n, Finite (W n)] [hW : PolySpace W]
    {lists : ∀ n, Law (κ n → V n)} {noise : ∀ n, Law (V n)} (h : Hides lists noise) (Λ : ∀ n, Z n → V n →ₗ[F2] W n)
    (onto : ∀ n T, ∃ Y : Z n → V n, ∑ z, Λ n z (Y z) = T) :
    LooksUniform fun n => (lists n).bind fun T => ∑ z, (law (combine T) + noise n).map (Λ n z) := by
  have := hV.linear; have := hW.linear
  have many := LooksUniformGiven.triangular_shared (ι := Z) (shared := lists)
    (coins := fun n => (unif (κ n → F2)).prod (noise n)) (out := fun _ T a => combine T a.1 + a.2)
    (LooksUniformGiven.of_eq h fun n => Law.ext' fun _ => rfl)
    (fun n a => (DegLE.sum Finset.univ fun i _ => (DegLE.const (d := 0) (a.1 i)).smul
      (degLE_of_affine (IsAffine.apply (δ := fun _ => V n) i))).add (.const a.2))
    (fun _ _ => 0) (fun _ _ _ => 0) fun _ _ _ _ _ => rfl
  let join (n : ℕ) : (Z n → V n) →ₗ[F2] W n := F2.linearMap (.mk' (fun Y => ∑ z, Λ n z (Y z)) fun _ _ => by
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib])
  have efficient : PolySize fun n (x : (κ n → V n) × (Z n → V n)) => join n x.2 :=
    polySize_of_affine fun n => .linearMap _ IsAffine.id.snd
  refine ((Indistinguishable.of_eq fun n => Law.ext' fun φ => ?_).trans (Indistinguishable.map many efficient)).trans
    (.of_eq fun n => Law.ext' fun φ => ?_)
  · have one (T : κ n → V n) (z : Z n) : (law (combine T) + noise n).map (Λ n z) =
        ((unif (κ n → F2)).prod (noise n)).map fun a => Λ n z (combine T a.1 + a.2) := Law.ext' fun _ => rfl
    simp only [one, sum_law, Law.pi_map, add_zero]
    rfl
  · simp only [Law.ex_map, Law.ex_prod, Law.ex_const]
    exact ex_unif_comp (law_of_surjective (join n).toAddMonoidHom (onto n)) φ

theorem law_combine_eq_uniformCoset {κ V : Type} [Fintype κ] [AddCommGroup V] [Module F2 V] [Finite V] (T : κ → V) :
    law (combine T) = uniformCoset (Submodule.span F2 (Set.range T)) 0 := by
  simp only [← Fintype.range_linearCombination, ← law_eq_uniformCoset, linearCombination_eq_combine, add_zero]

section
variable {I κ U : Type} [Fintype I] [DecidableEq I] [Fintype κ] [AddCommGroup U] [Module F2 U]

variable (I) in
/-- Each entry of the list `A` in each of the places `i`. -/
def spread (A : κ → U) (p : I × κ) (i : I) : U := if p.1 = i then A p.2 else 0

theorem combine_spread (A : κ → U) (H : I × κ → F2) (i : I) : combine (spread I A) H i = combine A fun c => H (i, c) := by
  simp only [combine, spread, Finset.sum_apply, Pi.smul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp

omit [Module F2 U] in
theorem isAffine_spread {X : Type} [Bits X] [Bits U] {A : X → κ → U} (h : IsAffine A) : IsAffine fun x => spread I (A x) := by
  refine IsAffine.pi (f := fun x => spread I (A x)) fun p => IsAffine.pi (f := fun x => spread I (A x) p) fun i => ?_
  by_cases same : p.1 = i
  · simpa only [spread, ite_eq_left same] using (IsAffine.apply (δ := fun _ => U) p.2).comp h
  · simpa only [spread, ite_eq_right same] using IsAffine.const (0 : U)

theorem span_spread (A : κ → U) :
    Submodule.span F2 (Set.range (spread I A)) = tuplesIn I (Submodule.span F2 (Set.range A)) := by
  rw [← Fintype.range_linearCombination, ← Fintype.range_linearCombination, tuplesIn_range]
  apply le_antisymm <;> rintro _ ⟨H, rfl⟩
  · exact ⟨fun i c => H (i, c), funext fun i => (combine_spread A H i).symm⟩
  · exact ⟨fun p => H p.1 p.2, funext (combine_spread A _)⟩

end

variable {I J X X' Z R C κ ζ : Type} [DecidableEq Z] (e : X' ≃ Z × X) {ρ t r ε δ : ℝ}

/-- Putting each member in the block of rows with the number `z`, with zeros in the other blocks. -/
def place (z : Z) : Fam J (X × R) C →ₗ[F2] Fam J (X' × R) C :=
  F2.linearMap <| .mk' (fun T j x c => (if (e x.1).1 = z then 1 else 0) * T j ((e x.1).2, x.2) c)
    fun _ _ => funext₃ fun _ _ _ => mul_add ..

theorem place_apply (z : Z) (T : Fam J (X × R) C) (j : J) (x : X' × R) (c : C) :
    place e z T j x c = (if (e x.1).1 = z then 1 else 0) * T j ((e x.1).2, x.2) c := rfl

theorem ShortSpace.place {ℒ : Submodule F2 (Fam J (X × R) C)} (h : ShortSpace r ℒ) (z : Z) :
    ShortSpace r (ℒ.map (BeyondAlekhnovich.place e z)) := by
  obtain ⟨K, _, L, hr, rfl⟩ := h
  refine ⟨K, inferInstance, fun p k => (if (e p.2).1 = z then 1 else 0) * L (p.1, (e p.2).2) k, hr, ?_⟩
  rw [← LinearMap.range_comp]
  congr 1
  exact LinearMap.ext fun W => funext₃ fun j x c => by
    simp only [LinearMap.comp_apply, place_apply, strips_apply, Finset.mul_sum, mul_assoc]

variable [Fintype Z]

theorem sum_place (Y : Z → I → Fam J (X × R) C) :
    ∑ z, (place e z).compLeft I (Y z) = fun i j x c => Y (e x.1).1 i j ((e x.1).2, x.2) c := by
  funext i j x c
  simp [Finset.sum_apply, LinearMap.compLeft_apply, place_apply]

theorem place_onto (T : I → Fam J (X' × R) C) : ∃ Y : Z → I → Fam J (X × R) C, ∑ z, (place e z).compLeft I (Y z) = T :=
  ⟨fun z i j x c => T i j (e.symm (z, x.1), x.2) c, (sum_place e _).trans (by simp)⟩

variable [Fintype I] [Fintype J] [Fintype X] [Fintype X'] [Fintype R] [Fintype C]

theorem Thin.place {F : Fam J (X × R) C} (h : Thin ε F) (hε : 0 ≤ ε) (z : Z) : Thin ε (BeyondAlekhnovich.place e z F) := by
  obtain ⟨A, B, hA, hB, h⟩ := h
  obtain ⟨_, _, P, Q, rows, hA⟩ := hA.factorization
  obtain ⟨_, _, P', Q', columns, hB⟩ := hB.factorization
  have more : Fintype.card (X × R) ≤ Fintype.card (X' × R) := by
    simp only [Fintype.card_prod, Fintype.card_congr e]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (Fintype.card_pos_iff.2 ⟨z⟩))
  let χ (x : X' × R) : F2 := if (e x.1).1 = z then 1 else 0
  refine ⟨fun x p => χ x * A ((e x.1).2, x.2) p, fun c p => χ p.2 * B c (p.1, (e p.2.1).2, p.2.2), ?_, ?_,
    fun j x c => by rw [place_apply, h, mul_add]⟩
  · exact RankLE.of_factors (fun x k => χ x * P ((e x.1).2, x.2) k) Q
      (rows.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 more) hε)) fun _ _ => by simp only [hA, Finset.mul_sum, mul_assoc]
  · exact RankLE.of_factors P' (fun k p => χ p.2 * Q' k (p.1, (e p.2.1).2, p.2.2)) columns
      fun _ p => by simp only [hB, Finset.mul_sum, mul_left_comm (χ p.2)]

/-- Combinations of one list, placed one below the other, are thin if there are many more of them than the list has
entries. -/
theorem thin_stacked [Fintype κ] (T : κ → I → Fam J (X × R) C) (s : Z → κ → F2) (hδ : 0 ≤ δ)
    (few : (Fintype.card κ : ℝ) ≤ δ * Fintype.card Z) :
    Thin δ (Function.uncurry (∑ z, (place e z).compLeft I (combine T (s z)))) := by
  rw [sum_place]
  refine Thin.of_columns hδ (RankLE.of_factors_along (fun x : X' × R => ((e x.1).2, x.2)) (fun _ => ())
    (fun x k _ => s (e x.1).1 k) (fun k x p => T k p.1.1 p.1.2 x p.2) ?_ fun x p => ?_)
  · simpa [Fintype.card_congr e, mul_assoc] using mul_le_mul_of_nonneg_right few (Nat.cast_nonneg (Fintype.card (X × R)))
  · simp only [Function.uncurry, combine, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem ShortNoise.place {ν : Law (I → Fam J (X × R) C)} (h : ShortNoise ρ t r ε ν) (hε : 0 ≤ ε) (z : Z) :
    ShortNoise ρ t r ε (ν.map ((BeyondAlekhnovich.place e z).compLeft I)) := by
  refine RandomCoset.map h _ ?_
  rintro _ F ⟨thin, 𝒜, ℒ, list, short, rfl⟩
  exact ⟨thin.place e hε z, _, _, list.map (BeyondAlekhnovich.place e z) fun _ _ hε h => h.place e hε z, short.place e z,
    by rw [← tuplesIn_map, Submodule.map_sup]⟩

variable [DecidableEq I] [Fintype κ] [Fintype ζ]

/-- The form of the stacked samples. The garbled list consists of uniform elements, of the short lists `Z` of the gate
pads, and of their long lists `A` of thin families. The first two kinds turn into thin noise. -/
theorem ShortNoise.stack {noise : Law (I → Fam J (X × R) C)} (h : ShortNoise ρ t r ε noise) {wires gates : ℕ}
    {lists : Law (ζ ⊕ I × κ → I → Fam J (X × R) C)}
    (form : ∀ G ∈ lists.support, ∃ short A, (∀ c, Thin ρ (A c)) ∧ G = Sum.elim short (spread I A))
    (hρ : 0 ≤ ρ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (few : (wires + gates * Fintype.card ζ : ℝ) ≤ δ * Fintype.card Z) :
    ShortNoise ρ (Fintype.card Z * (gates * Fintype.card κ * ρ + t)) (Fintype.card Z * r) (δ + Fintype.card Z * ε)
      ((garbledList wires gates lists).bind fun T =>
        ∑ z, (law (combine T) + noise).map ((BeyondAlekhnovich.place e z).compLeft I)) := by
  refine RandomCoset.bind _ fun T hT => ?_
  obtain ⟨T₀, -, hT⟩ := Law.mem_support_bind.1 hT
  obtain ⟨G, hG, rfl⟩ := Law.mem_support_map.1 hT
  choose short A thin eq using fun g => form (G g) (Law.mem_support_pi.1 hG g)
  obtain rfl := funext eq
  let bulk := Sum.elim T₀ (Function.uncurry short)
  have entries : Set.range (Sum.elim T₀ fun p : Fin gates × _ => Sum.elim (short p.1) (spread I (A p.1)) p.2) =
      Set.range bulk ∪ Set.range (spread I (Function.uncurry A)) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨w | ⟨g, z | ⟨i, c⟩⟩, rfl⟩
      exacts [.inl ⟨.inl w, rfl⟩, .inl ⟨.inr (g, z), rfl⟩, .inr ⟨(i, g, c), rfl⟩]
    · rintro _ (⟨w | ⟨g, z⟩, rfl⟩ | ⟨⟨i, g, c⟩, rfl⟩)
      exacts [⟨.inl w, rfl⟩, ⟨.inr (g, .inl z), rfl⟩, ⟨.inr (g, .inr (i, c)), rfl⟩]
  have first : ShortNoise ρ 0 0 δ (∑ z, (law (combine bulk)).map ((BeyondAlekhnovich.place e z).compLeft I)) := by
    refine .of_thin fun F hF => ?_
    simp only [law_map, sum_law, ← law_pi_eq_pi] at hF
    obtain ⟨s, rfl⟩ := mem_support_law.1 hF
    exact thin_stacked e bulk s hδ (by simpa using few)
  have second := ShortNoise.sum Finset.univ fun z =>
    ((ShortNoise.of_list (ThinlySpanned.of_list (A := Function.uncurry A) hρ fun p => thin p.1 p.2)).add h).place e
      (by simpa using hε) z
  rw [law_combine_eq_uniformCoset, entries, Submodule.span_union, span_spread, ← add_zero (0 : I → Fam J (X × R) C),
    ← uniformCoset_add, ← law_combine_eq_uniformCoset, add_assoc]
  simp only [map_add_law _ (law (combine bulk)), Finset.sum_add_distrib]
  simpa only [ShortNoise, zero_add, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] using first.add second

end BeyondAlekhnovich
