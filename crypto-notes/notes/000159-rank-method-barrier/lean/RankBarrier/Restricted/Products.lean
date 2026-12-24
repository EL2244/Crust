import RankBarrier.Circuits.Tuples
import RankBarrier.Restricted.Words
import RankBarrier.Tools.RankRatio

/-!
# One product of tuples of non-commutative forms (Proposition 7.2)

The variables `x` cannot be exchanged. Instead, the point at which a word `xᵢ u xⱼ` is cut into two factors slides from one
end of the word to the other, so that `u` passes from the right factor to the left one. The auxiliary variables `y` can still
be exchanged. Together these moves write each part of the splitting in two orders, with a monomial `μ` in `y` on the left
and on the right: `A(μ xᵢ) B(ν u xⱼ) = A'(ν xᵢ u) B'(μ xⱼ)`.
-/

noncomputable section

namespace RankBarrier

open AddMonoidAlgebra
open MvPolynomial (monomialsOfDegree)

/-- A tuple of non-commutative polynomials in `n` variables, indexed by monomials in `m` auxiliary variables. -/
abbrev WordTuple (F : Type) [Field F] (m n : ℕ) := Tuple m (NCPolynomial (Fin n) F)

/-- The products `PQ` with `P ∈ E'_l`, `Q ∈ E'_(e - l)` and `0 < l < e`. -/
def wordProducts (F : Type) [Field F] (m n e : ℕ) : Set (WordTuple F m n) :=
  {f | ∃ l ∈ Finset.Ioo 0 e, ∃ P ∈ tuples m 2 (wordSpace F n l), ∃ Q ∈ tuples m 2 (wordSpace F n (e - l)), P * Q = f}

variable {F : Type} [Field F] {m n e k p q r : ℕ} {μ ν : Fin m →₀ ℕ}

local notation "𝕄" => Matrix (Fin p) (Fin q) F
local notation "E'" l:max => tuples m 2 (wordSpace F n l)
local notation "Y₂" => monomialsOfDegree (Fin m) 2

theorem zero_mem_wordProducts (he : 2 ≤ e) : 0 ∈ wordProducts F m n e :=
  ⟨1, Finset.mem_Ioo.2 ⟨Nat.one_pos, he⟩, 0, zero_mem _, 0, zero_mem _, mul_zero _⟩

theorem isCone_wordProducts : IsCone F (wordProducts F m n e) := by
  rintro c _ ⟨l, hl, P, hP, Q, hQ, rfl⟩
  exact ⟨l, hl, c • P, Submodule.smul_mem _ c hP, Q, hQ, smul_mul_assoc c P Q⟩

theorem wordProducts_subset : wordProducts F m n e ⊆ tuples m 4 (wordSpace F n e) := by
  rintro _ ⟨l, hl, P, hP, Q, hQ, rfl⟩
  refine mul_mem_tuples (k := 2) (l := 2) hP hQ fun _ hf _ hg => ?_
  simpa only [Nat.add_sub_cancel' (Finset.mem_Ioo.1 hl).2.le] using mul_mem_wordSpace hf hg

variable (F) in
/-- The monomial `μ` in `y` times the word `u`. -/
private def term (μ : Fin m →₀ ℕ) (u : List (Fin n)) : WordTuple F m n := single μ (word u)

private theorem term_mul_term (u v : List (Fin n)) : term F μ u * term F ν v = term F (μ + ν) (u ++ v) := by
  rw [term, term, term, single_mul_single, word_append]

private theorem term_mem {u : List (Fin n)} (hμ : μ ∈ Y₂) (hu : u.length = e) : term F μ u ∈ E' e :=
  single_mem_tuples hμ (word_mem_wordSpace hu)

/-- Multiplication by `xᵢ` on the right. -/
private def append (i : Fin n) : WordTuple F m n →ₗ[F] WordTuple F m n := .mulRight F (term F 0 [i])

private theorem append_term (i : Fin n) (u : List (Fin n)) : append i (term F μ u) = term F μ (u ++ [i]) := by
  rw [append, LinearMap.mulRight_apply, term_mul_term, add_zero]

/-- A splitting of `Ψ(PQ)` for words of length `k + 2` that are cut after `l + 1` letters. -/
private abbrev CutSplitting (r k : ℕ) (Ψ : WordTuple F m n → 𝕄) (l : Fin (k + 1)) :=
  Splitting r (E' (l + 1)) (E' (k + 1 - l)) fun P Q => Ψ (P * Q)

variable [Infinite F]

/-- Split `Ψ` at each cut in turn. -/
private theorem exists_cutSplittings {Ψ : WordTuple F m n →ₗ[F] 𝕄} (low : ∀ f ∈ wordProducts F m n (k + 2), (Ψ f).rank ≤ r)
    (cuts : Finset (Fin (k + 1))) :
    ∃ Z : 𝕄 →ₗ[F] 𝕄, IsCompression (cuts.card * (2 * r)) Z ∧ ∀ l ∈ cuts, Nonempty (CutSplitting r k (Z ∘ₗ Ψ) l) := by
  induction cuts using Finset.induction_on with
  | empty => exact ⟨_, IsCompression.id.mono (Nat.zero_le _), fun _ h => absurd h (Finset.notMem_empty _)⟩
  | insert l cuts new ih =>
    obtain ⟨Z, hZ, splits⟩ := ih
    obtain ⟨Z', hZ', split⟩ := exists_splitting (r := r) (E' (l + 1)) (E' (k + 1 - l))
      ((LinearMap.mul F _).compr₂ (Z ∘ₗ Ψ)) fun P hP Q hQ => by
        obtain ⟨L, R, -, rfl⟩ := hZ
        exact (Matrix.rank_mul_mul_le L _ R).trans
          (low _ ⟨l + 1, Finset.mem_Ioo.2 (by omega), P, hP, Q, by rwa [Nat.succ_sub_succ], rfl⟩)
    rw [Finset.card_insert_of_notMem new, Nat.succ_mul]
    exact ⟨_, hZ.andThen hZ', Finset.forall_mem_insert _ _ _ |>.2 ⟨split, fun l hl => (splits l hl).map (·.compress hZ')⟩⟩

/-- The cut slides from the first letter to the last, one letter at a time. -/
private theorem exists_slide {Ψ : WordTuple F m n → 𝕄} (S : ∀ l, CutSplitting r k Ψ l) :
    ∃ Z : 𝕄 →ₗ[F] 𝕄, IsCompression (k * (2 * (n + 1) * r)) Z ∧ ∀ s, ∀ μ ∈ Y₂, ∀ ν ∈ Y₂, ∀ i j u, u.length = k →
      Z ((S 0).part s (term F μ [i]) (term F ν (u ++ [j]))) =
        Z ((S (.last k)).part s (term F μ (i :: u)) (term F ν [j])) := by
  choose Zs hZs moves using fun l : Fin k => (S l.castSucc).move (S l.succ) append fun i _ hg =>
    mul_mem_tuples (l := 0) hg (single_mem_tuples (by simp) (word_mem_wordSpace (e := 1) (u := [i]) rfl))
      fun _ hf _ => mul_mem_wordSpace hf
  obtain ⟨Z, hZ, all⟩ := IsCompression.exists_all .univ fun l _ => hZs l
  refine ⟨Z, by simpa using hZ, fun s μ hμ ν hν i j u hu => ?_⟩
  suffices ∀ (l : Fin (k + 1)) (v v' : List (Fin n)), v.length = l → v'.length = k + 1 - l →
      Z ((S 0).part s (term F μ [i]) (term F ν (v ++ v'))) = Z ((S l).part s (term F μ (i :: v)) (term F ν v')) from
    this (.last k) u [j] hu (by simp)
  intro l
  induction l using Fin.induction with
  | zero => intro v v' hv _; rw [List.length_eq_zero_iff.1 hv, List.nil_append]
  | succ l ih =>
    intro v v' hv hv'
    obtain rfl | ⟨v, x, rfl⟩ := v.eq_nil_or_concat
    · cases hv
    rw [List.concat_eq_append] at hv ⊢
    have hv : v.length = l := by simpa using hv
    have hxv : (x :: v').length = k + 1 - l := by have := l.2; simp at hv' ⊢; omega
    rw [List.append_assoc, List.singleton_append, ih v _ hv hxv, ← List.cons_append, ← append_term]
    refine all l (Finset.mem_univ l) _ _ (moves l x _ (term_mem hν hxv) _ (term_mem hν hv') (fun g _ => congrArg Ψ ?_) s _
      (term_mem hμ (by simp [hv])))
    rw [append, LinearMap.mulRight_apply, mul_assoc, term_mul_term, zero_add, List.singleton_append]

/-- The two orders, for a family in which `μ xᵢ` stands on the left and `μ xⱼ` on the right. -/
private theorem two_orders_monomial {M M' : WordTuple F m n →ₗ[F] WordTuple F m n →ₗ[F] 𝕄} (h : IsProduct r M)
    (h' : IsProduct r M') : ∃ Z : 𝕄 →ₗ[F] 𝕄, IsCompression (2 * n * r) Z ∧ ∀ i j P Q,
      (∀ μ ∈ Y₂, M (term F μ [i]) Q = M' P (term F μ [j])) → ∀ μ ∈ Y₂, Z (M (term F μ [i]) Q) = 0 := by
  obtain ⟨Z, hZ, kills⟩ := two_orders_single (E' 0) (fun i => h.compl₁₂ (append i) .id) fun j => h'.compl₁₂ .id (append j)
  refine ⟨Z, by simpa using hZ, fun i j P Q eq μ hμ => ?_⟩
  have letter (μ : Fin m →₀ ℕ) (i : Fin n) : term F μ [i] = append i (term F μ []) := (append_term i []).symm
  simp only [letter] at eq ⊢
  refine kills i j Q P (fun g => tuples_ext le_rfl (M.flip Q ∘ₗ append i) (M' P ∘ₗ append j) ?_) _ (term_mem hμ rfl)
  rintro μ hμ _ ⟨u, hu, rfl⟩
  obtain rfl := List.length_eq_zero_iff.1 hu
  exact eq μ hμ

/-- The tuples `μ ν xᵢ u xⱼ` span `E_e`. -/
private theorem eq_zero_of_cut_words {Ψ : WordTuple F m n →ₗ[F] 𝕄}
    (h : ∀ μ ∈ Y₂, ∀ ν ∈ Y₂, ∀ i j u, u.length = k → Ψ (term F μ [i] * term F ν (u ++ [j])) = 0) :
    tuples m 4 (wordSpace F n (k + 2)) ≤ LinearMap.ker Ψ := by
  refine tuples_le le_rfl ?_
  rintro μ₄ hμ₄ _ ⟨_ | ⟨i, v⟩, hv, rfl⟩
  · cases hv
  obtain rfl | ⟨u, j, rfl⟩ := v.eq_nil_or_concat
  · cases hv
  obtain ⟨μ, hμ, ν, hν, rfl⟩ := exists_factors_of_mem (k := 2) (l := 2) hμ₄
  have := h μ hμ ν hν i j u (by simpa using hv)
  rw [term_mul_term] at this
  rwa [List.concat_eq_append]

/-- **Proposition 7.2.** -/
theorem rankRatioLE_wordProducts (he : 2 ≤ e) :
    RankRatioLE F (wordProducts F m n e) (tuples m 4 (wordSpace F n e)) (2 * e * (n + 2) + 2 * m : ℕ) := by
  refine .of_compression ⟨0, zero_mem_wordProducts he⟩ fun p q r Ψ low => ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' he
  obtain ⟨Z₁, h₁, splits⟩ := exists_cutSplittings low .univ
  have S (l) := (splits l (Finset.mem_univ l)).some
  -- Slide the cut and exchange `μ` with `ν`.
  obtain ⟨_, h₂, slide⟩ := exists_slide S
  obtain ⟨_, h₂', exchange⟩ := Splitting.exchange_auxiliary (Ψ := Z₁ ∘ₗ Ψ) (S 0)
  obtain ⟨Z₂, h₂, both₂⟩ := h₂.exists_both h₂'
  have orders (s i j u) (hu : u.length = k) (ν) (hν : ν ∈ Y₂) (μ) (hμ : μ ∈ Y₂) :=
    (both₂ _ _ (.inr (exchange s _ (word_mem_wordSpace (u := [i]) rfl) _ (word_mem_wordSpace (u := u ++ [j]) (by simp [hu]))
      μ hμ ν hν ν hν μ (add_comm μ ν)))).trans (both₂ _ _ (.inl (slide s ν hν μ hμ i j u hu)))
  -- Each part is now written in two orders, and can be removed.
  obtain ⟨_, h₃, plus⟩ := two_orders_monomial ((S 0).plus.compress h₂) ((S (.last k)).plus.compress h₂)
  obtain ⟨Z₃', h₃', minus⟩ := two_orders_monomial ((S (.last k)).minus.compress h₂) ((S 0).minus.compress h₂)
  obtain ⟨Z₃, h₃, both₃⟩ := h₃.exists_both h₃'
  refine ⟨_, ((h₁.andThen h₂).andThen h₃).mono ?_,
    eq_zero_of_cut_words (Ψ := Z₃ ∘ₗ Z₂ ∘ₗ Z₁ ∘ₗ Ψ) fun μ hμ ν hν i j u hu => ?_⟩
  · rw [Finset.card_univ, Fintype.card_fin]
    exact Nat.le.intro (k := 6 * r) (by ring)
  have plus := both₃ _ 0 <| .inl <| (plus i j _ _ (orders true i j u hu ν hν) μ hμ).trans (map_zero _).symm
  have minus := both₃ _ 0 <| .inr <| (congrArg Z₃' (orders false i j u hu ν hν μ hμ)).trans <|
    (minus j i _ _ (fun μ hμ => (orders false i j u hu ν hν μ hμ).symm) μ hμ).trans (map_zero _).symm
  rw [LinearMap.comp_apply, LinearMap.comp_apply, (S 0).eq _ (term_mem hμ rfl) _ (term_mem hν (by simp [hu])),
    Z₂.map_add, Z₃.map_add]
  exact (congrArg₂ (· + ·) plus minus).trans (by simp)

end RankBarrier
