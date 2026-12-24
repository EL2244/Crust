import RankBarrier.Tools.Compression

/-!
# The two orders of a product (Section 3.2)

* `exists_splitting`: after a compression, a bilinear map `M(P, Q)` of low rank is `A(P) B(Q) + C(Q) D(P)`.
* `two_orders`: a family that can be written both with `g` on the left and with `g` on the right can be compressed to zero.
* `Splitting.exchange`, `Splitting.move`: so each of the two terms inherits any identity that moves a single variable.
-/

namespace RankBarrier

open Matrix

variable {F U V U' V' G H H' : Type} [Field F] [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
  [AddCommGroup U'] [Module F U'] [AddCommGroup V'] [Module F V'] [AddCommGroup G] [Module F G]
  [AddCommGroup H] [Module F H] [AddCommGroup H'] [Module F H'] {p q r c : ℕ}

local notation "𝕄" => Matrix (Fin p) (Fin q) F

/-- `M(P, Q) = A(P) B(Q)` with linear factors and inner dimension `r`. The first argument stands on the left. -/
def IsProduct (r : ℕ) (M : U →ₗ[F] V →ₗ[F] 𝕄) : Prop :=
  ∃ (A : U →ₗ[F] Matrix (Fin p) (Fin r) F) (B : V →ₗ[F] Matrix (Fin r) (Fin q) F), ∀ P Q, M P Q = A P * B Q

theorem IsProduct.compl₁₂ {M : U →ₗ[F] V →ₗ[F] 𝕄} (h : IsProduct r M) (u : G →ₗ[F] U) (v : H →ₗ[F] V) :
    IsProduct r (M.compl₁₂ u v) :=
  let ⟨A, B, e⟩ := h
  ⟨A ∘ₗ u, B ∘ₗ v, fun _ _ => e _ _⟩

theorem IsProduct.compress {M : U →ₗ[F] V →ₗ[F] 𝕄} (h : IsProduct r M) {Z : 𝕄 →ₗ[F] 𝕄} (hZ : IsCompression c Z) :
    IsProduct r (M.compr₂ Z) := by
  obtain ⟨A, B, e⟩ := h
  obtain ⟨L, R, -, rfl⟩ := hZ
  exact ⟨sandwich L 1 ∘ₗ A, sandwich 1 R ∘ₗ B, fun P Q => by simp [e, Matrix.mul_assoc]⟩

/-- A *splitting of inner dimension `r`* of `M` on `𝒰 × 𝒱`: `M = M⁺ + M⁻`, where `M⁺(P, Q) = A(P) B(Q)` and
`M⁻(P, Q) = C(Q) D(P)`. The two parts are `part true` and `part false`. -/
structure Splitting (r : ℕ) (𝒰 : Submodule F U) (𝒱 : Submodule F V) (M : U → V → 𝕄) where
  part : Bool → U →ₗ[F] V →ₗ[F] 𝕄
  plus : IsProduct r (part true)
  minus : IsProduct r (part false).flip
  eq : ∀ P ∈ 𝒰, ∀ Q ∈ 𝒱, M P Q = part true P Q + part false P Q

variable {𝒰 : Submodule F U} {𝒱 : Submodule F V} {𝒰' : Submodule F U'} {𝒱' : Submodule F V'}

/-- Compressions take splittings to splittings. -/
def Splitting.compress {M : U → V → 𝕄} (S : Splitting r 𝒰 𝒱 M) {Z : 𝕄 →ₗ[F] 𝕄} (hZ : IsCompression c Z) :
    Splitting r 𝒰 𝒱 fun P Q => Z (M P Q) where
  part s := (S.part s).compr₂ Z
  plus := S.plus.compress hZ
  minus := S.minus.compress hZ
  eq P hP Q hQ := by simp [S.eq P hP Q hQ]

@[simp] theorem Splitting.compress_part {M : U → V → 𝕄} (S : Splitting r 𝒰 𝒱 M) {Z : 𝕄 →ₗ[F] 𝕄} (hZ : IsCompression c Z)
    (s : Bool) (P : U) (Q : V) : (S.compress hZ).part s P Q = Z (S.part s P Q) := rfl

/-- When the two arguments change places, so do the two parts. -/
def Splitting.flip {M : U → V → 𝕄} (S : Splitting r 𝒰 𝒱 M) : Splitting r 𝒱 𝒰 fun Q P => M P Q where
  part s := (S.part (!s)).flip
  plus := S.minus
  minus := S.plus
  eq Q hQ P hP := (S.eq P hP Q hQ).trans (add_comm _ _)

@[simp] theorem Splitting.flip_part {M : U → V → 𝕄} (S : Splitting r 𝒰 𝒱 M) (s : Bool) (P : U) (Q : V) :
    S.flip.part s Q P = S.part (!s) P Q := rfl

/-- A matrix of rank at most `r` has a generalized inverse with inner dimension `r`. -/
private theorem exists_generalized_inverse {M : 𝕄} (low : M.rank ≤ r) :
    ∃ (G₁ : Matrix (Fin q) (Fin r) F) (G₂ : Matrix (Fin r) (Fin p) F), M * (G₁ * G₂) * M = M := by
  obtain ⟨G, hG⟩ := exists_mul_mul_eq_self M
  obtain ⟨G₁, G₂, e⟩ := rank_le_iff_exists_mul.1 ((rank_mul_mul_le G M G).trans low)
  exact ⟨G₁, G₂, by rw [← e]; simp only [← Matrix.mul_assoc, hG]⟩

private theorem exists_isProduct (A : U →ₗ[F] Matrix (Fin p) (Fin r) F) (B : V →ₗ[F] Matrix (Fin r) (Fin q) F) :
    ∃ M : U →ₗ[F] V →ₗ[F] 𝕄, IsProduct r M ∧ ∀ P Q, M P Q = A P * B Q :=
  ⟨LinearMap.mk₂ F (fun P Q => A P * B Q) (fun _ _ _ => by rw [A.map_add, Matrix.add_mul])
    (fun _ _ _ => by rw [A.map_smul, Matrix.smul_mul]) (fun _ _ _ => by rw [B.map_add, Matrix.mul_add])
    fun _ _ _ => by rw [B.map_smul, Matrix.mul_smul], ⟨A, B, fun _ _ => rfl⟩, fun _ _ => rfl⟩

variable [Infinite F]

/-- **Lemma 3.2 (splitting).** With `G` a generalized inverse of a value `M(P₀, Q₀)` of the largest rank, the two parts are
`M(P, Q₀) G M(P₀, Q)` and `M(P₀, Q) G M(P, Q₀)`. -/
theorem exists_splitting (𝒰 : Submodule F U) (𝒱 : Submodule F V) (M : U →ₗ[F] V →ₗ[F] 𝕄)
    (low : ∀ P ∈ 𝒰, ∀ Q ∈ 𝒱, (M P Q).rank ≤ r) :
    ∃ Z : 𝕄 →ₗ[F] 𝕄, IsCompression (2 * r) Z ∧ Nonempty (Splitting r 𝒰 𝒱 fun P Q => Z (M P Q)) := by
  obtain ⟨⟨P₀, Q₀⟩, ⟨hP₀, hQ₀⟩, max⟩ := exists_max_of_bounded (s := {x : U × V | x.1 ∈ 𝒰 ∧ x.2 ∈ 𝒱})
    ⟨0, 𝒰.zero_mem, 𝒱.zero_mem⟩ (fun x => (M x.1 x.2).rank) fun x hx => low _ hx.1 _ hx.2
  have low₀ : (M P₀ Q₀).rank ≤ r := low _ hP₀ _ hQ₀
  obtain ⟨L, R, hL, hR, hZ⟩ := exists_compression (M P₀ Q₀) (M P₀ Q₀)
  obtain ⟨G₁, G₂, hG⟩ := exists_generalized_inverse low₀
  have second (P) (hP : P ∈ 𝒰) (Q) (hQ : Q ∈ 𝒱) :
      L * M P Q * R = L * ((M P Q₀ + M P₀ Q) * (G₁ * G₂) * (M P Q₀ + M P₀ Q)) * R := by
    refine flanders_second_order hL hR hG fun τ => le_of_eq_of_le (congrArg rank ?_)
      (max (P₀ + τ • P, Q₀ + τ • Q) ⟨𝒰.add_mem hP₀ (𝒰.smul_mem τ hP), 𝒱.add_mem hQ₀ (𝒱.smul_mem τ hQ)⟩)
    simp only [LinearMap.map_add, LinearMap.map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_add, pow_two,
      mul_smul, add_assoc]
  obtain ⟨plus, h₁, e₁⟩ := exists_isProduct (sandwich L G₁ ∘ₗ M.flip Q₀) (sandwich G₂ R ∘ₗ M P₀)
  obtain ⟨minus, h₂, e₂⟩ := exists_isProduct (sandwich L G₁ ∘ₗ M P₀) (sandwich G₂ R ∘ₗ M.flip Q₀)
  refine ⟨_, hZ.mono (by omega), ⟨fun s => bif s then plus else minus.flip, h₁, h₂, fun P hP Q hQ => ?_⟩⟩
  -- The terms that are quadratic in `P` alone, or in `Q` alone, vanish.
  have onlyP := second P hP 0 𝒱.zero_mem
  have onlyQ := second 0 𝒰.zero_mem Q hQ
  simp only [LinearMap.map_zero, LinearMap.zero_apply, add_zero, zero_add, Matrix.mul_assoc, Matrix.mul_zero,
    Matrix.zero_mul] at onlyP onlyQ
  rw [sandwich_apply, second P hP Q hQ]
  change _ = plus P Q + minus Q P
  rw [e₁, e₂, add_comm (_ * _)]
  simp only [LinearMap.comp_apply, sandwich_apply, LinearMap.flip_apply, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc,
    ← onlyP, ← onlyQ, add_zero, zero_add]

/-- **Lemma 3.3 (two orders).** Let `k` products have `g` on the left, and `k` others have `g` on the right. One compression
of cost `2kr` removes every family that is both a sum of the former and a sum of the latter. -/
theorem two_orders {ι : Type} [Fintype ι] (𝒢 : Submodule F G) {left : ι → G →ₗ[F] H →ₗ[F] 𝕄}
    {right : ι → H' →ₗ[F] G →ₗ[F] 𝕄} (hl : ∀ i, IsProduct r (left i)) (hr : ∀ i, IsProduct r (right i)) :
    ∃ Z : 𝕄 →ₗ[F] 𝕄, IsCompression (2 * Fintype.card ι * r) Z ∧ ∀ (h : ι → H) (h' : ι → H'),
      (∀ g ∈ 𝒢, ∑ i, left i g (h i) = ∑ i, right i (h' i) g) → ∀ g ∈ 𝒢, Z (∑ i, left i g (h i)) = 0 := by
  choose A B hl using hl
  choose C D hr using hr
  -- Place the `A i g` side by side, and stack the `D i g`.
  let row (g : G) : Matrix (Fin p) (ι × Fin r) F := .of fun a x => A x.1 g a x.2
  let col (g : G) : Matrix (ι × Fin r) (Fin q) F := .of fun x b => D x.1 g x.2 b
  obtain ⟨g₀, hg₀, max⟩ := exists_max_of_bounded (s := (𝒢 : Set G)) ⟨0, 𝒢.zero_mem⟩ (fun g => (row g).rank)
    fun g _ => rank_le_card_width _
  obtain ⟨L, R, hL, hR, hZ⟩ := exists_compression (row g₀) (col g₀)
  refine ⟨_, hZ.mono ?_, fun h h' eq g hg => ?_⟩
  · exact (add_le_add (rank_le_card_width _) (rank_le_card_height _)).trans (by simp [two_mul, add_mul])
  let Bh : Matrix (ι × Fin r) (Fin q) F := .of fun x b => B x.1 (h x.1) x.2 b
  let Ch : Matrix (Fin p) (ι × Fin r) F := .of fun a x => C x.1 (h' x.1) a x.2
  have onLeft (g : G) : ∑ i, left i g (h i) = row g * Bh := by
    ext; simp [hl, row, Bh, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  have onRight (g : G) : ∑ i, right i (h' i) g = Ch * col g := by
    ext; simp [hr, col, Ch, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  -- By the second order, `Bh` maps the kernel of `col g₀` to that of `row g₀`. Now apply Flanders's lemma to `row`.
  have kernel : row g₀ * (Bh * R) = 0 := by
    rw [← Matrix.mul_assoc, ← onLeft, eq g₀ hg₀, onRight, Matrix.mul_assoc, hR, Matrix.mul_zero]
  have := flanders hL kernel (M₁ := row g) fun τ =>
    le_of_eq_of_le (congrArg rank (by ext; simp [row])) (max (g₀ + τ • g) (𝒢.add_mem hg₀ (𝒢.smul_mem τ hg)))
  simpa only [sandwich_apply, onLeft, Matrix.mul_assoc] using this

/-- The two orders, for families that use one of the `k` products on each side. -/
theorem two_orders_single {ι : Type} [Fintype ι] (𝒢 : Submodule F G) {left : ι → G →ₗ[F] H →ₗ[F] 𝕄}
    {right : ι → H' →ₗ[F] G →ₗ[F] 𝕄} (hl : ∀ i, IsProduct r (left i)) (hr : ∀ i, IsProduct r (right i)) :
    ∃ Z : 𝕄 →ₗ[F] 𝕄, IsCompression (2 * Fintype.card ι * r) Z ∧ ∀ (i j : ι) (h : H) (h' : H'),
      (∀ g ∈ 𝒢, left i g h = right j h' g) → ∀ g ∈ 𝒢, Z (left i g h) = 0 := by
  classical
  obtain ⟨Z, hZ, kills⟩ := two_orders 𝒢 hl hr
  refine ⟨Z, hZ, fun i j h h' => ?_⟩
  have e₁ (g) : ∑ l, left l g (if l = i then h else 0) = left i g h := by
    rw [Finset.sum_eq_single i] <;> simp +contextual
  have e₂ (g) : ∑ l, right l (if l = j then h' else 0) g = right j h' g := by
    rw [Finset.sum_eq_single j] <;> simp +contextual
  simpa only [e₁, e₂] using kills (fun l => if l = i then h else 0) fun l => if l = j then h' else 0

/-- **Lemma 3.4(a).** After a compression of cost `2kr`, each part inherits every identity of `M` that exchanges the
variable `u i` of the first argument for another variable `u j`. -/
theorem Splitting.exchange {M : U → V → 𝕄} (S : Splitting r 𝒰 𝒱 M) {ι : Type} [Fintype ι] (𝒢 : Submodule F G)
    (u : ι → G →ₗ[F] U) (hu : ∀ i, ∀ g ∈ 𝒢, u i g ∈ 𝒰) :
    ∃ Z : 𝕄 →ₗ[F] 𝕄, IsCompression (2 * Fintype.card ι * r) Z ∧ ∀ (i j : ι), ∀ Q ∈ 𝒱, ∀ Q' ∈ 𝒱,
      (∀ g ∈ 𝒢, M (u i g) Q = M (u j g) Q') → ∀ s, ∀ g ∈ 𝒢, Z (S.part s (u i g) Q) = Z (S.part s (u j g) Q') := by
  classical
  obtain ⟨Z, hZ, kills⟩ := two_orders 𝒢 (fun i => S.plus.compl₁₂ (u i) .id) fun i => S.minus.compl₁₂ .id (u i)
  refine ⟨Z, hZ, fun i j Q hQ Q' hQ' eq s g hg => ?_⟩
  -- What the exchange takes from one part it gives to the other, so it is written in two orders.
  have passes (g) (hg : g ∈ 𝒢) : S.part true (u i g) Q - S.part true (u j g) Q' =
      -(S.part false (u i g) Q - S.part false (u j g) Q') := by
    rw [neg_sub, sub_eq_sub_iff_add_eq_add, ← S.eq _ (hu i g hg) _ hQ, eq g hg, S.eq _ (hu j g hg) _ hQ', add_comm]
  let h (l : ι) : V := (if l = i then Q else 0) - if l = j then Q' else 0
  have sum (s g) : ∑ l, S.part s (u l g) (h l) = S.part s (u i g) Q - S.part s (u j g) Q' := by
    simp [h, apply_ite (S.part s _)]
  have zero := kills h (-h) (fun g hg => by simpa [sum] using passes g hg) g hg
  simp only [LinearMap.compl₁₂_apply, LinearMap.id_apply, sum] at zero
  cases s
  · rwa [passes g hg, map_neg, neg_eq_zero, map_sub, sub_eq_zero] at zero
  · rwa [map_sub, sub_eq_zero] at zero

/-- **Lemma 3.4(b).** After a compression of cost `2(k + 1)r`, the parts of `M` and `M'` inherit every identity that moves
a variable `u i` into the first argument. -/
theorem Splitting.move {M : U → V → 𝕄} {M' : U' → V' → 𝕄} (S : Splitting r 𝒰 𝒱 M) (S' : Splitting r 𝒰' 𝒱' M')
    {ι : Type} [Fintype ι] (u : ι → U →ₗ[F] U') (hu : ∀ i, ∀ g ∈ 𝒰, u i g ∈ 𝒰') :
    ∃ Z : 𝕄 →ₗ[F] 𝕄, IsCompression (2 * (Fintype.card ι + 1) * r) Z ∧ ∀ (i : ι), ∀ Q ∈ 𝒱, ∀ Q' ∈ 𝒱',
      (∀ g ∈ 𝒰, M g Q = M' (u i g) Q') → ∀ s, ∀ g ∈ 𝒰, Z (S.part s g Q) = Z (S'.part s (u i g) Q') := by
  classical
  let term (s : Bool) : Option ι → U →ₗ[F] V × V' →ₗ[F] 𝕄
    | none => (S.part s).compl₁₂ .id (.fst F V V')
    | some i => (S'.part s).compl₁₂ (u i) (.snd F V V')
  obtain ⟨Z, hZ, kills⟩ := two_orders 𝒰 (left := term true) (right := fun l => (term false l).flip)
    (Option.rec (S.plus.compl₁₂ _ _) fun _ => S'.plus.compl₁₂ _ _)
    (Option.rec (S.minus.compl₁₂ (.fst F V V') .id) fun i => S'.minus.compl₁₂ (.snd F V V') (u i))
  refine ⟨Z, by simpa using hZ, fun i Q hQ Q' hQ' eq s g hg => ?_⟩
  have passes (g) (hg : g ∈ 𝒰) : S.part true g Q - S'.part true (u i g) Q' =
      -(S.part false g Q - S'.part false (u i g) Q') := by
    rw [neg_sub, sub_eq_sub_iff_add_eq_add, ← S.eq _ hg _ hQ, eq g hg, S'.eq _ (hu i g hg) _ hQ', add_comm]
  let h : Option ι → V × V' := Option.rec (Q, 0) fun l => (0, -if l = i then Q' else 0)
  have sum (s g) : ∑ l, term s l g (h l) = S.part s g Q - S'.part s (u i g) Q' := by
    simp [term, h, apply_ite (S'.part s _), sub_eq_add_neg]
  have zero := kills h (-h) (fun g hg => by simpa only [LinearMap.flip_apply, Pi.neg_apply, map_neg,
    LinearMap.neg_apply, Finset.sum_neg_distrib, sum] using passes g hg) g hg
  rw [sum] at zero
  cases s
  · rwa [passes g hg, map_neg, neg_eq_zero, map_sub, sub_eq_zero] at zero
  · rwa [map_sub, sub_eq_zero] at zero

end RankBarrier
