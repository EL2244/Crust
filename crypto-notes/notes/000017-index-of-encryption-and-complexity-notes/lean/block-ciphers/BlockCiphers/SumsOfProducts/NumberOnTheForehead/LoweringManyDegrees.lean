import BlockCiphers.SumsOfProducts.NumberOnTheForehead.ChainsOfMaskedVectors

/-! Each of several vectors `α w` is joined to a common vector `β` by `L` chains (`masked`). Using their entries, a
polynomial of suitable degrees in all these vectors splits into summands whose degree is lowered in at least half of
the `α w`, or else is small in `β` (`aff_pow_mul_prod_le`). -/

open scoped Classical

noncomputable section

namespace Pke.Keys.Forehead

variable {K R P : Type} [Field K] [CommRing R] [Algebra K R] {L V : ℕ}

/-- The index type for the entries of `L` chains. -/
abbrev MaskIdx (L V : ℕ) : Type := Fin L × Σ τ : Fin (steps L), Fin (width V (τ + 1))

theorem card_maskIdx (L V : ℕ) : Fintype.card (MaskIdx L V) ≤ L * steps L * width V (steps L) := by
  have hsum : ∑ τ : Fin (steps L), width V (τ + 1) ≤ steps L * width V (steps L) := by
    refine (Finset.sum_le_card_nsmul _ _ (width V (steps L)) fun τ _ => ?_).trans_eq (by simp)
    rw [width_eq, width_eq]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ τ.2) V
  simpa [mul_assoc] using Nat.mul_le_mul_left L hsum

/-- For each `j < L`, the chain of `(α, β, d ^ j, θ, 2 ^ (L - j), D / L)`. -/
def masked (L : ℕ) (α β : Fin V → R) (d : MaskIdx L V → R) (θ : R) (D : ℕ) (k : MaskIdx L V) : R :=
  chain L α β (fun τ l => if h : τ < steps L then d (k.1, ⟨⟨τ, h⟩, l⟩) else 0) θ
    (D / L / (6 * (L + 1) * 2 ^ (L - k.1))) (k.2.1 + 1) k.2.2

theorem masked_zero (α β : Fin V → R) (d : MaskIdx L V → R) (D : ℕ) : masked L α β d 0 D = d := by
  funext k
  simp [masked, chain]

theorem isPolyFun_masked (α β : Fin V → R) (d : MaskIdx L V → R) (D : ℕ) (k : MaskIdx L V) :
    IsPolyFun (steps L) fun θ => masked L α β d θ D k :=
  (isPolyFun_chain _ _).mono k.2.1.2

theorem masked_mem {A : Subalgebra K R} {α β : Fin V → R} {d : MaskIdx L V → R} (hα : ∀ i, α i ∈ A)
    (hβ : ∀ i, β i ∈ A) (hd : ∀ k, d k ∈ A) (θ : K) (D : ℕ) (k : MaskIdx L V) :
    masked L α β d (algebraMap K R θ) D k ∈ A := by
  have hle : A.toSubmodule * aff K β ≤ A.toSubmodule :=
    mul_le_toSubmodule le_rfl (aff_le.2 ⟨one_le_toSubmodule A, hβ⟩)
  refine hle (chain_mem θ hα (fun τ hτ l => ?_) _)
  rw [dite_eq_left (hτ.trans_le k.2.1.2)]
  exact hd _

/-- The inclusion that the `j`-th chain yields. -/
theorem aff_pow_mul_le_masked {A B : Subalgebra K R} {W : Submodule K R} {θ : K} {α β : Fin V → R} {d : MaskIdx L V → R}
    {D : ℕ} (hθ : θ ≠ 0) (hD : 6 * L * (L + 1) * 2 ^ L ≤ D) (hα : ∀ i, α i ∈ A) (hd : ∀ k, d k ∈ A) (hβ : ∀ i, β i ∈ B)
    (hW : 1 ≤ W) (hy : ∀ k, masked L α β d (algebraMap K R θ) D k ∈ W) (j : Fin L) {κ : ℕ} (hj : 2 ^ (L - j) = κ) :
    aff K α ^ (D / L) * aff K β ^ κ ≤ B.toSubmodule * aff K α ^ (D / L / 2) * W ^ κ ⊔
      (B.toSubmodule * aff K α ^ (D / L) * W ^ κ ⊓ A.toSubmodule * aff K β ^ width V (steps L)) := by
  subst hj
  have hκ : 2 ^ (L - j) ≤ 2 ^ L := Nat.pow_le_pow_right two_pos (Nat.sub_le L j)
  refine aff_pow_mul_le_chain (d := fun τ l => if h : τ < steps L then d (j, ⟨⟨τ, h⟩, l⟩) else 0) j.pos hθ
    Nat.one_le_two_pow hκ ((Nat.le_div_iff_mul_le j.pos).2 ?_) hα (fun τ hτ l => ?_) hβ hW
    fun τ hτ l => hy (j, ⟨⟨τ, hτ⟩, l⟩)
  · exact (Nat.mul_le_mul_right L (Nat.mul_le_mul_left _ hκ)).trans (le_trans (le_of_eq (by ring)) hD)
  · rw [dite_eq_left hτ]
    exact hd _

section Round

variable {G : Finset P} {A B : Subalgebra K R} {W b : Submodule K R}

theorem mul_le_toSubmodule_mul_mul {U U' x x' : Submodule K R} (h : U ≤ A.toSubmodule * x)
    (h' : U' ≤ A.toSubmodule * x') : U * U' ≤ A.toSubmodule * (x * x') :=
  ((mul_le_mul' h h').trans_eq (mul_mul_mul_comm ..)).trans (mul_le_mul_left (mul_le_toSubmodule le_rfl le_rfl) _)

theorem prod_le_toSubmodule_mul {U x : P → Submodule K R} (h : ∀ w ∈ G, U w ≤ A.toSubmodule * x w) :
    ∏ w ∈ G, U w ≤ A.toSubmodule * ∏ w ∈ G, x w :=
  ((Finset.prod_le_prod h).trans_eq Finset.prod_mul_distrib).trans
    (mul_le_mul_left (prod_le_toSubmodule fun _ _ => le_rfl) _)

variable [DecidableEq P]

/-- Multiplying out a product in which every factor is a sum of two spaces. -/
theorem prod_sup_le {f g : P → Submodule K R} (h : ∀ X ⊆ G, (∏ w ∈ G, if w ∈ X then f w else g w) ≤ W) :
    ∏ w ∈ G, (f w ⊔ g w) ≤ W := by
  simp only [← Submodule.add_eq_sup]
  rw [Finset.prod_add]
  refine Finset.sum_induction _ (· ≤ W) (fun _ _ => sup_le) bot_le fun X hX => ?_
  rw [Finset.mem_powerset] at hX
  refine le_trans (le_of_eq ?_) (h X hX)
  exact ((Finset.prod_piecewise G X f g).trans (by rw [Finset.inter_eq_right.2 hX])).symm

/-- Suppose every factor `a w * b ^ (2 * κ)` splits into `h w` and `l w`. Then in the product either `h`
supplies at least half of the factors, or the exponent of `b` drops to half. -/
theorem pow_mul_prod_le_of_le_sup {a h l : P → Submodule K R} {κ : ℕ} (hb : 1 ≤ b) (hal : ∀ w ∈ G, a w ≤ l w)
    (hsplit : ∀ w ∈ G, a w * b ^ (2 * κ) ≤ h w ⊔ l w) :
    b ^ (G.card * (2 * κ)) * ∏ w ∈ G, a w ≤ b ^ (G.card * κ) * (∏ w ∈ G, l w) ⊔
      ⨆ X ∈ G.powerset.filter fun X => G.card ≤ 2 * X.card, ∏ w ∈ G, if w ∈ X then h w else l w := by
  have hsplit' : ∀ w ∈ G, a w * b ^ (2 * κ) ≤ (h w ⊓ l w * b ^ (2 * κ)) ⊔ l w := fun w hw => by
    rw [inf_comm, inf_sup_assoc_of_le _ (le_mul_of_one_le_right' (one_le_pow_of_one_le' hb _))]
    exact le_inf (mul_le_mul_left (hal w hw) _) (hsplit w hw)
  rw [mul_comm, pow_mul', ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine (Finset.prod_le_prod hsplit').trans (prod_sup_le fun X hX => ?_)
  by_cases hcard : G.card ≤ 2 * X.card
  · refine le_sup_of_le_right (le_iSup₂_of_le X (by simp [hX, hcard]) (Finset.prod_le_prod fun w _ => ?_))
    split_ifs
    exacts [inf_le_left, le_rfl]
  · refine le_sup_of_le_left ?_
    calc _ ≤ ∏ w ∈ G, (if w ∈ X then b ^ (2 * κ) else 1) * l w := Finset.prod_le_prod fun w _ => by
          split_ifs
          exacts [inf_le_right.trans_eq (mul_comm ..), (one_mul _).ge]
      _ = b ^ (2 * κ * X.card) * ∏ w ∈ G, l w := by
          rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.inter_eq_right.2 hX, Finset.prod_const, ← pow_mul]
      _ ≤ _ := mul_le_mul_left (pow_le_pow_right' hb (by
          rw [mul_right_comm]; exact Nat.mul_le_mul_right κ (by omega))) _

/-- A single round: it takes a factor `a w ^ D w` from every `w` and halves the exponent of `b`. -/
theorem round_le {a : P → Submodule K R} {D E F : P → ℕ} {κ s t V : ℕ} (hb : 1 ≤ b) (hW : 1 ≤ W)
    (ha : ∀ w ∈ G, a w ≤ A.toSubmodule)
    (hsplit : ∀ w ∈ G, a w ^ D w * b ^ (2 * κ) ≤ B.toSubmodule * a w ^ (D w / 2) * W ^ (2 * κ) ⊔
      (B.toSubmodule * a w ^ D w * W ^ (2 * κ) ⊓ A.toSubmodule * b ^ V)) :
    b ^ (G.card * (2 * κ)) * (∏ w ∈ G, a w ^ (D w + E w)) *
        (B.toSubmodule * (W ^ s * ∏ w ∈ G, a w ^ F w) ⊓ A.toSubmodule * b ^ t) ≤
      b ^ (G.card * κ) * (∏ w ∈ G, a w ^ E w) *
        (B.toSubmodule * (W ^ (s + 2 * κ * G.card) * ∏ w ∈ G, a w ^ (F w + D w)) ⊓
          A.toSubmodule * b ^ (t + V * G.card)) ⊔
      ⨆ X ∈ G.powerset.filter fun X => G.card ≤ 2 * X.card, B.toSubmodule * W ^ (s + 2 * κ * G.card) *
        ∏ w ∈ G, a w ^ (E w + F w + if w ∈ X then D w / 2 else D w) := by
  have hprod : ∀ {U : P → Submodule K R} {e : P → ℕ}, (∀ w ∈ G, U w ≤ B.toSubmodule * a w ^ e w * W ^ (2 * κ)) →
      (B.toSubmodule * (W ^ s * ∏ w ∈ G, a w ^ F w) ⊓ A.toSubmodule * b ^ t) * ∏ w ∈ G, U w ≤
        B.toSubmodule * (W ^ (s + 2 * κ * G.card) * ∏ w ∈ G, a w ^ (F w + e w)) := fun h => by
    refine (mul_le_toSubmodule_mul_mul inf_le_left
      (prod_le_toSubmodule_mul fun w hw => (h w hw).trans_eq (mul_assoc ..))).trans_eq ?_
    simp only [Finset.prod_mul_distrib, Finset.prod_const, pow_add, ← pow_mul]
    ring
  have hround := pow_mul_prod_le_of_le_sup hb (fun w hw => le_inf
    ((le_mul_of_one_le_left' (one_le_toSubmodule B)).trans (le_mul_of_one_le_right' (one_le_pow_of_one_le' hW _)))
    ((pow_le_toSubmodule (ha w hw) _).trans (le_mul_of_one_le_right' (one_le_pow_of_one_le' hb _)))) hsplit
  simp only [pow_add _ (D _) (E _), Finset.prod_mul_distrib, ← mul_assoc (b ^ _)]
  refine (mul_le_mul_left (mul_le_mul_left hround _) _).trans ?_
  simp only [Submodule.sup_mul, Submodule.iSup_mul]
  refine sup_le_sup ?_ (iSup₂_mono fun X _ => ?_)
  · rw [mul_right_comm (b ^ _), mul_assoc, mul_comm (∏ w ∈ G, _ ⊓ _)]
    refine mul_le_mul_right (le_inf (hprod fun _ _ => inf_le_left) ?_) _
    refine (mul_le_toSubmodule_mul_mul inf_le_right (prod_le_toSubmodule_mul fun _ _ => inf_le_right)).trans_eq ?_
    rw [Finset.prod_const, ← pow_mul, ← pow_add]
  · rw [mul_right_comm, mul_comm (∏ w ∈ G, _)]
    refine (mul_le_mul_left (hprod (e := fun w => if w ∈ X then D w / 2 else D w) fun w _ => ?_) _).trans_eq ?_
    · split_ifs
      exacts [le_rfl, inf_le_left]
    · simp only [Finset.prod_mul_distrib, pow_add]
      ring

end Round

/-- The lowered degree `D⁻`. -/
def lower (L D : ℕ) : ℕ := D - D / L + D / L / 2

/-- Here `α` and `d` lie in `A`, `β` lies in `B`, and `1` and the chains lie in `W`. -/
theorem aff_pow_mul_prod_le [DecidableEq P] {G : Finset P} {A B : Subalgebra K R} {W : Submodule K R} {θ : K}
    {α : P → Fin V → R} {β : Fin V → R} {d : P → MaskIdx L V → R} {D : P → ℕ} (hL : 1 ≤ L) (hG : G.Nonempty)
    (hθ : θ ≠ 0) (hD : ∀ w ∈ G, 6 * L * (L + 1) * 2 ^ L ≤ D w) (hα : ∀ w ∈ G, ∀ i, α w i ∈ A)
    (hd : ∀ w ∈ G, ∀ k, d w k ∈ A) (hβ : ∀ i, β i ∈ B) (hW : 1 ≤ W)
    (hy : ∀ w ∈ G, ∀ k, masked L (α w) β (d w) (algebraMap K R θ) (D w) k ∈ W) :
    aff K β ^ 2 ^ L * ∏ w ∈ G, aff K (α w) ^ D w ≤
      A.toSubmodule * aff K β ^ (G.card * (L * width V (steps L) + 1)) ⊔
        ⨆ X ∈ G.powerset.filter fun X => G.card ≤ 2 * X.card,
          B.toSubmodule * W ^ (2 ^ (L + 1) * G.card) * ∏ w ∈ G, aff K (α w) ^ if w ∈ X then lower L (D w) else D w := by
  have hb : 1 ≤ aff K β := one_le_aff β
  have ha : ∀ w ∈ G, aff K (α w) ≤ A.toSubmodule := fun w hw => aff_le.2 ⟨one_le_toSubmodule A, hα w hw⟩
  set S := ⨆ X ∈ G.powerset.filter fun X => G.card ≤ 2 * X.card,
    B.toSubmodule * W ^ (2 ^ (L + 1) * G.card) * ∏ w ∈ G, aff K (α w) ^ if w ∈ X then lower L (D w) else D w
  have key : ∀ j i, i + j = L → ∃ s, s + 2 ^ (i + 1) * G.card = 2 ^ (L + 1) * G.card ∧
      aff K β ^ 2 ^ L * ∏ w ∈ G, aff K (α w) ^ D w ≤
        aff K β ^ (G.card * 2 ^ i) * (∏ w ∈ G, aff K (α w) ^ (D w - j * (D w / L))) *
          (B.toSubmodule * (W ^ s * ∏ w ∈ G, aff K (α w) ^ (j * (D w / L))) ⊓
            A.toSubmodule * aff K β ^ (j * (width V (steps L) * G.card))) ⊔ S := by
    intro j
    induction j with
    | zero =>
      rintro i rfl
      refine ⟨0, zero_add _, le_sup_of_le_left ?_⟩
      simp only [zero_mul, pow_zero, Finset.prod_const_one, mul_one, Nat.sub_zero]
      exact (mul_le_mul_left (aff_pow_mono β (Nat.le_mul_of_pos_left _ hG.card_pos)) _).trans
        (le_mul_of_one_le_right' (le_inf (one_le_toSubmodule B) (one_le_toSubmodule A)))
    | succ j ih =>
      intro i hi
      obtain ⟨s, hs, ih⟩ := ih (i + 1) (by omega)
      have hj : ∀ w, j * (D w / L) + D w / L ≤ D w := fun w =>
        (Nat.succ_mul ..).ge.trans ((Nat.mul_le_mul_right _ (by omega)).trans (Nat.mul_div_le (D w) L))
      have hκ : 2 ^ (L - j) = 2 * 2 ^ i := by rw [← pow_succ', show L - j = i + 1 by omega]
      have hround := round_le (E := fun w => D w - (j + 1) * (D w / L)) (F := fun w => j * (D w / L)) (s := s)
        (t := j * (width V (steps L) * G.card)) hb hW ha fun w hw =>
        aff_pow_mul_le_masked hθ (hD w hw) (hα w hw) (hd w hw) hβ hW (hy w hw) ⟨j, by omega⟩ hκ
      have hs' : s + 2 ^ (i + 1) * G.card + 2 ^ (i + 1) * G.card = 2 ^ (L + 1) * G.card := by rw [← hs]; ring
      refine ⟨_, hs', ih.trans (sup_le ?_ le_sup_right)⟩
      have hE : ∀ w, D w / L + (D w - (j + 1) * (D w / L)) = D w - j * (D w / L) := fun w => by
        rw [Nat.succ_mul, Nat.sub_add_eq, Nat.add_sub_cancel' (Nat.le_sub_of_add_le' (hj w))]
      simp only [hE, ← pow_succ', ← Nat.succ_mul] at hround
      refine hround.trans (sup_le_sup_left (iSup₂_mono fun X _ => mul_le_mul' (mul_le_mul_right
        (pow_le_pow_right' hW (by omega)) _) (Finset.prod_le_prod fun w _ => aff_pow_mono _ ?_)) _)
      have := hj w
      rw [Nat.succ_mul, lower]
      split_ifs <;> omega
  obtain ⟨s, -, h⟩ := key L 0 (zero_add L)
  refine h.trans (sup_le_sup_right ?_ _)
  rw [mul_assoc]
  refine (mul_le_mul_right (mul_le_toSubmodule_mul (prod_le_toSubmodule fun w hw =>
    pow_le_toSubmodule (ha w hw) _) inf_le_right) _).trans_eq ?_
  rw [mul_left_comm, ← pow_add]
  congr 2
  ring

end Pke.Keys.Forehead
