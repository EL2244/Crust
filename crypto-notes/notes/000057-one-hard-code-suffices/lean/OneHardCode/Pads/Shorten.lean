import OneHardCode.Pads.Words
import OneHardCode.Pads.Select
import OneHardCode.Objects.Masks

/-!
# Shortening the secret

Masked by a syndrome, a secret becomes a polynomial of constant degree in a polynomially shorter one. The selector turns a
polynomial into a product, with few more index bits. After `O(log N)` repetitions, the secret has length `poly(N)`.

These are Lemmas 11.6 and 11.7. The paper halves the degree `j` repeatedly and gets `j` factors. We take off one degree at a
time and get `2 ^ j - 1` factors, which is still a constant.
-/

noncomputable section
namespace OneHardCode.Pads
open Complexity Fintype Matrix
open scoped Kronecker

variable {I Q S V m n : Type} [AddCommGroup Q] [AddCommGroup S] [AddCommGroup V] [Fintype m] [Fintype n]
  {κ x j a b t ω f s s' s₀ W h r : ℕ}

/-! ## Polynomials are products -/

/-- `F q ψ` is a polynomial of degree `j` in the secret `ψ`, whose coefficients are affine in the public string `q`. -/
inductive Degree : ∀ {V : Type} [AddCommGroup V], (Q → S → V) → ℕ → Prop
  | zero : Degree (fun q _ => q) 0
  | map {V V' : Type} [AddCommGroup V] [AddCommGroup V'] {F : Q → S → V} {j} (Φ : V → V') :
    Degree F j → Affine Φ → Degree (fun q ψ => Φ (F q ψ)) j
  | succ {V V' : Type} [AddCommGroup V] [AddCommGroup V'] {F : Q → S → V} {j} (Φ : V → S → V') :
    Degree F j → Affine Φ → (∀ y, Affine (Φ y)) → Degree (fun q ψ => Φ (F q ψ) ψ) (j + 1)

omit [AddCommGroup S] in
theorem isWord_middle [DecidableEq m] [DecidableEq n] (Θ : S → Square a) {y : ℕ} (fits : (card m + card n) * 2 ^ y ≤ 2 ^ t) :
    IsWord (fun ψ => Θ ψ ⊗ₖ (1 : Square t)) 1 0 fun (_ : Q) ψ =>
      fromBlocks ((1 : Matrix m m F2) ⊗ₖ Θ ψ) 0 0 ((1 : Matrix n n F2) ⊗ₖ Θ ψ) ⊗ₖ (1 : Square y) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := (m ⊕ n) × Fin (2 ^ y)) (β := Fin (2 ^ t)) (by simpa using fits)
  let place (x : (m × Fin (2 ^ a) ⊕ n × Fin (2 ^ a)) × Fin (2 ^ y)) :=
    (x.1.elim Prod.snd Prod.snd, e (x.1.map Prod.fst Prod.fst, x.2))
  refine IsWord.secret.submatrix place place fun _ ψ => ?_
  ext ⟨x | x, c⟩ ⟨y | y, c'⟩ <;> by_cases same : c = c' <;> simp [place, Matrix.one_apply, same]

/-- Copies of a polynomial are a product. The selector takes off one degree, and leaves a polynomial on each side. -/
theorem Degree.isWord {F : Q → S → V} (degree : Degree F j) {Θ : S → Square a} (selector : Selector Θ ω) (le : ω ≤ a) :
    ∀ {m n : Type} [Fintype m] [Fintype n] (Ψ : V → Matrix m n F2) (b y v : ℕ), Affine Ψ → card m ≤ 2 ^ b → card n ≤ 2 ^ b →
      v ≤ j * ω + y → b + y + j * (a + 1) ≤ a + t →
      IsWord (fun ψ => Θ ψ ⊗ₖ (1 : Square t)) (2 ^ j - 1) (2 * (2 ^ j - 1)) fun q ψ => Ψ (F q ψ) ⊗ₖ (1 : Square v) := by
  induction degree with intro m n _ _ Ψ b y v affine rows columns copies room
  | zero =>
    have fits {c} (h : c ≤ 2 ^ b) : c * 2 ^ v ≤ 2 ^ a * 2 ^ t :=
      pow_add 2 a t ▸ (mul_le_two_pow h le_rfl).trans (two_pow_le (by omega))
    exact .of_affine (affine.additive (· ⊗ₖ (1 : Square v)) fun _ _ => add_kronecker _ _ _)
      (by simpa using fits rows) (by simpa using fits columns)
  | map Φ _ hΦ ih => exact ih _ b y v (hΦ.map affine) rows columns copies room
  | @succ V V' _ _ F j Φ _ hΦ each ih =>
    have := Classical.decEq m
    have := Classical.decEq n
    rw [Nat.succ_mul] at copies room
    obtain ⟨P, P', hP, hP', eq⟩ := selector m n
    have list : Affine fun c ψ => Ψ (Φ c ψ) := .pi fun ψ => (hΦ.additive (· ψ) fun _ _ => rfl).map affine
    have both : card m + card n ≤ 2 ^ (b + 1) := by omega
    have inner : card (m × Fin (2 ^ a) ⊕ n × Fin (2 ^ a)) ≤ 2 ^ (b + 1 + a) := by
      simpa [add_mul] using mul_le_two_pow both (le_refl (2 ^ a))
    have outer {o : Type} [Fintype o] (h : card o ≤ 2 ^ b) : card (o × Fin (2 ^ ω)) ≤ 2 ^ (b + 1 + a) := by
      simpa using mul_le_two_pow (h.trans (two_pow_le b.le_succ)) (two_pow_le le)
    have left := ih _ (b + 1 + a) y _ (list.map hP) (outer rows) inner le_rfl (by omega)
    have right := ih _ (b + 1 + a) y _ (list.map hP') inner (outer columns) le_rfl (by omega)
    have := Nat.mul_le_mul_left j (show ω ≤ a + 1 by omega)
    have middle := isWord_middle (Q := Q) (t := t) Θ
      ((mul_le_two_pow both (le_refl (2 ^ (j * ω + y)))).trans (two_pow_le (by omega)))
    obtain ⟨f, g, split⟩ := split_copies m n (show v ≤ ω + (j * ω + y) by omega)
    have := Nat.two_pow_pos j
    rw [show 2 * (2 ^ (j + 1) - 1) = 2 * (2 ^ j - 1) + 0 + 1 + 2 * (2 ^ j - 1) + 1 by omega,
      show 2 ^ (j + 1) - 1 = 2 ^ j - 1 + 1 + (2 ^ j - 1) by omega]
    refine ((left.mul middle).mul right).submatrix f g fun q ψ => ?_
    rw [split, eq _ ((each (F q ψ)).map affine) ψ, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]

/-- Copies of a polynomial of degree `j` have a factorization. -/
theorem Degree.factored {S : Space} {F : Q → S → Matrix m n F2} {U : I → Matrix m n F2} (degree : Degree F j)
    (hides : Hides (loss κ x) fun i q => ∃ ψ, (U i + F q ψ).rank ≤ r) (selects : Selects s ω f) (short : dim S ≤ 2 ^ s)
    (rows : card m ≤ 2 ^ b) (columns : card n ≤ 2 ^ b) (pos : 0 < j) (few : 2 ^ j - 1 ≤ 2 ^ h) (fits : b + t ≤ W)
    (room : b + j * ω ≤ W) :
    Factored (fun i => U i ⊗ₖ (1 : Square t)) (W + j * (f + 1)) (ω + f) s h (r * 2 ^ t)
      (loss κ (x + h + 4 * (W + j * (f + 1)) + 2)) := by
  obtain ⟨Θ, affine, selector⟩ := selects S short
  have total : j * (ω + f + 1) = j * ω + j * (f + 1) := by ring
  have := Nat.le_mul_of_pos_left (ω + f + 1) pos
  have word := degree.isWord (t := W + j * (f + 1) - (ω + f)) selector (by omega) (fun A => A) b (W - (b + j * ω)) t (.refl _)
    rows columns (by omega) (by omega)
  refine ⟨_, _, _, S, Θ, le_rfl, ?_, short, few, affine,
    (word.writes (y := h + 1) (W := W + j * (f + 1)) (hides.imp fun i q H => H.imp fun ψ H => ?_) (by omega) ?_).mono
      le_rfl (by omega)⟩
  · omega
  · rw [← add_kronecker]
    exact (rank_copies_le _ _).trans (Nat.mul_le_mul_right _ H)
  · simp only [card_prod, card_fin, ← pow_add]
    exact two_pow_le (by omega)

/-! ## Masking the secret -/

/-- A secret of length `2 ^ s` can be hidden as a polynomial of degree `j` in a secret of length `2 ^ s'`. -/
def Shortens (κ j s s' : ℕ) : Prop :=
  ∀ S : Space, dim S ≤ 2 ^ s → ∃ (Q S' : Space) (F : Q → S' → S),
    dim S' ≤ 2 ^ s' ∧ Degree F j ∧ Hides (loss κ 0) fun ψ q => ∃ ψ', ψ = F q ψ'

/-- The new secret lists the positions of the errors, each as `j` unit vectors of length `2 ^ u`. -/
theorem shortens_of_masks {n w u : ℕ} (masks : Masks n r w (loss κ 0)) (rows : 2 ^ s ≤ r) (digits : n < (2 ^ u) ^ j)
    (short : w * (j * 2 ^ u) ≤ 2 ^ s') : Shortens κ j s s' := fun S fits => by
  have partial_products (T : Finset (Fin j)) :
      Degree (fun (q : ((Fin j → Fin (2 ^ u)) → S) × S) (ψ : Fin w → Fin j → Fin (2 ^ u) → F2) =>
        (fun i (c : Fin j → Fin (2 ^ u)) => (∏ t ∈ T, ψ i t (c t)) • q.1 c, q.2)) T.card := by
    induction T using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, one_smul]
      exact Degree.zero.map (fun q : ((Fin j → Fin (2 ^ u)) → S) × S => (fun (_ : Fin w) c => q.1 c, q.2)) (by affine)
    | insert t T new ih =>
      simp only [Finset.prod_insert new, Finset.card_insert_of_notMem new, mul_smul]
      exact ih.succ (fun y ψ => (fun i c => ψ i t (c t) • y.1 i c, y.2)) (by affine) (by affine)
  have degree := (partial_products .univ).map
    (fun y : (Fin w → (Fin j → Fin (2 ^ u)) → S) × S => y.2 + ∑ i, ∑ c, y.1 i c) (by affine)
  rw [Finset.card_univ, card_fin] at degree
  refine ⟨.of F2 (((Fin j → Fin (2 ^ u)) → S) × S), .of F2 (Fin w → Fin j → Fin (2 ^ u) → F2), _, by simpa using short, degree,
    (masks.columns S (fits.trans rows) (Fin j → Fin (2 ^ u)) (by simpa using digits)).imp ?_⟩
  rintro _ q ⟨σ, rfl⟩
  have select (i c) : (∏ t, if σ i t = c t then (1 : F2) else 0) = if σ i = c then 1 else 0 :=
    (F2.prod_eq_ite _ _ (by simp [funext_iff])).symm
  exact ⟨fun i t c => if σ i t = c then 1 else 0, by simp [select]⟩

/-- In at most `n` steps, a secret of length `2 ^ s` can be shortened to the length `2 ^ s₀`. -/
inductive ShortensTo (κ j s₀ : ℕ) : ℕ → ℕ → Prop
  | last {n s : ℕ} : s₀ ≤ s → Shortens κ j s s₀ → ShortensTo κ j s₀ (n + 1) s
  | step {n s s' : ℕ} : s' ≤ s → Shortens κ j s s' → ShortensTo κ j s₀ n s' → ShortensTo κ j s₀ (n + 1) s

variable {U : I → Matrix m n F2}
omit [Fintype m]

/-- One step (Lemma 11.6). -/
theorem Factored.shorter (H : Factored U W a s h r (loss κ x)) (shortens : Shortens κ j s s') (selects : Selects s' ω f)
    (pos : 0 < j) (room : a + j * ω ≤ W) :
    Factored U (W + j * (f + 1)) (ω + f) s' (h + j) r (loss κ (x + h + j + 8 * (W + j * (f + 1)) + 5)) := by
  refine (H.subst (a' := ω + f) (s' := s') (h' := j) (r' := 0) (x' := j + 4 * (W + j * (f + 1)) + 2)
    (Nat.le_add_right W (j * (f + 1))) fun b t S Γ _ fits short affine => ?_).mono le_rfl (by omega)
  obtain ⟨Q, S', F, short', degree, hides⟩ := shortens S short
  exact ((degree.map Γ affine).factored (U := Γ) (r := 0)
    (hides.imp fun ψ q H => H.imp fun _ H => by simp [H, F2.module_add_self])
    selects short' (card_fin _).le (card_fin _).le pos (Nat.sub_le _ _) fits (by omega)).mono (by simp) (by omega)

/-- **Shortening the secret** (Lemma 11.7). The number `N` bounds all numbers of index bits. -/
theorem Factored.shorten {N steps : ℕ} (H : Factored U W a s h r (loss κ x)) (shortens : ShortensTo κ j s₀ steps s)
    (selects : Selects s ω f) (pos : 0 < j) (room : max a (ω + f) + j * ω ≤ W) (narrow : W + steps * (j * (f + 1)) ≤ N)
    (few : h + steps * j + 5 ≤ N) :
    Factored U (W + steps * (j * (f + 1))) (ω + f) s₀ (h + steps * j) r (loss κ (x + steps * (9 * N))) := by
  induction shortens generalizing W a h x with
  | @last n s le first =>
    simp only [Nat.add_one_mul n] at narrow few ⊢
    exact (H.shorter first (selects.mono le) pos (by omega)).mono le_rfl (by omega)
  | @step n s s' le first _ ih =>
    simp only [Nat.add_one_mul n] at narrow few ⊢
    have next : Factored U (W + j * (f + 1)) (ω + f) s' (h + j) r (loss κ (x + 9 * N)) :=
      (H.shorter first (selects.mono le) pos (by omega)).mono le_rfl (by omega)
    exact (ih next (selects.mono le) (by omega) (by omega) (by omega)).mono le_rfl (by omega)

end OneHardCode.Pads
