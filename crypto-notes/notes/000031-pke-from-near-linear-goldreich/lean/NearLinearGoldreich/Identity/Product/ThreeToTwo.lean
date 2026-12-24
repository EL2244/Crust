import NearLinearGoldreich.Identity.Product.Reduces

/-! # From three factors to two (Lemma 15.2)

Lemma 15.1 is applied to the first two factors, with x and y' among the bits that the third factor ignores. Each
resulting term is a product of two factors that ignore disjoint parts of some way of writing the address. -/
open scoped Classical

noncomputable section
namespace NearLinearGoldreich.Shortening
open Finset Pke Pke.NormalForm

variable {Ω Z Y ι Seen α β : Type} [Fintype ι] {S : Setting Ω (Z × Y)} {see : ι → Ω → Seen} {u l a a' m m' n N : ℕ} {H : Class Ω}

/-- **Lemma 15.2.** Three factors ignore the parts c₀, c₁ and c₂, and all see r and o. Their product reduces if products
of two factors do, for every way of rewriting (c₀, c₁, c₂, r) as two parts of l bits and a rest of m' bits. -/
theorem three_to_two (referee : HasReferee u l) (hu : 0 < u) (long : (3 * u + 1) * l ≤ a) (long' : (3 * u + 1) * l ≤ a')
    (c₀ c₁ : Z → V a) (c₂ : Z → V a') {r : Z → α} (o : Z × Y → β) (fits : Fits Prod.snd m fun p : Z × Y => r p.1)
    (length : 2 * a + a' + m ≤ 2 * l + m')
    (two : ∀ {ρ : Type} (d₀ d₁ : Z → V l) (r' : Z → ρ), (Fits Prod.snd m' fun p : Z × Y => r' p.1) →
      (∀ z z', (d₀ z, d₁ z, r' z) = (d₀ z', d₁ z', r' z') → (c₀ z, c₁ z, c₂ z, r z) = (c₀ z', c₁ z', c₂ z', r z')) →
      Reduces S see n N H ((S.Of fun p => (d₁ p.1, r' p.1, o p)).mul (S.Of fun p => (d₀ p.1, r' p.1, o p)))) :
    Reduces S see n ((2 * u + 1) * N) H (((S.Of fun p => (c₁ p.1, c₂ p.1, r p.1, o p)).mul
      (S.Of fun p => (c₀ p.1, c₂ p.1, r p.1, o p))).mul (S.Of fun p => (c₀ p.1, c₁ p.1, r p.1, o p))) := by
  rw [add_one_mul, mul_assoc] at long long'
  have := Nat.le_mul_of_pos_left l hu
  obtain ⟨M⟩ := exists_message referee (V l) (card_strings l).le
  -- The three parts contain (φ, w), (y, w') and (y', x, ψ).
  obtain ⟨A, r₀, det₀⟩ := exists_cut _ (card_pair (card_strings l) (card_strings (u * l))) c₀
  obtain ⟨B, r₁, det₁⟩ := exists_cut _ (card_pair (card_words u l) (card_strings (u * l))) c₁
  obtain ⟨C, r₂, det₂⟩ := exists_cut _ (card_pair (card_words u l) (card_pair (card_strings l) (card_strings l))) c₂
  obtain ⟨φ, w, rfl⟩ : ∃ (φ : Z → V l) (w : Z → V (u * l)), A = fun z => (φ z, w z) := ⟨fun z => (A z).1, fun z => (A z).2, rfl⟩
  obtain ⟨y, w', rfl⟩ : ∃ (y : Z → Fin u → V l) (w' : Z → V (u * l)), B = fun z => (y z, w' z) := ⟨fun z => (B z).1, fun z => (B z).2, rfl⟩
  obtain ⟨y', x, ψ, rfl⟩ : ∃ (y' : Z → Fin u → V l) (x ψ : Z → V l), C = fun z => (y' z, x z, ψ z) :=
    ⟨fun z => (C z).1, fun z => (C z).2.1, fun z => (C z).2.2, rfl⟩
  simp only [Prod.mk.injEq] at det₀ det₁ det₂
  have bits {k : ℕ} (g : Z → V k) : Fits Prod.snd k fun p : Z × Y => g p.1 := .bits _
  have words (g : Z → Fin u → V l) : Fits Prod.snd (u * l) fun p : Z × Y => g p.1 := .words _
  have others (i : Fin u) (g : Z → Fin u → V l) : Fits Prod.snd (u * l - l) fun p : Z × Y => without i (g p.1) := .without i _
  have rest := (bits r₀).pair ((bits r₁).pair ((bits r₂).pair fits))
  refine .three_kinds
    -- The factors ignore y i and ψ.
    (fun i => two (y · i) ψ (fun z => (x z, without i (y z), y' z, w z, w' z, φ z, r₀ z, r₁ z, r₂ z, r z))
      (((bits x).pair ((others i y).pair ((words y').pair ((bits w).pair ((bits w').pair ((bits φ).pair rest)))))).mono (by omega))
      (by have := @eq_of_without _ (V l) i; read_off))
    -- With the two messages as coordinates, they ignore x and ψ.
    (two x ψ (fun z => (y z, y' z, M.write (x z) (y z) (w z), M.write (x z) (y' z) (w' z), φ z, r₀ z, r₁ z, r₂ z, r z))
      (((words y).pair ((words y').pair ((bits fun z => M.write (x z) (y z) (w z)).pair
        ((bits fun z => M.write (x z) (y' z) (w' z)).pair ((bits φ).pair rest))))).mono (by omega))
      (by have := M.inj; read_off))
    -- They ignore φ and y' j.
    (fun j => two φ (y' · j) (fun z => (x z, y z, without j (y' z), w z, w' z, ψ z, r₀ z, r₁ z, r₂ z, r z))
      (((bits x).pair ((words y).pair ((others j y').pair ((bits w).pair ((bits w').pair ((bits ψ).pair rest)))))).mono (by omega))
      (by have := @eq_of_without _ (V l) j; read_off)) ?_
  clear two
  rintro e _ ⟨e₁₂, e₃, _, R, le, ⟨e₁, e₂, P, Q, le', hP, hQ, rfl⟩, hR, rfl⟩
  obtain ⟨P₀, Q₀, T, Q', hP₀, hQ₀, hT, hQ', eq⟩ := two_factors (S := S) M M (x ·.1) (y ·.1) (y' ·.1) (w ·.1) (w' ·.1) (φ ·.1)
    (fun p => (ψ p.1, r₀ p.1, r₁ p.1, r₂ p.1, r p.1, o p)) (view_imp hP (by read_off)) (view_imp hQ (by read_off))
  refine ⟨fun i => T i * R, P₀ * Q₀ * R, fun j => P₀ * (Q' j * R),
    fun i => ⟨e₁ + e₂, e₃, _, _, by omega, view_imp (hT i) (by read_off),
      view_imp hR (by have := @eq_of_without _ (V l) i; read_off), rfl⟩,
    ⟨e₁ + e₂, e₃, _, _, by omega, view_mul (view_imp hP₀ (by read_off)) (view_imp hQ₀ (by read_off)),
      view_imp hR (by have := M.inj; read_off), rfl⟩,
    fun j => ⟨e₁, e₂ + e₃, _, _, by omega, view_imp hP₀ (by have := @eq_of_without _ (V l) j; read_off),
      view_mul (view_imp (hQ' j) (by read_off)) (view_imp hR (by read_off)), rfl⟩, ?_⟩
  simp only [eq, add_mul, sum_mul, mul_assoc P₀ (Q' _)]

end NearLinearGoldreich.Shortening
