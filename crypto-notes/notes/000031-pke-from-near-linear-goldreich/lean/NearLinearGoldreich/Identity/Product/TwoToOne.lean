import NearLinearGoldreich.Identity.Product.Reduces

/-! # From two factors to one (Lemma 15.3)

Lemma 15.1 is used twice. The first use hands the second factor to players. The second use, with the roles exchanged,
hands over the first factor. All other terms are functions of shorter lists. -/
open scoped Classical

noncomputable section
namespace NearLinearGoldreich.Shortening
open Finset Pke Pke.NormalForm

variable {Ω Z Y ι Seen α β δ : Type} [Fintype ι] {see : ι → Ω → Seen} {u l f a m n N : ℕ}

/-- One use of Lemma 15.1. The terms that ignore x or one of the y are functions of shorter lists. What is left are
products of a factor that ignores φ and a factor that ignores one of the y'. -/
theorem reduces_of_two_factors {S : Setting Ω (Z × Y)} (M : Message u l (V l)) (M' : Message u l β) (x : Z × Y → V l)
    (y : Z × Y → Fin u → V l) (y' : Z × Y → Fin u → β) (w w' : Z × Y → V (u * l)) (φ : Z × Y → δ) (s : Z × Y → α)
    (hu : 0 < u) (pos : 0 < N) (fits : Fits Prod.snd m fun p => (y' p, φ p, s p)) (short : m + 3 * (u * l) ≤ n)
    (left : ∀ j, Reduces S see n N .one ((S.Of fun p => (x p, y p, y' p, w p, w' p, s p)).mul
      (S.Of fun p => (x p, y p, without j (y' p), w p, w' p, φ p, s p)))) :
    Reduces S see n ((2 * u + 1) * N) .one
      ((S.Of fun p => (x p, y p, y' p, w' p, s p)).mul (S.Of fun p => (x p, y' p, w p, φ p, s p))) := by
  have := Nat.le_mul_of_pos_left l hu
  have no_y (i : Fin u) : Fits Prod.snd n fun p => (x p, without i (y p), y' p, w p, w' p, φ p, s p) :=
    (((Fits.bits x).pair ((Fits.without i y).pair ((Fits.bits w).pair ((Fits.bits w').pair fits)))).mono (by omega)).imp (by read_off)
  have no_x : Fits Prod.snd n fun p => (y p, y' p, M.write (x p) (y p) (w p), M'.write (x p) (y' p) (w' p), φ p, s p) :=
    (((Fits.words y).pair ((Fits.bits fun p => M.write (x p) (y p) (w p)).pair
      ((Fits.bits fun p => M'.write (x p) (y' p) (w' p)).pair fits))).mono (by omega)).imp (by read_off)
  refine .three_kinds (fun i => .of_fits (no_y i) pos) (.of_fits no_x pos) left ?_
  rintro e _ ⟨e₁, e₂, P, Q, le, hP, hQ, rfl⟩
  obtain ⟨P₀, Q₀, T, Q', hP₀, hQ₀, hT, hQ', eq⟩ := two_factors M M' x y y' w w' φ s hP hQ
  exact ⟨T, P₀ * Q₀, fun j => P₀ * Q' j, fun i => view_mono (hT i) le, view_mono (view_mul (view_imp hP₀ (by read_off)) hQ₀) le,
    fun j => ⟨e₁, e₂, P₀, Q' j, le, view_imp hP₀ (by read_off), hQ' j, rfl⟩, eq⟩

/-- Two groups of u blocks. -/
abbrev Team (u f : ℕ) : Type := (Fin u → V f) × (Fin u → V f)

/-- Each block of the team has a player who knows everything else. -/
structure Setting.HasPlayers (S : Setting Ω (Z × Team u f)) (see : ι → Ω → Seen) : Prop where
  first : ∀ j, S.Known see fun p => (p.1, without j p.2.1, p.2.2)
  second : ∀ j, S.Known see fun p => (p.1, p.2.1, without j p.2.2)

theorem pairs_eq {κ : Type} {b b' : κ → α} {w w' : κ → β} : ((fun j => (b j, w j)) = fun j => (b' j, w' j)) ↔ b = b' ∧ w = w' := by
  simp [funext_iff, forall_and]

/-- **Lemma 15.3.** The address consists of two parts of a bits and a rest of m bits. The product of two factors that
each ignore one part reduces to lists that are l bits shorter. -/
theorem two_to_one {S : Setting Ω (Z × Team u f)} (players : S.HasPlayers see) (referee : ∀ l, 0 < l → l ≤ a → HasReferee u l)
    (hu : 0 < u) (hl : 0 < l) (hf : f ≤ l) (long : (3 * u + 1) * ((3 * u + 1) * l) ≤ a) (c₀ c₁ : Z → V a) {r : Z → α}
    (fits : Fits Prod.snd m fun p : Z × Team u f => r p.1) (short : 2 * a + m ≤ n + l) :
    Reduces S see n ((2 * u + 1) * ((2 * u + 1) * 1)) .one
      ((S.Of fun p => (c₁ p.1, r p.1, p.2)).mul (S.Of fun p => (c₀ p.1, r p.1, p.2))) := by
  -- The first use works with strings of k bits, and the second with strings of l bits.
  obtain ⟨k, hk⟩ : ∃ k, k = l + (u * l + u * l) := ⟨_, rfl⟩
  have room : 3 * (u * k) + k ≤ a := le_trans (le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_left (3 * u + 1)
    (show k ≤ _ by rw [add_one_mul, mul_assoc]; omega))) long
  have masks : u * (u * l) ≤ u * k := Nat.mul_le_mul_left u (by omega)
  have := Nat.le_mul_of_pos_left (u * l) hu
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  obtain ⟨M⟩ := exists_message (referee k (by omega) (by omega)) (V k) (card_strings k).le
  obtain ⟨M'⟩ := exists_message (referee k (by omega) (by omega)) (V f × V (u * l))
    ((card_pair (card_strings _) (card_strings _)).trans_le (pow (by omega)))
  obtain ⟨M₂⟩ := exists_message (referee l hl (by omega)) (V l) (card_strings l).le
  obtain ⟨M₂'⟩ := exists_message (referee l hl (by omega)) (V f) ((card_strings f).trans_le (pow hf))
  -- The first part contains φ = (x₂, y₂, w₂) and w. The second contains x, y, w' and one mask for each block.
  obtain ⟨A, r₀, det₀⟩ := exists_cut _ (card_pair (card_pair (card_strings l) (card_pair (card_words u l) (card_strings (u * l))))
    (card_strings (u * k))) c₀
  obtain ⟨B, r₁, det₁⟩ := exists_cut _ (card_pair (card_pair (card_strings k) (card_pair (card_words u k) (card_strings (u * k))))
    (card_words u (u * l))) c₁
  obtain ⟨x₂, y₂, w₂, w, rfl⟩ : ∃ (x₂ : Z → V l) (y₂ : Z → Fin u → V l) (w₂ : Z → V (u * l)) (w : Z → V (u * k)),
    A = fun z => ((x₂ z, y₂ z, w₂ z), w z) := ⟨fun z => (A z).1.1, fun z => (A z).1.2.1, fun z => (A z).1.2.2, fun z => (A z).2, rfl⟩
  obtain ⟨x, y, w', mask, rfl⟩ : ∃ (x : Z → V k) (y : Z → Fin u → V k) (w' : Z → V (u * k)) (mask : Z → Fin u → V (u * l)),
    B = fun z => ((x z, y z, w' z), mask z) := ⟨fun z => (B z).1.1, fun z => (B z).1.2.1, fun z => (B z).1.2.2, fun z => (B z).2, rfl⟩
  simp only [Prod.mk.injEq] at det₀ det₁
  clear pow referee long
  have rest := (Fits.bits fun p : Z × Team u f => r₀ p.1).pair ((Fits.bits fun p : Z × Team u f => r₁ p.1).pair fits)
  obtain ⟨y', all, others⟩ : ∃ y' : Z × Team u f → Fin u → V f × V (u * l), (∀ p q, y' p = y' q ↔ p.2.1 = q.2.1 ∧ mask p.1 = mask q.1) ∧
      ∀ j p q, without j (y' p) = without j (y' q) ↔ without j p.2.1 = without j q.2.1 ∧ without j (mask p.1) = without j (mask q.1) :=
    ⟨fun p j => (p.2.1 j, mask p.1 j), fun _ _ => pairs_eq, fun _ _ _ => pairs_eq⟩
  refine (reduces_of_two_factors M M' (x ·.1) (y ·.1) y' (w ·.1) (w' ·.1) (fun p => (x₂ p.1, y₂ p.1, w₂ p.1))
    (fun p => (p.2.2, r₀ p.1, r₁ p.1, r p.1)) hu (by omega)
    (((Fits.words fun p : Z × Team u f => mask p.1).pair ((Fits.bits fun p : Z × Team u f => x₂ p.1).pair
      ((Fits.words fun p : Z × Team u f => y₂ p.1).pair ((Fits.bits fun p : Z × Team u f => w₂ p.1).pair rest)))).imp
        (by simp only [Prod.mk.injEq, all]; grind)) (by omega) fun j => ?_).views
    (fun p q => by have := @Prod.ext _ _ p.2 q.2; simp only [Prod.mk.injEq, all]; grind)
    (fun p q => by have := @Prod.ext _ _ p.2 q.2; simp only [Prod.mk.injEq, all]; grind)
  -- The factor that ignores block j and its mask now plays the first role.
  clear det₀ det₁
  refine ((reduces_of_two_factors M₂ M₂' (x₂ ·.1) (y₂ ·.1) (·.2.2) (mask ·.1 j) (w₂ ·.1) (·.2.1 j)
    (fun p => (without j p.2.1, without j (mask p.1), x p.1, y p.1, w p.1, w' p.1, r₀ p.1, r₁ p.1, r p.1)) hu Nat.one_pos
    (((Fits.without j fun p : Z × Team u f => mask p.1).pair ((Fits.bits fun p : Z × Team u f => x p.1).pair
      ((Fits.words fun p : Z × Team u f => y p.1).pair ((Fits.bits fun p : Z × Team u f => w p.1).pair
        ((Fits.bits fun p : Z × Team u f => w' p.1).pair rest))))).imp (by read_off)) (by omega)
    fun j' => .of_known ((players.first j).imp (by read_off))
      ((players.second j').imp fun p q h => by simp only [Prod.mk.injEq] at h; simp only [h.1, h.2.1, h.2.2])).views ?_ ?_).swap
  · simp only [Prod.mk.injEq, others]; grind
  · intro p q
    have := eq_of_without (i := j) (y := p.2.1) (y' := q.2.1)
    have := eq_of_without (i := j) (y := mask p.1) (y' := mask q.1)
    simp only [Prod.mk.injEq, all]; grind

end NearLinearGoldreich.Shortening
