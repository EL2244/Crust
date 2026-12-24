import LearningDnf.Juntas.Strings

/-! # One scheme from many candidates

At the security parameter t there are t candidates, all computed by one polynomial-time algorithm and all correct. Which
of them is secure may depend on the size of the attacker. Sharing the message among all of them gives a scheme that
resists every polynomial size. -/

noncomputable section
namespace LearningDnf.Juntas
open Pke Pke.Unif Filter
open Pke.Cca (System)
open Pke.IndependentFactors (UCca)

/-- The code of a pair (t, i) with i < t, both in unary. -/
abbrev candidateCode : (Σ t, Fin t) → Unif.Tree := ext Coded.enc fun t => Fin t

theorem passive_encryption_of_equal_lengths {B : ℕ → ℕ}
    {E : ∀ t, Fin t → System (V (B t)) (V (B t)) (V (B t)) F2 (V (B t))} (length : PTime Coded.enc B)
    (time : UCca candidateCode fun p => E p.1 p.2) (secure : ∀ j, ∀ᶠ t in atTop, SecureAt (combine (E t)) (t ^ j)) :
    PassiveSchemeExists := by
  -- A candidate can be called from within any polynomial-time computation.
  have key (α : Type) (e : α → Unif.Tree) (t : α → ℕ) (i : ∀ a, Fin (t a)) (ω : ∀ a, V (B (t a))) (ht : PTime e t) (hi : PTime e i)
      (hω : PTime e ω) : PTime e fun a => (E (t a) (i a)).key (ω a) :=
    time.key.pull (fun a => ⟨⟨t a, i a⟩, ω a⟩) ((PTree.node ht hi).node hω)
  have encrypt (α : Type) (e : α → Unif.Tree) (t : α → ℕ) (i : ∀ a, Fin (t a)) (k r : ∀ a, V (B (t a))) (μ : α → F2) (ht : PTime e t)
      (hi : PTime e i) (hk : PTime e k) (hμ : PTime e μ) (hr : PTime e r) :
      PTime e fun a => (E (t a) (i a)).enc (k a) (μ a) (r a) :=
    time.enc.pull (fun a => ⟨⟨t a, i a⟩, k a, μ a, r a⟩) ((PTree.node ht hi).node (hk.pair (hμ.pair hr)))
  have decrypt (α : Type) (e : α → Unif.Tree) (t : α → ℕ) (i : ∀ a, Fin (t a)) (ω c : ∀ a, V (B (t a))) (ht : PTime e t)
      (hi : PTime e i) (hω : PTime e ω) (hc : PTime e c) : PTime e fun a => (E (t a) (i a)).dec (ω a) (c a) :=
    time.dec.pull (fun a => ⟨⟨t a, i a⟩, ω a, c a⟩) ((PTree.node ht hi).node (hω.pair hc))
  have parameter : PTime (Coded.enc : ℕ → Unif.Tree) fun t => t := .self
  have lists := PSpace.arrow (.fin parameter) (.cube length)
  refine passive_encryption_of_spaces ⟨fun t => Fin t → V (B t)⟩ ⟨fun t => Fin t → V (B t)⟩ ⟨fun t => V t × (Fin t → V (B t))⟩
    ⟨fun t => F2 × (Fin t → V (B t))⟩ (fun t => combine (E t))
    ⟨lists, lists, (PSpace.cube parameter).prod lists, (PSpace.const F2).prod lists⟩ ?_ ?_ ?_ secure
  · show PTime (ext Coded.enc fun t => Fin t → V (B t)) fun p (i : Fin p.1) => ((E p.1 i).key (p.2 i) : V (B p.1))
    ptime [key]
  · show PTime (ext Coded.enc fun t => (Fin t → V (B t)) × F2 × V t × (Fin t → V (B t))) fun p =>
      (p.2.2.1 + ∑ i, p.2.2.2.1 i, fun i : Fin p.1 => ((E p.1 i).enc (p.2.1 i) (p.2.2.2.1 i) (p.2.2.2.2 i) : V (B p.1)))
    ptime [encrypt]
  · show PTime (ext Coded.enc fun t => (Fin t → V (B t)) × F2 × (Fin t → V (B t))) fun p =>
      ((1 : F2), p.2.2.1 + ∑ i, ((E p.1 i).dec (p.2.1 i) (p.2.2.2 i)).2)
    ptime [decrypt]

theorem passive_encryption_of_candidates {ω k r c : (Σ t, Fin t) → ℕ}
    {E : ∀ p, System (V (ω p)) (V (k p)) (V (r p)) F2 (V (c p))} (time : UCca candidateCode E)
    (all_correct : ∀ j, ∀ᶠ t in atTop, ∀ i, (E ⟨t, i⟩).Correct (1 / (t ^ j : ℕ)))
    (one_secure : ∀ j, ∀ᶠ t in atTop, ∃ i, ∃ S ≥ t ^ j, ∃ ε : ℝ, (E ⟨t, i⟩).Secure S ε ∧ ε ≤ 1 / (t ^ j : ℕ)) :
    PassiveSchemeExists := by
  -- Pad all candidates to one length B. This costs a factor t^(2a) in the size of the attacker.
  obtain ⟨b, polynomial, le⟩ := (((time.secret.pbound.add time.key_len.pbound).add time.coins.pbound).add
    time.text.pbound).exists_forall_le (Listed.fin (e := (Coded.enc : ℕ → Unif.Tree)) .self).bounded
  obtain ⟨B, length, le'⟩ := polynomial.exists_ptime
  obtain ⟨E', time', padded⟩ := time.exists_pad (B := fun p => B p.1) length.weaken fun p => (le p).trans (le' p.1)
  obtain ⟨a, cost⟩ := ((PBound.const 4).mul length.pbound).add (.const 4)
  refine passive_encryption_of_equal_lengths (E := fun t i => E' ⟨t, i⟩) length time' fun j => ?_
  filter_upwards [all_correct (j + 1), one_secure (j + 1 + 2 * a), eventually_ge_atTop 3] with t correct secure three_le
  obtain ⟨i, S, size, ε, secure, advantage⟩ := secure
  have pos : 0 < t ^ j := Nat.pow_pos (by omega)
  have room : (t ^ j + 1) * (4 * B t + 4) ≤ t ^ (j + 1 + 2 * a) := by
    rw [pow_add t (j + 1), pow_succ]
    exact Nat.mul_le_mul (by nlinarith) ((cost t).trans (pow_le_pow_mul (by rw [size_enc_nat]; nlinarith) a))
  constructor
  · refine le_trans (combine_correct fun i => (padded ⟨t, i⟩).1 _ (correct i)) (le_of_eq ?_)
    have : (0 : ℝ) < t := Nat.cast_pos.2 (by omega)
    rw [Fintype.card_fin, pow_succ]
    push_cast
    field_simp
  · refine combine_hides (i₀ := i) <|
      Indist.mono (hides_of_secure ((padded ⟨t, i⟩).2 _ _ _ secure (room.trans size))) le_rfl (advantage.trans ?_)
    exact one_div_le_one_div_of_le (Nat.cast_pos.2 pos) (Nat.cast_le.2 (Nat.pow_le_pow_right (by omega) (by omega)))

end LearningDnf.Juntas
