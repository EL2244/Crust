import BraidConjugacy.Rotation.FindRing

/-!
# Conjugating one rotation to another

Two `q`-th roots of the full twist are conjugate, and every bijection of the pegs that takes the permutation of one to
that of the other comes from a conjugator. We peel any ring off the first root, peel the corresponding ring off the
second, and continue inside. The bijection is given as the permutation of a braid word, so that it can be restricted by
deleting strands.
-/

noncomputable section

namespace BraidConjugacy.Rotation

open FreeGroup hiding map_mul
open Finset Complexity

variable {m n q k : ℕ} {d d' o : Word} {δ δ' ω : Braid}

/-- A root with its number of strands and its order, a second root, and a word for the bijection. -/
abbrev Pair : Type := (ℕ × ℕ × Word) × Word × Word

/-- A word that shows the ring of the second root which corresponds to the chosen ring of the first. -/
def matchingRing (p : Pair) : Word :=
  if p.1.1 ≤ 1 then [] else
    let w := allRings p.1.1 (p.1.1, p.1.2.1, p.2.1)
    ringThrough p.1.1 p.1.2.1 p.2.1 w (perm (braid (invRev w ++ p.2.2 ++ someRing p.1.1 p.1.2.1 p.1.2.2)) (p.1.1 - 1))

/-- Deleting the strands of the two rings. -/
def peelPair (p : Pair) : Pair :=
  (peel p.1, deleteWord (braid (matchingRing p) • range (p.1.1 - p.1.2.1)) p.2.1,
    deleteWord (braid (someRing p.1.1 p.1.2.1 p.1.2.2) • range (p.1.1 - p.1.2.1)) p.2.2)

/-- The word that takes the first `k` rings of one root to the corresponding rings of the other. -/
def matchRings (k : ℕ) (p : Pair) : Word :=
  collect matchingRing peelPair k p ++ invRev (collect (fun p => someRing p.1.1 p.1.2.1 p.1.2.2) peelPair k p)

theorem matchRings_succ (k : ℕ) (p : Pair) :
    matchRings (k + 1) p = matchingRing p ++ matchRings k (peelPair p) ++ invRev (someRing p.1.1 p.1.2.1 p.1.2.2) := by
  simp [matchRings, collect_succ, invRev]

@[polytime] theorem polyTime_matchRings : PolyTime fun p : ℕ × Pair => matchRings p.1 p.2 := by
  have ring : PolyTime matchingRing := by unfold matchingRing; polytime
  have step : PolyTime peelPair := by unfold peelPair; polytime
  have shrinks (p : Pair) : (enc (peelPair p)).size ≤ (enc p).size :=
    Nat.succ_le_succ (Nat.add_le_add (size_peel_le p.1)
      (Nat.succ_le_succ (Nat.add_le_add (size_deleteWord_le _ p.2.1) (size_deleteWord_le _ p.2.2))))
  have := polyTime_collect ring step shrinks
  have := polyTime_collect (out := fun p : Pair => someRing p.1.1 p.1.2.1 p.1.2.2) (by polytime) step shrinks
  unfold matchRings; polytime

theorem matchRings_of_le_one {p : Pair} (h : p.1.1 ≤ 1) : matchRings k p = [] := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [matchRings_succ, ih ((Nat.sub_le _ _).trans h), matchingRing, ite_eq_left h, someRing, ite_eq_left h]; rfl

theorem perm_pow_of_semiconj (h : SemiconjBy (perm ω) (perm δ) (perm δ')) (k i : ℕ) :
    perm ω (perm (δ ^ k) i) = perm (δ' ^ k) (perm ω i) := by
  simpa using DFunLike.congr_fun (h.pow_right k).eq i

/-- A bijection that matches the last pegs of two rings matches all their pegs. -/
theorem HasRing.perm_eq (h : HasRing m q δ) (h' : HasRing m q δ') (hω : ω ∈ Br 0 (m + q))
    (semi : SemiconjBy (perm ω) (perm δ) (perm δ')) (last : perm ω (m + q - 1) = m + q - 1) :
    (∀ i, m ≤ i → perm ω i = i) ∧ ω • range m = range m := by
  have fixed (i : ℕ) (le : m ≤ i) : perm ω i = i := by
    obtain lt | ge := lt_or_ge i (m + q)
    · have := perm_pow_of_semiconj semi (m + q - 1 - i) (m + q - 1)
      rwa [last, h.perm_pow_last (by omega), h'.perm_pow_last (by omega),
        show m + q - 1 - (m + q - 1 - i) = i by omega] at this
    · exact perm_of_outside hω (.inr ge)
  refine ⟨fixed, smul_strands_eq_self fun i hi => mem_range.2 (lt_of_not_ge fun le => ?_)⟩
  have := (perm ω).injective (fixed _ le)
  have := mem_range.1 hi
  omega

theorem matchingRing_spec (h' : IsRoot (m + q) q (braid d')) (ho : braid o ∈ Br 0 (m + q)) (two : 2 ≤ m + q)
    (semi : SemiconjBy (perm (braid o)) (perm (braid d)) (perm (braid d')))
    (shows : ShowsRing m q (braid d) (braid (someRing (m + q) q d))) :
    ∀ b, b = matchingRing ((m + q, q, d), d', o) → OnStrands 0 (m + q) b ∧ ShowsRing m q (braid d') (braid b) ∧
      perm ((braid b)⁻¹ * braid o * braid (someRing (m + q) q d)) (m + q - 1) = m + q - 1 := by
  intro b eq
  obtain ⟨mem, petals⟩ := allRings_spec h' le_rfl
  rw [matchingRing, ite_eq_right (show ¬ m + q ≤ 1 by omega)] at eq
  simp only [braid_append, braid_invRev] at eq
  generalize braid (someRing (m + q) q d) = β at shows eq
  have lt :=
    (perm_mem_interval (mul_mem (mul_mem (inv_mem mem) ho) shows.mem) (Nat.zero_le _) (show m + q - 1 < _ by omega)).2
  obtain ⟨strands, hollow, ring⟩ := ringThrough_spec h' mem lt b eq
  have peg (μ : Braid) : perm μ (perm (μ⁻¹ * braid o * β) (m + q - 1)) = perm (braid o) (perm β (m + q - 1)) := by simp
  obtain ⟨ring, last⟩ := ring <| petals _ lt fun k h₁ h₂ e => by
    rw [peg, ← perm_pow_of_semiconj semi, (perm _).injective.eq_iff] at e
    have := shows.hasRing.perm_pow_last h₂
    rw [inv_conj_pow, map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, e] at this
    simp at this
    omega
  rw [peg] at last
  exact ⟨strands, ⟨strands.mem, ring, hollow⟩, by simp [← last]⟩

/-- **Proposition 18.3(b), for one root.** -/
theorem matchRings_spec (h : IsRoot n q (braid d)) (h' : IsRoot n q (braid d')) (ho : braid o ∈ Br 0 n)
    (semi : SemiconjBy (perm (braid o)) (perm (braid d)) (perm (braid d'))) (hk : n ≤ k) :
    ∀ ψ, ψ = matchRings k ((n, q, d), d', o) →
      OnStrands 0 n ψ ∧ SemiconjBy (braid ψ) (braid d) (braid d') ∧ perm (braid ψ) = perm (braid o) := by
  induction n using Nat.strong_induction_on generalizing k d d' o with | _ n ih => ?_
  rintro _ rfl
  have pos := h.pos
  obtain few | two := le_or_gt n 1
  · rw [matchRings_of_le_one few, eq_one_of_mem_Br h.mem few, eq_one_of_mem_Br h'.mem few, eq_one_of_mem_Br ho few]
    exact ⟨onStrands_nil, .one_right _, rfl⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  obtain ⟨m, rfl, strands, shows⟩ := someRing_spec h two
  obtain ⟨strands', shows', last⟩ := matchingRing_spec h' ho two semi shows _ rfl
  simp only [matchRings_succ, peelPair, peel, Nat.add_sub_cancel, braid_append, braid_invRev, onStrands_append,
    onStrands_invRev, strands, strands', true_and, and_true]
  generalize braid (someRing (m + q) q d) = β, braid (matchingRing _) = β' at shows shows' last
  have semi₁ : SemiconjBy (perm (β'⁻¹ * braid o * β)) (perm (β⁻¹ * braid d * β)) (perm (β'⁻¹ * braid d' * β')) := by
    simpa [SemiconjBy, mul_assoc] using congrArg (· * perm β) semi.eq
  obtain ⟨outside, inside⟩ :=
    shows.hasRing.perm_eq shows'.hasRing (mul_mem (mul_mem (inv_mem shows'.mem) ho) shows.mem) semi₁ last
  have e := (braid_deleteWord (β • range m) d).trans shows.delete_eq.symm
  have e' := (braid_deleteWord (β' • range m) d').trans shows'.delete_eq.symm
  have eo := (braid_deleteWord (β • range m) o).trans (delete_between shows.hollow shows'.hollow inside).symm
  have same : perm (delete (range m) (β'⁻¹ * braid o * β)) = perm (β'⁻¹ * braid o * β) := Equiv.ext fun i =>
    (lt_or_ge i m).elim (perm_delete_range inside) fun le =>
      (perm_of_outside (delete_range_mem m _) (.inr le)).trans (outside i le).symm
  obtain ⟨strands₁, conj, perm₁⟩ := ih m (by omega) (k := k) (e ▸ shows.hasRing.isRoot_delete)
    (e' ▸ shows'.hasRing.isRoot_delete) (eo ▸ delete_range_mem m _) (by
      rw [e, e', eo, same]
      refine Equiv.ext fun i => ?_
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      obtain lt | le := lt_or_ge i m
      · have lt' : perm (β'⁻¹ * braid o * β) i < m := mem_range.1 (inside ▸ perm_mem_smul.2 (mem_range.2 lt))
        rw [perm_delete_range shows.hasRing.inside.1 lt, perm_delete_range shows'.hasRing.inside.1 lt']
        exact DFunLike.congr_fun semi₁.eq i
      · simp only [perm_of_outside (delete_range_mem m _) (.inr le), outside i le]) (by omega) _ rfl
  rw [e, e'] at conj
  refine ⟨strands₁.mono le_rfl (by omega), ?_, ?_⟩
  · simpa [SemiconjBy, mul_assoc] using congrArg (β' * · * β⁻¹) (shows.hasRing.conj shows'.hasRing strands₁.mem conj)
  · rw [map_mul, map_mul, perm₁, eo, same]
    simp [mul_assoc]

end BraidConjugacy.Rotation
