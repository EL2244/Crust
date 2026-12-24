import RandomWiring.Network.Locality

/-!
# Collisions reveal key words

The attacker sees an inner word only through an unknown bijection, so all it learns is which of its inputs collide. That
is enough: the collisions after an S-box determine the key word before it (Lemma 9.4). Both families of plaintexts use
this at a node where the paths of two varying words meet.
-/

noncomputable section
namespace RandomWiring
open Complexity Function Network

variable {F : Type} [Words F] {a h : ℕ}

/-- The two maps have the same collisions. -/
def SameCollisions {X Y : Type} (f g : X → Y) : Prop := ∀ x x', f x = f x' ↔ g x = g x'

/-- **Lemma 9.4.** A shift `d ≠ 0` in front of the S-box changes the collisions of a sum with a second varying word. -/
theorem Admissible.eq_zero_of_sameCollisions {S : Equiv.Perm F} {M : Matrix (Fin a) (Fin a) F} (adm : Admissible S M)
    {α d : F} {φ π π' : F → F} (α_ne : α ≠ 0) (φ_onto : Surjective φ) (π_onto : Surjective π)
    (same : SameCollisions (fun p : F × F => α * S (φ p.1) + π p.2) fun p => α * S (φ p.1 + d) + π' p.2) : d = 0 := by
  by_contra d_ne
  obtain ⟨p, q, nonAffine⟩ := adm.nonAffine d d_ne
  obtain ⟨y₀, at_y₀⟩ := π_onto 0
  obtain ⟨y₁, at_y₁⟩ := π_onto (α * q)
  -- Adding `q` after the S-box is undone by passing from `y₁` to `y₀`, so it has a constant effect on the shifted
  -- S-box.
  have collision (p : F) : α * S (S.symm (p + q) + d) + π' y₀ = α * S (S.symm p + d) + π' y₁ := by
    obtain ⟨x₀, at_x₀⟩ := φ_onto (S.symm (p + q))
    obtain ⟨x₁, at_x₁⟩ := φ_onto (S.symm p)
    simpa only [at_x₀, at_x₁] using (same (x₀, y₀) (x₁, y₁)).1 (by simp [at_x₀, at_x₁, at_y₀, at_y₁, mul_add])
  have at_zero := collision 0
  rw [zero_add] at at_zero
  refine nonAffine ?_
  show S (S.symm (p + q) + d) = S (S.symm p + d) + S (S.symm q + d) + S (S.symm 0 + d)
  rw [← CharTwo.sub_eq_add _ (S (S.symm 0 + d))]
  exact mul_left_cancel₀ α_ne (by linear_combination collision p - at_zero)

/-- The collisions at one output of a node determine the key words at all its inputs. -/
theorem Admissible.eq_of_sameCollisions {S : Equiv.Perm F} {M : Matrix (Fin a) (Fin a) F} (adm : Admissible S M)
    {i : Fin a} {d d' : Fin a → F}
    (same : SameCollisions (fun z : Fin a → F => ∑ j, M i j * S (z j + d j)) fun z => ∑ j, M i j * S (z j + d' j)) :
    d = d' := by
  funext j
  obtain ⟨j', ne⟩ := Fintype.exists_ne_of_one_lt_card (by simpa using Nat.lt_of_succ_lt adm.three_le) j
  -- Vary the inputs `j` and `j'` only.
  let z (p : F × F) : Fin a → F := Pi.single j p.1 + Pi.single j' p.2
  let rest (d : Fin a → F) (y : F) : F := M i j' * S (y + d j') + ∑ k ∈ (Finset.univ.erase j).erase j', M i k * S (d k)
  have split (d : Fin a → F) (p) : ∑ k, M i k * S (z p k + d k) = M i j * S (p.1 + d j) + rest d p.2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ (by simpa using ne : j' ∈ _)]
    refine congrArg₂ _ (by simp [z, ne.symm]) (congrArg₂ _ (by simp [z, ne]) (Finset.sum_congr rfl fun k mem => ?_))
    obtain ⟨ne', ne⟩ : k ≠ j' ∧ k ≠ j := by simpa using mem
    simp [z, ne, ne']
  have onto : Surjective (rest d) := Finite.injective_iff_surjective.1 fun y y' eq => by
    simpa [rest, adm.mds.ne_zero] using eq
  refine (sub_eq_zero.1 (adm.eq_zero_of_sameCollisions (π' := rest d') (adm.mds.ne_zero i j)
    (φ := (· + d j)) (add_right_surjective _) onto fun p p' => ?_)).symm
  have shift (x : F) : x + d j + (d' j - d j) = x + d' j := by ring
  simpa only [split, shift] using same (z p) (z p')

/-! ## Two paths that meet -/

/-- The only path from `u` to `τ` passes through every wire between them. -/
theorem Wiring.OnePath.prefix {W : Wiring a h} {t k : ℕ} {u τ : Position a h} (one : W.OnePath t u τ)
    {ξ ω : List (Fin a)} (level : t = k + ξ.length) (below : W.Below k u (W.down τ ξ)) (length : ω.length = t)
    (ends : W.down τ ω = u) : ξ <+: ω := by
  obtain ⟨ρ, rfl, ends'⟩ := below
  exact ⟨ρ, one.unique ⟨by rw [List.length_append]; omega, by rw [W.down_append, ends']⟩ ⟨length, ends⟩⟩

/-- It enters each node on the way at only one input. -/
theorem Wiring.OnePath.not_below {W : Wiring a h} {t k : ℕ} {u τ : Position a h} (one : W.OnePath t u τ)
    {w : Position a h} {n : ℕ} (stem : W.Below n w τ) (level : t = k + 1 + n) {j j' : Fin a}
    (below : W.Below k u (W (w.1, j))) (ne : j' ≠ j) : ¬W.Below k u (W (w.1, j')) := by
  obtain ⟨ξ, rfl, rfl⟩ := stem
  obtain ⟨ρ, length, ends⟩ := below
  rintro ⟨ρ', length', ends'⟩
  have same : ξ ++ j' :: ρ' = ξ ++ j :: ρ :=
    one.unique ⟨by simp; omega, by rwa [W.down_append]⟩ ⟨by simp; omega, by rwa [W.down_append]⟩
  exact ne (List.cons.inj (List.append_cancel_left same)).1

/-- The wires `u` and `u'` each have only one path to the wire `τ`, which lies `t` levels higher. After `k` levels these
paths enter the node that writes `w`, at two different inputs of which the first is `j`. -/
structure Wiring.Meet (W : Wiring a h) (t : ℕ) (τ u u' : Position a h) (k : ℕ) (w : Position a h) (j : Fin a) :
    Prop where
  one : W.OnePath t u τ
  one' : W.OnePath t u' τ
  stem : ∃ n, t = k + 1 + n ∧ W.Below n w τ
  left : W.Below k u (W (w.1, j))
  right : ∃ j', j' ≠ j ∧ W.Below k u' (W (w.1, j'))

namespace Network
variable {N : Network F a h} {κ κ' : RoundKeys F a h} {ℓ t k : ℕ} {s s' : State F a h} {τ u u' w : Position a h}
  {j : Fin a}

variable (N) in
/-- The value of `τ`, as a function of two words that are added to the state `s` at `u` and `u'`. -/
def response (κ : RoundKeys F a h) (ℓ t : ℕ) (τ u u' : Position a h) (s : State F a h) (δ : F × F) : F :=
  N.rounds κ ℓ t (s + Pi.single u δ.1 + Pi.single u' δ.2) τ

/-- The wire where the paths meet has the same collisions as `τ`. -/
theorem sameCollisions_meet (mds : IsMDS N.M) (meet : N.W.Meet t τ u u' k w j) :
    SameCollisions (N.response κ ℓ t τ u u' s) (N.response κ ℓ (k + 1) w u u' s) := by
  obtain ⟨one, one', ⟨_, level, ξ, rfl, rfl⟩, ⟨ρ, length, ends⟩, j', -, ρ', length', ends'⟩ := meet
  refine fun δ δ' => rounds_eq_iff_of_through mds ξ level fun ω long differ => ?_
  by_cases first : N.W.down τ ω = u
  · exact one.prefix level ⟨j :: ρ, congrArg (· + 1) length, ends⟩ long first
  · refine one'.prefix level ⟨j' :: ρ', congrArg (· + 1) length', ends'⟩ long ?_
    by_contra second
    simp [first, second] at differ

/-- If two encryptions differ by a constant `d` at the first of the two inputs, and `τ` has the same collisions in both,
then `d = 0`. -/
theorem eq_zero_of_meet (adm : Admissible N.S N.M) (meet : N.W.Meet t τ u u' k w j) {d : F}
    (shift : ∀ δ, N.rounds κ' ℓ k (s' + Pi.single u δ) (N.W (w.1, j)) =
      N.rounds κ ℓ k (s + Pi.single u δ) (N.W (w.1, j)) + d)
    (same : SameCollisions (N.response κ ℓ t τ u u' s) (N.response κ' ℓ t τ u u' s')) : d = 0 := by
  obtain ⟨n, level, stem⟩ := meet.stem
  obtain ⟨j', ne, right⟩ := meet.right
  -- The value of `w` is a function of the first word, which ends in an S-box, plus a function of the second.
  let φ (κ : RoundKeys F a h) (s : State F a h) (δ : F) := N.rounds κ ℓ k (s + Pi.single u δ) (N.W (w.1, j))
  let π (κ : RoundKeys F a h) (s : State F a h) (δ' : F) :=
    N.response κ ℓ (k + 1) w u u' s (0, δ') - N.M w.2 j * N.S (φ κ s 0)
  have split (κ s) (δ : F × F) : N.response κ ℓ (k + 1) w u u' s δ = N.M w.2 j * N.S (φ κ s δ.1) + π κ s δ.2 := by
    have change := rounds_succ_sub (N := N) (κ := κ) (ℓ := ℓ) (t := k) (v := w)
      (s := s + Pi.single u δ.1 + Pi.single u' δ.2) (s' := s + Pi.single u 0 + Pi.single u' δ.2) j fun i ne => by
        rw [add_right_comm s, add_right_comm s (Pi.single u 0)]
        simp only [rounds_add_single (meet.one.not_below stem level meet.left ne)]
    simp only [rounds_add_single (meet.one'.not_below stem level right ne.symm)] at change
    simp only [response, φ, π]
    linear_combination change
  have φ_onto : Surjective (φ κ s) := Finite.injective_iff_surjective.1 fun δ δ' eq =>
    (bijective_of_onePath adm.mds meet.one κ ℓ s).1 <| by
      simpa [response] using (sameCollisions_meet (κ := κ) (ℓ := ℓ) (s := s) adm.mds meet (δ, 0) (δ', 0)).2
        (by rw [split, split, eq])
  have π_onto : Surjective (π κ s) := Finite.injective_iff_surjective.1 fun δ δ' eq =>
    (bijective_of_onePath adm.mds meet.one' κ ℓ s).1 <| by
      simpa [response] using (sameCollisions_meet (κ := κ) (ℓ := ℓ) (s := s) adm.mds meet (0, δ) (0, δ')).2
        (by rw [split, split, eq])
  refine adm.eq_zero_of_sameCollisions (π' := π κ' s') (adm.mds.ne_zero w.2 j) φ_onto π_onto fun δ δ' => ?_
  have same := same δ δ'
  rw [sameCollisions_meet adm.mds meet, sameCollisions_meet adm.mds meet, split, split, split, split] at same
  simpa only [show ∀ δ, φ κ' s' δ = φ κ s δ + d from shift] using same

end Network
end RandomWiring
