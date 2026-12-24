import Mathlib
import WindowTheorem

open Finset Classical

/-! ### The binding game of the cascade, with its lists, and Lemma 5 joined to Theorem 5 -/
namespace SpotCheckBinding.CascadeBinding
variable {M : ℕ} {n σ : ℕ → ℕ} {X : Type} {J : ℕ}

/-- A batch challenge: one call in each stratum. -/
abbrev Coin (n : ℕ → ℕ) (J : ℕ) := ∀ s : Fin J, Fin (n s)

variable (M n σ X J) in
/-- An attacker with Nc attempts. It makes N half-steps and commits batch j at time tm j. Its moves
before that time and the batch itself do not depend on challenge j. -/
structure Attacker (Nc : ℕ) where
  N : ℕ
  tm : Fin Nc → ℕ
  tm_le : ∀ j, tm j ≤ N
  move : (Fin Nc → Coin n J) → ℕ → DB n σ X → Move n X
  com : (Fin Nc → Coin n J) → Fin Nc → DB n σ X → Finset (Z M n σ J)
  fresh : ∀ j c c', (∀ i ≠ j, c i = c' i) →
    (∀ t < tm j, move c t = move c' t) ∧ com c j = com c' j

variable {Nc : ℕ} (a : Attacker M n σ X J Nc) (c : Fin Nc → Coin n J) (G : Orc n σ X J)
/-- The database at time t. -/
noncomputable def Attacker.db (t : ℕ) : DB n σ X := run (a.move c) G t
/-- The batch of attempt j. -/
noncomputable def Attacker.batch (j : Fin Nc) : Finset (Z M n σ J) := a.com c j (a.db c G (a.tm j))

/-- The string u of a transcript. -/
def str : ∀ s, Z M n σ s → Fin (2 ^ M)
  | 0, u => u
  | s + 1, z => str s z.1
/-- The prefixes of a transcript. -/
noncomputable def prefixes (z : Z M n σ J) : ∀ s, Z M n σ s := (exists_chain J z).choose

variable [Fintype X] (E : ∀ s, Fin (n s) → Z M n σ s → X) (Es : Z M n σ J → X)

/-- The game's accounting: at most Q points asked, at most Q transcripts committed, and the last
point of a committed transcript asked by the time of its commitment. -/
structure Attacker.Charged (Q : ℕ) : Prop where
  points : ∀ c G, size J (a.db c G a.N) ≤ Q
  commits : ∀ c G, (univ.biUnion (a.batch c G)).card ≤ Q
  asked : ∀ c G j, ∀ z ∈ a.batch c G j, (a.db c G (a.tm j)).star (Es z)

/-- All lists together: (β, u) is a member if a transcript with string u and last point β is pinned
at the time when β is first asked. -/
noncomputable def Attacker.lists : Finset (X × Fin (2 ^ M)) :=
  (univ.filter fun z => ∃ t ≤ a.N, (∀ t' < t, ¬ (a.db c G t').star (Es z)) ∧
    pinned 640 E (a.db c G t) J Es z).image fun z => (Es z, str J z)

/-- Some batch passes its challenge and holds a string outside the list of its last point. -/
def Attacker.Wins : Prop := ∃ j, (∀ z ∈ a.batch c G j, pass E G (prefixes z) (c j)) ∧
  ∃ z ∈ a.batch c G j, (Es z, str J z) ∉ a.lists c G E Es

/-- The conclusion of Theorem 5 at q = 128. -/
def Binding (lam : ℕ) : Prop :=
  ∀ Q ≤ 2 ^ 128, ∀ (Nc : ℕ) (a : Attacker M n σ X J Nc), a.Charged Es Q →
    (∀ c G, (a.lists c G E Es).card ≤ 16 * (Q + 1)) ∧
    pr (fun w : (Fin Nc → Coin n J) × Orc n σ X J => a.Wins w.1 w.2 E Es)
      ≤ (17 * Q + 16) * (1 / 2) ^ 133 + Nc * (1 / 2) ^ lam

/-- The maps read from an element of EE. -/
noncomputable def maps [Nonempty X] : ∀ J, EE M n σ X J → ∀ s, Fin (n s) → Z M n σ s → X
  | 0, _ => fun _ _ _ => Classical.arbitrary X
  | J + 1, e => Function.update (maps J e.1) J fun i z => e.2 z i

omit [Fintype X] in
lemma restrict_congr (E E' : ∀ s, Fin (n s) → Z M n σ s → X) :
    ∀ J, (∀ s < J, E s = E' s) → restrict E J = restrict E' J
  | 0, _ => rfl
  | J + 1, h => by simp only [restrict, restrict_congr E E' J fun s hs => h s (by omega), h J (by omega)]; rfl

omit [Fintype X] in
lemma restrict_maps [Nonempty X] : ∀ J (e : EE M n σ X J), restrict (maps J e) J = e
  | 0, _ => rfl
  | J + 1, e => by
    have := restrict_congr (maps (J + 1) e) (maps J e.1) J fun s hs =>
      Function.update_of_ne hs.ne _ _
    simp only [restrict, this, restrict_maps J]
    simp only [maps, Function.update_self]; rfl

/-- **Clause 3 of the main theorem.** Inputs have 768 bits. For a shape that meets the window
condition, all but a 2^-1000 fraction of the maps are binding. -/
theorem cascade_binding [Nonempty X] (hX : Fintype.card X = 2 ^ 768) (lam : ℕ) (hJ : J < 2 ^ 32)
    (hn : ∀ s, 0 < n s ∧ n s ≤ 2 ^ 32) (hσ : ∀ s, σ s ≤ 256)
    (hD : WindowCondition M n σ 640 J ((1 / 2) ^ 133) ((1 / 2) ^ lam)) :
    pr (fun e : EE M n σ X J × (Z M n σ J → X) => ¬ Binding (maps J e.1) e.2 lam) ≤ (1 / 2) ^ 1000 := by
  let lab : ∀ s, Fin (n s) → Fin (J + 1) × Fin (2 ^ 32) := fun s i =>
    (⟨min s J, by omega⟩, i.castLE (hn s).2)
  let st : Fin (J + 1) × Fin (2 ^ 32) := (Fin.last J, ⟨0, by norm_num⟩)
  let cut : ∀ s, Fin (2 ^ 256) → Fin (2 ^ σ s) := fun s y => ⟨y % 2 ^ σ s, Nat.mod_lt _ (by positivity)⟩
  haveI : Nonempty (∀ s : Fin J, Fin (n s)) := ⟨fun s => ⟨0, (hn s).1⟩⟩
  refine le_trans (pr_mono fun e he => ?_) (pinning_bound_concrete (M := M) (X := X)
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega) (Fintype.card_fin _).le (hX.trans rfl) J
    (by omega) lab (fun s i j h => Fin.castLE_injective (hn s).2 (Prod.ext_iff.1 h).2) st cut)
  by_contra good
  refine he fun Q hQ Nc a h => ?_
  have hp : ∀ z : Z M n σ J, _ := fun z => (exists_chain J z).choose_spec
  obtain ⟨h1, h2⟩ := window_bound_concrete (maps J e.1) lam hD lab st cut
    (fun s _ y => ⟨⟨y, y.2.trans_le (Nat.pow_le_pow_right two_pos (hσ s))⟩, Fin.ext (Nat.mod_eq_of_lt y.2)⟩)
    (by
      rintro ⟨s, i⟩ ⟨s', i'⟩ h
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h
      obtain rfl : s = s' := Fin.ext (by
        have := congrArg Fin.val e1; have := s.2; have := s'.2; simp only [lab] at *; omega)
      exact congrArg (Sigma.mk s) (Fin.castLE_injective (hn s).2 e2))
    (fun s hs i h => by
      have := congrArg Fin.val (Prod.ext_iff.1 h).1; simp only [lab, st, Fin.val_last] at this; omega)
    e.2 (by rw [restrict_maps]; exact good) prefixes (fun z => (hp z).1) (fun z => (hp z).2)
    a.N Q Q Nc hQ a.tm a.tm_le a.move a.com a.fresh h.commits h.points
  refine ⟨fun c G => card_image_le.trans (le_trans (card_le_card fun z hz => ?_) (h1 c G)),
    (pr_mono ?_).trans (h2.trans (le_of_eq (by push_cast; ring)))⟩
  · obtain ⟨t, ht, -, hz⟩ := (mf.mp hz).2
    exact mf.mpr ⟨mem_univ _, pinned_mono _ _ (run_le _ G ht) J _ _ hz⟩
  · rintro ⟨c, G⟩ ⟨j, hpass, z, hz, hl⟩
    have hex : ∃ t, (a.db c G t).star (e.2 z) := ⟨_, h.asked c G j z hz⟩
    have b := Nat.find_min' hex (h.asked c G j z hz)
    exact ⟨j, ⟨z, hz, Nat.find hex, b, Nat.find_spec hex, fun hp => hl (mem_image.mpr
      ⟨z, mf.mpr ⟨mem_univ _, _, b.trans (a.tm_le j), fun t ht => Nat.find_min hex ht, hp⟩, rfl⟩)⟩, hpass⟩

/-- The list of β is settled when β is first asked: two runs that agree up to a time at which β has
been asked give β the same list. -/
theorem lists_fixed {Nc' : ℕ} (a' : Attacker M n σ X J Nc') (c') (G') (β : X) (u) (t : ℕ) (ht : t ≤ a'.N)
    (e : ∀ t' ≤ t, a.db c G t' = a'.db c' G' t') (hβ : (a.db c G t).star β)
    (h : (β, u) ∈ a.lists c G E Es) : (β, u) ∈ a'.lists c' G' E Es := by
  obtain ⟨z, hz, h⟩ := mem_image.mp h
  obtain ⟨t0, -, h1, h2⟩ := (mf.mp hz).2
  have : t0 ≤ t := not_lt.1 fun k => h1 t k ((show Es z = β from (Prod.ext_iff.1 h).1) ▸ hβ)
  exact mem_image.mpr ⟨z, mf.mpr ⟨mem_univ _, t0, this.trans ht,
    fun t' k => e t' (by omega) ▸ h1 t' k, e t0 this ▸ h2⟩, h⟩

omit [Fintype X] in
/-- Completeness: every string has a transcript that passes every challenge. -/
theorem honest_passes (u : Fin (2 ^ M)) :
    ∃ z : Z M n σ J, str J z = u ∧ ∀ c, pass E G (prefixes z) c := by
  let h : ∀ s, Z M n σ s := fun s => Nat.rec (motive := fun s => Z M n σ s) u (fun s z =>
    (z, fun i => if hs : s < J then G ⟨s, hs⟩ i (E s i z) else ⟨0, by positivity⟩)) s
  obtain ⟨p1, p2⟩ := (exists_chain J (h J)).choose_spec
  have e : ∀ d s, s + d = J → prefixes (h J) s = h s := by
    intro d
    induction d with
    | zero => rintro s rfl; exact p2
    | succ d ih => intro s hs; exact (p1 s).symm.trans (congrArg Prod.fst (ih (s + 1) (by omega)))
  refine ⟨h J, ?_, fun c s => ?_⟩
  · generalize J = k; induction k with
    | zero => rfl
    | succ k ih => exact ih
  · rw [e (J - (s + 1)) (s + 1) (by have := s.2; omega)]
    simp only [h, dif_pos s.2]

/-- A shape that loses: with no strata and a string of more than 566 bits, no map is binding. -/
theorem no_strata_loses (hM : 566 < M) (E : ∀ s, Fin (n s) → Z M n σ s → X) (Es : Z M n σ 0 → X)
    (lam : ℕ) (hl : 0 < lam) : ¬ Binding E Es lam := by
  intro h
  let u : Z M n σ 0 := (⟨0, by positivity⟩ : Fin (2 ^ M))
  let a : Attacker M n σ X 0 1 := ⟨1, fun _ => 1, fun _ => le_rfl, fun _ _ _ => .star (Es u),
    fun _ _ _ => {u}, fun _ _ _ _ => ⟨fun _ _ => rfl, rfl⟩⟩
  have := (h 1 (by norm_num) 1 a ⟨fun c G => ?_, fun c G => ?_, fun c G j z hz => ?_⟩).2
  · have e : pr (fun w : (Fin 1 → Coin n 0) × Orc n σ X 0 => a.Wins w.1 w.2 E Es) = 1 := by
      haveI : Nonempty ((Fin 1 → Coin n 0) × Orc n σ X 0) := ⟨(fun _ s => s.elim0, fun s => s.elim0)⟩
      rw [pr, filter_true_of_mem fun w _ => ?_, card_univ, div_self (by exact_mod_cast Fintype.card_ne_zero)]
      refine ⟨0, fun _ _ s => s.elim0, u, mem_singleton_self _, fun hm => ?_⟩
      obtain ⟨z, hz, -⟩ := mem_image.mp hm
      obtain ⟨t, -, -, -, hp⟩ := (mf.mp hz).2
      simp only [Phi] at hp; omega
    have : ((1 : ℝ) / 2) ^ lam ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hl
    norm_num at *; linarith
  · have : (univ.filter (a.db c G a.N).star) ⊆ {Es u} := fun x hx => by
      simpa [a, Attacker.db, run, step] using (mf.mp hx).2
    simpa [size] using card_le_card this
  · exact (card_le_card fun z hz => (mem_biUnion.mp hz).choose_spec.2).trans (card_singleton u).le
  · exact Or.inr (congrArg Es (mem_singleton.mp hz))

#print axioms cascade_binding
#print axioms honest_passes
#print axioms no_strata_loses
end SpotCheckBinding.CascadeBinding
