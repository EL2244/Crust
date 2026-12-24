import OneWayHelp.World.GroundRules

/-!
# The ground rules are rarely felt

An algorithm that is fixed in advance does not find two secret keys with the same public key, and the only replies that
it can read are those of keys that it has already used. This file bounds the chance that a single query is an exception.

The paper samples the oracle lazily. We instead apply a random involution that leaves the past queries as they were: it
exchanges two unused keys, or shifts all the pads that have not been read.
-/

noncomputable section
namespace OneWayHelp
open Complexity Function
variable {κ : Param}

/-! ## A new key has a random public key -/

section Keys
variable {K S α : Type} [DecidableEq K]

/-- Exchange two keys, if neither has been used. -/
def swapUnused (used : List K) (a x : K) : Equiv.Perm K := if a ∈ used ∨ x ∈ used then .refl K else .swap a x

theorem swapUnused_of_mem {used : List K} {a' : K} (h : a' ∈ used) (a x : K) : swapUnused used a x a' = a' := by
  unfold swapUnused
  split_ifs with old
  · rfl
  · exact Equiv.swap_apply_of_ne_of_ne (fun e => old (.inl (e ▸ h))) fun e => old (.inr (e ▸ h))

theorem swapUnused_twice (used : List K) (a x : K) (π : K ≃ α) :
    (swapUnused used a x).trans ((swapUnused used a x).trans π) = π :=
  Equiv.ext fun k => by unfold swapUnused; split_ifs <;> simp

theorem pr_collides [Finite K] [Nonempty K] [Finite S] [Nonempty S] (π : K ≃ PublicKey κ × S) {used : List K} {s : ℕ}
    (short : used.length ≤ s) (a : K) :
    ((unif K).pr fun x => Collides ((swapUnused used a x).trans π) used a) ≤ s * (1 / 2 ^ κ.val) :=
  calc _ ≤ (unif K).pr fun x => ∃ a' ∈ used.toFinset, (π x).1 = (π a').1 :=
        Law.pr_mono _ fun x ⟨new, a', old, e⟩ => by
          by_cases hx : x ∈ used
          · exact ⟨x, List.mem_toFinset.2 hx, rfl⟩
          · rw [Equiv.trans_apply, Equiv.trans_apply, swapUnused_of_mem old, swapUnused, ite_eq_right (not_or.2 ⟨new, hx⟩),
              Equiv.swap_apply_left] at e
            exact ⟨a', List.mem_toFinset.2 old, e⟩
    _ ≤ used.toFinset.card * (1 / 2 ^ κ.val) := Law.pr_exists_mem_le_card_mul _ _ fun a' _ =>
        ((pr_unif_equiv π fun p => p.1 = (π a').1).trans ((pr_unif_fst (· = (π a').1)).trans (pr_str_eq _))).le
    _ ≤ _ := by grw [used.toFinset_card_le, short]

end Keys

/-! ## The next query -/

/-- `H Z (l, x)` says that, at some fixed time, an algorithm has made the visits `l` to `Z` and is about to ask `x`. -/
structure IsMoment (s : ℕ) (H : Layer κ → List (Visit κ) × Query (Helper κ) → Prop) : Prop where
  unique : ∀ Z p, H Z p → ∀ p', H Z p' → p' = p
  short : ∀ Z p, H Z p → p.1.length ≤ s
  /-- The algorithm knows only what its visits have shown it. -/
  congr : ∀ Z Z' p, H Z p → (∀ v ∈ p.1, Z'.AgreeOn Z v) → H Z' p

namespace IsMoment
variable {s : ℕ} {H : Layer κ → List (Visit κ) × Query (Helper κ) → Prop} (moment : IsMoment s H)
include moment

/-- Whatever has not been visited may be shuffled. -/
theorem pr_le {X : Type} [Finite X] [Nonempty X] (g : List (Visit κ) × Query (Helper κ) → X → Layer κ → Layer κ)
    (inv : ∀ p x, Involutive (g p x)) (fixes : ∀ p x Z, ∀ v ∈ p.1, (g p x Z).AgreeOn Z v)
    {bad : Layer κ → List (Visit κ) × Query (Helper κ) → Prop} {c : ℝ} (nonneg : 0 ≤ c)
    (rare : ∀ Z p, p.1.length ≤ s → ((unif X).pr fun x => bad (g p x Z) p) ≤ c) :
    ((unif (Layer κ)).pr fun Z => ∃ p, H Z p ∧ bad Z p) ≤ c := by
  let G (x : X) (Z : Layer κ) : Layer κ := (pickOne (H Z)).elim Z fun p => g p x Z
  have now {Z p} (h : H Z p) (x : X) : G x Z = g p x Z := by
    simp only [G, pickOne_eq_some h (moment.unique Z p h), Option.elim]
  have never {Z} (h : ¬∃ p, H Z p) (x : X) : G x Z = Z := by
    simp only [G, Option.eq_none_iff_forall_ne_some.2 fun p e => h ⟨p, of_pickOne e⟩, Option.elim]
  have still {Z p} (h : H Z p) (x : X) : H (g p x Z) p := moment.congr Z _ p h (fixes p x Z)
  refine pr_le_of_involutions G (fun x Z => ?_) fun Z => ?_ <;> by_cases h : ∃ p, H Z p
  · obtain ⟨p, h⟩ := h
    rw [now h, now (still h x), inv]
  · rw [never h, never h]
  · obtain ⟨p, h⟩ := h
    simp only [now h]
    exact (Law.pr_mono _ fun x ⟨p', h', b⟩ => by rwa [moment.unique _ p (still h x) p' h'] at b).trans
      (rare Z p (moment.short Z p h))
  · simp only [never h]
    exact (Law.pr_eq_zero _ fun _ ⟨p, hp, _⟩ => h ⟨p, hp⟩).trans_le nonneg

theorem pr_collidesA (a : Query (Helper κ) → KeyA κ) :
    ((unif (Layer κ)).pr fun Z => ∃ p, H Z p ∧ Collides Z.keyA (usedA p.1) (a p.2)) ≤ s * (1 / 2 ^ κ.val) := by
  refine moment.pr_le (fun p x Z => { Z with keyA := (swapUnused (usedA p.1) (a p.2) x).trans Z.keyA })
    (fun p x Z => Layer.ext (swapUnused_twice ..) rfl rfl) ?_ (by positivity)
    fun Z p short => pr_collides _ ((List.length_filterMap_le ..).trans short) _
  rintro p x Z (q | q) old
  · simp only [Layer.AgreeOn, Layer.answerA, Equiv.trans_apply, swapUnused_of_mem (mem_usedA old), and_self]
  · exact ⟨rfl, rfl⟩

theorem pr_collidesB (b : Query (Helper κ) → KeyB κ) :
    ((unif (Layer κ)).pr fun Z => ∃ p, H Z p ∧ Collides Z.keyB (usedB p.1) (b p.2)) ≤ s * (1 / 2 ^ κ.val) := by
  refine moment.pr_le (fun p x Z => { Z with keyB := (swapUnused (usedB p.1) (b p.2) x).trans Z.keyB })
    (fun p x Z => Layer.ext rfl (swapUnused_twice ..) rfl) ?_ (by positivity)
    fun Z p short => pr_collides _ ((List.length_filterMap_le ..).trans short) _
  rintro p x Z (q | q) old
  · exact ⟨rfl, rfl⟩
  · simp only [Layer.AgreeOn, Layer.answerB, Equiv.trans_apply, swapUnused_of_mem (mem_usedB old), and_self]

theorem pr_unseen_fits (q : Query (Helper κ) → KeyA κ × PublicKey κ × Reply κ) : ((unif (Layer κ)).pr fun Z =>
    ∃ p, H Z p ∧ ∃ b, Z.Fits (q p.2) b ∧ .inr (b, (Z.keyA (q p.2).1).1) ∉ p.1) ≤ 1 / 2 ^ κ.val := by
  refine moment.pr_le (fun p d Z => Z.shiftPads (fun σ b => .inr (Z.bob σ b, σ.1) ∉ p.1) d)
    (fun p d Z => Z.shiftPads_shiftPads _ d) ?_ (by positivity) fun Z p _ => ?_
  · rintro p d Z (q | q) old
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, SessionData.answerB_shiftPads _ (by simpa [Layer.bob, Layer.shiftPads] using old) d⟩
  · generalize q p.2 = q
    let σ : Session κ := ((Z.keyA q.1).1, q.2.1)
    refine (Law.pr_mono _ fun d ⟨b, fits, unseen⟩ => ?_).trans
      ((Z.session σ).pr_shiftPads_reply (fun b => .inr (Z.bob σ b, σ.1) ∉ p.1) (Z.keyA q.1).2.1 q.2.2)
    obtain ⟨key, reply⟩ := Layer.fits_iff.1 fits
    have same : Z.bob σ (Z.keyB b).2 = b := Z.keyB.symm_apply_eq.2 (Prod.ext key.symm rfl)
    exact ⟨(Z.keyB b).2, by rw [same]; exact unseen, reply⟩

/-- **A single query is unlikely to bring a surprise.** -/
theorem pr_surprise :
    ((unif (Layer κ)).pr fun Z => ∃ p, H Z p ∧ Z.Surprise p.1 p.2) ≤ (2 * s + 1) / 2 ^ κ.val := by
  choose m determined using Layer.ask_congr (κ := κ)
  have alice := moment.pr_collidesA fun x => (visit x).elim Prod.fst 0
  have bob := moment.pr_collidesB fun x => (visit x).elim 0 Prod.fst
  have dec := moment.pr_unseen_fits fun x => (visit x).elim (fun q => (q.1, q.2, m x)) 0
  refine le_trans (Law.pr_le_add _ fun Z ⟨p, now, distinct, surprise⟩ => by_contra fun h => surprise ?_)
    ((add_le_add ((Law.pr_or_le ..).trans (add_le_add alice bob)) dec).trans_eq (by ring))
  refine ⟨distinct.cons (fun c => h (.inl (.inl ⟨p, now, c⟩))) fun c => h (.inl (.inr ⟨p, now, c⟩)),
    determined p.2 Z Z _ Z.toHelper.dec (by cases visit p.2 <;> exact ⟨rfl, rfl⟩) fun q hq => ?_⟩
  refine Layer.decAmong_eq distinct fun b fits => by_contra fun unseen => h (.inr ⟨p, now, b, ?_⟩)
  rw [hq]
  exact ⟨fits, unseen⟩

end IsMoment
end OneWayHelp
