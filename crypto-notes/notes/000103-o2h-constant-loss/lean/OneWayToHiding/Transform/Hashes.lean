import OneWayToHiding.Definitions.FujisakiOkamoto
import OneWayToHiding.Transform.RandomFunctions

/-! # Two hash functions under which decapsulation is a random function F

The *programmed* one uses the secret key and is exactly uniform. The *ideal* one, the paper's H_G, uses no secret key.
They differ only at the seed and at messages that are decrypted wrongly. Both leave the challenge message `secret` alone. -/

noncomputable section
namespace OneWayToHiding.Transform
open RandomFunctions
open scoped Classical
variable {P : Scheme} (T : Transform P) (G : P.M → P.R) (H : T.Point → T.K) (F : P.C → T.K) (pk : P.PK) (sk : P.SK)
  (seed : T.Seed) (secret : P.M)

theorem eq_of_accept_eq {m m' : P.M} {c c' : P.C} (h : T.accept m c = T.accept m' c') : m = m' := by
  simpa [T.message_accept] using congrArg T.message h

/-- The input at which decapsulation evaluates H. -/
def pointOf (c : P.C) : T.Point :=
  match P.dec sk c with
  | some m => if P.enc pk m (G m) = c then T.accept m c else T.reject seed c
  | none => T.reject seed c

theorem decaps_eq (c : P.C) : T.decaps G H pk sk seed c = H (T.pointOf G pk sk seed c) := by
  cases h : P.dec sk c <;> simp only [decaps, pointOf, h, apply_ite H]

theorem pointOf_cases (c : P.C) :
    T.pointOf G pk sk seed c = T.reject seed c ∨ ∃ m, P.enc pk m (G m) = c ∧ T.pointOf G pk sk seed c = T.accept m c := by
  unfold pointOf
  rcases P.dec sk c with _ | m
  · exact .inl rfl
  · by_cases h : P.enc pk m (G m) = c
    exacts [.inr ⟨m, h, ite_eq_left h⟩, .inl (ite_eq_right h)]

variable {G pk sk seed} in
theorem eq_of_pointOf_eq_accept {c : P.C} {m : P.M} (h : T.pointOf G pk sk seed c = T.accept m (P.enc pk m (G m))) :
    c = P.enc pk m (G m) := by
  rcases T.pointOf_cases G pk sk seed c with e | ⟨m', rfl, e⟩
  · exact T.reject_eq_accept _ _ _ _ (e.symm.trans h)
  · rw [T.eq_of_accept_eq (e.symm.trans h)]

theorem pointOf_injective : Function.Injective (T.pointOf G pk sk seed) := fun c c' h => by
  rcases T.pointOf_cases G pk sk seed c' with e' | ⟨m, rfl, e'⟩
  · rcases T.pointOf_cases G pk sk seed c with e | ⟨m, rfl, e⟩
    · exact (T.reject_injective _ _ _ _ (e.symm.trans (h.trans e'))).2
    · exact (T.eq_of_pointOf_eq_accept (h.symm.trans e)).symm
  · exact T.eq_of_pointOf_eq_accept (h.trans e')

/-! ## The programmed function -/

def programmedHash : T.Point → T.K :=
  patch (fun x c => x ≠ T.accept secret (P.enc pk secret (G secret)) ∧ x = T.pointOf G pk sk seed c) F H

theorem ex_programmedHash (φ : (T.Point → T.K) → ℝ) : (unif (T.Point → T.K)).ex φ =
    (unif (T.Point → T.K)).ex fun H => (unif (P.C → T.K)).ex fun F => φ (T.programmedHash G H F pk sk seed secret) :=
  ex_patch (fun _ _ _ h h' => h.2.trans h'.2.symm) φ

theorem programmedHash_challenge : T.programmedHash G H F pk sk seed secret (T.accept secret (P.enc pk secret (G secret))) =
    H (T.accept secret (P.enc pk secret (G secret))) := patch_of_not fun _ h => h.1 rfl

theorem decaps_programmedHash {c : P.C} (h : c ≠ P.enc pk secret (G secret)) :
    T.decaps G (T.programmedHash G H F pk sk seed secret) pk sk seed c = F c := by
  rw [decaps_eq]
  exact patch_of ⟨fun e => h (T.eq_of_pointOf_eq_accept e), rfl⟩ fun _ e => T.pointOf_injective G pk sk seed e.2.symm

/-! ## The ideal function -/

def idealHash : T.Point → T.K := patch (fun x c => ∃ m, m ≠ secret ∧ P.enc pk m (G m) = c ∧ x = T.accept m c) F H

/-- Away from the secret, it is the function that the reductions simulate. -/
theorem idealHash_eq (x : T.Point) :
    T.idealHash G H F pk secret x = if T.message x = some secret then H x else T.simulatedHash G H pk F x := by
  by_cases h : ∃ m, m ≠ secret ∧ x = T.accept m (P.enc pk m (G m))
  · obtain ⟨m, hm, rfl⟩ := h
    refine (patch_of ⟨m, hm, rfl, rfl⟩ ?_).trans (by simp [simulatedHash, T.message_accept, hm])
    rintro _ ⟨m', -, rfl, e⟩
    rw [T.eq_of_accept_eq e]
  · refine (patch_of_not ?_).trans ?_
    · rintro _ ⟨m, hm, rfl, e⟩; exact h ⟨m, hm, e⟩
    rcases hx : T.message x with _ | m
    · simp [simulatedHash, hx]
    by_cases hm : m = secret
    · simp [hm]
    · simp only [simulatedHash, hx, ite_eq_right fun e => h ⟨m, hm, e⟩, ite_self]

theorem idealHash_challenge (c : P.C) : T.idealHash G H F pk secret (T.accept secret c) = H (T.accept secret c) := by
  rw [idealHash_eq, ite_eq_left (T.message_accept ..)]

theorem idealHash_congr {G G' : P.M → P.R} {x : T.Point} (h : ∀ m, T.message x = some m → G m = G' m) :
    T.idealHash G H F pk secret x = T.idealHash G' H F pk secret x :=
  patch_congr fun c => exists_congr fun m => and_congr_right fun _ => and_congr_left fun e => by
    rw [h m (e ▸ T.message_accept m c)]

theorem programmedHash_eq_idealHash {x : T.Point} (notSeed : ∀ c, x ≠ T.reject seed c)
    (correct : ∀ m, T.message x = some m → m = secret ∨ P.dec sk (P.enc pk m (G m)) = some m) :
    T.programmedHash G H F pk sk seed secret x = T.idealHash G H F pk secret x := patch_congr fun c => by
  constructor
  · rintro ⟨other, hx⟩
    rcases T.pointOf_cases G pk sk seed c with e | ⟨m, rfl, e⟩
    · exact (notSeed c (hx.trans e)).elim
    · exact ⟨m, fun same => other (same ▸ hx.trans e), rfl, hx.trans e⟩
  · rintro ⟨m, hm, rfl, rfl⟩
    exact ⟨fun e => hm (T.eq_of_accept_eq e), by simp [pointOf, (correct m (T.message_accept ..)).resolve_left hm]⟩

end OneWayToHiding.Transform
