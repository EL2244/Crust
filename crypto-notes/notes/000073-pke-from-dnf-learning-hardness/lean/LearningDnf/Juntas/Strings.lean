import LearningDnf.Juntas.Sharing
import ThreeXors.ExplicitGeneralTheorem
import Foundations.Machines

/-! # Writing a scheme on strings of bits

The secret keys, public keys, coins and ciphertexts of a scheme may lie in any spaces of bits. Here all four are padded to
strings of one polynomial length. `PTime` is the calculus of polynomial time in Foundations. -/

noncomputable section
namespace LearningDnf.Juntas
open Pke Pke.Unif Filter
open Pke.Cca (System)
open Pke.IndependentFactors (Spaces UCca)

section
variable {Ω PK R C Ω' PK' R' C' : Type} [Finite Ω] [Nonempty Ω] [Finite R] [Nonempty R] [Bits PK] [Bits C]
  [Finite Ω'] [Nonempty Ω'] [Finite R'] [Nonempty R'] [Bits PK'] [Bits C']

/-- The scheme errs on a fraction 1/S of its keys at most, and hides the message from size S up to the advantage 1/S. -/
def SecureAt (E : System Ω PK R F2 C) (S : ℕ) : Prop := E.Correct (1 / S) ∧ Hides E S (1 / S)

/-- It does no harm to cut the coins from longer strings, and to pad keys and ciphertexts. -/
theorem SecureAt.pad {E : System Ω PK R F2 C} {S : ℕ} (h : SecureAt E S) {cutΩ : Ω' → Ω} {cutR : R' → R} {padK : PK → PK'}
    {cutK : PK' → PK} {padC : C → C'} {cutC : C' → C} (lawΩ : law cutΩ = unif Ω) (lawR : law cutR = unif R)
    (copiesK : IsProj padK) (undoK : ∀ k, cutK (padK k) = k) (copiesC : IsProj padC) (undoC : ∀ c, cutC (padC c) = c) :
    SecureAt ⟨fun ρ => padK (E.key (cutΩ ρ)), fun k μ r => padC (E.enc (cutK k) μ (cutR r)),
      fun ρ c => E.dec (cutΩ ρ) (cutC c)⟩ S := by
  obtain ⟨correct, hides⟩ := h
  constructor
  · rw [System.Correct, ← lawΩ, pr_law] at correct
    simp only [System.Correct, undoK, undoC]
    exact le_trans (Law.pr_mono _ fun _ ⟨μ, r, wrong⟩ => ⟨μ, cutR r, wrong⟩) correct
  · have coins := law_pair_unif lawΩ fun _ => lawR
    rw [Hides, ← law_comp coins (view E 0), ← law_comp coins (view E 1)] at hides
    unfold Hides view
    simp only [undoK]
    exact hides.map_proj (f := fun x => (padK x.1, padC x.2)) (by fun_prop)
end

/-- One polynomial-time scheme, whose keys, coins and ciphertexts are strings of one length, is secure against every
polynomial size. -/
def PassiveSchemeExists : Prop :=
  ∃ (P : Crypto.LenExpr) (E : ∀ t, System (V (P.eval t)) (V (P.eval t)) (V (P.eval t)) F2 (V (P.eval t))),
    UCca Coded.enc E ∧ ∀ j, ∀ᶠ t in atTop, SecureAt (E t) (t ^ j)

theorem passive_encryption_of_spaces (Ω PK R C : Spaces ℕ) (E : ∀ t, System (Ω.1 t) (PK.1 t) (R.1 t) F2 (C.1 t))
    (spaces : PSpace Coded.enc Ω.1 ∧ PSpace Coded.enc PK.1 ∧ PSpace Coded.enc R.1 ∧ PSpace Coded.enc C.1)
    (key : PTime (ext Coded.enc Ω.1) fun p => (E p.1).key p.2)
    (encrypt : PTime (ext Coded.enc fun t => PK.1 t × F2 × R.1 t) fun p => (E p.1).enc p.2.1 p.2.2.1 p.2.2.2)
    (decrypt : PTime (ext Coded.enc fun t => Ω.1 t × C.1 t) fun p => (E p.1).dec p.2.1 p.2.2)
    (secure : ∀ j, ∀ᶠ t in atTop, SecureAt (E t) (t ^ j)) : PassiveSchemeExists := by
  obtain ⟨hΩ, hK, hR, hC⟩ := spaces
  obtain ⟨P, long⟩ :=
    ((((PTime.len hΩ.idx).addNat (PTime.len hK.idx)).addNat (PTime.len hR.idx)).addNat (PTime.len hC.idx)).exists_lenExpr_ge
  have hP := ptime_lenExpr P
  obtain ⟨_, cutΩ, -, timeΩ, goodΩ⟩ := hΩ.exists_padding hP fun t => by have := long t; omega
  obtain ⟨padK, cutK, timePadK, timeCutK, goodK⟩ := hK.exists_padding hP fun t => by have := long t; omega
  obtain ⟨_, cutR, -, timeR, goodR⟩ := hR.exists_padding hP fun t => by have := long t; omega
  obtain ⟨padC, cutC, timePadC, timeCutC, goodC⟩ := hC.exists_padding hP fun t => by have := long t; omega
  refine ⟨P, _, ⟨hP, hP, hP, hP, ?_, ?_, ?_⟩, fun j => (secure j).mono fun t h =>
    h.pad (goodΩ t).2.2.1 (goodR t).2.2.1 (goodK t).1 (goodK t).2.1 (goodC t).1 (goodC t).2.1⟩
  · dsimp only; ptime [timePadK, key, timeΩ]
  · dsimp only; ptime [timePadC, encrypt, timeCutK, timeR]
  · dsimp only; ptime [decrypt, timeΩ, timeCutC]

/-! ## One input string for each algorithm -/

/-- The scheme with the arguments of each algorithm joined into one string, as a machine reads them. -/
def joined {n : ℕ} (E : System (V n) (V n) (V n) F2 (V n)) : ThreeXors.Scheme where
  coins := n
  keyLen := n
  encCoins := n
  ctLen := n
  key := E.key
  enc := fun z : V (n + 1 + n) => E.enc (left (left z)) (right (left z) 0) (right z)
  dec := fun z : V (n + n) =>
    Fin.append (fun _ : Fin 1 => (E.dec (left z) (right z)).1) fun _ : Fin 1 => (E.dec (left z) (right z)).2

open ThreeXors.Bridge in
theorem polyTime_joined {P : Crypto.LenExpr} {E : ∀ t, System (V (P.eval t)) (V (P.eval t)) (V (P.eval t)) F2 (V (P.eval t))}
    (time : UCca Coded.enc E) : ThreeXors.PolyTime _ _ (fun t => (joined (E t)).key) ∧
      ThreeXors.PolyTime _ _ (fun t => (joined (E t)).enc) ∧ ThreeXors.PolyTime _ _ fun t => (joined (E t)).dec := by
  obtain ⟨length, -, -, -, key, encrypt, decrypt⟩ := time
  refine ⟨polyTime (polyTime_of_ptime (la := P) (lb := P) key),
    polyTime (polyTime_of_ptime (la := (P.add (.const 1)).add P) (lb := P) ?_),
    polyTime (polyTime_of_ptime (la := P.add P) (lb := .add (.const 1) (.const 1)) ?_)⟩
  · change PTime (ext Coded.enc fun t => V (P.eval t + 1 + P.eval t)) fun p =>
      (E p.1).enc (left (left p.2)) (right (left p.2) 0) (right p.2)
    ptime
  · change PTime (ext Coded.enc fun t => V (P.eval t + P.eval t)) fun p => Fin.append
      (fun _ : Fin 1 => ((E p.1).dec (left p.2) (right p.2)).1) fun _ : Fin 1 => ((E p.1).dec (left p.2) (right p.2)).2
    ptime

end LearningDnf.Juntas
