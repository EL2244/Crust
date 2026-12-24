import MaskedHiding.TopTails
import MaskedHiding.TopStatements
import MaskedHiding.TopTestAgreement
import MaskedHiding.ZeroKnowledgeStatements
/-! The early top meets the premises of wi_true_coins and sim_bound_true_top; non-vacuity of Fits. -/
open Finset Classical Module
noncomputable section
namespace MaskedHiding.HidingStatements
open Reproofs Law MaskedHiding Top

section
variable {s : Shape} {E K In : Type} [Field E] [Field K] [Algebra (ZMod 2) E] [Algebra E K]
  [Algebra (ZMod 2) K] [IsScalarTower (ZMod 2) E K] [Finite E] [Finite K] (P : Prog s E K In)
  {Msg Val Nn Sn St Wd J A V Z Rc : Type} [AddCommGroup A] [AddCommGroup V] [Finite A] [LinearOrder Nn]
  [Fintype J] [Finite Val] [Nonempty Val] {Y : Early P Val Msg}
  {I : Iop In (Mask s E K) Msg Val Nn Sn St J A V}

/-- HypWI feeds wi_true_coins; Hyp and MassTop (mass q^-4, q = |K|, with nxt bound p) feed sim_bound_true_top and its lifts -/
theorem top_premises (F : Fits P Y I) (hR : P.Rd) {m p : ℝ} (hk : Universal I.key)
    (hs : ∀ s, I.salt.w s ≤ m) : I.HypWI m ∧
    (I.s < I.n → (∀ i < I.n, ∀ j < I.n, I.num i = I.num j → i = j) →
      (∀ cs, cs.length = I.s → I.pass cs = I.ps) → I.Hyp m ∧
      ∀ (H : Hsh Msg Val Nn St Wd J A V Z Rc) (i : ℕ) (e : Fin 4 ↪ s.Jn), I.s = i + 1 → Absorbs P Y H i e →
        (∀ cs y, cs.length = i → I.pass cs y) → (∀ st, ((unif Val).Pr fun y => I.nxt y = st) ≤ p) →
        MassTop I H ((Nat.card K : ℝ) ^ 4)⁻¹ p) :=
  ⟨F.hypWI P hR hk hs, fun a b c => ⟨F.hyp P hR hk hs a b c, fun H i e h1 h2 h3 h4 =>
    ⟨i, h1, by simpa [Nat.card_fun] using F.mass P H i (by omega) e h2, h3, h4⟩⟩⟩

/-- non-vacuity of Fits and Absorbs: five messages (words, four d', blank, D'', columns) over any
program and any coins that pass the tests at t = 0 -/
theorem top_fits (c : Top.Coins s E K In) (h1 : T1a P c) (h2 : Top.T2 c) (h3 : Top.T3 c)
    (h4 : Top.T4 c (Empty.elim : Empty → Pl s → E)) (e : Fin 4 ↪ s.Jn) (evJ : J → Pl s → E) (p0 : s.Lo)
    (X0 : ∀ j, evJ j (.inl p0) = 1) (pts : K → J → Prop) (u0 : In) (z1 : K) (hz : z1 ≠ 0 ∧ z1 ≠ 1)
    (τ : Law (V →+ (Ro s → E) × K)) (ϖ : Law V) (h : J → ((Ro s → E) × K) × V → Z) :
    Nonempty (Fits P (tail P c e evJ pts h1 h2 h3) (tailI P c e evJ pts h1 h2 h3 u0 z1 τ ϖ)) ∧
    Absorbs (Nn := Unit) P (tail P c e evJ pts h1 h2 h3)
      ⟨h, (0 : K), fun _ _ ms _ i => ms.head?.elim 0 fun m => m.1.2 (e i), id⟩ 1 e := by
  refine ⟨⟨⟨evJ, p0, X0, .refl _, u0, id, z1, hz, fun _ => rfl, fun _ => rfl,
    fun u cs hu x => by have := hu x; exact this, fun cs a b => ⟨b, ?_⟩, fun y cs l a b => ?_,
    fun md u x cs j a b => ?_⟩⟩, fun m i => m.1.2 (e i), .refl _, fun _ _ _ _ _ _ => rfl, fun cs _ l => ?_⟩
  · rcases cs with _ | ⟨y, cs⟩
    · refine ⟨by simp, ?_⟩
      have := T4_comp c _ (fun t : {j // ([] : List K).length = 4 ∧ pts (([] : List K).headD 0) j} =>
        (by simpa using t.2.1 : False).elim) (fun t => (by simpa using t.2.1 : False).elim) h4
      convert this using 1
      funext t; exact (by simpa using t.2.1 : False).elim
    · exact a.2.2
  · match cs, (show cs.length ≤ 4 from l) with
    | [], _ | [_], _ | [_, _], _ => exact absurd (show 5 ≤ 4 from b) (by omega)
    | [_, _, _], _ => exact a.2 rfl
    | [_, _, _, _], _ => exact a.1.2 rfl
  · have b' : (tm e _ _ _ cs.length).2.2 j = some a := b
    unfold tm at b'
    split at b' <;> try cases b'
    simp only at b'
    split_ifs at b'
    exact Option.some.inj b'
  · match cs, l with
    | [_], _ => exact ⟨show 1 ≤ 4 by omega, fun w => [(w, 0, fun _ => none)], fun _ _ => ⟨rfl, rfl⟩⟩
end

/-- At the fields and sizes of the design (63 opened points, 14 out-of-domain points) there are a program with `Rd` and passing challenges
for which the inputs (a, 0) are valid, with different tables, and the inputs (a, b), b ≠ 0, are not. -/
theorem top_instance : ∃ (E K : Type) (_ : Field E) (_ : Field K) (_ : Finite E) (_ : Finite K)
    (_ : Algebra (ZMod 2) E) (_ : Algebra E K) (_ : Algebra (ZMod 2) K) (_ : IsScalarTower (ZMod 2) E K)
    (P : Prog (topShape Unit Unit Unit Unit Unit Unit) E K (E × K))
    (c : Top.Coins (topShape Unit Unit Unit Unit Unit Unit) E K (E × K)) (ev : Fin 63 → _),
    Nat.card E = 2 ^ 32 ∧ Nat.card K = 2 ^ 128 ∧ P.Rd ∧ Top.Pass P c ev ∧
    (∀ u, Complete P c u ↔ u.2 = 0) ∧ ∀ u x ρ, tab P u x ρ (.inr (.inr (.inr ()))) = u.1 := by
  obtain ⟨E, K, _, _, _, _, _, _, X, idx, pt, hE, hK, hX, hp⟩ := spans_instance
  have : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
  have : CharP E 2 := (algebraMap E K).charP (algebraMap E K).injective 2
  let _ : Algebra (ZMod 2) E := ZMod.algebra E 2
  have tw : IsScalarTower (ZMod 2) E K := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have fr : finrank (ZMod 2) E = 32 := by
    have := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := E)
    rw [hE, Nat.card_zmod] at this
    exact (Nat.pow_right_injective le_rfl this).symm
  obtain ⟨b, hb⟩ : ∃ b : Basis (Fin 32) (ZMod 2) E, b 0 = 1 := by
    let b0 := Module.finBasisOfFinrankEq (ZMod 2) E fr
    refine ⟨b0.map ((Units.mk0 (b0 0) (b0.ne_zero 0))⁻¹.mulLeftLinearEquiv (ZMod 2) E), ?_⟩
    exact inv_mul_cancel₀ (b0.ne_zero 0)
  obtain ⟨k, hk⟩ := (early_test_failure hE hK X hX idx (m := 0) (by omega) default 0 (ret ()) (fun _ => 63)
    (fun _ => le_rfl) (fun _ => pt) fun _ => hp).2.2 ()
  let P : Prog (topShape Unit Unit Unit Unit Unit Unit) E K (E × K) :=
    ⟨b, 0, hb, fun u _ _ _ _ => u.1, fun u _ r _ i => if i = default then r else (u.2, u.2), default,
      .refl _, .refl _⟩
  let c' : Top.Coins (topShape Unit Unit Unit Unit Unit Unit) E K (E × K) :=
    { tv1 := fun u _ => u.2, wc := fun _ => 1, wc1 := by simp, ws := eqv k.2.1.1
      X := fun ρ => Sum.elim (ringX k.2.2.1.1 ρ) fun _ => 1, σ := k.2.2.2, zr := k.2.2.1.2
      tv2 := fun _ _ _ _ _ => 0, v := fun w => w.2.2.2 (), lam := fun _ _ => 1, z := k.2.1.2
      pr := fun _ _ => 0, pw := fun j => Sum.elim (pinW (0 : Fin 2 → E) (k.1 j)) fun _ => 1
      ηs := fun j => (k.1 j).2.2 }
  let c : Top.Coins (topShape Unit Unit Unit Unit Unit Unit) E K (E × K) :=
    {c' with tv2 := fun u mw r ri _ => c0 P c' u (mw, r, 0, 0, ri, 0) + u.2}
  refine ⟨E, K, _, _, inferInstance, inferInstance, _, _, _, tw, P, c,
    fun i => Sum.elim (fun l => (X (idx l)).eval (pt i)) 1, hE, hK, fun u mw r n => ⟨by simp [P],
      fun r' i h => by simp only [P] at h ⊢; rw [if_neg h, if_neg h]⟩,
    (tests_agree P c _ 0 k rfl rfl (fun _ _ => rfl) rfl rfl (fun _ _ => rfl) fun _ => rfl).mpr hk,
    fun u => ?_, fun _ _ _ => rfl⟩
  have e : ∀ x, c.v (Top.pub P c u x) = c0 P c u x + dot (lamf c (Top.pub P c u x)) (piR x) + u.2 := by
    intro x
    have a : c0 P c u x = c0 P c' u (x.1, x.2.1, 0, 0, x.2.2.2.2.1, 0) := by
      rw [← c0_sh P c' u _ x.2.2.1 x.2.2.2.1 x.2.2.2.2.2]
      exact congrArg (c0 P c' u) (by simp [sh])
    have d : dot (lamf c (Top.pub P c u x)) (piR x) = piR x (.inr (.inl ())) := by
      simp [dot, Fintype.sum_sum_type, lamf, c, c']
    rw [a, d]
    exact add_right_comm _ _ _
  simp only [Complete, e]
  exact ⟨fun h => by simpa using h 0, fun h x => by rw [h, add_zero]⟩
end MaskedHiding.HidingStatements
