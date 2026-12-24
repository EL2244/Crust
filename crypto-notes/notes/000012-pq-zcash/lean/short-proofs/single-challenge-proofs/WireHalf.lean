import Mathlib
import ModularAntiConcentration
/-! Lemma B3 for the challenge of Section B.2. -/
open Finset Polynomial Classical
namespace LaneReading
variable {F I J G : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] [Fintype I] [Fintype J] [Fintype G]
  (b : Module.Basis I (ZMod 2) F) (al : J → F)
/-- the point x and the signs ς, ε -/
abbrev Chal (F I J : Type) := F × (I → J → Bool) × (I → J → Bool)
def sgn (s : Bool) : ℤ := if s then 1 else -1
/-- C = ε if coordinate a of L_j(x)/Z(x) is 1, and ς + ε if it is 0 -/
noncomputable def lift (ω : Chal F I J) (a : I) (j : J) : ℤ :=
  (if b.repr ((Lagrange.basis univ al j).eval ω.1 / (Lagrange.nodal univ al).eval ω.1) a = 0 then sgn (ω.2.1 a j) else 0) + sgn (ω.2.2 a j)
variable (q Ω : ℤ) (φm : G → I → ℤ) (φ : G → J → ℤ)
/-- the congruence and the size bound of Lemma B2(b) -/
def Reads (ω : Chal F I J) (v : G → I → ℤ) : Prop := ∀ p a, |v p a| ≤ Ω ∧ q ∣ v p a - (φm p a + ∑ j, lift b al ω a j * φ p j)
def Passes (ω : Chal F I J) : Prop := (Lagrange.nodal univ al).eval ω.1 ≠ 0 ∧ ∃ v, Reads b al q Ω φm φ ω v

omit [Fintype F] [Fintype G] in
lemma lift_le (ω : Chal F I J) (a j) : |lift b al ω a j| ≤ 2 := by
  unfold lift sgn; split_ifs <;> norm_num
omit [Fintype F] [Fintype G] in
/-- Small phases pass wherever Z(x) is not zero. -/
theorem passes_of_small (h : ∀ p a, |φm p a| + ∑ j, 2 * |φ p j| ≤ Ω) (ω : Chal F I J)
    (hz : (Lagrange.nodal univ al).eval ω.1 ≠ 0) : Passes b al q Ω φm φ ω :=
  ⟨hz, fun p a => φm p a + ∑ j, lift b al ω a j * φ p j, fun p a => ⟨((abs_add_le _ _).trans (add_le_add le_rfl
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (lift_le ..) (abs_nonneg _))))).trans (h p a), by simp⟩⟩

/-- **Lemma B3**, with the second range of q proved only for e = |I| ≤ 227. -/
theorem wire_half [Nonempty J] (hal : Function.Injective al) (odd : Odd q) (Ω0 : 0 < Ω)
    (hq : 4 * Ω * (1 + 2 * Fintype.card J) < q ∨
      200 * Ω ≤ q ∧ Fintype.card I ≤ 227 ∧ Fintype.card G * Fintype.card I ≤ 2 ^ 22)
    (cm : ∀ p a, 2 * |φm p a| ≤ q) (cφ : ∀ p j, 2 * |φ p j| ≤ q) :
    (univ.filter (Passes b al q Ω φm φ)).card * 2 ^ Fintype.card I ≤ (Fintype.card J + 1) * Fintype.card (Chal F I J) ∨
    ∃ Bad : Finset (Chal F I J), Bad.card * 2 ^ Fintype.card I ≤ Fintype.card (Chal F I J) ∧
      ∀ ω ∉ Bad, (Lagrange.nodal univ al).eval ω.1 ≠ 0 → ∀ v, Reads b al q Ω φm φ ω v → ∀ p,
        (Lagrange.nodal univ al).eval ω.1 * ∑ a, (v p a : F) * b a =
          (∑ j, C (φ p j : F) * Lagrange.basis univ al j + Lagrange.nodal univ al * C (∑ a, (φm p a : F) * b a)).eval ω.1 := by
  haveI : CharP F 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2
  have cF : Fintype.card F = 2 ^ Fintype.card I := by rw [Module.card_fintype b, ZMod.card]
  have k0 : 0 < Fintype.card J := Fintype.card_pos
  have q4 : 4 * Ω < q := by rcases hq with h | h; nlinarith; omega
  let e : (F × ((I × Fin 1) × J → Bool)) × (I × Fin 1 → J → Bool) ≃ Chal F I J :=
    ⟨fun ω => (ω.1.1, fun a j => ω.1.2 ((a, 0), j), fun a => ω.2 (a, 0)), fun ω => ((ω.1, fun z => ω.2.1 z.1.1 z.2), fun a => ω.2.2 a.1),
      fun ⟨⟨x, s⟩, t⟩ => by
        refine Prod.ext (Prod.ext rfl (funext fun ⟨⟨a, i⟩, j⟩ => ?_)) (funext fun ⟨a, i⟩ => ?_) <;> rw [Subsingleton.elim i 0],
      fun _ => rfl⟩
  have ce : ∀ P : Chal F I J → Prop, (univ.filter fun ω => P (e ω)).card = (univ.filter P).card := fun P =>
    card_equiv e (by simp)
  have ct := Fintype.card_congr e
  have hβ : ∀ y : I → ℤ, ∑ i, (y i : F) * b i = 0 → ∀ i, (y i : F) = 0 := fun y h i => by
    have := Fintype.linearIndependent_iff.1 b.linearIndependent (fun i => (y i : ZMod 2)) (by simpa [Algebra.smul_def] using h) i
    simpa using congrArg (algebraMap (ZMod 2) F) this
  have ex : ∀ ω, ∃ v, Passes b al q Ω φm φ ω → Reads b al q Ω φm φ ω v := fun ω => by
    by_cases h : Passes b al q Ω φm φ ω
    exacts [h.2.imp fun _ h _ => h, ⟨0, fun c => absurd c h⟩]
  choose V hV using ex
  have un : ∀ ω v, Passes b al q Ω φm φ ω → Reads b al q Ω φm φ ω v → v = V ω := fun ω v h r => funext₂ fun p a => by
    have d := dvd_sub (r p a).2 (hV ω h p a).2
    rw [sub_sub_sub_cancel_right] at d
    have := abs_sub (v p a) (V ω p a); have := (r p a).1; have := (hV ω h p a).1
    exact sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd d (by omega))
  have lag : ∀ ω : Chal F I J, (Lagrange.nodal univ al).eval ω.1 ≠ 0 → ∀ j, (Lagrange.nodal univ al).eval ω.1 *
      ∑ a : I × Fin 1, (lift b al ω a.1 j : F) * (b a.1 * ω.1 ^ a.2.val) = (Lagrange.basis univ al j).eval ω.1 := fun ω hz j => by
    have s : ∀ t, (sgn t : F) = 1 := fun t => by cases t <;> simp [sgn, CharTwo.neg_eq]
    rw [← mul_div_cancel₀ ((Lagrange.basis univ al j).eval ω.1) hz, ← b.sum_repr (_ / _), Fintype.sum_prod_type]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    rw [Fin.sum_univ_one, Fin.val_zero, pow_zero, mul_one, lift]
    generalize b.repr _ a = z
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) z with rfl | rfl <;> simp [s, CharTwo.add_self_eq_zero]
  have fin : ∀ (ω : Chal F I J) p, (Lagrange.nodal univ al).eval ω.1 * ∑ a : I × Fin 1, (V ω p a.1 : F) * (b a.1 * ω.1 ^ a.2.val) =
      (∑ j, C (φ p j : F) * Lagrange.basis univ al j +
        Lagrange.nodal univ al * ∑ a : I × Fin 1, C (φm p a.1 : F) * (C (b a.1) * X ^ a.2.val)).eval ω.1 →
      (Lagrange.nodal univ al).eval ω.1 * ∑ a, (V ω p a : F) * b a =
        (∑ j, C (φ p j : F) * Lagrange.basis univ al j + Lagrange.nodal univ al * C (∑ a, (φm p a : F) * b a)).eval ω.1 := fun ω p h => by
    simpa [Fintype.sum_prod_type] using h
  rcases hq with hq | ⟨hq, he, hH⟩
  · rcases trichotomy_filtered 1 q Ω (2 * Fintype.card J) odd hq q4 al hal b hβ id Function.injective_id
      (fun x a j => lift b al (e (x, fun _ _ => true)) a.1 j - 1) (fun p a => φm p a.1) φ (fun _ _ => cm _ _) cφ
      (fun ω => Passes b al q Ω φm φ (e ω)) (fun ω p a => V (e ω) p a.1) (fun ω a j => lift b al (e ω) a.1 j)
      (fun ω ⟨a, i⟩ j => by rw [Subsingleton.elim i 0]; simp [lift, e, sgn])
      (fun ω h => ⟨fun p a => hV _ h p a.1, fun a => (sum_le_sum fun j _ => lift_le ..).trans (by simp [mul_comm]), lag _ h.1⟩) with h | h | h
    · left; rw [ce (Passes b al q Ω φm φ), ct, mul_one] at h; nlinarith
    · left; rw [ce (Passes b al q Ω φm φ), ct, cF, Nat.add_sub_cancel] at h; nlinarith
    · refine .inr ⟨∅, by simp, fun ω _ hz v r p => ?_⟩
      obtain ⟨ω, rfl⟩ := e.surjective ω
      rw [un _ v ⟨hz, v, r⟩ r]; exact fin _ p (h ω ⟨hz, v, r⟩ p)
  · obtain ⟨Bad, b1, h⟩ := trichotomy_unfiltered 1 q Ω odd Ω0 hq (by omega) (by rwa [mul_one]) al hal b hβ id Function.injective_id
      (fun x a j => b.repr ((Lagrange.basis univ al j).eval x / (Lagrange.nodal univ al).eval x) a.1 = 0)
      (fun p a => φm p a.1) φ (fun _ _ => cm _ _) cφ
      (fun ω => Passes b al q Ω φm φ (e ω)) (fun ω p a => V (e ω) p a.1) (fun ω a j => lift b al (e ω) a.1 j)
      (fun ω ⟨a, i⟩ j => by rw [Subsingleton.elim i 0]; simp [lift, e, sgn])
      (fun ω h => ⟨fun p a => hV _ h p a.1, lag _ h.1⟩)
    have sp := card_filter_add_card_filter_not (s := univ.filter fun ω => Passes b al q Ω φm φ (e ω)) Bad
    rw [filter_filter, filter_filter, ce (Passes b al q Ω φm φ)] at sp
    rw [ct, mul_one] at b1 h
    rcases h with h | h | h
    · left; rw [← sp, add_mul]; nlinarith
    · left; rw [cF, Nat.add_sub_cancel] at h; rw [← sp, add_mul]; nlinarith
    · refine .inr ⟨(univ.filter fun ω => Passes b al q Ω φm φ (e ω) ∧ Bad ω).map e.toEmbedding, by rwa [card_map], fun ω n hz v r p => ?_⟩
      obtain ⟨ω, rfl⟩ := e.surjective ω
      rw [un _ v ⟨hz, v, r⟩ r]
      exact fin _ p (h ω ⟨⟨hz, v, r⟩, fun c => n (mem_map_of_mem _ (mem_filter.2 ⟨mem_univ _, ⟨hz, v, r⟩, c⟩))⟩ p)
end LaneReading
#print axioms LaneReading.wire_half
#print axioms LaneReading.passes_of_small
