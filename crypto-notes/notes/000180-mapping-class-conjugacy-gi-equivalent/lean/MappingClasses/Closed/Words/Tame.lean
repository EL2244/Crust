import MappingClasses.Closed.Words.Powers
import MappingClasses.Returns.Ostrowski

/-!
# Pushing along a part of a simple arc

A push around a loop of exponential length can have doubly exponential norm, and then it cannot be written down. Pushes
along parts of a simple arc are tame in this respect. Any point of the arc is joined to its end by a product of
polynomially many powers of simple loops (`exists_spirals`). So the norm of the push to that point has polynomially many
bits, and the same follows for the push along any part of the arc. We can therefore multiply these pushes as the
straight-line program of the arc says.

This is our way to "move a point to `*`" (Section 8.1). The paper does so by editing cutting sequences.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

namespace Triangulation

variable (T : Triangulation)

/-- The cusp `p` as a point of the universal cover of the closed surface, given by the push from `∞` to it. -/
def site (p : Cusp) : Perm T.Circle := T.push (T.position p)

/-- The class `g` has norm at most about `2 ^ H`. -/
def HasBits (g : Perm T.Circle) (H : ℕ) : Prop := ∃ φ, IsLift T T φ ∧ T.act φ = g ∧ NormBits φ H

variable {T} {H K : ℕ} {g h : Perm T.Circle} {p q : Cusp} {γ : Perm Cusp} {a : Chord}

theorem HasBits.mono (b : T.HasBits g H) (le : H ≤ K) : T.HasBits g K := b.imp fun _ b => ⟨b.1, b.2.1, b.2.2.mono le⟩

section
variable [T.IsClosed]

theorem site_mem_pi (p : Cusp) : T.site p ∈ T.pi := push_mem_pi (T.position_mem p)

theorem site_eq (hγ : γ ∈ T.deck) (eq : γ ⊤ = p) : T.site p = T.push γ :=
  push_eq_of_apply_eq (T.position_mem p) hγ ((T.position_apply_top p).trans eq.symm)

@[simp] theorem site_top : T.site ⊤ = 1 := (site_eq (one_mem _) rfl).trans push_one

theorem site_apply (hγ : γ ∈ T.deck) (p : Cusp) : T.site (γ p) = T.push γ * T.site p :=
  (site_eq (mul_mem hγ (T.position_mem p)) (by simp)).trans (push_mul hγ (T.position_mem p))

theorem IsArc.site_snd (ha : T.IsArc a) : T.site a.2 = T.site a.1 * (T.point a).push := ha.push_position_snd

theorem hasBits_one : T.HasBits 1 H := ⟨1, .one T, act_one, .of_mem (one_mem _) H⟩

theorem HasBits.inv (b : T.HasBits g H) : T.HasBits g⁻¹ H :=
  let ⟨_, lift, eq, bits⟩ := b
  ⟨_, lift.inv, eq ▸ act_inv lift, bits.inv⟩

theorem HasBits.mul (b : T.HasBits g H) (b' : T.HasBits h K) : T.HasBits (g * h) (H + K + 2) :=
  let ⟨_, lift, eq, bits⟩ := b
  let ⟨_, lift', eq', bits'⟩ := b'
  ⟨_, lift.mul lift', eq ▸ eq' ▸ act_mul lift lift', bits.mul bits' lift.preservesOrder lift'.preservesOrder⟩

theorem tidyClass_congr {φ ψ : Lift} (hφ : IsLift T T φ.1) (hψ : IsLift T T ψ.1) (eq : T.act φ.1 = T.act ψ.1) :
    tidyClass T T φ = tidyClass T T ψ := by
  rw [tidyClass, tidyClass, hφ.codeOfClass_eq, hψ.codeOfClass_eq,
    (classCode_eq_iff hφ hψ).2 ((act_eq_act_iff hφ hψ).1 eq)]

theorem act_tidyClass {φ : Lift} (hφ : IsLift T T φ.1) :
    IsLift T T (tidyClass T T φ).1 ∧ T.act (tidyClass T T φ).1 = T.act φ.1 := by
  obtain ⟨δ, hδ, eq⟩ := hφ.tidyClass_eq
  rw [eq, act_mul (.of_mem hδ) hφ, act_of_mem hδ, one_mul]
  exact ⟨hφ.deck_mul hδ, rfl⟩

end

/-! ## The bound -/

section
variable {α : Type} {e : α → Tree} {T : α → Triangulation} [∀ i, (T i).IsClosed] {H : α → ℕ}

/-- A power of a simple push has small norm, since it can be computed. -/
theorem exists_hasBits_pow (hT : PTime e T) (hH : PBound e H) : ∃ K, PBound e K ∧ ∀ i a, (T i).IsArc a →
    weight a.1 a.2 < 2 ^ H i → ∀ k < 2 ^ H i, (T i).HasBits (((T i).point a).push ^ k) (K i) := by
  obtain ⟨n, hn, short⟩ := StraightLine.smallIf_image ((smallIf_tidyArc hT hH).prod (.lt_two_pow hH))
    (fun i (p : Chord × Binary ℕ) => canFind_pushPow.run (T i, p.1, ⟨p.2.val⟩)) (by polytime)
  obtain ⟨c, bits⟩ := exists_normBits_codeLength
  refine ⟨fun i => (n i + 1) ^ c, (hn.add (.const 1)).pow c, fun i a ha light k lt => ?_⟩
  obtain ⟨lift, eq⟩ := canFind_pushPow.spec (T i, (T i).tidyArc a, ⟨k⟩) ⟨inferInstance, ha.congr ha.sameArc_tidyArc⟩
  refine ⟨_, lift, by rw [eq, ← ha.sameArc_tidyArc.point_eq, zpow_natCast], (bits _).mono (Nat.pow_le_pow_left ?_ c)⟩
  rw [codeLength_eq]
  exact Nat.succ_le_succ (short i _ ⟨(_, ⟨k⟩), ⟨⟨a, light, rfl⟩, lt⟩, rfl⟩)

/-- The push to the end of any edge that a simple arc crosses has small norm. -/
theorem exists_hasBits_site {q : α → Cusp} (arc : ∀ i, (T i).IsArc (⊤, q i)) (hT : PTime e T) (hq : PTime e q) :
    ∃ K, PBound e K ∧ ∀ i, ∀ E ∈ edgesCrossed ⊤ (q i), (T i).HasBits (((T i).site E.1)⁻¹ * (T i).site (q i)) (K i) := by
  have hH : PBound e fun i => (weight ⊤ (q i)).log2 + 1 := PTime.pbound (by polytime)
  have size : PBound e fun i => (T i).size := PTime.pbound (by polytime)
  obtain ⟨K, hK, powers⟩ := exists_hasBits_pow hT (hH.add (.const 2))
  obtain ⟨c, spirals⟩ := exists_spirals
  refine ⟨_, (((size.add hH).add (.const 2)).pow c).mul (hK.add (.const 2)), fun i E ⟨edge, crossed⟩ => ?_⟩
  obtain ⟨δ, hδ, top⟩ := (T i).exists_deck_apply ⊤ (q i)
  obtain ⟨u, hu, tail⟩ := (T i).exists_deck_apply ⊤ E.1
  obtain ⟨L, few, eq, simple⟩ := spirals (T i) ⊤ (u⁻¹ E.2) δ ((weight ⊤ (q i)).log2 + 1) hδ (top ▸ arc i)
    (by simpa [← tail] using edge.map (inv_mem (deck_le_modular hu))) (top ▸ Nat.lt_log2_self) u
    ⟨hu, by rw [top, tail, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]; by_picture [crossed]⟩
  obtain ⟨mem, bits⟩ : (L.map fun d => d.1 ^ d.2).prod ∈ (T i).deck ∧
      (T i).HasBits ((T i).push (L.map fun d => d.1 ^ d.2).prod) (L.length * (K i + 2)) := by
    clear few eq
    induction L with
    | nil => exact ⟨one_mem _, by simpa using hasBits_one⟩
    | cons d L ih =>
      obtain ⟨⟨hd, kind, light, le⟩, rest⟩ := List.forall_mem_cons.1 simple
      obtain ⟨mem, bits⟩ := ih rest
      have first : (T i).HasBits ((T i).push d.1 ^ d.2) (K i) := by
        obtain fixed | ha := kind
        · simpa [← site_eq hd fixed] using hasBits_one
        · rw [← ha.push_wall hd rfl, wall_top]
          exact powers i _ ha light _ (le.trans_lt (Nat.pow_lt_pow_right (by omega) (by omega)))
      rw [List.map_cons, List.prod_cons, push_mul (pow_mem hd _) mem, push_pow hd]
      exact ⟨mul_mem (pow_mem hd _) mem, (first.mul bits).mono (by rw [List.length_cons]; linarith)⟩
  rw [site_eq hu tail, site_eq (mul_mem hu mem) (eq.trans top), push_mul hu mem, inv_mul_cancel_left]
  exact bits.mono (Nat.mul_le_mul_right _ few)

/-- A compressed product of classes can be computed if all its partial products have small norm. -/
theorem ptime_tidyClass_prod {w : α → Word Lift} (lift : ∀ i, ∀ φ ∈ (w i).toList, IsLift (T i) (T i) φ.1)
    (bits : ∀ i n, (T i).HasBits ((T i).act ((w i).toList.take n).prod.1) (H i)) (hH : PBound e H) (hT : PTime e T)
    (hw : PTime e w) : PTime e fun i => tidyClass (T i) (T i) (w i).toList.prod := by
  have prod {i : α} {u : List Lift} (factor : u <:+: (w i).toList) : IsLift (T i) (T i) u.prod.1 :=
    List.prod_induction (fun φ : Lift => IsLift (T i) (T i) φ.1) (fun _ _ => .mul) (.one _) fun φ h =>
      lift i φ (factor.subset h)
  refine Word.ptime_recursion (fun i (u : List Lift) => tidyClass (T i) (T i) u.prod)
    (fun i u v => tidyClass (T i) (T i) (u.2 * v.2)) (fun i u v _ _ factor => ?_)
    (smallIf_tidyClass (m := fun i => (T i).size) (PTime.pbound (by polytime)) ((hH.add hH).add (.const 2)))
    (fun i u factor => ?_) hw (by simp only [List.prod_nil]; polytime) (by simp only [List.prod_singleton]; polytime)
    (by polytime)
  · have hu := prod ((List.prefix_append u v).isInfix.trans factor)
    have hv := prod ((List.suffix_append u v).isInfix.trans factor)
    refine tidyClass_congr (prod factor) ((act_tidyClass hu).1.mul (act_tidyClass hv).1) ?_
    rw [List.prod_append, Subgroup.coe_mul, Subgroup.coe_mul, act_mul hu hv,
      act_mul (act_tidyClass hu).1 (act_tidyClass hv).1, (act_tidyClass hu).2, (act_tidyClass hv).2]
  · have hu := prod factor
    obtain ⟨s, t, split⟩ := factor
    obtain ⟨φ, hφ, eq, small⟩ := (bits i s.length).inv.mul (bits i (s ++ u).length)
    rw [← split, List.take_left, List.append_assoc, List.take_left, List.prod_append, Subgroup.coe_mul,
      act_mul (prod ⟨[], u ++ t, by simpa using split⟩) hu, inv_mul_cancel_left] at eq
    exact ⟨_, _, ⟨φ, hφ.mem_lifts⟩, le_rfl, le_rfl, small, tidyClass_congr hu hφ eq.symm⟩

end

/-! ## The algorithm -/

variable (T) in
/-- The push along an edge, which may have shrunk to a point. -/
def stepPush (p q : Cusp) : Lift := if p = q then 1 else canFind_pushPow.run (T, (p, q), ⟨1⟩)

variable (T) in
/-- The pushes that follow the left end of an edge through a sequence of turns. -/
def turnPushes (E : Chord) (w : Word Bool) : Word Lift :=
  w.transduce T.afterTurn (fun i t => ⟨[if t then 1 else canFind_pushPow.run (T, T.edge (T.afterTurn i true), ⟨1⟩)]⟩)
    (T.under E.1 E.2)

variable [T.IsClosed]

/-- The class `P` pushes the puncture from the cusp `p` to the cusp `q`. -/
structure Drags (T : Triangulation) (P : Lift) (p q : Cusp) : Prop where
  isLift : IsLift T T P.1
  act_eq : T.act P.1 = (T.site p)⁻¹ * T.site q

theorem Drags.refl (p : Cusp) : T.Drags 1 p p := ⟨.one T, by simp⟩

theorem Drags.trans {P Q : Lift} {r : Cusp} (h : T.Drags P p q) (h' : T.Drags Q q r) : T.Drags (P * Q) p r :=
  ⟨h.isLift.mul h'.isLift, (act_mul h.isLift h'.isLift).trans (by simp [h.act_eq, h'.act_eq, mul_assoc])⟩

theorem SameArc.drags (same : T.SameArc a (p, q)) (ha : T.IsArc a) : T.Drags (canFind_pushPow.run (T, a, ⟨1⟩)) p q :=
  have ⟨lift, eq⟩ := canFind_pushPow.spec (T, a, ⟨1⟩) ⟨inferInstance, ha⟩
  ⟨lift, by rw [eq, (ha.congr same).site_snd, inv_mul_cancel_left, same.point_eq, zpow_one]⟩

theorem drags_stepPush (h : p = q ∨ Farey p q) : T.Drags (T.stepPush p q) p q := by
  unfold stepPush
  split
  next eq => exact eq ▸ .refl p
  next ne => exact (SameArc.refl (p, q)).drags (isArc_of_farey (h.resolve_left ne))

theorem turnPushes_spec {E : Chord} (hE : Farey E.1 E.2) (w : List Bool) :
    (∀ φ ∈ (T.turnPushes E ⟨w⟩).toList, IsLift T T φ.1) ∧ (T.turnPushes E ⟨w⟩).toList.length = w.length ∧
      ∀ n, T.Drags ((T.turnPushes E ⟨w⟩).toList.take n).prod E.1 (walkEdge E (w.take n)).1 := by
  induction w generalizing E with
  | nil => simpa [turnPushes, transduce] using Drags.refl _
  | cons t w ih =>
    obtain ⟨P, first, eq⟩ : ∃ P, T.Drags P E.1 (turnEdge E t).1 ∧
        (T.turnPushes E ⟨t :: w⟩).toList = P :: (T.turnPushes (turnEdge E t) ⟨w⟩).toList := by
      refine ⟨_, ?_, by rw [turnPushes, turnPushes, T.under_turnEdge_eq hE]; rfl⟩
      cases t
      · rw [ite_eq_right (by simp), ← T.under_turnEdge_eq hE]
        exact SameArc.drags ((T.over_edge _).exists_deck (T.over_under (farey_turnEdge hE true)))
          (isArc_of_farey (T.over_edge _).farey)
      · exact .refl _
    obtain ⟨lift, length, drags⟩ := ih (farey_turnEdge hE t)
    rw [eq]
    exact ⟨List.forall_mem_cons.2 ⟨first.isLift, lift⟩, congrArg (· + 1) length, fun
      | 0 => .refl _
      | n + 1 => first.trans (drags n)⟩

end Triangulation

open Triangulation

/-- One can push the puncture to the left end of any edge that a simple arc crosses. -/
theorem canFind_drags_crossedEdge : CanFind
    (fun p : Triangulation × Cusp × Binary ℕ => p.1.IsClosed ∧ p.1.IsArc (⊤, p.2.1) ∧ p.2.2.val < weight ⊤ p.2.1)
    fun p (P : Lift) => p.1.Drags P ⊤ (crossedEdge ⊤ p.2.1 p.2.2.val).1 := by
  let Valid (p : Triangulation × Cusp × Binary ℕ) := p.1.IsClosed ∧ p.1.IsArc (⊤, p.2.1) ∧ p.2.2.val < weight ⊤ p.2.1
  let w (p : Subtype Valid) := p.1.1.turnPushes (firstEdge ⊤ p.1.2.1) ((chordTurns ⊤ p.1.2.1).take p.1.2.2.val)
  have closed (p : Subtype Valid) : p.1.1.IsClosed := p.2.1
  have first (p : Subtype Valid) := fareyTriangle_firstEdge p.2.2.1.ne
  have spec (p : Subtype Valid) :=
    p.1.1.turnPushes_spec (first p).farey.symm ((chordTurns ⊤ p.1.2.1).toList.take p.1.2.2.val)
  have drags (p : Subtype Valid) (n : ℕ) :
      p.1.1.Drags ((w p).toList.take n).prod (crossedEdge ⊤ p.1.2.1 0).1
      (crossedEdge ⊤ p.1.2.1 (min n p.1.2.2.val)).1 := by
    rw [crossedEdge_eq p.2.2.1.ne, crossedEdge_eq p.2.2.1.ne, ← List.take_take]
    exact (spec p).2.2 n
  obtain ⟨K, hK, bits⟩ :=
    exists_hasBits_site (e := sub enc Valid) (T := (·.1.1)) (q := (·.1.2.1)) (·.2.2.1) (by polytime) (by polytime)
  have fast := ptime_tidyClass_prod (e := sub enc Valid) (T := (·.1.1)) (w := w) (fun p => (spec p).1) (fun p n => by
    rw [(drags p n).act_eq]
    simpa [mul_assoc] using (bits p _ (crossedEdge_mem (Nat.zero_lt_of_lt p.2.2.2))).mul
      (bits p _ (crossedEdge_mem ((min_le_right n _).trans_lt p.2.2.2))).inv)
    ((hK.add hK).add (.const 2)) (by polytime) (by simp only [w]; polytime)
  refine .of_ptime (f := fun p => p.1.1.stepPush ⊤ (firstEdge ⊤ p.1.2.1).1 * tidyClass p.1.1 p.1.1 (w p).toList.prod)
    (ptime_lift_mul (by polytime) fast) fun p => (drags_stepPush (.inr (first p).rotate.farey.symm)).trans ?_
  have all := drags p p.1.2.2.val
  rw [List.take_of_length_le (l := (w p).toList) ((spec p).2.1.trans_le (List.length_take_le ..)), min_self,
    crossedEdge_eq p.2.2.1.ne 0] at all
  exact ⟨(act_tidyClass all.isLift).1, (act_tidyClass all.isLift).2.trans all.act_eq⟩

end MappingClasses
