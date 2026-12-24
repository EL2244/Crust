import VrfRefine.AsconRingRaw.Proof.Carries
import VrfRefine.AsconRingRaw.Proof.Lifts
import VrfRefine.AsconRing.Proof.GamesSecret
import VrfRefine.Raw.Main
/-! # The bounds of the model, for the crate with one random oracle -/
noncomputable section
namespace VrfRefine.AsconRingRaw
open Aeneas Aeneas.Std Classical ascon_ring_vrf Vrf.Ring Vrf.Ring.Code Vrf.Core
open Common hiding Out
open VrfRefine.AsconRing hiding Family Owns Asks truth AnyKey Honest Secret tables logged reaches Unbiased
open VrfRefine.AsconRingHash hiding tables table back cut
open VrfRefine.AsconRingHash (tables)
open VrfRefine.Raw (Mean Under)
set_option exponentiation.threshold 1100
theorem Under.le {S : Type} {B : S → Type} {β : (s : S) → PMF (B s)} {f p q} (h : Under β f p) (e : p ≤ q) : Under β f q :=
  let ⟨f', p', a, b, c⟩ := h; ⟨f', p', a, b, c.trans e⟩
theorem anyKey_of (s : Single) : AnyKey := fun κ L hL X hX => by
  have c := carries_of s κ L hL X hX
  refine ⟨fun A a h q n f => ?_, fun T p A q hT hq => ?_⟩
  · have k := (shared a (2 * h) q n).1 _ (owns_turned (owns (κ := κ) f))
    simp only [Nat.cast_mul, Nat.cast_ofNat, nv_eq] at k
    exact ⟨owns_turned (owns f), fun still => Under.le ((c.1 A).1 still) (k.1 _), Under.le (c.1 A).2 k.2⟩
  · let T' (x : In) : Set Out := {y | ∃ x', input x' = x ∧ y ∈ T x'}
    have j : T' ∘ input = T := funext fun x => Set.ext fun y => ⟨fun ⟨_, a, b⟩ => strings_exact.inp a ▸ b, fun b => ⟨x, rfl, b⟩⟩
    have h0 : 0 ≤ p := ENNReal.toReal_nonneg.trans (hT empty)
    refine j ▸ Under.le (c.2.1 T' A) (hits_rare rings T' h0 (fun x => ?_) _ (.map ((turned_calls (k := 1) (o' := second)
      (layer_calls (fun y x e c => ?_) hq) fun y => ?_).mono (one_mul q).le)))
    · by_cases c : ∃ x', input x' = x
      · obtain ⟨x', rfl⟩ := c; exact (congrArg (mass _) (congrFun j x')).trans_le (hT x')
      · rw [show T' x = ∅ from Set.eq_empty_of_forall_notMem fun y ⟨x', a, _⟩ => c ⟨x', a⟩, mass]; simpa using h0
    · rw [kind_named e]; rcases y with (_ | _) | _ <;> first | rfl | cases c
    · exact AsconRing.back_calls y (fun _ => .inl (Nat.zero_le _)) (fun _ _ => Nat.zero_le _) (by rintro _ rfl; exact le_rfl)
theorem honest_of (s : Single) : Honest := fun κ L hL X hX U a h q n => by
  intro b S G h' forge
  have m := (carries_of s κ L hL X hX).2.2 U false
  have k := (shared (a + 2 * n) (2 * h + (nv + 16) * n) q n).2 U
  have c : ((2 * h + (nv + 16) * n : ℕ) : ℝ) = h' := by simp [h']
  refine ⟨fun _ _ f _ p => plays_carried f (asks p), fun A p l => ?_, fun hn => ⟨fun d A p => ?_, fun d A p => ?_⟩⟩
  · refine Under.le (m.1 A) ((k.1 _ (plays_carried _ (asks p)) fun pk => ?_).trans (codeStall.2 _))
    rw [carried, Wire.relay_run]
    refine Vrf.Nizk.leaves_map_iff.2 (Vrf.Nizk.leaves_via ?_ _)
    rw [turn_same]
    exact layer_leaves _ (layer_leaves _ (Vrf.Nizk.leaves_mono (l _) fun _ e => (List.length_map _).trans e))
  · refine Under.le (m.2.1 A) (((k.2 hn).1 d _ (plays_carried _ (asks p))).trans ?_)
    simp only [c, forge, ext, nv_eq]; linarith [zk_le (h' + nv + 16) n]
  · refine Under.le (m.2.2.1 A) (((k.2 hn).2.1 d _ (plays_carried _ (asks p))).trans ?_)
    simp only [c, forge, ext, nv_eq]
    iterate 8 refine add_le_add ?_ le_rfl
    exact zk_le ..
theorem side_turn {Q P : Type} {R : Q → Type} {O : P → Type} {M : Vrf.Core.Ring Q R} {w : Wire M} {Q' : Type} {R' : Q' → Type}
    (b : Raw.Bridge O R') (c : w.Code) (U y) (A : _ → Prog _ ((c.ring O).Sides U) Prop) (i) :
    Quantum.Same (((c.ring R').side U y).run (b.turn A) i) (b.turn (((c.ring O).side U y).run A) i) := by
  have : ((Raw.ring b.read (c.ring R')).side U y).run A = ((c.ring O).side U y).run A := by
    funext pk
    show (A pk).serve ((Raw.ring b.read (c.ring R')).side U y).host (pk, []) >>= _ = (A pk).serve ((c.ring O).side U y).host (pk, []) >>= _
    refine congrArg (· >>= _) (congrArg (Prog.serve · (A pk) (pk, [])) (funext₂ fun x s => ?_))
    rcases x with y | (e | (⟨i, l, x, m, a⟩ | i) | p) | ⟨i, l, x, m, a⟩ <;> rfl
  exact this ▸ ((Raw.Proof.ideals _ _ _ _ b).2.2 (c.ring R') U).1 y A i
theorem real_same {ω U} {A A' : strings.Player (Calls ω) U Prop} (e : ∀ i, Quantum.Same (A i) (A' i)) (E) :
    (model.system U false).real E (carried id A) = (model.system U false).real E (carried id A') := by
  refine Prog.Same.pr (Proof.same_run (Proof.same_run (fun i => ?_) _) _ ()) E
  rw [turn_same, turn_same]; exact same_layer e _ i
theorem answers_turn {P Q : Type} {O : P → Type} {R : Q → Type} (b : Raw.Bridge O R) (c : strings.Code) (U y μ)
    (A : ((c.ring O).system U false).Tester) (i) : (((c.ring R).system U false).answers (fun _ => μ) y).run (b.turn A) i =
      b.turn ((((c.ring O).system U false).answers (fun _ => μ) y).run A) i := by
  refine Eq.trans (by rfl) (Eq.trans (Raw.Proof.Parties.turn_inside (b := b) (h := (((c.ring R).system U false).answers (fun _ => μ) y).host)
    (h' := (((c.ring O).system U false).answers (fun _ => μ) y).host) (fun _ _ => rfl) (fun _ _ => rfl) (fun x s t => ?_) A i ([], ∅, fun _ => none)
    fun r => r.1 ∧ ∀ e ∈ r.2.2.1, System.Fresh (S := (c.ring R).system U false) r.2.1 e) ?_)
  · rcases x with (e | (⟨i, l, x, m, a⟩ | i) | p) | e
    exacts [rfl, rfl, rfl, p.elim, congrArg (Prog.ask _) (funext fun v => by
      show Prog.serve _ (ite _ _ _) _ = Prog.bind (Prog.via _ (ite _ _ _)) _
      by_cases u : y = true ∨ v = none
      · erw [if_pos u, if_pos u]; rfl
      · erw [if_neg u, if_neg u]; cases s.2.2 e <;> rfl)]
  · rw [Wire.fresh_code (O := O) c c R]; rfl
theorem secret_of (s : Single) : Secret := fun κ L hL X hX U a h q n hn => by
  intro b S ε
  have m := ((carries_of s κ L hL X hX).2.2 U false).2.2.2
  have two (c) {A : Bool → strings.Player (Long L) U Prop} {A' : Bool → strings.Player (Calls κ.ω) U Prop} {f}
      (e : ∀ y i, Quantum.Same (A' y i) (b.turn (A y) i)) (p : ∀ y, AsconRing.Asks (A' y) a h q n) (j : ideal c (A' true) = ideal c (A' false))
      (u : ∀ G, f G = ((S G).system U false).real (.fixed G) (A true) - ((S G).system U false).real (.fixed G) (A false)) :
      ∃ p, Mean (coins L) f p ∧ |p| ≤ ε (A' true) + ε (A' false) := by
    have k (y) : Mean (coins L) (fun G => ((S G).system U false).real (.fixed G) (A y))
        ((model.system U false).real (design.hashes Out) (carried id (A' y))) := real_same (e y) _ ▸ m _
    refine ⟨_ - (model.system U false).real (design.hashes Out) (carried id (A' false)), ?_,
      (abs_sub_le _ (ideal c (A' true)) _).trans (add_le_add (delta_le hn c (p true)) ?_)⟩
    · rw [funext u]
      exact ⟨(k true).1.sub (k false).1, (MeasureTheory.integral_sub (k true).1 (k false).1).trans (by rw [(k true).2, (k false).2])⟩
    · rw [j, abs_sub_comm]; exact delta_le hn c (p false)
  refine ⟨fun c A p => ⟨_, m A, delta_le hn c (asks p)⟩, fun c A p => ⟨fun y => side_asks c y (asks p), ?_⟩,
    fun c A p => ⟨fun y => answers_asks c y (asks p), ?_⟩⟩
  · exact two c (A := fun y => ((c.ring (Long L)).side U y).run A) (A' := fun y => ((c.ring (Calls κ.ω)).side U y).run (b.turn A))
      (fun y => side_turn b c U y A) (fun y => side_asks c y (asks p)) (ideal_sides c _) fun G => Wire.anonymous_eq c (code (X G) .Shake) (.fixed G) A
  · exact two c (A := fun y => (((c.ring (Long L)).system U false).answers (fun _ => unif Out) y).run A)
      (A' := fun y => (((c.ring (Calls κ.ω)).system U false).answers (fun _ => unif Out) y).run (b.turn A))
      (fun y i => Prog.Same.of_eq (answers_turn b c U y (unif Out) A i)) (fun y => answers_asks c y (asks p)) (ideal_worlds c _)
      fun G => Wire.pseudorandom_eq c (code (X G) .Shake) (unif Out) (.fixed G) A
end VrfRefine.AsconRingRaw
