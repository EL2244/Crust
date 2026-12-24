import Vrf.Lattice.Proof.Lifts.Sim
import Vrf.Lattice.Proof.Bytes.Calls
import Vrf.Lattice.Statement
import Vrf.Qrom.Proof.Rerand.Runs
/-! # The reductions of Theorems 4 and 5 are circuits, and the ideal game answers the hash pointwise -/
noncomputable section
namespace Vrf.Lattice.Lifts
open Classical Common Vrf.Core Quantum Qrom Claims

section
variable {Q G α : Type} {R : Q → Type} {RG : G → Type} {o : Q → Bool} {a : G → Bool} {n : ℕ}
theorem plain_via {p : Prog Q R α} {r : (x : Q) → Prog G RG (R x)} (h : Law.Plain o p n) (hr : ∀ x, Law.Plain a (r x) 1) :
    Law.Plain a (p.via r) n := by
  induction p generalizing n with
  | ret b => trivial
  | draw q k ih => exact h
  | ask x k ih => exact (Law.Plain.bind (hr x) fun v => ih v (h.2.2 v)).mono (by have := h.2.1; omega)
theorem via_map {β : Type} (f : α → β) (p : Prog Q R α) (r : (x : Q) → Prog G RG (R x)) : (f <$> p).via r = f <$> p.via r := by
  induction p with
  | ret b => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact (congrArg (r x).bind (funext ih)).trans (Law.bind_assoc ..).symm
theorem plain_call {x : Q} (h : o x) : Law.Plain o (call x : Prog Q R _) 1 := ⟨h, one_pos, fun _ => trivial⟩
theorem calls_via {p : Prog Q R α} {r : (x : Q) → Prog G RG (R x)} (h : Law.Calls (fun _ => true) p n) (hr : ∀ x, Law.Calls a (r x) 1) :
    Law.Calls a (p.via r) n := by
  induction p generalizing n with
  | ret b => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact Hop.calls_le (p := r x) (hr x) (fun v => ih v (h.2 v)) (Nat.add_sub_cancel' h.1).le
theorem Within.mono {J : Type} {B : Attacker J Q R α} {ok q d n n'} (h : B.Within o ok q d n) (l : n ≤ n') : B.Within o ok q d n' :=
  ⟨h.1, fun j => (h.2 j).mono l⟩
end
variable {P : Params} [NeZero P.q]

/-! ## The ideal game -/
/-- The simulator answers a query from w, the hash and the output. -/
theorem still (P : Params) [NeZero P.q] (rule : Rule) (μ) : (simulator P rule).Still μ 3 := by
  rintro (p | e | c | e) s h
  · have e : ∃ H, (∀ p, Law.Plain (fun _ => true) (H p) 3) ∧ (simulator P rule).oracle p s.1 = (·, s.1) <$> lookup H s.1.2 p := by
      refine ⟨_, fun p => ?_, rfl⟩
      dsimp only
      split
      · exact (plain_call rfl).mono (by norm_num)
      refine Law.Plain.bind (a := 1) (b := 2) ((plain_map _).2 (plain_call rfl)) fun w => ?_
      split_ifs
      · exact Law.Plain.bind (a := 1) (b := 1) (plain_call rfl) fun _ => Law.Plain.bind (b := 0) (plain_call rfl) fun _ => trivial
      · exact (plain_call rfl).mono (by norm_num)
    obtain ⟨H, u, e⟩ := e
    refine ⟨(simulator P rule).under s.2 (lookup H s.1.2 p), plain_via (lookup_plain (u p) _) ?_, ?_⟩
    swap
    · simp only [System.Sim.game, e, System.Sim.under, via_map]
      exact Law.map_bind ..
    · rintro ((x | z) | e)
      · exact plain_call rfl
      · exact plain_call rfl
      · dsimp only; split_ifs
        exacts [(plain_map _).2 (plain_call rfl), trivial]
  exacts [absurd h (by simp [System.mark]), absurd h (by simp [System.mark]), e.elim]

/-! ## Step 5 -/
theorem hybrid_lifts {J : Type} (i : ℕ) (patch : J → Bytes → P.Stream → P.Stream) (put : J → Secrets P → Head P → Head P) :
    Step6.Honest P fun A q d h N => (A.inside (hybrid P i patch put)).Within (fun _ => true) (Law.Plain (fun _ => true) · 1) q d (h + 2 * N + 7) ∧
      ∀ z, Same ((hybrid P i patch put).run A.shadow z) ((A.inside (hybrid P i patch put)).shadow z) := fun A q d h N hA hN _ => by
  refine (simCode_lifts (n := 7) (v := 1) (fun j => ?_) (fun _ _ => ?_) (fun _ _ => ?_) hA hN).imp_left fun w => Within.mono w (by omega)
  · exact Hop.calls_add (n := 6) (m := 1) (calls_via ((shared_total P).law _) fun _ => Law.calls_map.2 (Hop.calls_one _))
      fun _ _ _ _ _ => ⟨le_rfl, fun _ _ _ => trivial⟩
  exacts [(plain_map _).2 (plain_call rfl), ⟨le_rfl, fun _ => trivial⟩]

/-! ## Step 6 -/
variable (S : Step6) [NeZero S.P.q]
theorem around_lifts : Step6.Honest S.P fun A q d h N =>
    (A.inside S.around).Within (fun _ => true) (Law.Plain (S.rerand.marks (fun _ => true) false) · 2) q d (2 * h + 3 * N + 7) ∧
      ∀ z, Same (S.around.run A.shadow z) ((A.inside S.around).shadow z) := fun A q d h N hA hN _ => by
  refine (simCode_lifts (n := 7) (v := 1) (fun j => ?_) (fun _ _ => ?_) (fun _ _ => ?_) hA hN).imp_left fun w => Within.mono w (by omega)
  · exact Hop.calls_add (n := 6) (m := 1) (calls_via ((shared_total _).law _) fun _ => Hop.calls_one _)
      fun _ _ _ => ⟨le_rfl, fun _ _ _ => trivial⟩
  · refine Law.Plain.bind (a := 1) (b := 1) (plain_call rfl) fun σ => ?_
    split
    exacts [(plain_map _).2 (plain_call rfl), trivial]
  · exact Hop.calls_one _
theorem left_free {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {m : Q ⊕ Q' → Bool} (hm : ∀ x, m (.inl x) = false) (p : Prog Q R α) :
    Law.Calls m (left (R' := R') p) 0 := by
  induction p with
  | ret b => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨by simp [hm], fun r => Law.calls_mono (ih r) (Nat.zero_le _)⟩
theorem function_lifts : Step6.Honest S.P fun A q d h N => ∀ v, let L := S.rerand.reduction (fun _ : Bytes => S.P.Stream) (some v)
    ((A.inside S.around).through L).Within (fun _ => true) (Law.Plain (fun _ => true) · 2) q d (2 * h + 3 * N + 7) ∧
    ∀ z, Same (L.run (S.around.run A.shadow) z) (aside L.ν (((A.inside S.around).through L).shadow z)) := by
  intro A q d h N hA hN hl v L
  obtain ⟨F, same⟩ := around_lifts S A q d h N hA hN hl
  have pw : Law.Pointwise (S.rerand.marks (fun _ => true) false) (fun _ => true) 1 L.host := by
    rintro (y | x | x) s hx
    · exact ⟨.ask (.inl y) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
    · exact ⟨.ask (.inr x) fun u => .ret _, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
    · cases hx
  refine ⟨⟨⟨F.1.1, fun i => caps_serve _ (F.1.2 i.1) (fun f s v => (plain_served pw v s).mono (mul_one 2).le) _⟩, fun i => ?_⟩, fun i => ?_⟩
  · refine Rerand.live_one ?_ (F.1.2 i.1) (fun f v => stays_plain pw v) (F.2 i.1) _
    rintro (y | x | x) s <;> exact ⟨_, _, rfl, rfl⟩
  · exact Same.aside L.ν ((Same.bind ((same i.1).serve L.host _) fun _ => .refl _).trans
      (same_of_alike (shadow_serve L.last (F.1.2 i.1) (fun f v => stays_plain pw v) _ _)))

/-! ## Code that passes calls on -/
/-- Code that answers an oracle call by one oracle call and a message by one message keeps the counts on all branches. -/
theorem relay_lifts {I J Q G α β : Type} {R : Q → Type} {RG : G → Type} {o : Q → Bool} {a : G → Bool} {c : Code I R α J RG β} {n : ℕ}
    (pw : Law.Pointwise o a 1 c.host) (hf : ∀ j m, Law.Calls m (c.first j) 0)
    (hh : ∀ x s, Law.Calls a (c.host x s) (o x).toNat ∧ Law.Calls (!a ·) (c.host x s) (!o x).toNat)
    (hl : ∀ r s, Law.Calls a (c.last r s) n ∧ Law.Calls (!a ·) (c.last r s) 0) {A : Attacker I Q R α} {q d h N : ℕ}
    (hA : A.Caps o 1 q d h) (hN : Sends o A.shadow N) :
    (A.inside c).Caps a 1 q d (h + n) ∧ Sends a (A.inside c).shadow N ∧ ∀ z, Same (c.run A.shadow z) ((A.inside c).shadow z) := by
  have al (z) : Alike (c.run A.shadow z) ((A.inside c).shadow z) := by
    refine (congrArg (Alike _) (shadow_after _ _ A.start)).mpr ?_
    exact Alike.bind_right _ fun y => shadow_serve _ (hA.2 y.1) (fun f u => stays_plain pw u) _ _
  refine ⟨⟨hA.1, fun z => caps_of_skel (caps_after_none fun y => caps_serve _ (hA.2 y.1) (fun f s v => plain_served pw v s) _) ?_⟩,
    fun z => (Alike.calls_iff (al z) _).1 ?_, fun z => same_of_alike (al z)⟩
  · refine (congrArg (Law.Calls _ · _) (skel_after ..)).mpr (Hop.calls_le (hf z _) (fun y => ?_) (Nat.zero_add _).le)
    refine (congrArg (Law.Calls _ · _) (skel_served _ _ (A.tree y.1) _)).mpr ?_
    exact Hop.calls_add (calls_serve (fun x s => (hh x s).1) (hA.2 y.1).skel _) fun r => (hl ..).1
  · exact Hop.calls_le (hf z _) (fun y => Hop.calls_add (m := 0) (calls_serve (fun x s => (hh x s).2) (hN y.1) _) fun r => (hl ..).2)
      (Nat.zero_add _).le
omit [NeZero P.q] in
theorem tester_lifts : Step6.Honest P fun A q d h N => (A.inside (Step6.tester P)).Caps Sum.isLeft 1 q d (h + 10) ∧
    Sends Sum.isLeft (A.inside (Step6.tester P)).shadow N ∧
    ∀ z, Same ((Step6.tester P).run A.shadow z) ((A.inside (Step6.tester P)).shadow z) := fun A q d h N hA hN _ => by
  refine relay_lifts (c := Step6.tester P) (fun | .inl _, _, _ => ⟨call _, plain_call rfl, rfl⟩) (fun _ _ => trivial) ?_ (fun r s => ⟨?_, ?_⟩) hA hN
  · rintro (_ | _ | (_ | _) | e) _
    all_goals exact ⟨⟨le_rfl, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩
  · exact Law.calls_map.2 (calls_via ((verify_total ..).law _) fun _ => Hop.calls_one _)
  · exact Law.calls_map.2 (left_free (fun _ => rfl) _)
/-- A tester's challenge costs one request. -/
theorem answers_lifts {Q : Type} {R : Q → Type} (U : System Q R) (μ b) {A : Attacker _ _ U.Tests Prop} {q d h N : ℕ}
    (hA : A.Caps Sum.isLeft 1 q d h) (hN : Sends Sum.isLeft A.shadow N) : let c := U.answers μ b
    (A.inside c).Caps Sum.isLeft 1 q d h ∧ Sends Sum.isLeft (A.inside c).shadow N ∧ ∀ z, Same (c.run A.shadow z) ((A.inside c).shadow z) := by
  refine relay_lifts (c := U.answers μ b) (n := 0) (fun | .inl x, _, _ => ⟨call (R := Two R U.Reply) (.inl x), plain_call rfl, rfl⟩) (fun _ _ => trivial) ?_
    (fun _ _ => ⟨trivial, trivial⟩) hA hN
  rintro (_ | _ | e) s
  iterate 2 exact ⟨⟨le_rfl, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩
  constructor
  all_goals
    refine ⟨le_rfl, fun y => ?_⟩
    dsimp only [Prog.bind]
    split_ifs
    · trivial
    · refine Law.calls_map.2 ?_
      cases s.2.2 e
      exacts [Hop.calls_sample _, trivial]
theorem testLifts (P : Params) : Step6.TestLifts P := fun _ _ _ _ _ _ _ hA hN => answers_lifts _ _ _ hA hN

/-- **The lifts,** at every set and modulus. -/
theorem lifts : S.Lifts := ⟨hybrid_lifts _ _ _, hybrid_lifts _ _ _, hybrid_lifts _ _ _, hybrid_lifts _ _ _, hybrid_lifts _ _ _,
  hybrid_lifts _ _ _, function_lifts S, tester_lifts⟩
end Vrf.Lattice.Lifts
