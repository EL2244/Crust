import Vrf.Transparency.Cipher.Statement.Trees
import Vrf.Transparency.Quantum.Proof.Lists
import Vrf.Vole.Proof.ExplainParts
/-! The calls of the routines on the cipher. -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Fintype Vrf.Nizk Vrf.Vole Transparency.Lists
namespace Ctr
theorem calls_via_mul {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool} {k n : ℕ} {f : (x : Q) → Prog Q' R' (R x)}
    (hf : ∀ x, Law.Calls o' (f x) (k * (o x).toNat)) {p : Prog Q R α} (hp : Law.Calls o p n) : Law.Calls o' (p.via f) (k * n) := by
  have := calls_serve_one (h := fun x (u : Unit) => (·, u) <$> f x) (fun x _ => lawCalls_map _ (hf x)) hp ()
  rwa [serve_still, Law.calls_map] at this
theorem calls_mark {Q α : Type} {R : Q → Type} {o : Q → Bool} {n : ℕ} {p : Prog Q R α} (hp : Law.Calls Qrom.all p n) : Law.Calls o p n := by
  have := calls_via_mul (o' := o) (k := 1) (f := call) (fun x => Hop.calls_call _ (Bool.toNat_le _)) hp
  rwa [via_self, one_mul] at this
/-- The search calls the tree once. -/
theorem search_tree {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z : Type} {V : Z → Type} {O : Ops R Z V} {o : Z → Bool} (h) {rv} {n}
    (hl : ∀ i, Law.Calls o (O.C.last h i) 0) (hr : ∀ c, Law.Calls o (rv c) n) (hd : ∀ c, rv c = pure none ∨ Leaves (· ≠ none) (rv c)) (l) :
    Law.Calls o (O.search h rv l) n := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    refine Hop.calls_le (hl i) (fun c => ?_) (Nat.zero_add n).le
    rcases c with _ | c
    · exact ih
    dsimp only; split
    · exact ih
    rcases hd c with e | e
    · rw [e]; exact ih
    · rw [bind_congr_leaves e (g := fun y => pure (y.map fun o => (i, c, o))) fun y hy => by cases y; exacts [(hy rfl).elim, rfl]]
      exact lawCalls_bind (b := 0) (hr c) fun _ => trivial
theorem prove_marked {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z : Type} {V : Z → Type} {O : Ops R Z V} (H : O.Small) {o : Z → Bool}
    (hl : ∀ h i, Law.Calls o (O.C.last h i) 0) (x w) : Law.Calls o (O.prove x w) (nv S R) := by
  rw [(Ops.parts _).1]
  refine Hop.calls_le (lawCalls_of_all H.nonce) (fun _ => lawCalls_bind (lawCalls_of_all (H.salt ..).2) fun σ =>
    lawCalls_bind (lawCalls_of_all (H.coins ..)) fun k => lawCalls_bind (lawCalls_of_all (H.grow ..).2) fun _ =>
    lawCalls_bind (lawCalls_of_all (H.upto ..).2) fun r => lawCalls_map _ (search_tree _ (hl _)
      (fun c => lawCalls_of_all (H.reveal ..).2) (H.decides _ _ _) _)) ?_
  unfold nv Shape.width; omega
theorem verify_small {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z : Type} {V : Z → Type} {O : Ops R Z V} (H : O.Small) (s π) :
    Law.Calls Qrom.all (O.verify s π) (nv S R) := lawCalls_mono (H.verify s π).2.law (by have := le_nv S R; omega)
end Ctr
open Ctr
variable {F : Whole} {K : Blocks F} {T R J W Wit : Type} [Fintype T] [Fintype W] {z : Size} {L : Lists F.G.K (Empty ⊕ T) R J W z}
  [Fintype L.St] [Nonempty L.St] (Y : Layout K L) (U : L.Use Wit)
namespace Layout
theorem small : Y.form.ops.Small := small_running _ (salted K L).small
def tree : Y.form.Pts → Bool | .node .. | .leaf .. => true | _ => false
theorem brief_grow (c) : Brief (Y.grow c) (Y.b + 2) := by
  cases c with
  | node σ p s => exact (Brief.call _).bind_le (fun _ => (Brief.call _).bind (b := 0) fun _ => .pure _ _) (by omega)
  | leaf σ i j s => exact Brief.map _ (Brief.mono (Brief.all (ι := Fin (Y.b + 2)) (a := 1) fun _ => .call _) (by simp))
  | _ => exact (Brief.call _).mono (by omega)
theorem cipher_grow (c) : Law.Calls Sum.isLeft (Y.grow c) ((Y.b + 2) * (Y.tree c).toNat) := by
  cases c with
  | node => exact lawCalls_mono (lawCalls_of_all (Y.brief_grow _).2) (mul_one _).ge
  | leaf => exact lawCalls_mono (lawCalls_of_all (Y.brief_grow _).2) (mul_one _).ge
  | _ => exact Hop.calls_call _ (Nat.zero_le _)
theorem all_grow {α} {p : Prog _ Y.form.Ans α} {n} (h : Law.Calls Qrom.all p n) : Law.Calls Qrom.all (p.via Y.grow) ((Y.b + 2) * n) :=
  calls_via_mul (fun c => lawCalls_mono (lawCalls_of_all (Y.brief_grow c).2) (mul_one _).ge) h
abbrev nv' := nv Y.form.S L.rel
theorem verify_brief (s π) : NoDraw ((Y.system U).verify s π) ∧ Law.Calls Qrom.all ((Y.system U).verify s π) ((Y.b + 2) * Y.nv') :=
  ⟨noDraw_via (fun c => (Y.brief_grow c).1) (Y.small.verify s π).1,
    Y.all_grow (verify_small Y.small s π)⟩
theorem keep_calls (s u) : Law.Calls Qrom.all ((Y.tester U).simulate s u) ((Y.b + 2) * Y.nv') := by
  refine Y.all_grow ?_
  simp only [Blank.tester]; split
  exacts [trivial, lawCalls_map _ (Y.small.keep _ _)]
theorem lawful : Lawful (Y.system U) (Y.tester U) ((Y.b + 2) * (Y.nv' + 2 * F.z.counters)) ((Y.b + 2) * Y.nv') ((Y.b + 2) * Y.nv') :=
  ⟨fun s π => (Y.verify_brief U s π).1, fun _ _ => Y.all_grow (lawCalls_mono (Y.small.prove _ _).law (le_np Y.form.S L.rel Y.form.z)),
    fun s π => (Y.verify_brief U s π).2, Y.keep_calls U⟩
theorem prove_tree (x w) : Law.Calls Y.tree (Y.form.ops.prove x w) Y.nv' := prove_marked Y.small (fun h i => by
  refine lawCalls_bind (a := 0) (b := 0) (Hop.calls_call _ le_rfl) fun _ => ?_
  split
  exacts [lawCalls_map _ (Hop.calls_call _ le_rfl), trivial]) x w
end Layout
end Vrf.Transparency.Post
