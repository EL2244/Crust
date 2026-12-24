import OneWayHelp.Definitions.Standard
import OneWayHelp.Machines.Oracles
import Shared.Complexity.Circuit.Bool

/-! # Whatever offers a protocol can run it -/

noncomputable section
namespace OneWayHelp
open Complexity Cryptography

variable {α Q A : Type} [Coded Q] [Coded A] {e : α → Tree} {O : α → Q → A} {P : α → Exchange}

theorem presentable_exchanges : Presentable fun _ : ℕ => Exchange :=
  ⟨⟨0, Sum.inl (0, 0)⟩, .nat,
    (by ptime : Recognized enc fun _ : ℕ => ℕ × ℕ ⊕ (List Bool ⊕ List Bool) ⊕ List Bool ⊕ List Bool)⟩

/-- Coins as truth values. -/
theorem law_decide (n : ℕ) : (law fun (ρ : Str n) i => decide (ρ i = 1)) = unif (Fin n → Bool) :=
  law_bijective (Function.bijective_iff_has_inverse.2 ⟨fun c i => F2.ofBool (c i),
    fun _ => funext fun _ => F2.ofBool_toBool _, fun _ => funext fun _ => F2.toBool_ofBool _⟩)

theorem psample_coins {n : α → ℕ} (hn : PTime e n) : PSample e fun a => unif (Fin (n a) → Bool) :=
  PSample.congr (by ptime) fun a => (law_decide (n a)).symm

theorem Exchange.length_history (P : Exchange) (a b : List Bool) (i : ℕ) : (P.history a b i).length = i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [Exchange.history, ih]

theorem Exchange.length_le_of_mem_history (P : Exchange) (a b : List Bool) (i : ℕ) :
    ∀ m ∈ P.history a b i, m.length ≤ P.size := by
  induction i with
  | zero => nofun
  | succ i ih => exact List.forall_mem_append.2 ⟨ih, List.forall_mem_singleton.2 (List.length_take_le ..)⟩

namespace Offers

theorem exchange (numbers : PTime e fun a => ((P a).size, (P a).messages))
    (sayA : OTime (ext e fun _ => List Bool × Transcript) (fun p => (P p.1).alice.say p.2) fun p => O p.1)
    (keyA : OTime (ext e fun _ => List Bool × Transcript) (fun p => (P p.1).alice.key p.2) fun p => O p.1)
    (sayB : OTime (ext e fun _ => List Bool × Transcript) (fun p => (P p.1).bob.say p.2) fun p => O p.1)
    (keyB : OTime (ext e fun _ => List Bool × Transcript) (fun p => (P p.1).bob.key p.2) fun p => O p.1) :
    Offers e P O :=
  let alice (a : α) := Sum.map (P a).alice.say (P a).alice.key
  let bob (a : α) := Sum.map (P a).bob.say (P a).bob.key
  oTime_sumMap (fun a (_ : Unit) => ((P a).size, (P a).messages)) (fun a => Sum.map (alice a) (bob a))
    numbers.weaken.oTime <| oTime_sumMap alice bob
      (oTime_sumMap (fun a => (P a).alice.say) (fun a => (P a).alice.key) sayA keyA)
      (oTime_sumMap (fun a => (P a).bob.say) (fun a => (P a).bob.key) sayB keyB)

/-- The four functions of the parties. -/
theorem parties (h : Offers e P O) : OTime (ext e fun _ => List Bool × Transcript)
    (fun p => (((P p.1).alice.say p.2, (P p.1).alice.key p.2), (P p.1).bob.say p.2, (P p.1).bob.key p.2))
    fun p => O p.1 := by
  have h := h.weaken fun _ => List Bool × Transcript
  have input {t u v : Tree} := ptree_tagged (t := t) <| ptree_tagged (t := u) <| ptree_tagged (t := v)
    (PTree.self (e := ext e fun _ => List Bool × Transcript)).snd
  refine .pair (.pair ?_ ?_) (.pair ?_ ?_)
  · exact (oTree_snd <| oTree_snd <| oTree_snd <| h.call (fun p => Sum.inr (.inl (.inl p.2))) input :)
  · exact (oTree_snd <| oTree_snd <| oTree_snd <| h.call (fun p => Sum.inr (.inl (.inr p.2))) input :)
  · exact (oTree_snd <| oTree_snd <| oTree_snd <| h.call (fun p => Sum.inr (.inr (.inl p.2))) input :)
  · exact (oTree_snd <| oTree_snd <| oTree_snd <| h.call (fun p => Sum.inr (.inr (.inr p.2))) input :)

theorem numbers (h : Offers e P O) : OTime e (fun a => ((P a).size, (P a).messages)) O :=
  (oTree_snd <| h.call (fun _ => Sum.inl ()) (PTree.const _) :)

theorem history (h : Offers e P O) {x y : α → List Bool} {n : α → ℕ} (size : PTime e fun a => (P a).size)
    (hx : PTime e x) (hy : PTime e y) (hn : PTime e n) : OTime e (fun a => (P a).history (x a) (y a) (n a)) O := by
  have step {F : α → List Bool × Transcript → (List Bool × List Bool) × List Bool × List Bool} {k : α → ℕ}
      (hk : PTime e k) (hF : OTime (ext e fun _ => List Bool × Transcript) (fun p => F p.1 p.2) fun p => O p.1) :
      OTime (ext (ext e fun _ => ℕ) fun _ => Transcript) (fun p => p.2 ++
        [(if p.1.2 % 2 = 0 then (F p.1.1 (y p.1.1, p.2)).2.1 else (F p.1.1 (x p.1.1, p.2)).1.1).take (k p.1.1)])
        fun p => O p.1.1 := by oracletime
  refine OTime.recurrence_of_small (σ := fun a => (P a).history (x a) (y a))
    (fun a i t => t ++ [(if i % 2 = 0 then (P a).bob.say (y a, t) else (P a).alice.say (x a, t)).take (P a).size])
    (b := fun a => n a * ((P a).size * (3 + 1) + 1 + 1) + 1) (fun _ _ _ => rfl) hn PTime.nil
    (step (F := fun a q => (((P a).alice.say q, (P a).alice.key q), (P a).bob.say q, (P a).bob.key q)) size h.parties)
    ((hn.pbound.mul (((size.pbound.mul (.const _)).add (.const 1)).add (.const 1))).add (.const 1)) fun a i hi => ?_
  refine (size_enc_list_le fun m hm => ?_).trans
    (Nat.succ_le_succ (Nat.mul_le_mul_right _ (((P a).length_history ..).trans_le hi)))
  exact (size_enc_list_le (k := 3) fun b _ => by cases b <;> decide).trans
    (Nat.succ_le_succ (Nat.mul_le_mul_right _ ((P a).length_le_of_mem_history _ _ _ m hm)))

/-- The transcript and Bob's key can be sampled. -/
theorem execution (h : Offers e P O) : OPPT e (fun a => (P a).execution.map fun r => (r.transcript, r.keyB)) O := by
  -- first ask for the two numbers
  let N (a : α) := {n : ℕ × ℕ // n = ((P a).size, (P a).messages)}
  refine OPPT.after (X := N) (x := fun a => ⟨_, rfl⟩) h.numbers
    (fun a _ => (P a).execution.map fun r => (r.transcript, r.keyB)) ?_
  have known : PTime (ext e N) fun p => ((P p.1).size, (P p.1).messages) :=
    PTime.var.subtypeVal.congr fun p => p.2.2.symm
  let C (p : Σ a, N a) := (Fin (P p.1).size → Bool) × (Fin (P p.1).size → Bool)
  have coins : PSample (ext e N) fun p => unif (C p) :=
    ((psample_coins known.fst).prod (psample_coins known.fst)).congr fun _ => unif_prod_unif.symm
  have h' := (h.weaken N).weaken C
  have written {β : Type} {c : β → Tree} {n : β → ℕ} {x : ∀ b, Fin (n b) → Bool} (hx : PTime c x) :
      PTime c fun b => List.ofFn (x b) :=
    have := PTime.of_listed_fin hx.listed
    by ptime
  have alice : PTime (ext (ext e N) C) fun q => List.ofFn q.2.1 := written PTime.var.fst
  have bob : PTime (ext (ext e N) C) fun q => List.ofFn q.2.2 := written PTime.var.snd
  have transcript := h'.history known.fst.weaken alice bob known.snd.weaken
  have key := ((bob.oTime.pair transcript).bind (fun q i => (P q.1.1).bob.key i) (oTree_snd (oTree_snd h'.parties)))
  exact OPPT.of_psample (O := fun p => O p.1) (f := fun p (c : C p) =>
    let t := (P p.1).history (List.ofFn c.1) (List.ofFn c.2) (P p.1).messages
    (t, (P p.1).bob.key (List.ofFn c.2, t))) coins (transcript.pair key)

end Offers
end OneWayHelp
