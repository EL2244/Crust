import SymmetricActions.Agreement.Timed
import SymmetricActions.Circuits
import Shared.Cryptography.UniformAdvice

/-! # Messages as bit strings

The parties write each message as its code, padded to a fixed length. On strings that are not codes they run with a clock, so
they need not recognize objects. -/

noncomputable section
namespace SymmetricActions
open Complexity Cryptography

def writeTree (m : ℕ) (t : Tree) : Str m := fun i => if t.word.getD i false = true then 1 else 0

def readTree {m : ℕ} (s : Str m) : Tree := (Tree.parse (List.ofFn fun i => decide (s i = 1))).fst

theorem readTree_writeTree {m : ℕ} {t : Tree} (h : t.size ≤ m) : readTree (writeTree m t) = t := by
  rw [← Tree.length_word] at h
  have : (List.ofFn fun i => decide (writeTree m t i = 1)) = t.word ++ List.replicate (m - t.word.length) false :=
    List.ext_getElem (by simp only [List.length_ofFn, List.length_append, List.length_replicate]; omega) fun i _ _ => by
      simp only [List.getElem_ofFn, writeTree, List.getElem_append, List.getElem_replicate, List.getD_eq_getElem?_getD]
      by_cases lt : i < t.word.length
      · simp only [List.getElem?_eq_getElem lt, dite_eq_left lt]; simp
      · simp only [List.getElem?_eq_none (not_lt.1 lt), dite_eq_right lt]; simp
  rw [readTree, this, Tree.parse_word_append]
  rfl

variable {α : Type} {e : α → Tree}

theorem ptime_writeTree {m : α → ℕ} {t : α → Tree} (hm : PTime e m) (ht : PTree e t) : PTime e fun a => writeTree (m a) (t a) :=
  have : PTime e fun a => (t a).word := ht.word
  .lam (.fin hm) (.ite (by ptime) (.const 1) (.const 0))

@[ptime] theorem ptime_readTree {m : α → ℕ} {s : ∀ a, Str (m a)} (hm : PTime e m) (hs : PTime e s) :
    PTime e fun a => readTree (s a) :=
  (PTree.parse (show PTime e fun a => List.ofFn fun i => decide (s a i = 1) by ptime)).fst

namespace Parties
variable {X M M' : Type} (P : Parties X M) (moves : X → Str P.coins → List M' → M' × M' × F2 × F2)

/-- Parties with as many coins and messages as `P`, and the given moves. -/
@[reducible] def withMoves : Parties X M' :=
  ⟨P.coins, P.messages, (moves · · · |>.1), (moves · · · |>.2.1), (moves · · · |>.2.2.1), (moves · · · |>.2.2.2)⟩

theorem advantage_eq (x : X) (eve : P.Eavesdropper) :
    P.advantage x eve = ((P.play x).ex fun o => (eve (x, o.1)).mass o.2.2) - 1 / 2 := rfl

theorem outcome_withMoves {write : M → M'}
    (h : ∀ x r t, moves x r (t.map write) = (write (P.sayA x r t), write (P.sayB x r t), P.keyA x r t, P.keyB x r t)) (x : X) :
    ((P.withMoves moves).on x).outcome = (P.on x).outcome.map fun o => (write ∘ o.1, o.2) := by
  have next (a b t) : ((P.withMoves moves).on x).next a b (t.map write) = write ((P.on x).next a b t) := by
    simp only [Protocol.next, h, List.length_map, apply_ite write]
  have history (a b i) : ((P.withMoves moves).on x).history a b i = ((P.on x).history a b i).map write := by
    induction i with
    | zero => rfl
    | succ i ih => simp only [Protocol.history, ih, next, List.map_append, List.map_singleton]
  unfold Protocol.outcome Protocol.view Protocol.transcript
  simp only [history, next, h]
  rfl

end Parties

/-- Efficient parties can use bit strings as messages, and Eve gains only a polynomial number of gates. Her circuit may be
given advice, which `e'` adds to the parameters. -/
theorem Timed.exists_strings {X M : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (M a)] [∀ a, Bits (X a)] [∀ a, Bits (M a)]
    [∀ a, Coded (Idx (X a))] [∀ a, Coded (Idx (M a))] {P : ∀ a, Parties (X a) (M a)} (h : Timed e P) {e' : α → Tree}
    (base : PTree e' e) (advice : PBound e fun a => (e' a).size) (hX : PSpace e' X) (hM : PSpace e' M) :
    ∃ (m s : α → ℕ) (P' : ∀ a, Parties (X a) (Str (m a))), PTime e m ∧ PBound e s ∧ Timed e P' ∧ ∀ a x,
      ((P' a).on x).error = ((P a).on x).error ∧ ∀ Q S ε, (P a).Secure Q x (S + s a) ε → (P' a).Secure Q x S ε := by
  obtain ⟨b, hb, short⟩ := h.short
  obtain ⟨m, hm, long⟩ := hb.exists_ptime
  obtain ⟨G, hG, agrees⟩ := exists_total_of_ptree h.moves
  let moves (a : α) (x : X a) (r : Str (P a).coins) (t : List (Str (m a))) : Str (m a) × Str (m a) × F2 × F2 :=
    let out := G (.node (e a) (enc (x, r, t.map readTree)))
    (writeTree _ out.fst, writeTree _ out.snd.fst, if out.snd.snd.fst = enc (1 : F2) then 1 else 0,
      if out.snd.snd.snd = enc (1 : F2) then 1 else 0)
  have outcome (a : α) := (P a).outcome_withMoves (moves a) (write := fun y => writeTree (m a) (enc y)) fun x r t => by
    have read : (t.map fun y => writeTree (m a) (enc y)).map readTree = t.map enc := by
      simp only [List.map_map, Function.comp_def, readTree_writeTree ((short a _).trans (long a))]
    have code : enc (x, r, t.map enc) = enc (x, r, t) :=
      congrArg (fun l => (enc x).node (.node (enc r) (.ofList l))) (List.map_id (t.map enc))
    have bit (k : F2) : (if enc k = enc (1 : F2) then 1 else 0) = k := by
      simpa only [enc_injective.eq_iff] using (F2.eq_ite k).symm
    simp only [moves, read, code, show G (.node (e a) (enc (x, r, t))) = _ from agrees ⟨a, x, r, t⟩]
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext (bit _) (bit _)))
  have hm' := hm.pull id base
  have count := Listed.fin (h.messages.pull id base)
  have view := hX.prod (.arrow count (.cube hm'))
  obtain ⟨s, hs, circuit⟩ := PTime.hasCirc (e := e')
    (f := fun a (v : X a × (Fin (P a).messages → M a)) => (v.1, fun i => writeTree (m a) (enc (v.2 i))))
    (PTime.var.fst.pair (.lam (count.pull _ ptree_ext) (ptime_writeTree hm'.weaken.weaken
      (PTime.var (ι := fun a => X a × (Fin (P a).messages → M a))).snd.unlam)))
    (hX.prod (.arrow count hM)) view
  refine ⟨m, _, fun a => (P a).withMoves (moves a), hm, ((PBound.const 200).mul (hs.add view.idx.pbound_card)).pull_of_size id advice,
    ⟨h.coins, h.messages, (PSpace.cube hm).bounded, ?_⟩, fun a x => ⟨?_, fun Q S ε secure eve computes => ?_⟩⟩
  · have input : PTime (ext e fun a => X a × Str (P a).coins × List (Str (m a))) fun p =>
      (p.2.1, p.2.2.1, p.2.2.2.map fun s => readTree s) := by ptime
    have out := hG.pull _ (ptree_ext.node input)
    have bit {γ : Type} {e t : γ → Tree} (ht : PTime e t) : PTime e fun c => if t c = enc (1 : F2) then (1 : F2) else 0 := by ptime
    exact .pair (ptime_writeTree hm.weaken out.fst) (.pair (ptime_writeTree hm.weaken out.snd.fst)
      (.pair (bit out.snd.snd.fst) (bit out.snd.snd.snd)))
  · rw [Protocol.error_eq_outcome, outcome]
    rfl
  · rw [Parties.advantage_eq, Parties.play, outcome]
    exact secure _ ((computes.comp (circuit a)).mono (by push_cast; rfl))

end SymmetricActions
