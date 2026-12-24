import PermutablePRP.Cipher.Correctness
import PermutablePRP.Tables.SearchTime
import Shared.Complexity.Classes.RecognizedNumbers

/-!
# The cipher takes polynomial time, given an oracle for the seeds

The holder of a key can answer that oracle, which gives the running times of the five algorithms (`Algorithms`). The proofs of
security answer it in other ways.
-/

noncomputable section
namespace PermutablePRP
open Complexity Cryptography Equiv Finset

variable {α Q A : Type} [Coded Q] [Coded A] {e : α → Tree} {O : α → Q → A} {lam N : α → ℕ} {rule : α → Rule}

/-! ## Making and using a patch -/

theorem Rule.Computed.patched (h : Computed e rule O) {patch : α → Patch} (hp : PTime e patch) :
    Computed e (fun a => (rule a).patched (patch a)) O :=
  OTime.apply h fun p z => ((patch p.1).lookup p.2.1).getD z

/-- The dots of `π` in the rows `A`. -/
def dots {N : ℕ} (A : Finset (Fin N)) (π : Perm (Fin N)) : Finset Rect := A.image fun x => (word x, word (π x))

theorem countIn_eq_card_dots {N : ℕ} (A : Finset (Fin N)) (π : Perm (Fin N)) (u v : Word) :
    countIn A π u v = #{d ∈ dots A π | u <:+ d.1 ∧ v <:+ d.2} := by
  rw [dots, filter_image, card_image_of_injective _ fun x y h => word_inj.1 (Prod.mk.inj h).1]
  rfl

theorem toFinset_map_sorted {β γ : Type} [Coded β] [DecidableEq γ] (s : Finset β) (f : β → γ) :
    ((sorted s).map f).toFinset = s.image f := by ext; simp

variable {Γ : ∀ a, Perm (Fin (N a))} {c : α → Bool}

/-- Going through the list of moved points, each with its image under `Γ^c`. -/
theorem otime_image_support (f : ∀ a, Fin (N a) → Fin (N a) → Rect) (hΓ : PTime e fun a => Listing.mk (Γ a)) (hc : PTime e c)
    (hf : OTime (ext e fun a => Binary (Fin (N a)) × Binary (Fin (N a))) (fun p => f p.1 p.2.1.val p.2.2.val) fun p => O p.1) :
    OTime e (fun a => (Γ a).support.image fun x => f a x (bif c a then Γ a x else x)) O := by
  have pairs : PTime e fun a => Listing.pairs ⟨Γ a⟩ := hΓ
  have listed : PTime e fun a => sorted ((Listing.pairs ⟨Γ a⟩).image fun p => (p.1, bif c a then p.2 else p.1)) := by ptime
  refine ((OTime.map (f := fun a p => f a p.1.val p.2.val) listed hf).apply fun _ l => l.toFinset).congr fun a => ?_
  rw [toFinset_map_sorted, Listing.pairs, image_image, image_image]
  cases c a <;> rfl

theorem otime_word (hN : BTime e N) (x : ∀ a, Fin (N a)) (hx : OTime e (fun a => Binary.mk (x a).val) O) :
    OTime e (fun a => word (x a)) O :=
  OTime.apply (f := fun a => Binary.mk (x a)) hx (fun _ y => word y.val) (ptime_word (PTime.weaken hN) PTree.self.snd)

/-- Step 1 of Permute finds the dots that are moved. -/
theorem Rule.Computed.dots (h : Computed e rule O) (hN : BTime e N) (side : Side) (hΓ : PTime e fun a => Listing.mk (Γ a))
    (hc : PTime e c) :
    OTime e (fun a => dots (movedRows side (Γ a) ((rule a).perm (N a))) (permuted side (Γ a) (c a) ((rule a).perm (N a)))) O := by
  let e' := ext e fun a => Binary (Fin (N a)) × Binary (Fin (N a))
  have h := h.pull (e' := e') Sigma.fst ptree_ext
  have hN : BTime e' fun p => N p.1 := PTime.weaken hN
  have point : BTime e' fun p => p.2.1.val.val := PTree.self.snd.fst
  have image : BTime e' fun p => p.2.2.val.val := PTree.self.snd.snd
  cases side
  · refine (otime_image_support (fun a x x' => (word x, word ((rule a).perm (N a) x'))) hΓ hc
      ((ptime_word hN point).oTime.pair (otime_word hN _ (h.perm hN image)))).congr fun a => ?_
    cases c a <;> rfl
  · refine (otime_image_support (fun a y y' => (word (((rule a).perm (N a)).symm y), word y')) hΓ hc
      ((otime_word hN _ (h.perm_symm hN point)).pair (ptime_word hN image).oTime)).congr fun a => ?_
    rw [movedRows, PermutablePRP.dots, image_image]
    cases c a <;> simp [permuted, Function.comp_def]

/-- Step 2 finds the rectangles that these dots touch, computes their tables, and corrects them by (7.3). -/
theorem Rule.Computed.patch (h : Computed e rule O) (hN : BTime e N) {A : ∀ a, Finset (Fin (N a))} {π' : ∀ a, Perm (Fin (N a))}
    (agree : ∀ a, ∀ x ∉ A a, π' a x = (rule a).perm (N a) x)
    (before : PTime e fun a => PermutablePRP.dots (A a) ((rule a).perm (N a)))
    (after : PTime e fun a => PermutablePRP.dots (A a) (π' a)) :
    OTime e (fun a => patch (π' a) (touched (A a) ((A a).image ((rule a).perm (N a))))) O := by
  let W a := touched (A a) ((A a).image ((rule a).perm (N a)))
  let old a := PermutablePRP.dots (A a) ((rule a).perm (N a))
  have hW : PTime e W := .congr (f := fun a => ((old a).biUnion fun d => (prefixes d.1).toFinset) ×ˢ
    (old a).biUnion fun d => (prefixes d.2).toFinset) (by dsimp only [old]; ptime) fun a => by
      simp only [W, old, touched, intervals, PermutablePRP.dots, image_biUnion]
  let e' := ext e fun a => {r // r ∈ sorted (W a)}
  have inside (p : Σ a, {r // r ∈ sorted (W a)}) := mem_rects.1 (touched_subset (mem_sorted.1 p.2.2))
  have hr : PTime e' fun p => p.2.val := PTime.var.subtypeVal
  have entry := (h.pull (e' := e') Sigma.fst ptree_ext).counts (PTime.weaken hN) ((PTime.const false).cons hr.fst)
    ((PTime.const false).cons hr.snd) (fun p => (inside p).1) fun p => (inside p).2
  refine (OTime.map (f := fun a (r : {r // r ∈ sorted (W a)}) => (r.val, Binary.mk (tableAt (count (π' a)) r.val).t₀₀))
    hW.sorted.attach ((entry.apply (fun p z => (p.2.val, Binary.mk (z.val +
      countIn (A p.1) (π' p.1) (false :: p.2.val.1) (false :: p.2.val.2) -
      countIn (A p.1) ((rule p.1).perm (N p.1)) (false :: p.2.val.1) (false :: p.2.val.2))))
        (by simp only [countIn_eq_card_dots, e']; polytime)).congr fun p => ?_)).congr fun a => List.attach_map_val.symm
  dsimp only
  rw [← Rule.count_perm _ (u := false :: _) (v := false :: _) (inside p).1 (inside p).2,
    ← count_update (agree p.1), Nat.add_sub_cancel]
  rfl

@[ptime] theorem ptime_name {r : α → Rect} (hN : BTime e N) (hr : PTime e r) : PTime e fun a => name (N a) (r a) := by
  have hn : PTime e fun a => width (N a) := by polytime
  unfold name pad
  ptime

/-! ## The cipher -/

namespace Sampler
variable (sampler : Sampler) {tree : ∀ a, Seeds (lam a)}

theorem ptime_leaves (hlam : PTime e lam) (hN : BTime e N) : PTime e fun a => sampler.leaves (lam a) (N a) :=
  sampler.efficient_coins.ptime.pull (fun a => (width (N a), lam a + 2 * width (N a))) (show PTime e _ by polytime)

theorem computed_rule (hlam : PTime e lam) (hN : BTime e N) :
    Rule.Computed e (fun a => sampler.rule (N a) (values (tree a))) fun a => seedOracle (tree a) := by
  have hn : PTime e fun a => width (N a) := by polytime
  have hℓ := sampler.ptime_leaves hlam hN
  refine (otime_values (e := ext e fun _ => Rect × Margins) (tree := fun p => tree p.1) hlam.weaken (hn.addNat hn).weaken hℓ.weaken
    (ptime_name (PTime.weaken hN) PTime.var.fst)).apply
      (fun p seeds => Binary.mk (sampler.draw (width (N p.1)) (lam p.1 + 2 * width (N p.1)) p.2.2 fun j => orZero (seeds j) 0)) ?_
  exact sampler.efficient_draw.call (γ := Σ p : Σ _ : α, Rect × Margins, Fin (sampler.leaves (lam p.1) (N p.1)) → Str (lam p.1))
    (n := fun p => (width (N p.1.1), lam p.1.1 + 2 * width (N p.1.1))) (x := fun p => (p.1.2.2, fun j => orZero (p.2 j) 0))
    (by ptime) (by dsimp only; ptime)

theorem otime_perm (hlam : PTime e lam) (hN : BTime e N) {x : ∀ a, Fin (N a)} (hx : BTime e fun a => (x a).val) :
    OTime e (fun a => Binary.mk (sampler.perm (N a) (values (tree a)) (x a)).val) fun a => seedOracle (tree a) :=
  (sampler.computed_rule hlam hN).perm hN hx

theorem otime_perm_symm (hlam : PTime e lam) (hN : BTime e N) {y : ∀ a, Fin (N a)} (hy : BTime e fun a => (y a).val) :
    OTime e (fun a => Binary.mk ((sampler.perm (N a) (values (tree a))).symm (y a)).val) fun a => seedOracle (tree a) :=
  (sampler.computed_rule hlam hN).perm_symm hN hy

theorem otime_permute (hlam : PTime e lam) (hN : BTime e N) (side : Side) (hΓ : PTime e fun a => Listing.mk (Γ a))
    (hc : PTime e c) : OTime e (fun a => sampler.permute (tree a) side (Γ a) (c a)) fun a => seedOracle (tree a) := by
  have h := sampler.computed_rule (tree := tree) hlam hN
  have patch : OTime e (fun a => (sampler.permute (tree a) side (Γ a) (c a)).1) fun a => seedOracle (tree a) :=
    ((h.dots hN side hΓ (.const false)).pair (h.dots hN side hΓ hc)).andThen <|
      (h.pull (fun a => a) PTree.self.fst).patch (PTime.pull hN (fun a => a) PTree.self.fst)
        (fun a => permuted_agrees side (Γ a) _ (c a)) PTree.self.snd.fst PTree.self.snd.snd
  have hn : PTime e fun a => width (N a) := by polytime
  refine (patch.bind (fun a (l : Patch) => (l, puncture (tree a) (l.map fun p => name (N a) p.1).toFinset))
    (PTime.var.oTime.pair (otime_puncture hlam.weaken (hn.addNat hn).weaken (by ptime)))).congr fun a => ?_
  simp only [permute, PermutablePRP.patch, List.map_map, toFinset_map_sorted, Function.comp_def]

end Sampler
end PermutablePRP
