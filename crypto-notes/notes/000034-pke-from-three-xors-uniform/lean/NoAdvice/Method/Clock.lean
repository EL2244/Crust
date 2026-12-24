import Foundations.PolyTime.Calculus.Types
import Foundations.PolyTime.Calculus.Tactic
import Foundations.PolyTime.Calculus.Pull
import Foundations.Extra

/-! # Running a program under a clock

`PTree e g` promises a running time only on the codes `e a` of legal parameters. A reduction that guesses its advice
will also try illegal ones. So we put a clock on the program, which makes it halt in polynomial time on every input. -/

open scoped Classical

noncomputable section
namespace NoAdvice
open Pke Unif

variable {α : Type} {e g : α → Unif.Tree}

/-- A map that runs in polynomial time on all arguments. -/
abbrev Total {β γ : Type} [Coded β] [Coded γ] (F : β → γ) : Prop := PTime enc F

theorem Total.call {β γ : Type} [Coded β] [Coded γ] {F : β → γ} (h : Total F) {x : α → β} (hx : PTime e x) :
    PTime e fun a => F (x a) := PTime.pull h x hx

@[ptime] theorem ptime_treeSize (h : PTime e g) : PTime e fun a => (g a).size :=
  (ptime_size (e := (enc : Unif.Tree → Unif.Tree))).pull g h

@[ptime] theorem ptime_node {f : α → Unif.Tree} (hf : PTime e f) (hg : PTime e g) :
    PTime e fun a => Unif.Tree.node (f a) (g a) := PTree.node hf hg
@[ptime] theorem ptime_treeFst (h : PTime e g) : PTime e fun a => (g a).fst := PTree.fst h
@[ptime] theorem ptime_treeSnd (h : PTime e g) : PTime e fun a => (g a).snd := PTree.snd h

/-- Given a bound B in unary, one total map reproduces every run of the term t that fits into B. -/
theorem exists_clocked (t : Term) : ∃ G : ℕ × Unif.Tree → Unif.Tree, Total G ∧
    ∀ {B x y m}, Eval t x y m → x.size + m ≤ B → G (B, x) = y := by
  have arg : PTime (enc : ℕ × Unif.Tree → Unif.Tree) fun p => p.2 := PTime.self.snd
  have bound : PTime (enc : ℕ × Unif.Tree → Unif.Tree) fun p => p.1 := PTime.self.fst
  induction t with
  | id => exact ⟨fun p => p.2, arg, fun h _ => by cases h; rfl⟩
  | nil => exact ⟨fun _ => .nil, PTime.const _, fun h _ => by cases h; rfl⟩
  | fst => exact ⟨fun p => p.2.fst, ptime_treeFst arg, fun h _ => by cases h; rfl⟩
  | snd => exact ⟨fun p => p.2.snd, ptime_treeSnd arg, fun h _ => by cases h; rfl⟩
  | pair f g ihf ihg =>
    obtain ⟨F, hF, eF⟩ := ihf
    obtain ⟨G, hG, eG⟩ := ihg
    refine ⟨fun p => .node (F p) (G p), ptime_node hF hG, fun h le => ?_⟩
    cases h with | pair h₁ h₂ => exact congrArg₂ _ (eF h₁ (by omega)) (eG h₂ (by omega))
  | comp f g ihf ihg =>
    obtain ⟨F, hF, eF⟩ := ihf
    obtain ⟨G, hG, eG⟩ := ihg
    refine ⟨fun p => F (p.1, G p), hF.call (bound.pair hG), fun h le => ?_⟩
    cases h with
    | comp h₁ h₂ =>
      have := h₁.size_le
      dsimp only
      rw [eG h₁ (by omega), eF h₂ (by omega)]
  | ite c f g ihc ihf ihg =>
    obtain ⟨C, hC, eC⟩ := ihc
    obtain ⟨F, hF, eF⟩ := ihf
    obtain ⟨G, hG, eG⟩ := ihg
    refine ⟨fun p => if C p = .nil then G p else F p, PTime.ite (.eq hC (.const _)) hG hF, fun h le => ?_⟩
    dsimp only
    cases h with
    | yes h₁ ne h₂ => rw [eC h₁ (by omega), ite_eq_right ne, eF h₂ (by omega)]
    | no h₁ h₂ => rw [eC h₁ (by omega), ite_eq_left rfl, eG h₂ (by omega)]
  | loop c f ihc ihf =>
    obtain ⟨C, hC, eC⟩ := ihc
    obtain ⟨F, hF, eF⟩ := ihf
    -- One round, which does nothing if the loop has ended or the next state would be too large.
    let round (p : ℕ × Unif.Tree) : Unif.Tree := if C p ≠ .nil ∧ (F p).size ≤ p.1 then F p else p.2
    have time : Total round :=
      PTime.ite (.and (.ne hC (.const _)) (.leNat (ptime_treeSize hF) bound)) hF arg
    refine ⟨fun p => (fun x => round (p.1, x))^[p.1] p.2, ?_, fun {B x y m} h le => ?_⟩
    · refine PTime.iterate_of_small (f := fun (p : ℕ × Unif.Tree) x => round (p.1, x))
        (time.call (bound.weaken.pair .var)) bound arg (bound.pbound.add arg.size) fun p i _ => ?_
      clear * -
      induction i with
      | zero => exact Nat.le_add_left ..
      | succ i ih =>
        rw [Function.iterate_succ_apply']
        generalize (fun x => round (p.1, x))^[i] p.2 = x at ih
        simp only [round]
        split_ifs with small
        exacts [small.2.trans (Nat.le_add_right ..), ih]
    · suffices ∀ n, m ≤ n → (fun x => round (B, x))^[n] x = y from this B (by omega)
      generalize ht : Term.loop c f = t at h
      induction h with
      | done h₁ =>
        cases ht
        intro n _
        exact Function.iterate_fixed (by simp [round, eC (B := B) h₁ (by omega)]) n
      | @again _ _ x _ y _ _ _ _ h₁ ne h₂ _ _ _ ih =>
        cases ht
        rintro (_ | n) hn
        · omega
        have := h₂.size_le
        have first : round (B, x) = y := by
          simp only [round]
          rw [eC h₁ (by omega), eF h₂ (by omega), ite_eq_left ⟨ne, by omega⟩]
        rw [Function.iterate_succ_apply, first]
        exact ih (by omega) rfl n (by omega)
      | _ => cases ht

/-- A computation on the legal codes extends to one on all trees. -/
theorem exists_total (h : PTree e g) : ∃ G : Unif.Tree → Unif.Tree, Total G ∧ ∀ a, G (e a) = g a := by
  obtain ⟨t, s, ⟨c, le⟩, runs⟩ := h
  obtain ⟨G, hG, eq⟩ := exists_clocked t
  exact ⟨fun x => G (x.size + (x.size + 1) ^ c, x), hG.call (by ptime),
    fun a => eq (runs a) (Nat.add_le_add_left (le a) _)⟩

end NoAdvice
