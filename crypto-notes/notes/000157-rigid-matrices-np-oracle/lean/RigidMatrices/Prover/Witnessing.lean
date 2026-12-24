import RigidMatrices.Prover.Obtains

/-!
# Each rule of the prover is a step of an algorithm

The algorithm does not stop at the first hard matrix, but returns the list of all that it has met. If that list is
empty, then the statement holds.
-/

noncomputable section

namespace RigidMatrices

open Complexity Classical

variable {α β : Type} [Coded β] {e : α → Tree} {T : Lang} {n : α → ℕ} {Wanted : α → β → Prop} {P Q : α → Prop}

/-- With an oracle for `T`, a machine lists some wanted objects, and at least one unless `Q` holds. -/
def Finds (T : Lang) (e : α → Tree) (Wanted : α → β → Prop) (Q : α → Prop) : Prop :=
  ∃ out : α → List β, WithOracle T e out ∧ ∀ a, (∀ M ∈ out a, Wanted a M) ∧ (out a = [] → Q a)

namespace Finds

theorem mono (h : Finds T e Wanted P) (follows : ∀ a, P a → Q a) : Finds T e Wanted Q :=
  h.imp fun _ h => ⟨h.1, fun a => ⟨(h.2 a).1, fun empty => follows a ((h.2 a).2 empty)⟩⟩

/-- One candidate is tested. -/
theorem examine {M : α → β} (hM : WithOracle T e M) (test : WithOracle T e fun a => decide (P a))
    (wanted : ∀ a, ¬P a → Wanted a (M a)) : Finds T e Wanted P :=
  ⟨_, (OTime.pair test hM).apply fun _ x => if x.1 = true then [] else [x.2], fun a => by
    by_cases p : P a <;> simp [p, wanted a]⟩

/-- Two searches are run one after the other. -/
protected theorem and : Finds T e Wanted P → Finds T e Wanted Q → Finds T e Wanted fun a => P a ∧ Q a :=
  fun ⟨_, hl, spec⟩ ⟨_, hl', spec'⟩ => ⟨_, (OTime.pair hl hl').apply fun _ x => x.1 ++ x.2, fun a =>
    ⟨List.forall_mem_append.2 ⟨(spec a).1, (spec' a).1⟩,
      fun empty => (List.append_eq_nil_iff.1 empty).imp (spec a).2 (spec' a).2⟩⟩

/-- A search is run for each index. -/
theorem loop {Q : ∀ a, Fin (n a) → Prop} (hn : WithOracle T e n)
    (h : Finds T (ext e fun a => Fin (n a)) (fun x => Wanted x.1) fun x => Q x.1 x.2) :
    Finds T e Wanted fun a => ∀ i, Q a i := by
  obtain ⟨out, hout, spec⟩ := h
  refine ⟨fun a => ((List.finRange (n a)).map fun i => out ⟨a, i⟩).flatten, OTime.andThen hn ?_,
    fun a => ⟨?_, fun empty i => ?_⟩⟩
  · exact (OTime.map (f := fun a i => out ⟨a, i⟩) (ptime_last_result e n).finRange
      (OTime.pull hout id (PTree.self.fst.fst.node PTree.self.snd))).apply fun _ l => l.flatten
  · simp only [List.forall_mem_flatten, List.forall_mem_map]
    exact fun i _ => (spec ⟨a, i⟩).1
  · exact (spec ⟨a, i⟩).2 (List.flatten_eq_nil_iff.1 empty _ (List.mem_map_of_mem (List.mem_finRange i)))

/-- A conditional step is a loop that runs once or not at all. -/
theorem assume {Q : ∀ a, P a → Prop} (test : WithOracle T e fun a => decide (P a))
    (h : Finds T (sub e P) (fun x => Wanted x.1) fun x => Q x.1 x.2) : Finds T e Wanted fun a => ∀ p, Q a p := by
  obtain ⟨out, hout, spec⟩ := h
  have holds {a : α} (i : Fin (if decide (P a) = true then 1 else 0)) : P a := by have := i.2; grind
  exact (loop (Q := fun a i => Q a (holds i)) (OTime.apply test fun _ b => if b = true then 1 else 0)
    ⟨_, OTime.pull hout (fun x => ⟨x.1, holds x.2⟩) ptree_ext, fun x => spec ⟨x.1, holds x.2⟩⟩).mono
    fun a all p => all ⟨0, by simp [p]⟩

end Finds

variable {F : Type} [Data F]

/-- That a matrix is not hard has a certificate, such as a decomposition. -/
def Refutable (Hard : ℕ → ∀ n, Square n F → Prop) : Prop :=
  ∀ {Γ : Type} [Context Γ] {n : Γ → ℕ} {M : ∀ γ, Square (n γ) F}, PolyAccessible n → PolySize n → PolyAccessible M →
    InNP fun γ => ¬ Hard (logOrder γ) (n γ) (M γ)

/-- **A derivation is an algorithm.** It can be run on any input that the machine has obtained. -/
theorem OrAborts.finds [Coded F] [Word F] [Finite F] {Hard : ℕ → ∀ n, Square n F → Prop} (hard : HardFor NP T)
    (test : Refutable Hard) {Γ : Type} [Context Γ] {Q : Γ → Prop} (derivation : OrAborts Hard Q) {α : Type}
    {e : α → Tree} {x : α → Γ} (h : Obtains T e x) :
    Finds T e (fun a (M : Σ n, Square n F) => Hard (logOrder (x a)) M.1 M.2) fun a => Q (x a) := by
  induction derivation generalizing α with
  | examine M hn small hM =>
    exact .examine (h.matrix hard hn small hM) (h.decides hard (test hn small hM)) fun _ => of_not_not
  | combine _ _ follows ih ih' => exact ((ih h).and (ih' h)).mono fun _ both => follows _ both.1 both.2
  | comp _ g hg order ih => simpa only [order] using ih (h.comp g hg order)
  | assume hP _ ih => exact .assume (h.decides hard hP) (ih ((h.pull Subtype.val ptree_sub).subtype Subtype.property))
  | loop hn small _ ih => exact .loop (h.number hard hn small) (ih (h.index _))
  | @search _ _ _ _ R _ hD hR _ ih =>
    obtain ⟨y, hy, good⟩ :=
      (h.pull (e' := sub e fun a => ∃ y, R (x a) y) Subtype.val ptree_sub).witness hard hD hR Subtype.property
    exact .assume (h.decides hard (.exists hD hR)) ((ih hy).mono fun a rest => rest (good a))
  | @largest _ _ _ R _ hl small hR _ ih =>
    obtain ⟨y, hy, best⟩ :=
      (h.pull (e' := sub e fun a => ∃ y, R (x a) y) Subtype.val ptree_sub).largest hard hl small hR Subtype.property
    exact .assume (h.decides hard (P := fun γ => ∃ y, R γ y) (.exists (by checkable) hR))
      ((ih hy).mono fun a rest => rest (best a).1 (best a).2)

end RigidMatrices
