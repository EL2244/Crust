import Shared.Complexity.Classes.Oracle

/-!
# Classes with an oracle, and search with an NP oracle
-/

noncomputable section

namespace Complexity

open Classical

variable {α Q A Q' A' : Type} [Coded Q] [Coded A] [Coded Q'] [Coded A'] {e : α → Tree} {β : α → Type} [∀ a, Coded (β a)]
  {f : ∀ a, β a} {C : Set Lang} {p : α → Prop}

instance Tree.nonempty : Nonempty Tree := ⟨.nil⟩

/-! ## Replacing the oracle -/

section
variable [Finite A] [Nonempty Q] {O : α → Q → A}

/-- An oracle that can be computed in polynomial time is of no help. -/
theorem OTime.ptime (h : OTime e f O) (hO : PTime (ext e fun _ => Q) fun x => O x.1 x.2)
    (hQ : Recognized (enc : Unit → Tree) fun _ => Q := by ptime) : PTime e f := by
  obtain ⟨M, hM, run⟩ := OTime.exists_algorithm (x := e) (f := fun a => enc (f a)) h hQ
  have rounds := hM.rounds.ptime.pull (e' := e) e .self
  obtain ⟨b, hb, le⟩ := (Bounded.const (e := e) A).list rounds.pbound
  have answers := PTime.recurrence_of_small (σ := fun a => M.answers (O a) (e a))
    (f := fun a _ l => l ++ [O a (M.query (e a) l)]) (fun _ _ _ => rfl) rounds PTime.nil
    (PTime.var.append ((hO.pull (fun x : Σ _ : Σ _ : α, ℕ, List A => ⟨x.1.1, M.query (e x.1.1) x.2⟩)
      (PTree.self.fst.fst.node (hM.query.ptime.pull (fun x : Σ _ : Σ _ : α, ℕ, List A => (e x.1.1, x.2))
        (PTree.self.fst.fst.node PTree.self.snd)))).cons .nil)) hb fun a i hi => le a ⟨_, by simpa⟩
  exact PTree.congr (hM.output.ptime.pull (fun a => (e a, M.answers (O a) (e a) (M.rounds (e a)))) (PTree.self.node answers))
    fun a => (run a).symm

/-- An oracle that can be computed with a second one can be replaced by it. -/
theorem OTime.trans {O' : α → Q' → A'} (h : OTime e f O)
    (hO : OTime (ext e fun _ => Q) (fun x => O x.1 x.2) fun x => O' x.1)
    (hQ : Recognized (enc : Unit → Tree) fun _ => Q := by ptime) : OTime e f O' := by
  obtain ⟨M, hM, run⟩ := OTime.exists_algorithm (x := e) (f := fun a => enc (f a)) h hQ
  have rounds := hM.rounds.ptime.pull (e' := e) e .self
  obtain ⟨b, hb, le⟩ := (Bounded.const (e := e) A).list rounds.pbound
  have answers := OTime.recurrence_of_small (O := O') (σ := fun a => M.answers (O a) (e a))
    (fun a _ l => l ++ [O a (M.query (e a) l)]) (fun _ _ _ => rfl) rounds PTime.nil
    ((hO.pull (e' := ext (ext e fun _ => ℕ) fun _ => List A) (fun x => ⟨x.1.1, M.query (e x.1.1) x.2⟩)
      (PTree.self.fst.fst.node (hM.query.ptime.pull (fun x : Σ _ : Σ _ : α, ℕ, List A => (e x.1.1, x.2))
        (PTree.self.fst.fst.node PTree.self.snd)))).apply fun x r => x.2 ++ [r]) hb fun a i hi => le a ⟨_, by simpa⟩
  exact answers.andThen (PTree.congr (hM.output.ptime.pull (fun a => (e a, M.answers (O a) (e a) (M.rounds (e a)))) .self)
    fun a => (run a).symm).oTree

end

/-! ## The class `P ^ C` -/

theorem pIn_PWith : PIn e p (PWith C) ↔ ∃ L ∈ C, OTime e (fun a => decide (p a)) fun _ q => decide (q ∈ L) := by
  constructor
  · rintro ⟨L', ⟨L, hL, h⟩, f, hf, eq⟩
    exact ⟨L, hL, ((PolyTimeWith.oTime h).pull f hf).congr fun a => decide_eq_decide.2 (eq a)⟩
  · rintro ⟨L, hL, h⟩
    obtain ⟨M, hM, run⟩ := (h.pull (e' := fun a => enc (e a).word) (fun a => a) (.of_word PTree.self)).exists_algorithm
    exact ⟨{x | M.run (fun q => decide (q ∈ L)) x = true}, ⟨L, hL, OTime.polyTimeWith
      ((hM.oTime (O := fun _ q => decide (q ∈ L)) PTime.self).congr fun x => by simp)⟩, _, PTree.self.word,
      fun a => by simp [run]⟩

/-- `P ^ C` is robust if any two oracles of `C` can be computed with a single one. -/
theorem robust_PWith (nonempty : C.Nonempty) (directed : ∀ L₁ ∈ C, ∀ L₂ ∈ C, ∃ L ∈ C, L₁ ≤ₚ L ∧ L₂ ≤ₚ L) :
    Robust (PWith C) := by
  have table {α : Type} {e : α → Tree} {n : α → ℕ} {r : α → ℕ → Prop} (hn : PTime e n)
      (h : PIn (ext e fun _ => ℕ) (fun x => r x.1 x.2) (PWith C)) :
      ∃ L ∈ C, OTime e (fun a => (List.range (n a)).map fun i => decide (r a i)) fun _ q => decide (q ∈ L) :=
    let ⟨L, hL, h⟩ := pIn_PWith.1 h
    ⟨L, hL, .map hn.range h⟩
  refine ⟨fun h => ?_, fun h => ?_, fun {α e c p q} hc hp hq => ?_, fun hn h => ?_, fun hn h => ?_⟩
  · obtain ⟨L, hL, h⟩ := pIn_PWith.1 h
    exact ⟨L, hL, h.polyTimeWith⟩
  · exact pIn_PWith.2 ⟨_, nonempty.some_mem, PTime.oTime h⟩
  · obtain ⟨L₁, h₁, hp⟩ := pIn_PWith.1 hp
    obtain ⟨L₂, h₂, hq⟩ := pIn_PWith.1 hq
    obtain ⟨L, hL, r₁, r₂⟩ := directed L₁ h₁ L₂ h₂
    have answer {L' : Lang} : L' ≤ₚ L →
        OTime (ext e fun _ => List Bool) (fun x => decide (x.2 ∈ L')) fun _ q => decide (q ∈ L) := fun ⟨f, hf, eq⟩ =>
      (OTime.ask (O := fun _ q => decide (q ∈ L)) (hf.ptime.pull _ (PTime.var (ι := fun _ => List Bool)))).congr
        fun x => decide_eq_decide.2 (eq _)
    exact pIn_PWith.2 ⟨L, hL, (((hp.trans (O' := fun _ q => decide (q ∈ L)) (answer r₁)).pair (hq.trans (answer r₂))).apply
      fun a x => if c a then x.1 else x.2).congr fun a => by by_cases h : c a <;> simp [h]⟩
  · obtain ⟨L, hL, h⟩ := table hn h
    exact pIn_PWith.2 ⟨L, hL, (h.apply fun _ l => decide (¬false ∈ l)).congr fun a => decide_eq_decide.2 (by simp)⟩
  · obtain ⟨L, hL, h⟩ := table hn h
    exact pIn_PWith.2 ⟨L, hL, (h.apply fun _ l => decide (true ∈ l)).congr fun a => decide_eq_decide.2 (by simp)⟩

instance (L : Lang) : Robust (PWith {L}) := robust_PWith ⟨L, rfl⟩ <| by
  rintro _ rfl _ rfl
  exact ⟨_, rfl, .refl _, .refl _⟩

instance [Robust C] : Robust (PWith C) := by
  refine robust_PWith ⟨∅, Robust.mem (PDec.const False).pIn⟩ fun L₁ h₁ L₂ h₂ => ?_
  obtain ⟨L, hL, eq⟩ := (Robust.cases (e := (enc : Bool × List Bool → Tree)) (PDec.eq PTime.self.fst (.const true))
    (.of_mem h₁ PTime.self.snd) (.of_mem h₂ PTime.self.snd)).exists_lang
  exact ⟨L, hL, ⟨fun x => encode (true, x), PTime.polyTime (by ptime), fun x => Iff.trans (by simp) (eq (true, x))⟩,
    fun x => encode (false, x), PTime.polyTime (by ptime), fun x => Iff.trans (by simp) (eq (false, x))⟩

theorem subset_PWith : C ⊆ PWith C :=
  fun L h => ⟨L, h, (OTime.ask (O := fun _ q => decide (q ∈ L)) PTime.self).polyTimeWith⟩

@[simp] theorem co_PWith : co (PWith C) = PWith C := by
  have : PWith C ⊆ co (PWith C) := fun _ ⟨L, hL, h⟩ =>
    ⟨L, hL, OTime.polyTimeWith (((PolyTimeWith.oTime h).apply fun _ b => decide (b = false)).congr fun _ => by simp)⟩
  exact (co_subset_comm.2 this).antisymm this

/-! ## Asking and searching -/

/-- An oracle for a hard problem answers every question of the class. -/
theorem HardFor.oTime {T : Set Q} (h : HardFor C T) (hp : PIn e p C) :
    OTime e (fun a => decide (p a)) fun _ q => decide (q ∈ T) :=
  let ⟨_, hf, eq⟩ := h.exists_reduction hp
  (OTime.ask (O := fun _ q => decide (q ∈ T)) hf).congr fun a => decide_eq_decide.2 (eq a)

/-- If it can be decided whether a string extends to a solution of length `n`, then the lexicographically first solution
can be found, bit by bit. -/
theorem OTime.exists_first {O : α → Q → A} {n : α → ℕ} {q : α → List Bool → Prop} (hn : PTime e n)
    (h : OTime (ext e fun _ => List Bool) (fun x => decide (∃ w, w.length = n x.1 ∧ x.2 <+: w ∧ q x.1 w)) fun x => O x.1) :
    ∃ w : α → List Bool, OTime e w O ∧ ∀ a, (w a).length = n a ∧ ∀ v, v.length = n a → q a v → q a (w a) ∧ ¬v < w a := by
  let extend (a : α) (u : List Bool) := ∃ w, w.length = n a ∧ u <+: w ∧ q a w
  let σ (a : α) : ℕ → List Bool := Nat.rec [] fun _ u => u ++ [decide (decide (extend a (u ++ [false])) = false)]
  have step (a i) : σ a (i + 1) = σ a i ++ [decide (decide (extend a (σ a i ++ [false])) = false)] := rfl
  have length (a i) : (σ a i).length = i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [step, List.length_append, ih]; rfl
  refine ⟨fun a => σ a (n a), .recurrence_of_small (fun a _ u => u ++ [decide (decide (extend a (u ++ [false])) = false)])
    (fun a i _ => step a i) hn PTime.nil
    ((h.pull (e' := ext (ext e fun _ => ℕ) fun _ => List Bool) (fun x => ⟨x.1.1, x.2 ++ [false]⟩)
      (PTree.self.fst.fst.node (PTime.var.append (.const [false])))).apply fun x b => x.2 ++ [decide (b = false)])
    (((PBound.const 4).mul hn.pbound).add (.const 1))
    fun a i hi => (Tree.size_ofBits_le _).trans (by rw [length]; omega), fun a => ⟨length .., fun v hv solves => ?_⟩⟩
  have invariant (i) (hi : i ≤ n a) : extend a (σ a i) ∧ (σ a i <+: v ∨ ∀ t, σ a i ++ t < v) := by
    induction i with
    | zero => exact ⟨⟨v, hv, List.nil_prefix, solves⟩, .inl List.nil_prefix⟩
    | succ i ih =>
      have longer {w : List Bool} (hw : w.length = n a) : σ a i <+: w → ∃ b t, w = σ a i ++ [b] ++ t := by
        rintro ⟨_ | ⟨b, t⟩, rfl⟩
        · rw [List.append_nil, length] at hw
          omega
        · exact ⟨b, t, by simp⟩
      obtain ⟨⟨w, hw, pre, holds⟩, below⟩ := ih (by omega)
      rw [step]
      refine ⟨?_, below.elim (fun pre => ?_) fun lt => .inr fun t => List.append_assoc .. ▸ lt _⟩
      · by_cases zero : extend a (σ a i ++ [false])
        · simp [zero]
        · obtain ⟨_ | _, t, rfl⟩ := longer hw pre
          · exact (zero ⟨_, hw, ⟨t, rfl⟩, holds⟩).elim
          · exact ⟨_, hw, ⟨t, by simp [zero]⟩, holds⟩
      · obtain ⟨b, t, rfl⟩ := longer hv pre
        by_cases zero : extend a (σ a i ++ [false]) <;> cases b
        · exact .inl ⟨t, by simp [zero]⟩
        · refine .inr fun t' => ?_
          simp only [zero, List.append_assoc]
          exact List.append_left_lt (List.cons_lt_cons_iff.2 (.inl (by decide)))
        · exact (zero ⟨_, hv, ⟨t, rfl⟩, solves⟩).elim
        · exact .inl ⟨t, by simp [zero]⟩
  obtain ⟨⟨w, hw, pre, holds⟩, below⟩ := invariant _ le_rfl
  obtain rfl : σ a (n a) = w := pre.eq_of_length (by rw [length, hw])
  refine ⟨holds, below.elim (fun pre => ?_) fun lt => ?_⟩
  · obtain rfl : σ a (n a) = v := pre.eq_of_length (by rw [length, hv])
    exact List.lt_irrefl _
  · exact List.lt_asymm (by simpa using lt [])

/-- An oracle for an NP-hard problem finds the first string of a given length that has a property in NP. -/
theorem HardFor.exists_first {T : Set Q} (h : HardFor NP T) {n : α → ℕ} {q : α → List Bool → Prop} (hn : PTime e n)
    (hq : PIn (ext e fun _ => List Bool) (fun x => q x.1 x.2) NP) :
    ∃ w : α → List Bool, (OTime e w fun _ q => decide (q ∈ T)) ∧
      ∀ a, (w a).length = n a ∧ ∀ v, v.length = n a → q a v → q a (w a) ∧ ¬v < w a := by
  have extend := PIn.exists_string (e := ext e fun _ => List Bool) (C := NP)
    (q := fun x w => w.length = n x.1 ∧ x.2 = w.take x.2.length ∧ q x.1 w)
    (.guard (by ptime) (.guard (by ptime) (hq.pull _ (ptree_ext.ext_map _)))) hn.weaken.pbound fun _ w h => ⟨w, h.1.le, h⟩
  exact OTime.exists_first hn ((h.oTime (extend.mono (withWitness_withWitness (C := P)).subset)).congr fun x =>
    decide_eq_decide.2 (by simp only [List.prefix_iff_eq_take]))

end Complexity
