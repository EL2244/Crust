import Shared.ProofSystems.Frege.Depth
/-!
# Derived rules

In a complete Frege system every sound rule can be used at a constant cost: a constant number of lines, a constant factor in
their size, and an additive constant in their depth (`System.Complete.imitates`). So an upper bound may be proved with any
convenient finite list of sound rules. Reckhow's theorem for two systems with the same connectives is
`System.Complete.simulates`.
-/
namespace ProofSystems.Frege
variable {V W : Type} {basis : List Connective} {s s' d d' m n : Nat}

/-- The formula is written with `basis`, and has size at most `s` and depth at most `d`. -/
structure Formula.Within (basis : List Connective) (s d : Nat) (A : Formula V) : Prop where
  over : A.Over basis
  size_le : A.size ≤ s
  depth_le : A.depth ≤ d

namespace Formula.Within
variable {A B : Formula V}

theorem mono (h : A.Within basis s d) (hs : s ≤ s') (hd : d ≤ d') : A.Within basis s' d' :=
  ⟨h.over, Nat.le_trans h.size_le hs, Nat.le_trans h.depth_le hd⟩

protected theorem not (hnot : .not ∈ basis) (h : A.Within basis s d) : A.not.Within basis (s + 1) d :=
  ⟨⟨hnot, h.over⟩, Nat.succ_le_succ h.size_le, h.depth_le⟩

protected theorem or (hor : .or ∈ basis) (hA : A.Within basis s d) (hB : B.Within basis s' d) :
    (A.or B).Within basis (s + s' + 1) (d + 1) :=
  ⟨⟨hor, hA.over, hB.over⟩, Nat.succ_le_succ (Nat.add_le_add hA.size_le hB.size_le),
    Nat.le_trans (depth_or_le A B) (Nat.succ_le_succ (Nat.max_le.2 ⟨hA.depth_le, hB.depth_le⟩))⟩

/-- The bounds pass to subformulas. -/
theorem subformula (h : A.Within basis s d) (hB : B ∈ A.subformulas) : B.Within basis s d := by
  have : A.Over basis → B.Over basis ∧ B.size ≤ A.size := by
    clear h
    induction A <;> simp only [subformulas] at hB <;> grind [Over, size]
  exact ⟨(this h.over).1, Nat.le_trans (this h.over).2 h.size_le,
    Nat.le_trans (depth_le_of_mem_subformulas hB) h.depth_le⟩

theorem of_or (h : (A.or B).Within basis s d) : A.Within basis s d ∧ B.Within basis s d := by
  constructor <;> exact h.subformula (by simp [subformulas, mem_subformulas_self])

theorem of_subst {σ : V → Formula W} (h : (A.subst σ).Within basis s d) {v : V} (hv : v ∈ A.vars) :
    (σ v).Within basis s d := by
  refine h.subformula ?_
  clear h
  induction A <;> simp only [vars, subst, subformulas] at * <;> grind [mem_subformulas_self]

end Formula.Within

/-- From the lines `Γ`, the rules of `F` reach `A` with at most `n` new lines, all of which have the property `P`. -/
inductive System.Derives (F : System) (P : Formula V → Prop) : List (Formula V) → Formula V → Nat → Prop
  | mem {Γ A n} : A ∈ Γ → Derives F P Γ A n
  | step {Γ A n r} (σ : Nat → Formula V) : r ∈ F → r.premises.map (.subst σ) ⊆ Γ → P (r.conclusion.subst σ) →
      Derives F P (r.conclusion.subst σ :: Γ) A n → Derives F P Γ A (n + 1)

variable {F G : System} {H P Q : Formula V → Prop} {Γ Δ lines : List (Formula V)} {A B C : Formula V}

namespace System.Derives

theorem weaken (h : F.Derives P Γ A n) (hΓ : Γ ⊆ Δ) : F.Derives P Δ A n := by
  induction h generalizing Δ with
  | mem h => exact mem (hΓ h)
  | step σ hr hs hP _ ih => exact step σ hr (hs.trans hΓ) hP (ih (List.cons_subset_cons _ hΓ))

theorem le (h : F.Derives P Γ A m) (hn : m ≤ n) : F.Derives P Γ A n := by
  induction h generalizing n with
  | mem h => exact mem h
  | step σ hr hs hP _ ih =>
    obtain _ | n := n
    · omega
    · exact step σ hr hs hP (ih (by omega))

theorem mono (h : F.Derives P Γ A n) (hPQ : ∀ B, P B → Q B) : F.Derives Q Γ A n := by
  induction h with
  | mem h => exact mem h
  | step σ hr hs hP _ ih => exact step σ hr hs (hPQ _ hP) ih

theorem more_rules (h : F.Derives P Γ A n) (hF : F ⊆ G) : G.Derives P Γ A n := by
  induction h with
  | mem h => exact mem h
  | step σ hr hs hP _ ih => exact step σ (hF hr) hs hP ih

/-- A derived line can be used any number of times. -/
theorem cut (hB : F.Derives P Γ B m) (hA : F.Derives P (B :: Γ) A n) : F.Derives P Γ A (m + n) := by
  induction hB with
  | mem h => exact (hA.weaken (by simp [h])).le (by omega)
  | step σ hr hs hP _ ih =>
    exact (step σ hr hs hP (ih (hA.weaken (List.cons_subset_cons _ (by simp))))).le (by omega)

theorem rule (r : Rule) (σ : Nat → Formula V) (hr : r ∈ F) (hP : P (r.conclusion.subst σ)) :
    F.Derives P (r.premises.map (.subst σ)) (r.conclusion.subst σ) 1 :=
  step σ hr (List.Subset.refl _) hP (mem (.head _))

theorem trans (hB : F.Derives P Γ B m) (hA : F.Derives P [B] A n) : F.Derives P Γ A (m + n) :=
  hB.cut (hA.weaken (by simp))

theorem trans₂ {k} (hB : F.Derives P Γ B k) (hC : F.Derives P Γ C m) (hA : F.Derives P [B, C] A n) :
    F.Derives P Γ A (k + (m + n)) :=
  hB.cut ((hC.weaken (by simp)).cut (hA.weaken (by simp)))

/-- The new lines continue a derivation. -/
theorem extend (h : F.Derives P Γ A n) (hΓ : Derivation (F.Infers H) Γ) (hP : ∀ B ∈ Γ, P B) :
    ∃ lines, Derivation (F.Infers H) lines ∧ A :: Γ ⊆ lines ∧ lines.length ≤ Γ.length + n ∧ ∀ B ∈ lines, P B := by
  induction h with
  | mem h => exact ⟨_, hΓ, by simp [h], by omega, hP⟩
  | step σ hr hs hnew _ ih =>
    obtain ⟨lines, hd, hsub, hlen, hP⟩ := ih (hΓ.cons (.rule σ hr) hs) (List.forall_mem_cons.2 ⟨hnew, hP⟩)
    exact ⟨lines, hd, (List.cons_subset_cons _ (by simp)).trans hsub, by simp at hlen; omega, hP⟩

/-- A derivation from hypotheses gives a way to continue from any substitution instance of them. -/
theorem of_derivation {Γ lines : List (Formula W)} {A : Formula W} (h : Derivation (F.Infers (· ∈ Γ)) lines)
    (hA : A ∈ lines) (τ : W → Formula V) (hP : ∀ B ∈ lines, P (B.subst τ)) :
    F.Derives P (Γ.map (.subst τ)) (A.subst τ) lines.length := by
  suffices ∀ n, F.Derives P ((lines ++ Γ).map (.subst τ)) (A.subst τ) n →
      F.Derives P (Γ.map (.subst τ)) (A.subst τ) (lines.length + n) from
    this 0 (mem (List.mem_map_of_mem (List.mem_append_left _ hA)))
  clear hA
  induction h with
  | nil => simp
  | @cons old ps B _ infer sub ih =>
    rw [List.forall_mem_cons] at hP
    have hB : F.Derives P ((old ++ Γ).map (.subst τ)) (B.subst τ) 1 := by
      cases infer with
      | hypothesis h => exact mem (List.mem_map_of_mem (List.mem_append_right _ h))
      | @rule r σ hr =>
        rw [Formula.subst_subst] at hP ⊢
        refine (rule r _ hr hP.1).weaken ?_
        simpa [Function.comp_def] using List.map_subset (Formula.subst τ) (List.subset_append_of_subset_left Γ sub)
    exact fun n hn => (ih hP.2 _ (hB.cut hn)).le (by simp; omega)

end System.Derives

/-- To translate a derivation from any proof system, it is enough to translate each of its inferences. -/
theorem System.translate {Line : Type} {R : List Line → Line → Prop} {source : List Line} (h : Derivation R source)
    (f : Line → Formula V) (step : ∀ ps l, R ps l → l :: ps ⊆ source →
      F.Derives P (ps.map f) (f l) n ∨ ∃ A, H A ∧ P A ∧ F.Derives P [A] (f l) n) :
    ∃ lines, Derivation (F.Infers H) lines ∧ source.map f ⊆ lines ∧ lines.length ≤ (n + 1) * source.length ∧
      ∀ B ∈ lines, P B := by
  induction h with
  | nil => exact ⟨[], .nil, by simp⟩
  | @cons earlier ps l _ infer sub ih =>
    obtain ⟨old, hold, hmem, hlen, hP⟩ := ih fun ps l hr hs => step ps l hr (List.subset_cons_of_subset _ hs)
    rw [List.length_cons, Nat.mul_succ]
    obtain hl | ⟨A, hH, hA, hl⟩ := step ps l infer (List.cons_subset_cons _ sub)
    · obtain ⟨new, hnew, hsub, hlen', hP⟩ := (hl.weaken ((List.map_subset f sub).trans hmem)).extend hold hP
      exact ⟨new, hnew, (List.cons_subset_cons _ hmem).trans hsub, by omega, hP⟩
    · obtain ⟨new, hnew, hsub, hlen', hP⟩ := (hl.weaken (Δ := A :: old) (by simp)).extend
        (hold.cons (.hypothesis hH) (by simp)) (List.forall_mem_cons.2 ⟨hA, hP⟩)
      exact ⟨new, hnew, (List.cons_subset_cons _ (List.subset_cons_of_subset _ hmem)).trans hsub,
        by simp at hlen'; omega, hP⟩

namespace System.Complete
open Formula

/-- **A sound rule is a derived rule.** Fix one derivation of the conclusion from the premises, and substitute into it. -/
theorem derived_rule (hF : F.Complete basis) (r : Rule) (hr : ∀ A ∈ r.conclusion :: r.premises, A.Over basis) :
    ∃ c, ∀ {V : Type} (σ : Nat → Formula V) (s d : Nat), (∀ A ∈ r.conclusion :: r.premises, (A.subst σ).Within basis s d) →
      F.Derives (Within basis (c * s) (c + d)) (r.premises.map (.subst σ)) (r.conclusion.subst σ) c := by
  obtain ⟨lines, hd, hmem, hover⟩ := hF.derives r.premises r.conclusion hr r.sound
  obtain ⟨c, hlen, hc⟩ : ∃ c, lines.length ≤ c ∧ ∀ A ∈ lines, A.size ≤ c ∧ A.depth ≤ c := by
    clear hd hmem hover
    induction lines with
    | nil => exact ⟨0, by simp⟩
    | cons A _ ih => obtain ⟨c, ih⟩ := ih; exact ⟨c + A.size + A.depth + 1, by grind⟩
  refine ⟨c, fun σ s d h => ?_⟩
  classical
  -- The derivation may use further variables, at which `σ` can be large. Put the conclusion there.
  let τ i := if ∃ A ∈ r.conclusion :: r.premises, i ∈ A.vars then σ i else r.conclusion.subst σ
  have hτ i : (τ i).Within basis s d := by
    unfold τ; split
    next hi => obtain ⟨A, hA, hi⟩ := hi; exact (h A hA).of_subst hi
    next => exact h _ (.head _)
  have same A (hA : A ∈ r.conclusion :: r.premises) : A.subst σ = A.subst τ :=
    subst_congr fun i hi => (ite_eq_left ⟨A, hA, hi⟩).symm
  rw [same _ (.head _), List.map_congr_left fun A hA => same A (.tail _ hA)]
  refine (Derives.of_derivation hd hmem τ fun B hB => ?_).le hlen
  exact Within.mono ⟨(hover B hB).subst fun i => (hτ i).over,
      size_subst_le (Nat.lt_of_lt_of_le (size_pos _) (hτ 0).size_le) (fun i => (hτ i).size_le) B,
      depth_subst_le (fun i => (hτ i).depth_le) B⟩
    (Nat.mul_le_mul_right _ (hc B hB).1) (Nat.add_le_add_right (hc B hB).2 _)

/-- One constant serves for finitely many rules. -/
theorem derived_rules (hF : F.Complete basis) (G : System) (hG : ∀ r ∈ G, ∀ A ∈ r.conclusion :: r.premises, A.Over basis) :
    ∃ c, 0 < c ∧ ∀ r ∈ G, ∀ {V : Type} (σ : Nat → Formula V) (s d : Nat),
      (∀ A ∈ r.conclusion :: r.premises, (A.subst σ).Within basis s d) →
      F.Derives (Within basis (c * s) (c + d)) (r.premises.map (.subst σ)) (r.conclusion.subst σ) c := by
  induction G with
  | nil => exact ⟨1, by simp⟩
  | cons r G ih =>
    obtain ⟨a, ha⟩ := hF.derived_rule r (hG r (.head _))
    obtain ⟨b, hpos, hb⟩ := ih fun r hr => hG r (.tail _ hr)
    refine ⟨a + b, by omega, List.forall_mem_cons.2 ⟨fun σ s d h => ?_, fun r hr V σ s d h => ?_⟩⟩
    · exact ((ha σ s d h).mono fun _ h => h.mono (Nat.mul_le_mul_right _ (by omega)) (by omega)).le (by omega)
    · exact ((hb r hr σ s d h).mono fun _ h => h.mono (Nat.mul_le_mul_right _ (by omega)) (by omega)).le (by omega)

/-- **A complete system imitates any finite list of sound rules** that is written with the same connectives. -/
theorem imitates (hF : F.Complete basis) (G : System) (hG : ∀ r ∈ G, ∀ A ∈ r.conclusion :: r.premises, A.Over basis) :
    ∃ c, 0 < c ∧ ∀ {V : Type} {Γ : List (Formula V)} {A s d n}, (∀ B ∈ Γ, B.Within basis s d) →
      G.Derives (Within basis s d) Γ A n → F.Derives (Within basis (c * s) (c + d)) Γ A (c * n) := by
  obtain ⟨c, hpos, hc⟩ := hF.derived_rules G hG
  refine ⟨c, hpos, fun {V Γ A s d n} hΓ h => ?_⟩
  induction h with
  | mem h => exact .mem h
  | step σ hr hs hP _ ih =>
    have first := hc _ hr σ s d (List.forall_mem_cons.2 ⟨hP, fun B hB => hΓ _ (hs (List.mem_map_of_mem hB))⟩)
    exact ((first.weaken hs).cut (ih (List.forall_mem_cons.2 ⟨hP, hΓ⟩))).le (by rw [Nat.mul_succ]; omega)

/-- **Reckhow's theorem, for one set of connectives.** A derivation in `G` extends to one in the complete system `F`. The
number of lines and their sizes grow by a constant factor, and their depth by an additive constant. -/
theorem simulates (hF : F.Complete basis) (G : System) (hG : ∀ r ∈ G, ∀ A ∈ r.conclusion :: r.premises, A.Over basis) :
    ∃ c, ∀ {V : Type} {H : Formula V → Prop} {source s d}, Derivation (G.Infers H) source →
      (∀ A ∈ source, A.Within basis s d) → ∃ lines, Derivation (F.Infers H) lines ∧ source ⊆ lines ∧
        lines.length ≤ c * source.length ∧ ∀ A ∈ lines, A.Within basis (c * s) (c + d) := by
  obtain ⟨c, -, hc⟩ := hF.derived_rules G hG
  refine ⟨c + 1, fun {V H source s d} h hP => ?_⟩
  have hs : (c + 1) * s = c * s + s := Nat.succ_mul ..
  have := System.translate (F := F) (H := H) (P := Within basis ((c + 1) * s) (c + 1 + d)) (n := c) h id
  simp only [List.map_id, id] at this
  refine this fun ps A infer sub => ?_
  cases infer with
  | hypothesis h => exact .inr ⟨A, h, (hP A (sub (.head _))).mono (by omega) (by omega), .mem (.head _)⟩
  | @rule r σ hr =>
    exact .inl ((hc r hr σ s d fun B hB => hP _ (sub (List.mem_map_of_mem (f := Formula.subst σ) hB))).mono
      fun _ h => h.mono (by omega) (by omega))

end System.Complete
end ProofSystems.Frege
