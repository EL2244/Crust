import StatelessSigner.PreimageCounting
/-! PRE, UD and ITSR with a fresh uniform draw at each query equal the games with hidden draws indexed by
the tweak, for algorithms that keep the rules. -/
set_option linter.unusedSectionVars false
open Finset BigOperators Classical
namespace HashSigs.MarkingChances
section
variable {Q A L V α : Type} [Fintype V] (lab : Q → Option L) (a1 : Q → V → A) (a0 : Q → A)
/-- Chance of E (on the list of queries with their draws, and the result) when each labelled
query draws a fresh uniform value. -/
noncomputable def fresh : Prog Q A α → (List (Q × V) → α → Prop) → ℝ
  | .ret a, E => if E [] a then 1 else 0
  | .ask q k, E => match lab q with
    | some _ => 𝔼 v, fresh (k (a1 q v)) fun l => E ((q, v) :: l)
    | none => fresh (k (a0 q)) E
def orx (x : L → V) (q : Q) : A := (lab q).elim (a0 q) fun l => a1 q (x l)
def logx (x : L → V) (qs : List Q) : List (Q × V) := qs.filterMap fun q => (lab q).map fun l => (q, x l)
theorem prog_congr (p : Prog Q A α) (o o' : Q → A) (h : ∀ q ∈ p.qs o, o' q = o q) :
    p.eval o' = p.eval o ∧ p.qs o' = p.qs o := by
  induction p with
  | ret a => exact ⟨rfl, rfl⟩
  | ask q k ih =>
    simp only [Prog.eval, Prog.qs, List.mem_cons, forall_eq_or_imp] at h ⊢
    rw [h.1, (ih _ h.2).1, (ih _ h.2).2]; exact ⟨rfl, rfl⟩
theorem fresh_eq [Fintype L] [Nonempty V] (p : Prog Q A α) (E : List (Q × V) → α → Prop)
    (h : ∀ x, ((p.qs (orx lab a1 a0 x)).filterMap lab).Nodup) :
    fresh lab a1 a0 p E =
      pr fun x : L → V => E (logx lab x (p.qs (orx lab a1 a0 x))) (p.eval (orx lab a1 a0 x)) := by
  induction p generalizing E with
  | ret a => exact (expect_const univ_nonempty _).symm
  | ask q k ih =>
    rw [fresh]
    cases hq : lab q with
    | none =>
      have e : ∀ x, orx lab a1 a0 x q = a0 q := fun x => by simp [orx, hq]
      simp only [Prog.eval, Prog.qs, e, logx, List.filterMap_cons, hq, Option.map_none] at h ⊢
      exact ih _ _ h
    | some τ =>
      have e : ∀ x, orx lab a1 a0 x q = a1 q (x τ) := fun x => by simp [orx, hq]
      simp only [Prog.eval, Prog.qs, e, logx, List.filterMap_cons, hq, Option.map_some, List.nodup_cons] at h ⊢
      have ne : ∀ x v, ∀ r ∈ (k (a1 q v)).qs (orx lab a1 a0 (Function.update x τ v)), ∀ l, lab r = some l →
          x l = Function.update x τ v l := fun x v r hr l hl => by
        refine (Function.update_of_ne ?_ _ _).symm
        rintro rfl
        have := (h (Function.update x l v)).1
        rw [Function.update_self] at this
        exact this (List.mem_filterMap.2 ⟨r, hr, hl⟩)
      have c := fun x v => prog_congr (k (a1 q v)) (orx lab a1 a0 (Function.update x τ v)) (orx lab a1 a0 x) fun r hr => by
        unfold orx; cases hl : lab r with
        | none => rfl
        | some l => exact congrArg (a1 r) (ne x v r hr l hl)
      rw [← pr_snd (Ω := V), ← pr_inj (fun ω : V × (L → V) => (ω.2 τ, Function.update ω.2 τ ω.1))
        (Function.Involutive.injective fun ω => by simp), pr_prod]
      congr 1; funext v
      rw [ih _ _ fun x => by have := (h (Function.update x τ v)).2; rwa [Function.update_self, ← (c x v).2] at this]
      refine pr_congr fun x => ?_
      simp only [Function.update_self, (c x v).1, (c x v).2, logx]
      refine iff_of_eq (congrArg (fun l => E ((q, v) :: l) _) (List.filterMap_congr fun r hr => ?_))
      cases hl : lab r with
      | none => rfl
      | some l => simp only [Option.map_some, ne x v r hr l hl]
theorem mem_logx {x : L → V} {qs q v} : (q, v) ∈ logx lab x qs ↔ q ∈ qs ∧ ∃ l, lab q = some l ∧ v = x l := by
  simp only [logx, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq]; grind
end
variable {C P Tw Msg Val St : Type} [Fintype C] [Fintype P] [Fintype Tw] [Fintype Val] [Inhabited Val]
  (Th : P → Tw → Msg → Val) (emb : Val → Msg)
/-- A first stage whose challenge oracle answers f τ x for a fresh uniform x. -/
noncomputable def stage1 (f : Tw → Val → Val) (co : Tw → Msg → Val) (p : Prog (SQ Tw Unit Msg) Val St) :=
  fresh SQ.ctw (fun q x => orc (fun τ _ => f τ x) co q) (orc (fun _ _ => default) co) p
theorem orx_orc (f : Tw → Val → Val) (co : Tw → Msg → Val) (x : Tw → Val) :
    orx SQ.ctw (fun q x => orc (fun τ (_ : Unit) => f τ x) co q) (orc (fun _ _ => default) co) x =
      orc (fun τ _ => f τ (x τ)) co := by funext q; cases q <;> rfl
theorem pre_fresh (B : Two C P Tw Unit Msg Val St (Tw × Val)) {ν} (h : B.Valid ν) :
    pre Th emb B = 𝔼 ω : P × C, stage1 (fun τ x => Th ω.1 τ (emb x)) (Th ω.1) (B.b1 ω.2) fun l st =>
      let r := B.b2 ω.2 ω.1 st
      ∃ x, (.chal r.1 (), x) ∈ l ∧ Th ω.1 r.1 (emb r.2) = Th ω.1 r.1 (emb x) := by
  rw [pre, pr_prod]; congr 1; funext ω
  rw [stage1, fresh_eq _ _ _ _ _ fun x => (h _ _).1]
  refine pr_congr fun x => ?_
  simp [orx_orc (fun τ x => Th ω.1 τ (emb x)), mem_logx, SQ.ctw]
theorem ud_fresh (B : Two C P Tw Unit Msg Val St Prop) {ν} (h : B.Valid ν) :
    ud Th emb B = |(𝔼 ω : P × C, stage1 (fun τ x => Th ω.1 τ (emb x)) (Th ω.1) (B.b1 ω.2) fun _ => B.b2 ω.2 ω.1) -
      𝔼 ω : P × C, stage1 (fun _ y => y) (Th ω.1) (B.b1 ω.2) fun _ => B.b2 ω.2 ω.1| := by
  rw [ud, pr_prod, pr_prod]; congr 3 <;> funext ω <;> rw [stage1, fresh_eq _ _ _ _ _ fun x => (h _ _).1]
  · simp only [orx_orc (fun τ x => Th ω.1 τ (emb x))]
  · simp only [orx_orc (fun _ y => y)]
theorem itsr_fresh {L R M S : Type} [Fintype L] [Fintype R] [Inhabited R] (G : P → R → M → Set S)
    (B : C → P → Prog (L × M) R (R × M)) {Q} (h : itsrValid B Q) :
    itsr G B = 𝔼 ω : P × C, fresh (fun q => some q.1) (fun _ r => r) (fun _ => default) (B ω.2 ω.1) fun l r =>
      (∀ e ∈ l, r ≠ (e.2, e.1.2)) ∧ ∀ s ∈ G ω.1 r.1 r.2, ∃ e ∈ l, s ∈ G ω.1 e.2 e.1.2 := by
  rw [itsr, pr_prod]; congr 1; funext ω
  rw [fresh_eq _ _ _ _ _ fun x => by
    have := (h ω.2 ω.1 x).1; rw [← List.filterMap_eq_map] at this; exact this]
  refine pr_congr fun x => ?_
  simp only [logx, Option.map_some, List.filterMap_eq_map', List.mem_map,
    exists_exists_and_eq_and, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  rfl
end HashSigs.MarkingChances
