import Vrf.Core.Proof.PinsSteps
import Vrf.Core.Statement.PinsGoals
/-! # Pins for all schemes -/
noncomputable section
namespace Vrf.Core.Pins
open Classical Common Quantum Vrf.Core.Scheme

theorem crowds : Crowds := by
  intro Q R S U T
  refine ⟨rfl, fun pk k i x => ⟨rfl, fun a => (bind_pure_comp _ _).symm.trans (bind_congr fun r => ?_), rfl, fun a r => ?_, fun r => ?_⟩,
    fun j y => ⟨by simp [T], fun l i b => ⟨fun x a => ?_, ?_⟩⟩⟩
  · refine congrArg (fun u => pure (r.1, u)) (funext fun j => Function.update_apply ..)
  · simp [T, Option.isSome_iff_ne_none]
  · simp [T, Option.isSome_iff_ne_none]
  · simp only [T, List.suffix_cons_iff, List.mem_cons, List.cons.injEq, Prod.mk.injEq, UserAct.prove.injEq, reduceCtorEq, false_and, false_or]
    constructor
    · rintro (h | ⟨x', a', ⟨⟨rfl, rfl, rfl⟩, rfl⟩ | h, s⟩)
      exacts [.inr (.inl h), .inl ⟨rfl, rfl, s⟩, .inr (.inr ⟨x', a', h, s⟩)]
    · rintro (⟨rfl, rfl, s⟩ | h | ⟨x', a', h, s⟩)
      exacts [.inr ⟨x, a, .inl ⟨⟨rfl, rfl, rfl⟩, rfl⟩, s⟩, .inl h, .inr ⟨x', a', .inr h, s⟩]
  · simp only [T, List.suffix_cons_iff, List.mem_cons, List.cons.injEq, Prod.mk.injEq, UserAct.corrupt.injEq, reduceCtorEq, false_and, false_or]
    constructor
    · rintro (⟨l', ⟨⟨rfl, rfl⟩, rfl⟩ | h, s⟩ | h)
      exacts [.inl ⟨rfl, rfl, s⟩, .inr (.inl ⟨l', h, s⟩), .inr (.inr h)]
    · rintro (⟨rfl, rfl, s⟩ | ⟨l', h, s⟩ | h)
      exacts [.inl ⟨l, .inl ⟨⟨rfl, rfl⟩, rfl⟩, s⟩, .inl ⟨l', .inr h, s⟩, .inr h]
theorem lastingUsers : Lasting := fun _ _ _ _ _ _ => ⟨rfl, rfl, fun _ => rfl⟩
theorem kept : Kept := by
  intro Q Q' J V Y R R' S pk k x a p
  exact ⟨fun T => ⟨T.plain _ _, rfl, rfl⟩, fun M => M.plain _ _, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
theorem fails_tabled {K X Y P SK A L : Type} (κ) (y : K → SK → X → Option Y) (v) (r : K → SK → X → A → (Option P × L) × SK)
    (b pk k x a) :
    (tabled κ y v r).fails b pk k x a = pure (if b then ¬ ∃ p ∈ (r pk k.2 x a).1.1, ∃ u ∈ v pk x p, y pk k.1 x = some u
      else ∃ p ∈ (r pk k.2 x a).1.1, ¬ ∃ u ∈ v pk x p, y pk k.1 x = some u) := by
  simp only [fails, pure_bind, map_pure, elim_pure]
  refine congrArg pure (propext ?_)
  cases (r pk k.2 x a).1.1 with
  | none => cases b <;> simp
  | some p => cases b <;> cases h : v pk x p <;> simp [h, eq_comm]
theorem mem_acts {Q : Type} {R : Q → Type} {S : System Q R} (l : S.Log) (a b) :
    (a, b) ∈ System.acts l ↔ ∃ r, ⟨.act a, r⟩ ∈ l ∧ S.done a r = b := by
  refine List.mem_filterMap.trans ⟨fun ⟨⟨c, r⟩, m, e⟩ => ?_, fun ⟨r, m, e⟩ => ⟨_, m, e ▸ rfl⟩⟩
  rcases c with _ | _ | _ <;> cases e
  exact ⟨r, m, rfl⟩
theorem goals : Goals := by
  intro K X Y P SK A L κ y v r U pk k l i x proof good
  refine ⟨fun due a => ?_, fun a => fails_tabled .., fun p => ⟨(pure_bind _ _).trans ((pure_bind _ _).trans (congrArg pure (propext ?_))),
    (pure_bind _ _).trans (congrArg pure (propext (and_congr ?_ ?_)))⟩⟩
  · exact congrArg (_ <$> ·) (fails_tabled ..)
  · cases h : v (pk i) x p <;> simp [good, h, eq_comm]
  · exact Option.ne_none_iff_exists'
  · refine ⟨fun ⟨h₁, h₂, h₃⟩ ⟨c, w⟩ m => ?_, fun h => ⟨fun a z m => ?_, fun m => ?_, fun x' a m n => ?_⟩⟩
    · rcases c with _ | (⟨j, x', a⟩ | j) | _
      any_goals trivial
      · rintro rfl
        split_ifs with e
        · subst e; rintro e; obtain ⟨_, z⟩ := w; cases e; exact h₁ a z m
        · exact fun d => h₃ x' a ((mem_acts l _ _).2 ⟨w, m, by simpa [Option.isSome_iff_ne_none] using d⟩) e
      · rintro rfl; by_contra n; exact h₂ ((mem_acts l _ _).2 ⟨w, m, Option.isSome_iff_ne_none.2 n⟩)
    · have := h _ m rfl; rw [if_pos rfl] at this; exact this rfl
    · obtain ⟨w, m, e⟩ := (mem_acts l _ _).1 m
      have := h _ m rfl; subst this; cases e
    · obtain ⟨w, m, e⟩ := (mem_acts l _ _).1 m
      have := h _ m rfl; rw [if_neg n] at this; exact this (by simpa [Option.isSome_iff_ne_none] using e)
theorem rates : Rates := by
  intro K X Y P SK A L Z κ y v r E S bad M
  have gap (x a) : S.gapAt E x a = bad x a := (congrArg E.Pr (bind_congr fun k => fails_tabled ..)).trans (mass_eq E κ _)
  refine ⟨gap, .rfl, fun m δ => and_congr .rfl (by simp only [gap]; rfl),
    fun list m η δ n => and_congr .rfl (and_congr .rfl (and_congr ?_ ?_)), fun l => ?_⟩
  · refine forall₃_congr fun k x p => ?_
    change (S.seen list (v k x p)).card ≤ n ↔ _
    cases v k x p <;> simp [Verifier.seen]
  · simp only [gap, forall_and]
    refine and_congr .rfl (forall₂_congr fun x _ => ?_)
    rw [← mass_eq E]
    refine iff_of_eq (congrArg (fun u => E.Pr u ≤ δ) (bind_congr fun k => (map_pure _ _).trans (congrArg pure (propext ?_))))
    cases y k.1 k.2 x <;> simp [Verifier.seen]
  · intro found
    have find (k x) : S.finds l k x = pure (found k x) := by
      induction l with
      | nil => rfl
      | cons a l ih =>
        rw [finds, List.foldr_cons, ← finds, ih]
        simp only [S, pure_bind, elim_pure, found, List.filterMap_cons]
        cases (r k.1 k.2 x a).1.1 with
        | none => simp
        | some p => cases h : v k.1 x p <;> simp [h]
    refine ⟨find, fun ν m s ε => and_congr .rfl (and_congr .rfl ?_)⟩
    have mn : (M m).Mean Prod.mk ν ((1 + ε) * s) ↔ ∀ k x, (m k x).card ≤ ENNReal.ofReal ((1 + ε) * s) := by
      simp [Verifier.Menu.Mean, M, Prog.pure_eq, fixed]; rfl
    have fd (x) : (Env.random ν).law (do S.finds l (← S.keygen) x) = κ.map (found · x) := by
      simp only [find, S, Env.law_sample_seq, Env.law_pure]; rfl
    simp only [mn, fd, mean_map]
    exact ⟨fun h => h.2.2, fun h => ⟨fun _ _ e => e, fun _ _ _ _ _ _ _ => rfl, h⟩⟩
theorem nearby : Nearby := by
  refine fun K X => ⟨fun f => ⟨fun h => funext₂ fun k x => by_contra fun n => ?_, ?_⟩, fun _ => ⟨rfl, fun _ => rfl⟩⟩
  · have := congrArg PMF.support (h (fun _ => false) k x (f k x).1 (f k x).2 true n)
    simp [← bind_pure_comp, ← Prog.ask_eq, Prog.pure_eq, fixed] at this
  · rintro rfl g k x k' x' u n
    exact congrArg (fun b => PMF.pure ({b} : Finset Bool)) (@Function.update_of_ne _ _ (fun _ _ => propDecidable _) _ _ n.symm u g)
theorem paths : Paths := by
  refine fun m v t list n => ⟨⟨fun h => h () (), fun h _ _ => h⟩, ⟨fun h u b y e => ?_, fun h _ _ _ u b => ?_⟩,
    ⟨fun h k => h () k () (), fun h _ k _ _ => h k⟩⟩
  · have : ((v u b).elim ∅ list).card ≤ n := h () () () u b
    rwa [e] at this
  · change ((v u b).elim ∅ list).card ≤ n
    cases e : v u b; exacts [Nat.zero_le _, h u b _ e]
theorem draws : Draws := by
  intro Q N R S E m f xs want μ h
  rw [← mass_eq E]
  refine (pr_point E xs _).trans (congrArg E.Pr ((if_pos h).trans ((bind_pure_comp _ _).symm.trans (bind_congr fun y => congrArg pure
    (propext ⟨fun ⟨s, w⟩ => ⟨_, fun i => ?_, w⟩, fun ⟨z, e, w⟩ => ⟨{i | z i ≠ none}, ?_⟩⟩)))))
  · split_ifs <;> simp
  · convert w with i
    rcases e i with e | e <;> simp [e]
theorem tosses : Tosses := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun x hx => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try interval_cases x
  all_goals play [Verifier.wrong, Verifier.forks, Verifier.collides, Verifier.hits, Verifier.displays, Verifier.splits, Verifier.escapes,
    Verifier.steers, Verifier.late, Verifier.seen, gapAt, fails, errs, lies, mauls, finds, System.foretells, ← bind_pure_comp, pr_bit, pr_pure,
    pr_point, each, Function.Injective, Subsingleton.elim (α := Fin 1) _ 0]
end Vrf.Core.Pins
