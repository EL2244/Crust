import Spec.Separation
import Proof.Game.Compose

/-! # Domain separation -/
namespace HashToGroup.Game
open Function
set_option linter.unusedSectionVars false

variable {M M' W X Y : Type} [DecidableEq M] [DecidableEq M'] [DecidableEq W] [Fintype X] [Nonempty X]
  [Fintype Y] [Nonempty Y]

theorem ro_restrict {e : M → W} {e' : M' → W} (he : Injective e) (hd : ∀ m m', e m ≠ e' m') (m : M)
    (T : W → Option X) :
    (randomOracle m (T ∘ e)).map (fun r => (r.1, r.2, T ∘ e'))
      = (randomOracle (e m) T).map fun r => (r.1, r.2 ∘ e, r.2 ∘ e') := by
  cases h : T (e m) with
  | some x => rw [ro_some h, ro_some (T := T ∘ e) h, PMF.pure_map, PMF.pure_map]
  | none =>
    rw [ro_none h, ro_none (T := T ∘ e) h]
    simp only [PMF.map_bind, PMF.pure_map, update_comp_eq_of_injective _ he,
      update_comp_eq_of_forall_ne _ _ fun m' => (hd m m').symm]

/-- On the images of two injective maps that share no value, one random oracle is two independent ones:
every program has the same law of results. -/
theorem separation {α : Type} (f : X → Y) {e : M → W} {e' : M' → W} (he : Injective e) (he' : Injective e')
    (hd : ∀ m m', e m ≠ e' m') (P : Prog ((M ⊕ M) ⊕ M') (Both (Answer M X Y) fun _ => X) α) :
    (P.run (sharedWorld f e e') fun _ => none).map Prod.fst
      = (P.run (beside (realWorld f) randomOracle) (fun _ => none, fun _ => none)).map Prod.fst := by
  refine (out_state _ _ (fun T : W → Option X => (T ∘ e, T ∘ e')) ?_ P fun _ => none).symm
  rintro ((m | m) | m) T
  · exact ro_restrict he hd m T
  · have := congrArg (PMF.map fun r : X × (M → Option X) × (M' → Option X) => (f r.1, r.2)) (ro_restrict he hd m T)
    simp only [beside, sharedWorld, realWorld, PMF.map_comp] at this ⊢
    exact this
  · have := congrArg (PMF.map fun r : X × (M' → Option X) × (M → Option X) => (r.1, r.2.2, r.2.1))
      (ro_restrict he' (fun a b => (hd b a).symm) m T)
    simp only [beside, sharedWorld, PMF.map_comp] at this ⊢
    exact this

/-- An independent oracle does not help the distinguisher, however often it is asked. -/
theorem indifferentiable_beside {Q σ : Type} {A : Q → Type} (O : Oracle Q A σ) (s : σ) {f : X → Y}
    {S : Simulator M X Y} {ε : ℝ} (h : Indifferentiable f S ε) (D : Prog ((M ⊕ M) ⊕ Q) (Both (Answer M X Y) A) Bool)
    {q : ℕ} (hq : D.Cost (weights 1 0) q) :
    |D.accept (beside (realWorld f) O) (fun _ => none, s)
      - D.accept (beside (idealWorld S) O) ((S.init, fun _ => none), s)| ≤ q * ε := by
  let g : (u : (M ⊕ M) ⊕ Q) → σ → Prog (M ⊕ M) (Answer M X Y) (Both (Answer M X Y) A u × σ) := fun
    | .inl u, s => .ask u fun a => .ret (a, s)
    | .inr u, s => .rand (O u s) .ret
  have e {τ} (O' : Oracle (M ⊕ M) (Answer M X Y) τ) (t : τ) :
      D.accept (beside O' O) (t, s) = ((D.via g s).bind fun r => .ret r.1).accept O' t := by
    change pr (D.out _ _) = pr (Prog.out _ _ _)
    refine congrArg pr ((out_state (fun u (v : σ × τ) => ((g u v.1).run O' v.2).map fun r => (r.1.1, r.1.2, r.2)) _
      (fun u : σ × τ => (u.2, u.1)) ?_ D (s, t)).trans ?_)
    · rintro (u | u) ⟨s, t⟩ <;> simp only [g, beside, Prog.run, PMF.map_bind, PMF.pure_map] <;> rfl
    · simp only [Prog.out, run_bind, run_via, Prog.run, PMF.bind_map, PMF.map_bind, PMF.pure_map, comp_def]
      rfl
  rw [e, e]
  refine h q _ ((asks_iff_cost _ _).2 ((hq.via (fun u s => ?_) s).bind (m := 0) fun _ => trivial))
  cases u with
  | inl u => exact ⟨le_rfl, fun _ => trivial⟩
  | inr u => exact fun _ => trivial

/-- With separated domains the bound holds although the oracle serves other purposes: the ideal world has
an independent random oracle there, and only the questions in the domain of the construction count. -/
theorem indifferentiable_shared {f : X → Y} {S : Simulator M X Y} {ε : ℝ} (h : Indifferentiable f S ε)
    {e : M → W} {e' : M' → W} (he : Injective e) (he' : Injective e') (hd : ∀ m m', e m ≠ e' m')
    (D : Prog ((M ⊕ M) ⊕ M') (Both (Answer M X Y) fun _ => X) Bool) {q : ℕ} (hq : D.Cost (weights 1 0) q) :
    |D.accept (sharedWorld f e e') (fun _ => none)
      - D.accept (beside (idealWorld S) randomOracle) ((S.init, fun _ => none), fun _ => none)| ≤ q * ε := by
  rw [Prog.accept, separation f he he' hd]
  exact indifferentiable_beside _ _ h D hq

/-- Two prefixes separate domains exactly if neither is a prefix of the other. -/
theorem prefixes_separate {B : Type} (a b : List B) :
    (∀ m m' : List B, a ++ m ≠ b ++ m') ↔ ¬a <+: b ∧ ¬b <+: a := by
  constructor
  · refine fun h => ⟨?_, ?_⟩
    · rintro ⟨t, rfl⟩; exact h t [] (by simp)
    · rintro ⟨t, rfl⟩; exact h [] t (by simp)
  · rintro ⟨h, h'⟩ m m' e
    exact (List.prefix_or_prefix_of_prefix (List.prefix_append a m) (e ▸ List.prefix_append b m')).elim h h'

theorem suffixes_separate {B : Type} (a b : List B) :
    (∀ m m' : List B, m ++ a ≠ m' ++ b) ↔ ¬a <:+ b ∧ ¬b <:+ a := by
  rw [← List.reverse_prefix, ← List.reverse_prefix, ← prefixes_separate]
  exact ⟨fun h m m' e => h m.reverse m'.reverse (by simpa using congrArg List.reverse e),
    fun h m m' e => h m.reverse m'.reverse (by simpa using congrArg List.reverse e)⟩

end HashToGroup.Game
