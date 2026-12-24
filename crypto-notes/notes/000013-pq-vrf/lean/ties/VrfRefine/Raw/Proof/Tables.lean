import VrfRefine.Raw.Proof.Core
/-! # Means over the functions on strings -/
noncomputable section
namespace VrfRefine.Raw.Proof
open Classical Common Function Vrf.Core Vrf.Core.Proof MeasureTheory
variable {S Q C Z α : Type} {B : S → Type} {R : Q → Type} {RC : C → Type} {V : Z → Type}

def join (g : (x : Q) → R x) (g' : (c : C) → RC c) : (y : Q ⊕ C) → Two R RC y | .inl x => g x | .inr c => g' c
theorem law_fixed_two (g : (x : Q) → R x) (g' : (c : C) → RC c) (p : Prog (Q ⊕ C) (Two R RC) α) :
    (beside (.fixed g) (.fixed g')).law p = fixed (join g g') p := ext_mean fun φ => by
  rw [mean_beside]
  refine (mean_pure _ _).trans ((mean_pure _ _).trans ?_)
  rw [lawWith_fixedAt (g := join g g') (by rintro (x | c) <;> exact PMF.pure_map _ _), mean_map]
theorem le_pr {E : Env Z V} (hE : Quantum.Tabled E fun _ => true) {p : Prog Z V Prop} {a : ℝ} (h : ∀ g, a ≤ (Env.fixed g).Pr p) : a ≤ E.Pr p := by
  simpa using linear Finset.univ (fun _ : Unit => -1) (fun _ => p) (-a) hE (by simpa using h)
theorem pr_le' {E : Env Z V} (hE : Quantum.Tabled E fun _ => true) {p : Prog Z V Prop} {a : ℝ} (h : ∀ g, (Env.fixed g).Pr p ≤ a) : E.Pr p ≤ a := by
  simpa using linear Finset.univ (fun _ : Unit => 1) (fun _ => p) a hE (by simpa using h)

section
variable {K : Cells B R} {β : (s : S) → PMF (B s)} {ν : (x : Q) → PMF (R x)} [∀ s, Inhabited (B s)] {k : ℕ}
theorem at_table (G : (s : S) → B s) (rest) (p : Mixed (S := S) (B := B) (R := R) α) :
    fixed (join G rest) (p.via (rawHost K β)) = fixed (K.table G rest) (freeze G p) := by
  rw [fixed_via _ (h := rawHost K β), freeze, fixed_via]
  · congr 1; funext y
    rcases y with s | x
    · rfl
    · dsimp only [rawHost]
      rcases e : K.home x with _ | c
      · rw [if_pos rfl]; simp [Cells.table, e, join]
      · rw [if_neg nofun, left, Hop.eval_via]
        exact (eval_read G x).trans (by simp [Cells.table, e])
  · rintro (s | x); exacts [trivial, fun _ => trivial]
  · rintro (s | x)
    · exact fun _ => trivial
    · dsimp only [rawHost]; split
      exacts [fun _ => trivial, Hop.noDraw_via (noDraw_read x) fun _ _ => trivial]
theorem one [∀ s, Countable (B s)] (h : K.Sound β ν k) (p : Mixed (S := S) (B := B) (R := R) Prop) : ∃ f : ((s : S) → B s) → ℝ,
    Mean β f ((Env.random ν).Pr ((K.bridge β).ideal p)) ∧ ∀ G a, let v rest := (Env.fixed (K.table G rest)).Pr (freeze G p)
      ((∀ rest, a ≤ v rest) → a ≤ f G) ∧ ((∀ rest, v rest ≤ a) → f G ≤ a) := by
  let P := p.via (rawHost K β)
  refine ⟨fun G => (Env.fixed G).Pr (inline (.random ν) P), ?_, fun G a => ?_⟩
  · let : ∀ s, MeasurableSpace (B s) := fun _ => ⊤
    have := (means S B).2 β (inline (.random ν) P)
    refine ⟨this.1, this.2.symm.trans ?_⟩
    rw [Env.Pr, Env.Pr, law_inline, law_random_two, core h]
  · have e : (Env.fixed G).Pr (inline (.random ν) P) = (Env.random ν).Pr (inline (.fixed G) (P.via swap)) := by
      rw [Env.Pr, Env.Pr, law_inline, law_inline, law_swap]
    have e' rest : (Env.fixed rest).Pr (inline (.fixed G) (P.via swap)) = (Env.fixed (K.table G rest)).Pr (freeze G p) := by
      rw [Env.Pr, Env.Pr, law_inline, ← law_swap, law_fixed_two, at_table, Env.law_fixed]
    simp only [e, ← e']
    exact ⟨le_pr (tabled_random _), pr_le' (tabled_random _)⟩
theorem plain [∀ s, Countable (B s)] (h : K.Sound β ν k) (p : Mixed (S := S) (B := B) (R := R) Prop) (f : ((s : S) → B s) → ℝ) :
    let v G rest := (Env.fixed (K.table G rest)).Pr (freeze G p)
    ((∀ G rest, f G = v G rest) → Mean β f ((Env.random ν).Pr ((K.bridge β).ideal p))) ∧
    ((∀ G rest, f G ≤ v G rest) → Under β f ((Env.random ν).Pr ((K.bridge β).ideal p))) := by
  obtain ⟨f', m, b⟩ := one h p
  refine ⟨fun e => ?_, fun e => ⟨f', _, fun G => (b G _).1 (e G), m, le_rfl⟩⟩
  rwa [show f = f' from funext fun G => le_antisymm ((b G _).1 fun r => (e G r).le) ((b G _).2 fun r => (e G r).ge)]
end

/-! ## Further oracles that read one draw -/
def pin (o : (c : C) → RC c) : (y : Q ⊕ C) → Prog Q R (Two R RC y) | .inl x => call x | .inr c => pure (o c)
def pin₂ (o : (c : C) → RC c) : (y : (S ⊕ C) ⊕ Q ⊕ C) → Prog (S ⊕ Q) (Two B R) (Two (Two B RC) (Two R RC) y)
  | .inl (.inl s) => call (R := Two B R) (.inl s) | .inr (.inl x) => call (R := Two B R) (.inr x)
  | .inl (.inr c) | .inr (.inr c) => pure (o c)
theorem law_pin (E : Env Q R) (o : (c : C) → RC c) (p : Prog (Q ⊕ C) (Two R RC) α) : (beside E (.fixed o)).law p = E.law (p.via (pin o)) := by
  rw [← law_inline, Proof.inline, Env.law_sample_seq]
  refine (PMF.pure_bind _ _).trans (ext_mean fun φ => ?_)
  rw [Env.mean_law, Env.mean_law]
  refine congrArg _ (funext fun s => ?_)
  induction p generalizing s with
  | ret a => rfl
  | draw d f ih => exact (mean_bind ..).trans ((mean_congr _ fun b _ => ih b s).trans (mean_bind ..).symm)
  | ask y f ih =>
    rcases y with x | c
    · exact (mean_bind ..).trans ((mean_congr _ fun r _ => ih r.1 r.2).trans (mean_bind ..).symm)
    · exact (mean_bind ..).trans ((mean_pure ..).trans (ih _ s))
theorem law_drawn {Ω : Type} (E : Env Q R) (ω : PMF Ω) (O : Ω → (c : C) → RC c) (p : Prog (Q ⊕ C) (Two R RC) α) :
    (beside E (table ω O)).law p = ω.bind fun w => (beside E (.fixed (O w))).law p := by
  simp only [law_swap E, ← law_inline, law_table, Env.law_fixed]
theorem aside_pin (ζ : (z : Z) → PMF (V z)) (o : (c : C) → RC c) (p : Prog ((Q ⊕ C) ⊕ Z) (Two (Two R RC) V) α) :
    (aside ζ p).via (pin o) = aside ζ (p.via (onLeft (pin o))) := by
  simp only [aside, via_map, via_serve, serve_via]
  congr 2; funext y T
  rcases y with (x | c) | z
  · rfl
  · rfl
  · simp only [onLeft, serve_call, keeps]; cases T z <;> rfl
theorem ideal_pin (b : Bridge B R) (o : (c : C) → RC c) (p : Prog _ (Two (Two B RC) (Two R RC)) α) :
    ((b.beside RC).ideal p).via (pin o) = b.ideal (p.via (pin₂ o)) := by
  refine (aside_pin b.ζ o _).trans (congrArg (aside b.ζ) ?_)
  rw [serve_via]; erw [via_map, via_serve]
  congr 2; funext y t
  rcases y with (s | c) | x | c
  · simp only [pin₂, Bridge.beside]
    erw [serve_call, via_via]
    refine .trans (congrArg (Prog.via · _) (funext ?_)) (via_self _)
    rintro (x | z) <;> rfl
  all_goals rfl
theorem frozen_ideal (G : (s : S) → B s) (g : (x : Q) → R x) (p : Prog (S ⊕ Q) (Two B R) α) :
    (frozen G g).ideal p = freeze G p := by
  induction p with
  | ret a => rfl
  | draw d f ih => exact congrArg (Prog.draw d) (funext ih)
  | ask y f ih =>
    rcases y with s | x
    exacts [ih _, congrArg (Prog.ask x) (funext ih)]
theorem pr_sample {Ω : Type} (E : Env Q R) (ω : PMF Ω) (p : Ω → Prog Q R Prop) :
    E.Pr (sample ω >>= p) = ∑' w, (ω w).toReal * E.Pr (p w) := by
  rw [Env.Pr, Env.law_sample_seq, PMF.bind_apply, ENNReal.tsum_toReal_eq fun _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  simp only [ENNReal.toReal_mul, Env.Pr]
theorem tables : AtTables := fun S Q B R _ K β ν k h _ => by
  refine ⟨fun p f => ⟨(plain h p f).1, (plain h p f).2, fun G g => frozen_ideal G g p⟩, fun C Ω RC ω O p f => ?_⟩
  intro v u F
  have := plain h (sample ω >>= fun w => p.via (pin₂ (O w))) F
  have e G rest : (Env.fixed (K.table G rest)).Pr (freeze G (sample ω >>= fun w => p.via (pin₂ (O w)))) = ∑' w, (ω w).toReal * v w G rest := by
    refine (pr_sample _ ω _).trans (tsum_congr fun w => ?_)
    simp only [v, Env.Pr, law_pin, ideal_pin, frozen_ideal]; rfl
  have e' : (Env.random ν).Pr ((K.bridge β).ideal (sample ω >>= fun w => p.via (pin₂ (O w)))) = u := by
    simp only [u, Env.Pr, law_drawn, law_pin, ideal_pin, ← Env.law_sample_seq]; rfl
  simp only [e, e'] at this
  have sum : Summable fun w => (ω w).toReal := ENNReal.summable_toReal (by simp)
  have s {g : Ω → ℝ} (h0 : ∀ w, 0 ≤ g w) (h1 : ∀ w, g w ≤ 1) : Summable fun w => (ω w).toReal * g w :=
    .of_nonneg_of_le (fun w => mul_nonneg ENNReal.toReal_nonneg (h0 w)) (fun w => mul_le_of_le_one_right ENNReal.toReal_nonneg (h1 w)) sum
  refine ⟨fun q => this.1 fun G r => tsum_congr fun w => by rw [q w G r], fun h0 q => this.2 fun G r => ?_⟩
  exact (s (h0 · G) fun w => (q w G r).trans (Env.pr_le_one ..)).tsum_le_tsum
    (fun w => mul_le_mul_of_nonneg_left (q w G r) ENNReal.toReal_nonneg) (s (fun _ => Env.pr_nonneg ..) fun _ => Env.pr_le_one ..)
end VrfRefine.Raw.Proof
