import SixRounds.Six.Hidden
import SixRounds.Six.Configuration

/-!
# From the absence of coincidences to configurations

The used points are reached by calls whose inputs are words of the table or are computed from a queried side. If these calls and
some further ones have no coincidence, then equal words change in the same way, and so every perturbation shifts the words.
-/

noncomputable section
namespace SixRounds.Six
open Cryptography Complexity

variable {K W : Type} [AddCommGroup W] {F : Point K W → W} {T S : Set (Point K W)} {C : Set (Side K W)} {c : Side K W}
  {revealed : List (Expr K W)}

/-- The word `xⱼ` of a chain, as an expression. -/
def Side.expr (c : Side K W) : ℕ → Expr K W
  | 0 => .word c.outer
  | 1 => .word c.inner
  | j + 2 => .add (c.expr j) (.call (nthRound c.forward (j + 1)) c.key (c.expr (j + 1)))

@[simp] theorem Side.val_expr : ∀ j, (c.expr j).val F = c.word F j
  | 0 | 1 => rfl
  | j + 2 => by simp [expr, word, val_expr j, val_expr (j + 1)]

@[simp] theorem Side.change_expr {δ} : ∀ j, (c.expr j).change F δ = c.drift F δ j
  | 0 | 1 => rfl
  | j + 2 => by simp [expr, drift, point, change_expr j]

theorem Side.LiesIn.readsIn (h : c.LiesIn F S) : ∀ j ≤ 7, (c.expr j).ReadsIn F S
  | 0, _ | 1, _ => trivial
  | j + 2, _ => ⟨h.readsIn j (by omega), h.readsIn (j + 1) (by omega), by rw [Side.val_expr]; exact h (j + 1) (by omega)⟩

/-- The six calls of a chain. -/
def Side.calls (c : Side K W) : Set (Point K (Expr K W)) :=
  (fun j => (nthRound c.forward j, c.key, c.expr j)) '' Set.Icc 1 6

/-- The calls that reach the used points. -/
def usedCalls (T : Set (Point K W)) (C : Set (Side K W)) : Set (Point K (Expr K W)) :=
  {a | (∃ p ∈ T, (p.1, p.2.1, .word p.input) = a) ∨ ∃ c ∈ C, a ∈ c.calls}

theorem Side.LiesIn.calls_readIn (h : c.LiesIn F S) : ∀ a ∈ c.calls, (Expr.call a.1 a.2.1 a.input).ReadsIn F S := by
  rintro _ ⟨j, hj : 1 ≤ j ∧ j ≤ 6, rfl⟩
  exact ⟨h.readsIn j (by omega), by simpa [Side.point, Point.input] using h j hj⟩

theorem usedCalls_readIn (hT : T ⊆ S) (hC : ∀ c ∈ C, c.LiesIn F S) :
    ∀ a ∈ usedCalls T C, (Expr.call a.1 a.2.1 a.input).ReadsIn F S := by
  rintro a (⟨p, hp, rfl⟩ | ⟨c, hc, ha⟩)
  exacts [⟨trivial, hT hp⟩, (hC c hc).calls_readIn a ha]

omit [AddCommGroup W] in
theorem usedCalls_finite [Finite K] [Finite W] : (usedCalls T C).Finite :=
  (T.toFinite.image _).union <| (C.toFinite.biUnion (t := Side.calls) fun _ _ => (Set.finite_Icc 1 6).image _).subset
    fun _ ⟨_, hc, ha⟩ => Set.mem_biUnion hc ha

/-- Without coincidences, the change of a word does not depend on the expression that gives it. -/
theorem NoCoincidence.tracks {more : Set (Point K (Expr K W))} (h : NoCoincidence F revealed (usedCalls T C ∪ more))
    (keeps : ∀ δ, Perturbs F T C δ → Keeps F revealed δ) : ∃ shift, Tracks F T C (used F T C ∪ site F '' more) shift ∧
      ∀ a ∈ more, ∀ δ, Perturbs F T C δ → shift δ (a.input.val F) = a.input.change F δ := by
  set parts := components (usedCalls T C ∪ more)
  have zero : Expr.word 0 ∈ parts := .inl rfl
  obtain ⟨shift, spec⟩ : ∃ shift : (Point K W → F2) → W → F2,
      ∀ {δ e}, Perturbs F T C δ → e ∈ parts → shift δ (e.val F) = e.change F δ := by
    refine ⟨fun δ => Function.extend (fun e : parts => e.1.val F) (·.1.change F δ) 0, fun {δ e} hδ he => ?_⟩
    have : Function.FactorsThrough (fun e : parts => e.1.change F δ) (·.1.val F) := fun a b same =>
      add_right_cancel (h δ (keeps δ hδ) _ a.2 _ zero _ b.2 _ zero (congrArg (· + _) same))
    exact this.extend_apply 0 ⟨e, he⟩
  have call {p} (hp : p ∈ used F T C ∪ site F '' more) : ∃ a ∈ usedCalls T C ∪ more, site F a = p := by
    rcases hp with (hp | ⟨c, hc, j, hj, rfl⟩) | ⟨a, ha, rfl⟩
    exacts [⟨_, .inl (.inl ⟨p, hp, rfl⟩), rfl⟩, ⟨_, .inl (.inr ⟨c, hc, j, hj, rfl⟩), by simp [site, Side.point, Point.input]⟩,
      ⟨a, .inr ha, rfl⟩]
  have word {w} (hw : w ∈ words F (used F T C ∪ site F '' more)) : ∃ e ∈ parts, e.val F = w := by
    rcases hw with rfl | ⟨p, hp, rfl | rfl⟩
    · exact ⟨_, zero, rfl⟩
    · obtain ⟨a, ha, rfl⟩ := call hp; exact ⟨_, .inr ⟨a, ha, .inl rfl⟩, rfl⟩
    · obtain ⟨a, ha, rfl⟩ := call hp; exact ⟨_, .inr ⟨a, ha, .inr rfl⟩, rfl⟩
  refine ⟨shift, ⟨fun _ => .inl, (spec · zero), fun hδ hp => ?_, fun hδ hp => ?_, fun hδ hc j hj => ?_,
      fun hδ => isAddFreimanHom_two.2 ⟨Set.mapsTo_univ .., fun _ ha _ hb _ hc _ hd => ?_⟩⟩,
    fun a ha δ hδ => spec hδ (.inr ⟨a, .inr ha, .inl rfl⟩)⟩
  · obtain ⟨a, ha, rfl⟩ := call hp
    exact spec hδ (.inr ⟨a, ha, .inr rfl⟩)
  · exact spec hδ (.inr ⟨_, .inl (.inl ⟨_, hp, rfl⟩), .inl rfl⟩)
  · simpa [Point.input] using spec hδ (.inr ⟨_, .inl (.inr ⟨_, hc, j, hj, rfl⟩), .inl rfl⟩)
  · obtain ⟨a, ha, rfl⟩ := word ha
    obtain ⟨b, hb, rfl⟩ := word hb
    obtain ⟨c, hc, rfl⟩ := word hc
    obtain ⟨d, hd, rfl⟩ := word hd
    rw [spec hδ ‹a ∈ parts›, spec hδ ‹b ∈ parts›, spec hδ ‹c ∈ parts›, spec hδ ‹d ∈ parts›]
    exact h _ (keeps _ hδ) a ‹_› b ‹_› c ‹_› d ‹_›

/-! ## Revealing many words -/

/-- Revealing several expressions, each of which is hidden given the earlier ones, gives independent random words. Only those
with an index in `chosen` are revealed. -/
theorem AtMost.reveal_all [Finite W] {S : (Point K W → W) → Set (Point K W)} {M : ℕ} {X : (Point K W → W) → Prop}
    (τ : Fin M → Expr K W) (chosen : Fin M → Prop) (g : (Fin M → W) → ℝ)
    (reads : ∀ F, X F → ∀ v, chosen v → (τ v).ReadsIn F (S F))
    (hidden : ∀ F, X F → ∀ v, chosen v →
      ∃ δ, Keeps F revealed δ ∧ (τ v).change F δ = 1 ∧ ∀ v' : Fin M, v'.val < v.val → (τ v').change F δ = 0)
    (h : ∀ ω revealed', (∀ e ∈ revealed', e ∈ revealed ∨ ∃ v, chosen v ∧ e = τ v) →
      AtMost S revealed' (fun F => X F ∧ ∀ v, chosen v → (τ v).val F = ω v) (g ω)) :
    AtMost S revealed X ((unif (Fin M → W)).ex g) := by
  induction M generalizing revealed X with
  | zero =>
    obtain ⟨ω, le⟩ := (unif (Fin 0 → W)).exists_le_ex g
    exact (h ω revealed fun _ => .inl).mono (fun F hF => ⟨hF, (·.elim0)⟩) le
  | succ M ih =>
    rw [show (unif _).ex g = (unif W).ex fun w => (unif (Fin M → W)).ex fun ω => g (Fin.cons w ω) by
      simpa using congrArg (·.ex id) (law_finCons g)]
    have rest (w) (now) (sub : ∀ e ∈ now, e ∈ revealed ∨ chosen 0 ∧ e = τ 0) :
        AtMost S now (fun F => X F ∧ (chosen 0 → (τ 0).val F = w)) ((unif (Fin M → W)).ex fun ω => g (Fin.cons w ω)) := by
      refine ih (τ ·.succ) (chosen ·.succ) _ (fun F hF v => reads F hF.1 _) (fun F hF v hv => ?_) fun ω later sub' => ?_
      · obtain ⟨δ, keeps, one, earlier⟩ := hidden F hF.1 _ hv
        exact ⟨δ, fun e he => (sub e he).elim (keeps e) fun h => h.2 ▸ earlier 0 (by simp), one,
          fun v' lt => earlier _ (by simpa using lt)⟩
      · refine (h (Fin.cons w ω) later fun e he => ?_).mono (fun F hF => ⟨hF.1.1, Fin.cases (by simpa using hF.1.2) ?_⟩) le_rfl
        · exact (sub' e he).elim (fun m => (sub e m).imp_right (⟨0, ·⟩)) fun ⟨v, h⟩ => .inr ⟨_, h⟩
        · simpa using hF.2
    by_cases first : chosen 0
    · refine .reveal (τ 0) _ (fun F hF => reads F hF 0 first)
        (fun F hF => (hidden F hF 0 first).imp fun _ h => ⟨h.1, h.2.1⟩) fun w => ?_
      exact (rest w _ fun e he => (List.mem_cons.1 he).symm.imp_right (⟨first, ·⟩)).mono
        (fun F hF => ⟨hF.1, fun _ => hF.2⟩) le_rfl
    · obtain ⟨w, le⟩ := (unif W).exists_le_ex fun w => (unif (Fin M → W)).ex fun ω => g (Fin.cons w ω)
      exact (rest w _ fun _ => .inl).mono (fun F hF => ⟨hF, (first · |>.elim)⟩) le

end SixRounds.Six
