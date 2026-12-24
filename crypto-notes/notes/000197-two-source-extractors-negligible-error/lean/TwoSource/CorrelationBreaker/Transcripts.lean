import TwoSource.Basic
import Shared.Probability.Independence

/-!
# Transcripts (Appendix A.1)

Two parties hold independent variables `X` and `Y` and talk in public. Given all that they have said, `X` and `Y` are
still independent. So a message tells nothing new about the other party's variable, and a message of `l` bits costs its
sender at most `l` bits of entropy.
-/

noncomputable section

namespace TwoSource

variable {Ω α β γ γ' τ τ' : Type} {μ : Law Ω} {X : Ω → α} {Y : Ω → β} {T : Ω → τ} {V : Ω → γ} {M : Ω → γ'}
  {k l : ℕ} {δ η : ℝ}

/-! ## Messages -/

/-- All that is used of a transcript `T` for `X` and `Y` is that they are independent given `T`. -/
def Transcript (μ : Law Ω) (X : Ω → α) (Y : Ω → β) (T : Ω → τ) : Prop := μ.CondIndep X Y T

/-- The party who holds `X` and has heard `T` knows `M`, which is a function of the two. -/
def Knows (X : Ω → α) (T : Ω → τ) (M : Ω → γ) : Prop := M.FactorsThrough fun ω => (T ω, X ω)

theorem Knows.compute (f : τ → α → γ) : Knows X T fun ω => f (T ω) (X ω) := fun _ _ => congrArg f.uncurry

theorem Knows.comp (h : Knows X T V) (f : γ → γ') : Knows X T fun ω => f (V ω) := h.comp_left f

theorem Knows.later (h : Knows X T V) : Knows X (fun ω => (T ω, M ω)) V :=
  fun _ _ eq => h (congrArg (Prod.map Prod.fst id) eq)

theorem Knows.exists_eq (h : Knows X T V) (ne : Nonempty Ω) : ∃ f : τ → α → γ, V = fun ω => f (T ω) (X ω) :=
  have := ne.map V
  let ⟨f, eq⟩ := (Function.factorsThrough_iff V).1 h
  ⟨f.curry, eq⟩

theorem Knows.uniformGiven [Finite γ] [Nonempty γ] (hM : Knows X T M)
    (h : μ.UniformGiven V (fun ω => (T ω, X ω)) δ) : μ.UniformGiven V (fun ω => (T ω, M ω)) δ :=
  h.of_determined fun _ _ _ _ eq => Prod.ext (Prod.mk.inj eq).1 (hM eq)

namespace Transcript

theorem empty (h : μ.Indep X Y) : Transcript μ X Y fun _ => () := fun _ _ => by
  rwa [Law.cond_eq_self fun _ _ => rfl]

theorem symm (h : Transcript μ X Y T) : Transcript μ Y X T := Law.CondIndep.symm h

/-- Anything that one party knows is independent of the other party, given the transcript. -/
theorem left (h : Transcript μ X Y T) (hV : Knows X T V) : Transcript μ V Y T := fun t pos => by
  obtain ⟨f, rfl⟩ := hV.exists_eq μ.nonempty
  refine Law.indep_of_map_eq_prod (.trans ?_ ((h t pos).comp (f t) id))
  exact Law.map_congr_support _ fun ω hω => by rw [← ((Law.mem_support_cond pos).1 hω).2]; rfl

theorem right (h : Transcript μ X Y T) (hM : Knows Y T M) : Transcript μ X M T := (h.symm.left hM).symm

theorem component {ι : Type} {X : Ω → ι → α} (h : Transcript μ X Y T) (i : ι) : Transcript μ (X · i) Y T :=
  h.left (.compute fun _ (x : ι → α) => x i)

/-- **Lemma A.2(a).** A party can say anything that it knows. -/
theorem sendLeft (h : Transcript μ X Y T) (hM : Knows X T M) : Transcript μ X Y fun ω => (T ω, M ω) := by
  obtain ⟨f, rfl⟩ := hM.exists_eq μ.nonempty
  rintro ⟨t, m⟩ pos
  have event : (fun ω => (T ω, f (T ω) (X ω)) = (t, m)) = fun ω => T ω = t ∧ f t (X ω) = m := by grind
  rw [event] at pos ⊢
  have heard : 0 < μ.pr (T · = t) := pos.trans_le (μ.pr_mono fun _ => And.left)
  have said : 0 < ((μ.cond (T · = t)).map X).pr (f t · = m) := by
    rw [Law.pr_map, Law.pr_cond heard]
    exact div_pos pos heard
  have product := Law.prod_cond (ν := (μ.cond (T · = t)).map Y) (G := fun _ => True) said (by simp [Law.pr_true])
  rw [← h t heard, Law.cond_map] at product
  simp only [and_true, Law.cond_cond pos] at product
  exact Law.indep_of_map_eq_prod product

theorem sendRight (h : Transcript μ X Y T) (hM : Knows Y T M) : Transcript μ X Y fun ω => (T ω, M ω) :=
  (h.symm.sendLeft hM).symm

/-- The variable `X` can be drawn afresh, given the transcript. -/
theorem resample (h : Transcript μ X Y T) (φ : τ → α → β → ℝ) :
    (μ.ex fun ω => φ (T ω) (X ω) (Y ω)) =
      μ.ex fun ω => (μ.cond (T · = T ω)).ex fun ω' => φ (T ω) (X ω') (Y ω) := by
  rw [← μ.ex_ex_cond T fun t ω => φ t (X ω) (Y ω),
    ← μ.ex_ex_cond T fun t ω => (μ.cond (T · = t)).ex fun ω' => φ t (X ω') (Y ω), Law.ex_map, Law.ex_map]
  exact μ.ex_congr_support fun ω hω => (h _ (Law.pr_fiber_pos T hω)).symm.ex_eq fun y x => φ (T ω) x y

/-- For any purpose that concerns `X`, some function of the transcript is as useful as `Y`. -/
theorem exists_substitute (h : Transcript μ X Y T) (φ : τ → α → β → ℝ) :
    ∃ y : τ → β, (μ.ex fun ω => φ (T ω) (X ω) (Y ω)) ≤ μ.ex fun ω => φ (T ω) (X ω) (y (T ω)) := by
  choose best le using fun t =>
    (μ.cond (T · = t)).exists_ex_le fun ω => (μ.cond (T · = t)).ex fun ω' => φ t (X ω') (Y ω)
  refine ⟨fun t => Y (best t), ?_⟩
  rw [h.resample, ← μ.ex_ex_cond T fun t ω => φ t (X ω) (Y (best t)),
    ← μ.ex_ex_cond T fun t ω => (μ.cond (T · = t)).ex fun ω' => φ t (X ω') (Y ω)]
  exact Law.ex_mono _ le

/-- **Lemma A.2(a).** What looks uniform given the transcript looks uniform to the other party. -/
theorem uniformGiven [Finite α] [Nonempty α] (h : Transcript μ X Y T) (hX : μ.UniformGiven X T δ) :
    μ.UniformGiven X (fun ω => (T ω, Y ω)) δ := Law.uniformGiven_iff.2 fun test =>
  let ⟨y, le⟩ := h.exists_substitute fun t x y => testFunction (test (t, y)) x
  le.trans (Law.uniformGiven_iff.1 hX fun t => test (t, y t))

end Transcript

/-! ## Entropy -/

/-- Someone who has heard `T` and makes `2 ^ k` guesses finds `V` with probability at most `η`. This is the form in
which we say that `V` has about `k` bits of min-entropy left. -/
def Unguessable (μ : Law Ω) (V : Ω → γ) (T : Ω → τ) (k : ℕ) (η : ℝ) : Prop :=
  ∀ guesses : τ → Finset γ, (∀ t, (guesses t).card ≤ 2 ^ k) → (μ.pr fun ω => V ω ∈ guesses (T ω)) ≤ η

namespace Unguessable

theorem mono (h : Unguessable μ V T k η) (le : l ≤ k) : Unguessable μ V T l η :=
  fun guesses few => h guesses fun t => (few t).trans (Nat.pow_le_pow_right two_pos le)

theorem of_source (h : μ.IsSource V (k + l)) : Unguessable μ V (fun _ => ()) k (2⁻¹ ^ l) :=
  fun _ few => h.pr_mem_le (few ())

theorem of_uniformGiven {w : ℕ} {V : Ω → BitString w} (h : μ.UniformGiven V T δ) (le : k + l ≤ w) :
    Unguessable μ V T k (δ + 2⁻¹ ^ l) := fun guesses few => by
  have close := Law.uniformGiven_iff.1 h fun t v => v ∈ guesses t
  have sparse : (μ.ex fun ω => (unif (BitString w)).pr (· ∈ guesses (T ω))) ≤ 2⁻¹ ^ l := μ.ex_le_const fun ω => by
    rw [pr_unif_mem, card_bitString, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv, ← inv_pow]
    exact mul_half_pow_le (few _) le
  rw [Law.ex_testFunction] at close
  linarith

/-- **Lemma A.2(b).** Revealing at most `N` strings of `d` bits costs at most `N * d` bits of entropy. -/
theorem reveal {ι : Type} [Fintype ι] {N d : ℕ} (h : Unguessable μ V T (k + N * d) η) (M : Ω → ι → BitString d)
    (hN : Fintype.card ι ≤ N) : Unguessable μ V (fun ω => (T ω, M ω)) k η := fun guesses few => by
  classical
  refine le_trans (μ.pr_mono fun ω hω => Finset.mem_biUnion.2 ⟨M ω, Finset.mem_univ _, hω⟩)
    (h (fun t => Finset.univ.biUnion fun m => guesses (t, m)) fun t => ?_)
  calc _ ≤ Fintype.card (ι → BitString d) * 2 ^ k := Finset.card_biUnion_le_card_mul _ _ _ fun _ _ => few _
    _ = 2 ^ (k + Fintype.card ι * d) := by simp [pow_add, ← pow_mul, mul_comm]
    _ ≤ 2 ^ (k + N * d) := Nat.pow_le_pow_right two_pos (by gcongr)

end Unguessable

/-- **Lemma A.2(b).** A message from the other party costs no entropy. -/
theorem Transcript.unguessable (h : Transcript μ X Y T) (hX : Unguessable μ X T k η) :
    Unguessable μ X (fun ω => (T ω, Y ω)) k η := fun guesses few => by
  classical
  obtain ⟨y, le⟩ := h.exists_substitute fun t x y => if x ∈ guesses (t, y) then 1 else 0
  rw [← Law.pr_eq, ← Law.pr_eq] at le
  exact le.trans (hX (fun t => guesses (t, y t)) fun _ => few _)

end TwoSource
