import Superquadratic.Resampling
import Superquadratic.Messages.Outcomes
/-!
# Replacing a message by longer ones that depend on fewer indices

This is the case d ≥ 1 of Lemma 12.1. A message M may be replaced by any value that fits, that is, occurs in a good
outcome with the same entries and the same other messages. A value that fits for a small sample of the indices that M's
sender does not see will fit for nearly all of them. To find one, it is enough to know the entries and the other messages
at the sample, and these lists depend on fewer indices.
-/
namespace Superquadratic
variable {ι G : Type} {A : Set (Outcome ι G)} {h : ℕ}

/-- The outcome ω^x, whose indices outside J are replaced by those of x. -/
def redraw (J : Finset (Fin 7)) (ω : Outcome ι G) (x : Fin 7 → ι) : Outcome ι G := (ω.1, J.piecewise ω.2 x)

theorem redraw_redraw (J : Finset (Fin 7)) (ω : Outcome ι G) (x x' : Fin 7 → ι) :
    redraw J (redraw J ω x) x' = redraw J ω x' :=
  Prod.ext rfl (J.piecewise_idem_left ω.2 x x')

theorem Message.send_redraw (M : Message ι G) {J : Finset (Fin 7)} (sub : M.sees ⊆ J) (ω : Outcome ι G)
    (x : Fin 7 → ι) : M.send (redraw J ω x) = M.send ω :=
  M.dependsOn ω.1 fun _ ht => J.piecewise_eq_of_mem _ _ (sub ht)

/-- The list of the entries at the sampled indices. -/
def Message.sampledEntries (sample : Fin h → Fin 7 → ι) : Message ι G where
  sees := ∅
  send ω k := selectedEntries (ω.1, sample k)
  dependsOn _ _ _ _ := rfl

/-- The list of the values of M when the indices outside J are taken from the sample. -/
def Message.sampled (J : Finset (Fin 7)) (sample : Fin h → Fin 7 → ι) (M : Message ι G) : Message ι G where
  sees := J ∩ M.sees
  send ω k := M.send (redraw J ω (sample k))
  dependsOn V i i' same := funext fun k => M.dependsOn V fun t ht =>
    ite_congr rfl (fun hJ => same t (Finset.mem_inter.2 ⟨hJ, ht⟩)) fun _ => rfl

/-- Two outcomes have the same selected entries and the same values of the messages in 𝓜. -/
structure Similar (𝓜 : Set (Message ι G)) (ω ω' : Outcome ι G) : Prop where
  entries : selectedEntries ω = selectedEntries ω'
  messages : ∀ M ∈ 𝓜, M.send ω = M.send ω'

/-- The value y of the message M occurs in a good outcome that is similar to ω. -/
def Message.Fits (M : Message ι G) (𝓜 : Set (Message ι G)) (A : Set (Outcome ι G)) (y : M.Value) (ω : Outcome ι G) :
    Prop :=
  ∃ ω' ∈ A, Similar 𝓜 ω' ω ∧ M.send ω' = y

theorem Message.Fits.of_similar {M : Message ι G} {𝓜 : Set (Message ι G)} {y : M.Value} {ω ω' : Outcome ι G}
    (fits : M.Fits 𝓜 A y ω) (similar : Similar 𝓜 ω ω') : M.Fits 𝓜 A y ω' :=
  let ⟨ω₀, good, h, value⟩ := fits
  ⟨ω₀, good, ⟨h.entries.trans similar.entries, fun M hM => (h.messages M hM).trans (similar.messages M hM)⟩, value⟩

/-- On average, the frequency of an event in a sample is its probability. -/
private theorem ex_frequency (K : Type) [Finite K] [Nonempty K] {α : Type} [Finite α] [Nonempty α] (E : α → Prop) :
    ((unif (K → α)).ex fun x => (unif K).pr fun k => E (x k)) = (unif α).pr E :=
  calc _ = (unif K).ex fun k => (unif (K → α)).pr fun x => E (x k) := Law.ex_comm _ _ _
    _ = (unif α).pr E := by simp only [unif_fun, Law.pr_pi_apply (fun _ : K => unif α), Law.ex_const]

variable [Finite G] [Nonempty G]

/-- **Step 1: a substitute for M.** The value that fits at the most members of a suitable sample nearly always fits. It
depends on the outcome only through which values fit at which members of the sample. -/
theorem Message.exists_substitute [Finite ι] [Nonempty ι] (M : Message ι G) (𝓜 : Set (Message ι G))
    (A : Set (Outcome ι G)) {ℓ D : ℕ} (short : HasBits M.send ℓ) (pos : 0 < D) (many : D ^ 3 * (ℓ + 1) ≤ h) :
    ∃ (sample : Fin h → Fin 7 → ι) (best : (M.Value → Fin h → Prop) → M.Value),
      ((unif (Outcome ι G)).pr fun ω => ¬M.Fits 𝓜 A (best fun y k => M.Fits 𝓜 A y (redraw M.sees ω (sample k))) ω) ≤
        (unif (Outcome ι G)).pr (· ∉ A) + 2 / D := by
  have : Nonempty (Fin h) := ⟨⟨0, lt_of_lt_of_le (by positivity) many⟩⟩
  obtain ⟨values, card, mem⟩ := short
  choose best best_mem best_le using fun fits : M.Value → Fin h → Prop =>
    values.exists_min_image (fun y => (unif (Fin h)).pr fun k => ¬fits y k) ⟨_, mem (Classical.arbitrary _)⟩
  let substitute (sample : Fin h → Fin 7 → ι) ω := best fun y k => M.Fits 𝓜 A y (redraw M.sees ω (sample k))
  -- The substitute fits at least as often as the true value, which fits every good outcome.
  have fixed (ω : Outcome ι G) : ((unif (Fin h → Fin 7 → ι)).ex fun sample =>
      (unif (Fin 7 → ι)).pr fun x => ¬M.Fits 𝓜 A (substitute sample ω) (redraw M.sees ω x)) ≤
        ((unif (Fin 7 → ι)).pr fun x => redraw M.sees ω x ∉ A) + 2 / D := by
    refine (sampling_bound (fun y x => ¬M.Fits 𝓜 A y (redraw M.sees ω x)) (y := (substitute · ω))
      ⟨values, card, fun _ => best_mem _⟩ pos (by rwa [Fintype.card_fin])).trans (add_le_add ?_ le_rfl)
    rw [← ex_frequency (Fin h)]
    refine Law.ex_mono _ fun sample => le_trans (best_le (fun y k => M.Fits 𝓜 A y (redraw M.sees ω (sample k))) _ (mem ω)) ?_
    exact Law.pr_mono _ fun k misfit good => misfit ⟨_, good, ⟨rfl, fun _ _ => rfl⟩, M.send_redraw le_rfl ω _⟩
  have uniform (E : Outcome ι G → Prop) :
      ((unif (Outcome ι G)).ex fun ω => (unif (Fin 7 → ι)).pr fun x => E (redraw M.sees ω x)) = (unif _).pr E := by
    classical
    simp only [Law.pr_eq, ex_unif_pair]
    exact Law.ex_congr _ fun V => ex_piecewise M.sees fun i => if E (V, i) then 1 else 0
  have average := (unif (Outcome ι G)).ex_mono fixed
  rw [Law.ex_add, Law.ex_const, uniform (· ∉ A), Law.ex_comm] at average
  obtain ⟨sample, le⟩ := Law.exists_le_ex (unif (Fin h → Fin 7 → ι)) fun sample => (unif (Outcome ι G)).ex fun ω =>
    (unif (Fin 7 → ι)).pr fun x => ¬M.Fits 𝓜 A (substitute sample ω) (redraw M.sees ω x)
  refine ⟨sample, best, ?_⟩
  rw [← uniform]
  simp only [redraw_redraw]
  exact le.trans average

/-- **Step 3: restoring M.** Suppose that the other messages and the lists of Step 2 are determined on a set of outcomes
which the substitute fits. Then the substitute is determined there too, and each of these outcomes can be exchanged for a
similar good one in which M really has that value. -/
theorem Determinable.restore {M : Message ι G} {𝓜 𝓜' : Set (Message ι G)} {sample : Fin h → Fin 7 → ι}
    {best : (M.Value → Fin h → Prop) → M.Value}
    (simpler : Determinable 𝓜' {ω | M.Fits 𝓜 A (best fun y k => M.Fits 𝓜 A y (redraw M.sees ω (sample k))) ω})
    (others : 𝓜 ⊆ 𝓜') (entries : .sampledEntries sample ∈ 𝓜')
    (lists : ∀ M₁ ∈ 𝓜, ¬M₁.sees ⊆ M.sees → M₁.sampled M.sees sample ∈ 𝓜') : Determinable (insert M 𝓜) A := by
  obtain ⟨B, fits, most, determined⟩ := simpler
  have similar_samples (ω) (hω : ω ∈ B) (ω') (hω' : ω' ∈ B)
      (same : ∀ t ∈ M.sees, selectedEntries ω t = selectedEntries ω' t) (k : Fin h) :
      Similar 𝓜 (redraw M.sees ω (sample k)) (redraw M.sees ω' (sample k)) := by
    have equal (M') (mem : M' ∈ 𝓜') (sub : M'.sees ⊆ M.sees) : M'.send ω = M'.send ω' :=
      determined M' mem ω hω ω' hω' fun t ht => same t (sub ht)
    refine ⟨funext fun t => ?_, fun M₁ mem => ?_⟩
    · simp only [selectedEntries, redraw, Finset.piecewise]
      split
      · exact same t ‹_›
      · exact congrFun₂ (equal _ entries (Finset.empty_subset _)) k t
    · by_cases sub : M₁.sees ⊆ M.sees
      · rw [M₁.send_redraw sub, M₁.send_redraw sub, equal M₁ (others mem) sub]
      · exact congrFun (equal _ (lists M₁ mem sub) Finset.inter_subset_left) k
  choose real good similar value using fun ω : B => fits ω.2
  refine ⟨Set.range real, Set.range_subset_iff.2 good, le_trans (Law.pr_mono _ fun v => mt ?_) most, ?_⟩
  · rintro ⟨ω, hω, rfl⟩
    exact ⟨_, ⟨⟨ω, hω⟩, rfl⟩, (similar _).entries⟩
  rintro M₁ mem _ ⟨ω, rfl⟩ _ ⟨ω', rfl⟩ same
  rw [(similar ω).entries, (similar ω').entries] at same
  rcases mem with rfl | mem
  · rw [value, value]
    exact congrArg best <| funext₂ fun y k => propext
      ⟨(·.of_similar (similar_samples _ ω.2 _ ω'.2 same k)),
        (·.of_similar (similar_samples _ ω'.2 _ ω.2 (fun t ht => (same t ht).symm) k))⟩
  · rw [(similar ω).messages M₁ mem, (similar ω').messages M₁ mem]
    exact determined M₁ (others mem) _ ω.2 _ ω'.2 same

end Superquadratic
