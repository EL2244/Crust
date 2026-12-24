import TweakableRounds.Extraction.Link

/-! # The solution, and its consistency with the history (Proposition 9.1, Steps 5 and 6) -/

noncomputable section
namespace TweakableRounds
open Finset Function Equiv Setting History

variable {τ : Setting} {o : Outcome τ} {h : History o} {t : Trail h} {P : Pattern τ} {S' : τ.SBoxes} {ω : τ.ι × ℕ → τ.State}
  {ℓ : τ.ι} {i : ℕ}

/-- The state `v i` is the next one in a decryption of query `ℓ` with the S-boxes `S'`. -/
def Outcome.Decrypts (o : Outcome τ) (S' : τ.SBoxes) (ℓ : τ.ι) (v : ℕ → τ.State) (i : ℕ) : Prop :=
  v i = (o.T i (τ.t ℓ)).symm (if i < τ.r then (S' (i + 1)).symm ∘ v (i + 1) else τ.y ℓ)

/-- A completed query has the same states in both directions. -/
theorem History.Valid.decrypts (valid : h.Valid) (allows : h.Allows S') (done : ℓ ∈ h.done) (le : i ≤ τ.r) :
    o.Decrypts S' ℓ (h.state ℓ) i := by
  rw [Outcome.Decrypts, eq_symm_apply]
  split_ifs with lt
  · rw [← allows.output_eq le (.inr done), ← allows.output_eq (i := i + 1) lt (.inr done), output_succ]
    exact funext fun a => (symm_apply_apply _ _).symm
  · obtain rfl : i = τ.r := by omega
    exact valid.joins ℓ done

namespace Trail

/-- The states of the trail and of the history solve the pattern, and wherever they are followed they use no left entry. -/
structure Fits (t : Trail h) (P : Pattern τ) : Prop where
  valid : P.Valid
  j_eq : P.j = t.j
  b_le : t.b ≤ P.c
  solution : P.Solution o.T o.S t.states
  arrives : ∀ ℓ ∈ P.J, ℓ ≠ t.j → ℓ ∈ h.done ∧ o.m ℓ ≤ P.c
  /-- Equation (9.2). -/
  avoids_left : ∀ ℓ ∈ P.J, ∀ i, P.c < i → i ≤ P.start ℓ → ¬Hits (h.left i) (t.states ℓ i)
  /-- Equation (9.3). -/
  isolated : ∀ ℓ ∈ P.Λ, ∃ i, P.start ℓ < i ∧ i ≤ τ.r ∧ h.NonColliding ℓ i ∧ ¬t.Meets ℓ i

/-- Step 5. A query with a left entry above round `c` is isolated, so we start to follow it only below that entry. -/
theorem Cut.Linked.fits {cut : t.Cut} {I : Finset ℕ} {type : PatternType} {d e : τ.ι} (linked : cut.Linked I type d e)
    (hI : I ⊆ Icc cut.c τ.r) : t.Fits (cut.pattern I type d e) := by
  let P := cut.pattern I type d e
  have one_le_c : 1 ≤ cut.c := ((o.one_le_m t.j).trans t.m_le_b).trans cut.b_le
  have valid : P.Valid :=
    ⟨one_le_c, cut.le_r, cut.partner_eq, hI, fun ℓ hℓ => mem_erase.2 ((mem_Λ.1 hℓ).imp_right (·.1)), linked.restriction⟩
  have arrives (ℓ) (hℓ : ℓ ∈ P.J) : cut.Arrives ℓ := by
    rcases Pattern.mem_J.1 hℓ with listed | rfl | ⟨adapted, rfl⟩
    exacts [Listed.arrives (Pattern.mem_J₀.1 listed), linked.e_arrives, linked.d_arrives adapted]
  have starts {ℓ} (hℓ : ℓ ∈ P.Λ) : P.start ℓ = cut.c ∨ t.Meets ℓ (P.start ℓ) :=
    (Pattern.start_cases hℓ).imp_right fun ⟨lt, le, (e : cut.partner _ = ℓ)⟩ =>
      IsPartner.meets (by simpa only [e] using cut.isPartner _ lt le) (mem_Λ.1 hℓ).1
  refine {
    valid, arrives
    j_eq := rfl
    b_le := cut.b_le
    solution := ⟨Outcome.mem_active.2 ((Nat.sub_lt one_le_c one_pos).trans_le linked.c_le_m), linked.link,
      fun i lt le => (cut.isPartner i lt le).collide⟩
    avoids_left := fun ℓ hℓ i (lt : cut.c < i) (le : i ≤ P.start ℓ) hits => ?_
    isolated := fun ℓ hℓ => ?_ }
  · have b_lt := cut.b_le.trans_lt lt
    have le_r := le.trans (valid.start_le ℓ)
    by_cases ne : ℓ = t.j
    · exact t.avoids_left i b_lt le_r (by rwa [ne, states_j] at hits)
    rw [states_of_ne ne] at hits
    have later (g) (meets : t.Meets ℓ g) : g < i := not_le.1 fun le => cut.avoids_left ℓ g i meets lt le hits
    obtain ⟨done, m_le⟩ := arrives ℓ hℓ ne
    have isolated := cut.isolated_of_hits done hits (m_le.trans_lt lt) b_lt lt.le le_r fun g meets => (later g meets).le
    exact not_lt.2 le ((starts (mem_Λ.2 ⟨ne, hℓ, isolated⟩)).elim (·.trans_lt lt) (later _))
  · obtain ⟨i, lt, le, free, later⟩ := (mem_Λ.1 hℓ).2.2
    exact ⟨i, (starts hℓ).elim (·.trans_lt lt) (later _), le, free, fun meets => (later i meets).false⟩

namespace Fits

/-- Step 6: if the trail restarts exactly in the rounds of `I`, then the states form an assignment. -/
theorem same (fits : t.Fits P) (allows : h.Allows S')
    (runs : ∀ i, P.c ≤ i → i ≤ τ.r → if i ∈ P.I then t.v i = ω (t.j, i) else o.Decrypts S' t.j t.v i) :
    P.Same t.states (P.assignment o.T (fun i => (S' i).symm) (P.pin h ω)) := by
  intro ℓ hℓ i c_le le
  induction n : τ.r - i using Nat.strong_induction_on generalizing i with | _ k ih
  have le_r := le.trans (fits.valid.start_le ℓ)
  rw [Pattern.assignment]
  by_cases restarts : P.Restarts ℓ i
  · rw [ite_eq_left restarts]
    rcases restarts with ⟨rfl, hi⟩ | pinned
    · rw [Pattern.pin, ite_eq_right fun e => fits.valid.j_notMem e.1, fits.j_eq, states_j]
      exact ((ite_eq_left hi).mp (runs i c_le le_r)).symm
    · rw [Pattern.pin, ite_eq_left pinned, states_of_ne (fits.j_eq ▸ ne_of_mem_erase (fits.valid.Λ_subset pinned.1))]
  have decrypts : o.Decrypts S' ℓ (t.states ℓ) i := by
    by_cases e : ℓ = t.j
    · rw [e, states_j]
      exact (ite_eq_right fun hi => restarts (.inl ⟨e.trans fits.j_eq.symm, hi⟩)).mp (runs i c_le le_r)
    · rw [states_of_ne e]
      exact t.valid.decrypts allows (fits.arrives ℓ hℓ e).1 le_r
  rw [ite_eq_right restarts, decrypts]
  split_ifs with lt
  · have followed : i < P.start ℓ := by
      by_cases hΛ : ℓ ∈ P.Λ
      exacts [lt_of_le_of_ne le fun e => restarts (.inr ⟨hΛ, e⟩), lt.trans_eq (ite_eq_right hΛ).symm]
    have lookup : τ.lookup (fun i => (S' i).symm) (i + 1) = (S' (i + 1)).symm := funext fun b =>
      ite_eq_right_iff.2 fun hb => (t.valid.contains_of_allows allows _ (mem_Icc.2 ⟨by omega, lt⟩) hb).symm
    rw [lookup, ih _ (by omega) (i + 1) (by omega) followed rfl]
  · rfl

/-- Step 6: the history is consistent with the constraint that this assignment induces. -/
theorem consistent (fits : t.Fits P) (allows : h.Allows S')
    (same : P.Same t.states (P.assignment o.T (fun i => (S' i).symm) (P.pin h ω))) :
    (P.constraint o.T (fun i => (S' i).symm) (P.pin h ω)).Consistent h := by
  rw [Pattern.constraint, same.outputs_eq]
  refine ⟨fun i hi => ⟨S' i, allows i hi, fun _ _ => rfl⟩, fun i _ b hb => ?_, fun ℓ (hΛ : ℓ ∈ P.Λ) done => ?_⟩
  · obtain ⟨new, ℓ, hℓ, lt, le, a, rfl⟩ := Pattern.mem_outputs.1 hb
    exact ⟨new, fun left => fits.avoids_left ℓ hℓ i lt le ⟨a, left⟩⟩
  obtain ⟨ne, hℓ⟩ := mem_erase.1 (fits.j_eq ▸ fits.valid.Λ_subset hΛ)
  obtain ⟨i, start_lt, le_r, free, misses⟩ := fits.isolated ℓ hΛ
  refine ⟨(fits.arrives ℓ hℓ ne).2.trans (fits.valid.c_le_start ℓ), by simp [Pattern.pin, hΛ], i, start_lt, le_r, free, ?_⟩
  rintro ⟨a, ha⟩
  obtain ⟨new, ℓ', hℓ', -, le, a', shared⟩ := Pattern.mem_outputs.1 ha
  by_cases e : ℓ' = t.j
  · rw [e, states_j] at shared
    have b_lt := (fits.b_le.trans (fits.valid.c_le_start ℓ)).trans_lt start_lt
    exact misses ⟨done, ne, b_lt, le_r, a, a', shared.symm, shared ▸ new⟩
  · rw [states_of_ne e] at shared
    have other : ℓ' ∈ h.done.erase ℓ := mem_erase.2 ⟨fun e => not_le.2 start_lt (e ▸ le), (fits.arrives ℓ' hℓ' e).1⟩
    exact free.2 a (shared ▸ output_mem_used other a')

theorem Λ_subset_done (fits : t.Fits P) : P.Λ ⊆ h.done := fun ℓ hΛ =>
  have ⟨ne, hℓ⟩ := mem_erase.1 (fits.valid.Λ_subset hΛ)
  (fits.arrives ℓ hℓ (fits.j_eq ▸ ne)).1

end Fits
end Trail
end TweakableRounds
