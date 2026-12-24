import ThreeXors.PostQuantum.FixingAnswers.Counting

/-! # A table that meets infinitely many requirements

An infinite table has independent entries, and entry i is drawn from `p i`. Each requirement is decided by finitely many
entries. If the probabilities of failure have a sum below 1, then some table meets all the requirements. The paper uses
the infinite product space for this. We use finite products and compactness. -/

noncomputable section
namespace ThreeXors.PostQuantum.FixingAnswers
open Filter
variable {ι α : Type} (p : ι → Law α)

/-- The probability that the entries in S do not guarantee P. -/
def failure (S : Finset ι) (P : (ι → α) → Prop) : ℝ :=
  (Law.pi fun i : S => p i).pr fun ρ => ∃ τ : ι → α, (∀ i : S, τ i = ρ i) ∧ ¬P τ

/-- Finitely many entries of the random table guarantee P, except with probability δ. -/
def Likely (δ : ℝ) (P : (ι → α) → Prop) : Prop := ∃ S, failure p S P ≤ δ

variable {p} {δ δ' : ℝ} {P P' : (ι → α) → Prop}

/-- If P can fail only through a bad event among some distinct entries in S, then the probability of this event bounds
`failure`. -/
theorem failure_le {I : Type} [Finite I] {e : I → ι} (inj : Function.Injective e) {S : Finset ι} (mem : ∀ i, e i ∈ S)
    {bad : (I → α) → Prop} (blame : ∀ τ, ¬P τ → bad fun i => τ (e i)) :
    failure p S P ≤ (Law.pi fun i => p (e i)).pr bad := by
  have marginal :=
    Law.pi_map_comp (fun i : S => p i) (e := fun i => ⟨e i, mem i⟩) fun i j same => inj (congrArg Subtype.val same)
  refine le_trans ?_ (congrArg (Law.pr · bad) marginal).le
  refine Law.pr_mono (Law.pi fun i : S => p i) fun ρ ⟨τ, agree, fails⟩ => ?_
  exact (congrArg bad (funext fun i => agree ⟨e i, mem i⟩)).mp (blame τ fails)

namespace Likely

/-- P is likely if it fails only when an unlikely event occurs among finitely many entries. -/
theorem of_bad {I : Type} [Finite I] (e : I → ι) (inj : Function.Injective e) (bad : (I → α) → Prop)
    (blame : ∀ τ, ¬P τ → bad fun i => τ (e i)) (rare : (Law.pi fun i => p (e i)).pr bad ≤ δ) : Likely p δ P := by
  classical
  have := Fintype.ofFinite I
  exact ⟨Finset.univ.image e,
    (failure_le inj (fun i => Finset.mem_image_of_mem e (Finset.mem_univ i)) blame).trans rare⟩

/-- What always holds is likely. -/
theorem of_forall (h : ∀ τ, P τ) (nonneg : 0 ≤ δ) : Likely p δ P :=
  ⟨∅, (Law.pr_eq_zero _ fun _ ⟨τ, _, fails⟩ => fails (h τ)).trans_le nonneg⟩

theorem mono (h : Likely p δ P) (le : δ ≤ δ') (imp : ∀ τ, P τ → P' τ) : Likely p δ' P' := by
  obtain ⟨S, rare⟩ := h
  refine ⟨S, le_trans (Law.pr_mono _ ?_) (rare.trans le)⟩
  exact fun _ ⟨τ, agree, fails⟩ => ⟨τ, agree, mt (imp τ) fails⟩

/-- A condition that does not involve the table can be moved inside. -/
theorem imp {c : Prop} (h : c → Likely p δ P) (nonneg : 0 ≤ δ) : Likely p δ fun τ => c → P τ := by
  by_cases hc : c
  · exact (h hc).mono le_rfl fun _ holds _ => holds
  · exact of_forall (fun _ holds => absurd holds hc) nonneg

/-- The probabilities of failure of two requirements add up. -/
theorem and (h : Likely p δ P) (h' : Likely p δ' P') : Likely p (δ + δ') fun τ => P τ ∧ P' τ := by
  classical
  obtain ⟨S, rare⟩ := h
  obtain ⟨S', rare'⟩ := h'
  have more {T : Finset ι} (sub : T ⊆ S ∪ S') (R : (ι → α) → Prop) : failure p (S ∪ S') R ≤ failure p T R :=
    failure_le (e := fun i : T => i.1) Subtype.val_injective (fun i => sub i.2) fun τ fails => ⟨τ, fun _ => rfl, fails⟩
  refine ⟨S ∪ S', le_trans (Law.pr_le_add _ ?_)
    (add_le_add ((more Finset.subset_union_left P).trans rare) ((more Finset.subset_union_right P').trans rare'))⟩
  rintro ρ ⟨τ, agree, fails⟩
  exact (not_and_or.1 fails).imp (fun left => ⟨τ, agree, left⟩) fun right => ⟨τ, agree, right⟩

/-- The union bound. -/
theorem forall_mem {J : Type} (T : Finset J) {δ : J → ℝ} {P : J → (ι → α) → Prop} (h : ∀ j, Likely p (δ j) (P j)) :
    Likely p (∑ j ∈ T, δ j) fun τ => ∀ j ∈ T, P j τ := by
  classical
  induction T using Finset.induction_on with
  | empty => exact of_forall (by simp) (by simp)
  | insert j T new ih => exact ((h j).and ih).mono (Finset.sum_insert new).ge fun τ both => by simpa using both

/-- A union bound over at most 2^a requirements costs a bits in the exponent. -/
theorem forall_of_few {J : Type} {a z : ℕ} {P : J → (ι → α) → Prop} (few : Few J a)
    (h : ∀ j, Likely p (1 / 2 ^ (a + z)) (P j)) :
    Likely p (1 / 2 ^ z) fun τ => ∀ j, P j τ := by
  have := few.finite
  have := Fintype.ofFinite J
  have card : (Fintype.card J : ℝ) ≤ 2 ^ a := by exact_mod_cast Nat.card_eq_fintype_card.ge.trans few.card_le
  refine (forall_mem Finset.univ h).mono ?_ fun τ all j => all j (Finset.mem_univ j)
  calc ∑ _j : J, (1 / 2 ^ (a + z) : ℝ) = Fintype.card J * (1 / 2 ^ (a + z)) := by simp
    _ ≤ 2 ^ a * (1 / 2 ^ (a + z)) := by gcongr
    _ = 1 / 2 ^ z := by rw [pow_add]; field_simp

/-- What fails with probability below 1 holds for some table. -/
theorem exists_table (h : Likely p δ P) (lt : δ < 1) : ∃ τ, P τ := by
  classical
  obtain ⟨S, rare⟩ := h
  obtain ⟨ρ, -, good⟩ := Law.exists_not_of_pr_lt_one _ (rare.trans_lt lt)
  let τ (i : ι) : α := if hi : i ∈ S then ρ ⟨i, hi⟩ else Classical.choice (p i).nonempty
  exact ⟨τ, not_not.1 fun fails => good ⟨τ, fun i => dite_eq_left i.2, fails⟩⟩

end Likely

/-- **Compactness.** Given a sequence of tables, some table agrees on each finite set `S s` with a late member of it. -/
theorem exists_cluster_point [Finite α] (S : ℕ → Finset ι) (τ : ℕ → ι → α) :
    ∃ σ : ι → α, ∀ s, ∃ N, s < N ∧ ∀ i ∈ S s, σ i = τ N i := by
  -- Each entry has a limit along an ultrafilter.
  have limit (i : ι) : ∃ a, ∀ᶠ N in hyperfilter ℕ, a = τ N i :=
    Ultrafilter.eventually_exists_iff.1 (.of_forall fun N => ⟨τ N i, rfl⟩)
  choose σ limit using limit
  exact ⟨σ, fun s => (((eventually_gt_atTop s).filter_mono Nat.hyperfilter_le_atTop).and
    ((S s).eventually_all.2 fun i _ => limit i)).exists⟩

/-- If requirement s fails with probability at most 2^-(s + 1), then one table meets them all. -/
theorem exists_forall_of_likely [Finite α] {P : ℕ → (ι → α) → Prop} (h : ∀ s, Likely p (1 / 2 ^ (s + 1)) (P s)) :
    ∃ τ, ∀ s, P s τ := by
  choose S rare using h
  -- Strengthen requirement s so that it depends only on the entries in `S s`.
  let Sure (s : ℕ) (τ : ι → α) : Prop := ∀ σ : ι → α, (∀ i ∈ S s, σ i = τ i) → P s σ
  have likely (s : ℕ) : Likely p (1 / 2 ^ (s + 1)) (Sure s) := by
    refine ⟨S s, le_trans (Law.pr_mono _ fun ρ ⟨τ, agree, unsure⟩ => ?_) (rare s)⟩
    exact not_not.1 fun good => unsure fun σ same => not_not.1 fun fails =>
      good ⟨σ, fun i => (same i i.2).trans (agree i), fails⟩
  -- By the union bound, some table τ N meets the first N requirements.
  have geometric (N : ℕ) : ∑ s ∈ Finset.range N, (1 / 2 ^ (s + 1) : ℝ) = 1 - 1 / 2 ^ N := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih]; ring
  choose τ sure using fun N =>
    (Likely.forall_mem (Finset.range N) likely).exists_table ((geometric N).trans_lt (sub_lt_self 1 (by positivity)))
  -- A cluster point of these tables meets them all.
  obtain ⟨σ, cluster⟩ := exists_cluster_point S τ
  refine ⟨σ, fun s => ?_⟩
  obtain ⟨N, late, agree⟩ := cluster s
  exact sure N s (Finset.mem_range.2 late) σ agree

end ThreeXors.PostQuantum.FixingAnswers
