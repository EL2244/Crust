import AnyHardCode.Advice.Algorithms.StringIsomorphism
import AnyHardCode.Advice.Plan.Layer
import AnyHardCode.Advice.Plan.Parts

/-! # The plan for a group that is not solvable

This is Lemma 11.10, in the form that the descent needs. A group `H` that is not solvable has a lowest layer `N` that is not
solvable either. On the cosets of some subgroup `A` of small index, `N` has a solvable kernel `R`, and acts as a direct product
of simple groups, one for each orbit. The *labels* are elements of `N` that move few cosets, and `M` fixes these. The stabilizer
`H'` of one mark in each orbit is a proper subgroup, which generates `H` together with the conjugates of the labels.

The solver does not recognize simple groups. It tries every candidate for `A`, and checks the result. -/

noncomputable section
namespace AnyHardCode.Advice
open Classical Complexity Equiv Finset MulAction PermGroups
open scoped Pointwise

/-- Labels over a solvable group `R`, and a proper subgroup `H'` that generates `H` together with their conjugates. -/
structure IsPlan {V : Type} [Fintype V] (s : Scale V) (H R M : Subgroup (Perm V)) (Λ : Finset (Perm V))
    (H' : Subgroup (Perm V)) : Prop extends AreLabels s H R M Λ where
  solvable : Group.IsSolvable R
  below : R ≤ H'
  proper : H' < H
  supplement : H ≤ conjugates H Λ ⊔ H'

/-- If `N` acts as a product of simple groups with a solvable kernel, then any nontrivial labels and any marks make a plan. -/
theorem ActsSemisimply.isPlan {V : Type} [Fintype V] [DecidableEq V] {s : Scale V} {H N A M : Subgroup (Perm V)}
    {Λ : Finset (Perm V)} {θ : Finset (Set (Perm V))} (acts : ActsSemisimply H N A)
    (solvable : Group.IsSolvable (fixing N (cosets H A))) (labels : AreLabels s H (fixing N (cosets H A)) M Λ)
    (inside : ∀ t ∈ Λ, t ∈ N) (moves : ∃ t ∈ Λ, t ∉ fixing N (cosets H A)) (marks : OnePerOrbit N (cosets H A) θ) :
    IsPlan s H (fixing N (cosets H A)) M Λ (H ⊓ stabilizer (Perm V) θ) where
  toAreLabels := labels
  solvable := solvable
  below := le_inf labels.kernel_le marks.fixing_le_stabilizer
  proper := inf_lt_left.2 fun keeps => acts.moves ((marks.le_fixing (acts.le.trans keeps)).trans fixing_cosets_le)
  supplement := by
    obtain ⟨t, label, moves⟩ := moves
    have le : conjugates H Λ ≤ N := conjugates_le inside acts.normal
    have separately := acts.movesSeparately le le_normalizer_conjugates fun fixes => moves (fixes (subset_conjugates label))
    exact marks.le_sup_stabilizer separately (le.trans acts.le) acts.normal invariant_cosets

variable {α : Type} {e : α → Tree} {V : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
  {s : ∀ a, Scale (V a)} {H R M H' : ∀ a, Subgroup (Perm (V a))} {Λ : ∀ a, Finset (Perm (V a))}

/-- Given labels, it can be checked whether they are part of a plan. -/
theorem pdec_isPlan (hH : PTime e H) (hR : PTime e R) (hH' : PTime e H') (hΛ : PTime e Λ)
    (labels : ∀ a, AreLabels (s a) (H a) (R a) (M a) (Λ a)) : PDec e fun a => IsPlan (s a) (H a) (R a) (M a) (Λ a) (H' a) := by
  have points := hH.coeSubgroup.points
  have test : PDec e fun a =>
      Group.IsSolvable (R a) ∧ R a ≤ H' a ∧ (H' a ≤ H a ∧ ¬H a ≤ H' a) ∧ H a ≤ conjugates (H a) (Λ a) ⊔ H' a := by polytime
  refine test.congr fun a => ?_
  rw [← lt_iff_le_not_ge]
  exact ⟨fun plan => ⟨plan.solvable, plan.below, plan.proper, plan.supplement⟩,
    fun ⟨solvable, below, proper, supplement⟩ => ⟨labels a, solvable, below, proper, supplement⟩⟩

/-- The stabilizer of a set of cosets is found by string isomorphism. -/
theorem HasStringIso.ptime_stabilizer {n : α → ℕ} {Δ θ : ∀ a, Finset (Set (Perm (V a)))} (babai : HasStringIso e n)
    (hH : PTime e H) (hΔ : PTime e Δ) (hθ : PTime e θ) (invariant : ∀ a, Invariant (H a) (Δ a)) (few : ∀ a, #(Δ a) ≤ n a)
    (subset : ∀ a, θ a ⊆ Δ a) : PTime e fun a => H a ⊓ stabilizer (Perm (V a)) (θ a) := by
  refine .of_coeSubgroup <| (babai.ptime_matching .cosets hH hΔ hθ hθ invariant few).congr fun a => Set.ext fun g => ?_
  exact and_congr_right fun _ => ⟨fun keeps p _ => mem_stabilizer_finset.1 keeps p,
    fun keeps => mem_stabilizer_finset'.2 fun p mem => (keeps p (subset a mem)).2 mem⟩

/-- **Every group that is not solvable has a plan,** which can be found in quasi-polynomial time. -/
theorem exists_plan (maroti : Maroti) (babai : HasStringIso e fun a => (s a).bound 12) (hs : PTime e s) (hH : PTime e H)
    (nonsolvable : ∀ a, ¬Group.IsSolvable (H a)) :
    ∃ (R M H' : ∀ a, Subgroup (Perm (V a))) (Λ : ∀ a, Finset (Perm (V a))), PTime e R ∧ PTime e M ∧ PTime e H' ∧ PTime e Λ ∧
      ∀ a, IsPlan (s a) (H a) (R a) (M a) (Λ a) (H' a) := by
  obtain ⟨N, hN, layer⟩ := exists_layer hs hH nonsolvable
  -- We make an attempt with each candidate.
  let Candidate (a) : Type := candidates (s a) (H a)
  have candidate (p : Σ a, Candidate a) := mem_candidates.1 p.2.2
  have hA : PTime (ext e Candidate) fun p => p.2.1 := PTime.var
  have hΔ := ptime_cosets hH.weaken hA (Scale.pbound hs.weaken 12 fun p => (candidate p).relIndex_le)
  have hO := ptime_cosets hN.weaken hA <| Scale.pbound hs.weaken 12 fun p =>
    (relIndex_mono le_rfl (layer p.1).le).trans (candidate p).relIndex_le
  have invariant (p : Σ a, Candidate a) : Invariant (N p.1) (cosets (H p.1) p.2.1) := invariant_cosets.mono (layer p.1).le
  obtain ⟨B, hB, support⟩ := exists_support hs.weaken hH.weaken hO
  obtain ⟨Λ, hΛ, labels⟩ := exists_labels hs.weaken hN.weaken hΔ hB (fun p => (layer p.1).le) (fun p => (layer p.1).normal)
    (fun _ => invariant_cosets) fun p => (support p).index
  obtain ⟨θ, hθ, marks⟩ := exists_marks hN.weaken hΔ invariant
  have hR := PTime.fixing_of_invariant .cosets hN.weaken hΔ invariant
  have hM := PTime.fixing_of_subset .cosets hH.weaken hB hΔ (fun _ => invariant_cosets) fun p =>
    (support p).subset.trans (cosets_mono (layer p.1).le)
  have hH' := (babai.pull Sigma.fst ptree_ext).ptime_stabilizer hH.weaken hΔ hθ (fun _ => invariant_cosets)
    (fun p => card_cosets.trans_le (candidate p).relIndex_le) fun p => (marks p).subset
  -- One of the attempts succeeds, and we search for it.
  have succeeds (a) : ∃ A : Candidate a, IsPlan (s a) (H a) (fixing (N a) (cosets (H a) A.1)) (fixing (H a) (B ⟨a, A⟩))
      (Λ ⟨a, A⟩) (H a ⊓ stabilizer (Perm (V a)) (θ ⟨a, A⟩)) := by
    have ⟨le, normal, nontrivial, perfect, solvable⟩ := layer a
    obtain ⟨A, candidate, simple, cases⟩ := exists_actsSimply maroti (s a) le normal perfect nontrivial
    have acts : ActsSemisimply (H a) (N a) A := ⟨simple, candidate.le, le, normal, perfect⟩
    specialize solvable A candidate acts.moves
    let p : Σ a, Candidate a := ⟨a, A, mem_candidates.2 candidate⟩
    obtain ⟨labels, inside, moves⟩ := labels p
    exact ⟨p.2, acts.isPlan solvable labels inside (moves solvable ((support p).not_isSolvable acts cases)) (marks p)⟩
  obtain ⟨A, hA, plan⟩ := PDec.exists_ptime (.coeFinset (ptime_candidates hs hH))
    (by exact pdec_isPlan hH.weaken hR hH' hΛ fun p => (labels p).1) succeeds
  have chosen : PTree e fun a => ext e Candidate ⟨a, A a⟩ := PTree.self.node hA
  exact ⟨_, _, _, _, hR.pull _ chosen, hM.pull _ chosen, hH'.pull _ chosen, hΛ.pull _ chosen, plan⟩

end AnyHardCode.Advice
