import ThreeXors.AnyPredicate.DistinctPositions.ProjectingOneSample
import ThreeXors.AnyPredicate.DistinctPositions.SimulatingSamples
import ThreeXors.AnyPredicate.ToParities.KeyFromListDecoder

/-! # A list that contains the whole key

If the samples simulate noisy parities on each block of the key, then a circuit that finds keys of noisy parities gives
a list containing the whole key, except with small probability (`list_from_simulated_parities`). For each block, the
list tries every candidate for a balanced set, and both the recovered block and its complement.

The main theorem does not need this file. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace DistinctPositions
open Pke KeySearch Finset Classical NoisyPredicate
open AnyPredicate (Hyperedge)

/-- Suppose that, once a balanced set is known in every block, the samples simulate noisy parities on each block. Then a
circuit that finds the key of these parities gives a list decoder for the whole key. Each of the 2^k blocks adds three
errors: δ' that it has no balanced set, δ for the simulation, and ε that the circuit fails. -/
theorem list_from_simulated_parities {u w k K M M' s s' j : ℕ} [Nonempty (DistinctTuple u k)] {T N J : Type} [Finite T]
    [Nonempty T] [Finite N] [Nonempty N] [Fintype J] {P : V k → T → F2} {ν : N → F2} (φ : V u ≃ V k × V w)
    (H : J → V w → Prop) {δ δ' ε : ℝ} (δ0 : 0 ≤ δ) (hH : ∀ i, 1 / 2 ^ j ≤ (unif (V w)).pr (H i))
    (bad : ((unif (Key w)).pr fun x => ¬∃ i, BalancedOn (H i) x) ≤ δ')
    (S : ∀ p : (V k → J) × V k,
      Sim (fun x : {x : Key u // ∀ γ, BalancedOn (H (p.1 γ)) (blockOfKey φ x γ)} => distinctSample P x.1)
        (fun x => noisyParitySample (K := K) ν (blockOfKey φ x.1 p.2)) (Fin M) (Fin M') s' δ)
    (nf : ¬KeyHardToFind (par K ν) w M' s (1 - ε)) :
    ListsDistinct P u M ((V k → J) × (V k → F2))
      (Fintype.card ((V k → J) × (V k → F2)) * (2 ^ u * 1) + Fintype.card ((V k → J) × V k) * (s + s')) (k + j + 1)
      (2 ^ k * (δ' + δ + ε)) := by
  -- Let A find the key of the noisy parities, and let F be the simulators.
  obtain ⟨A, nf⟩ := not_forall.1 nf
  obtain ⟨hA, nf⟩ := Classical.not_imp.1 nf
  choose C f n F hF ok using S
  haveI := f
  haveI := n
  let un : (Fin M' → Hyperedge w K × F2) → View w K M' := fun p => (fun i => (p i).1, fun i => (p i).2)
  have pun : IsProj fun p : Fin M' → Hyperedge w K × F2 => ((fun i => (p i).1, fun i => (p i).2) : View w K M') := by
    fun_prop
  -- A candidate is given by a guess of a balanced set and of one bit for each block. It is A's answer on each block,
  -- plus that bit.
  refine ⟨∀ p, C p, inferInstance, inferInstance,
    fun c z l v => A (un (F (l.1, (φ v).1) (c _) fun i => (z.1 i, z.2 i))) (φ v).2 + l.2 (φ v).1, fun c => ?_, ?_⟩
  -- The list takes one run of F and A for each block and each guess of the sets.
  · have a := HasCirc.pi_const (α := View u k M) (δ := fun _ : (V k → J) × V k => Key w)
        (f := fun z p => A (un (F p (c p) fun i => (z.1 i, z.2 i)))) fun p =>
      hA.comp (pun.comp_circ ((hF p (c p)).comp_proj (f := fun (z : View u k M) i => (z.1 i, z.2 i)) (by fun_prop)))
    have b := HasCirc.pi_const (α := (V k → J) × V k → Key w) (δ := fun _ : (V k → J) × (V k → F2) => Key u)
      (f := fun y l v => y (l.1, (φ v).1) (φ v).2 + l.2 (φ v).1) fun l =>
      HasCirc.pi_const (α := (V k → J) × V k → Key w) (δ := fun _ : V u => F2)
        (f := fun y v => y (l.1, (φ v).1) (φ v).2 + l.2 (φ v).1) fun v =>
        have p : IsProj fun y : (V k → J) × V k → Key w => y (l.1, (φ v).1) (φ v).2 := by fun_prop
        IsProj.op (fun a _ => a + l.2 (φ v).1) p p
    have cu : Fintype.card (V u) = 2 ^ u := by simp
    rw [cu] at b
    exact b.comp a
  -- The cost of a block bounds the probability that it is not recovered. Its mean is at most δ' + δ + ε.
  · let fail : Key w → ℝ :=
      fun x => (unif (Fin M' → Hyperedge w K × N)).pr fun ω => ¬Found (par K ν) (A (view (par K ν) x ω)) x
    let cost : Key w → ℝ := fun x => (if ¬∃ i, BalancedOn (H i) x then 1 else 0) + δ + fail x
    have f0 (x : Key w) : 0 ≤ fail x := Law.pr_nonneg _ _
    have c0 (x : Key w) : 0 ≤ cost x := add_nonneg (add_nonneg (by split <;> norm_num) δ0) (f0 x)
    have av : (unif (Key w)).ex cost ≤ δ' + δ + ε := by
      have t := pt_swap fun ω : (Fin M' → Hyperedge w K × N) × Key w =>
        ¬Found (par K ν) (A (view (par K ν) ω.2 ω.1)) ω.2
      rw [Law.pr_not] at t
      replace t : _ = (unif (Key w)).ex fail := t
      rw [Law.ex_add, Law.ex_add, Law.ex_const, ← Law.pr_eq, ← t]
      have := not_le.1 nf
      linarith
    -- Each block of a uniform key is uniform, so it is enough to fail with probability at most the total cost.
    have av' : ((unif (Key u)).ex fun x => ∑ β : V k, cost (blockOfKey φ x β)) ≤ 2 ^ k * (δ' + δ + ε) := by
      have ck : Fintype.card (V k) = 2 ^ k := by simp
      rw [Law.ex_sum]
      refine (sum_le_sum (g := fun _ => δ' + δ + ε) fun β _ => le_trans (le_of_eq ?_) av).trans (le_of_eq ?_)
      · exact congrArg (fun μ : Law (Key w) => μ.ex cost)
          (law_restrict (Ω := F2) (e := fun v : V w => φ.symm (β, v)) fun a b e =>
            congrArg Prod.snd (φ.symm.injective e))
      · rw [sum_const, card_univ, ck, nsmul_eq_mul]; push_cast; rfl
    rw [pr_unif_prod]
    refine le_trans ?_ (Law.ex_mono (φ := fun x => 1 - ∑ β : V k, cost (blockOfKey φ x β)) _ fun x => ?_)
    · rw [Law.ex_sub, Law.ex_const]; linarith
    by_cases g : ∀ β, ∃ i, BalancedOn (H i) (blockOfKey φ x β)
    -- If every block has a balanced set, then both bit values are frequent in the key.
    · choose h hb using g
      have dn := fi_dens (j := k + j) (by
        rw [pr_position_in_block, pow_add, ← one_div_mul_one_div]
        exact mul_le_mul_of_nonneg_left (hH _) (by positivity)) (balancedOn_of_blockOfKey (hb 0))
      -- With the right guess h of the sets, A misses block β with probability at most its cost.
      have each (β : V k) : ((unif ((∀ p, C p) × (Fin M → DistinctTuple u k × T))).pr fun ω =>
          ¬Found (par K ν) (A (un (F (h, β) (ω.1 _) fun i => distinctSample P x (ω.2 i)))) (blockOfKey φ x β)) ≤
              cost (blockOfKey φ x β) := by
        have q := (abs_le.1 (ok (h, β) ⟨x, hb⟩ fun z => ¬Found (par K ν) (A (un z)) (blockOfKey φ x β))).2
        rw [← law_prod fun ω : C (h, β) × (Fin M → DistinctTuple u k × T) =>
          F (h, β) ω.1 fun i => distinctSample P x (ω.2 i), pr_law, pr_law,
          ← SampleTests.so_pair (law_apply (K := C) (h, β)) (law_id (Ω := Fin M → DistinctTuple u k × T)), pr_law] at q
        replace q : _ - fail (blockOfKey φ x β) ≤ δ := q
        refine (sub_le_iff_le_add.1 q).trans (add_le_add (le_add_of_nonneg_left ?_) le_rfl)
        split <;> norm_num
      have un' := (Law.pr_exists_le _ _).trans (sum_le_sum fun β _ => each β)
      refine le_trans (sub_le_sub_left un' 1) ?_
      rw [← Law.pr_not]
      refine Law.pr_mono _ fun ω q => ⟨dn, ?_⟩
      -- If it misses no block, then some choice of the bits gives the key.
      have r (β : V k) : ∃ c : F2, ∀ v, A (un (F (h, β) (ω.1 _) fun i => distinctSample P x (ω.2 i))) v + c =
          blockOfKey φ x β v := by
        rcases not_not.1 fun c => q ⟨β, c⟩ with e | ⟨-, e⟩
        · exact ⟨0, fun v => (add_zero _).trans (congrFun e v)⟩
        · exact ⟨1, fun v => (congrArg (· + 1) (congrFun e v)).trans ((show ∀ a : F2, a + 1 + 1 = a by decide) _)⟩
      choose fl r using r
      exact ⟨(h, fl), funext fun v => (r (φ v).1 (φ v).2).trans (congrArg x (φ.symm_apply_apply v))⟩
    -- If some block has no balanced set, then the total cost is at least 1.
    · obtain ⟨β, g⟩ := not_forall.1 g
      have a := single_le_sum (f := fun β => cost (blockOfKey φ x β)) (fun β _ => c0 _) (mem_univ β)
      have b : 1 + δ + fail (blockOfKey φ x β) = cost (blockOfKey φ x β) :=
        congrArg (· + δ + fail (blockOfKey φ x β)) (ite_eq_left g).symm
      have c := f0 (blockOfKey φ x β)
      exact le_trans (by linarith) (Law.pr_nonneg _ _)

end DistinctPositions
