import SumsOfProducts.Circuits

/-!
# Branching programs for what the players compute (Lemmas 9.1 and 9.3)

A branching program is viewed as its list of nodes: it starts with `1`, and each node is a sum of earlier nodes times
affine functions. We work with the sums of nodes, which are closed under addition and cost one more node at the very
end.

Lemma 9.1(b) is not needed, because a gate is expanded in its arguments one at a time.
-/

noncomputable section

namespace SumsOfProducts

open Submodule

variable {X ι : Type} {S T : ℕ} {f g : BoolFun X} {p p' : ℕ → BoolFun X}

/-- The sums of the nodes `p 0, …, p S`. -/
def nodeSums (p : ℕ → BoolFun X) (S : ℕ) : Space (X → 𝔽₂) := span 𝔽₂ {f | ∃ v ≤ S, p v = f}

theorem mem_nodeSums {v : ℕ} (h : v ≤ S) : p v ∈ nodeSums p S := subset_span ⟨v, h, rfl⟩

theorem nodeSums_le {V : Space (X → 𝔽₂)} (h : ∀ v ≤ S, p v ∈ V) : nodeSums p S ≤ V :=
  span_le.2 fun _ ⟨v, hv, eq⟩ => eq ▸ h v hv

/-- The functions `p v` are the nodes of a branching program. -/
structure AreNodes (p : ℕ → BoolFun X) : Prop where
  start : p 0 = 1
  step : ∀ v, p (v + 1) ∈ nodeSums p v * affine (inputBits X)

/-- The function `f` is a sum of nodes of a branching program of size `S`. -/
def IsNodeSum (S : ℕ) (f : BoolFun X) : Prop := ∃ p, AreNodes p ∧ f ∈ nodeSums p S

/-- A second program can be started from any sum `g` of the first `S` nodes. -/
theorem AreNodes.append (h : AreNodes p) (h' : AreNodes p') (hg : g ∈ nodeSums p S) :
    ∃ q, AreNodes q ∧ (∀ v, q (S + v + 1) = g * p' (v + 1)) ∧
      ∀ T, nodeSums p S ≤ nodeSums q (S + T) ∧ ∀ f ∈ nodeSums p' T, g * f ∈ nodeSums q (S + T) := by
  let q v := if v ≤ S then p v else g * p' (v - S)
  have late (v) : q (S + v + 1) = g * p' (v + 1) := (ite_eq_right (by omega)).trans (by congr 2; omega)
  have old {v v'} (hv : v ≤ S) (le : v ≤ v') : nodeSums p v ≤ nodeSums q v' := nodeSums_le fun i hi =>
    (show q i = p i from ite_eq_left (hi.trans hv)) ▸ mem_nodeSums (hi.trans le)
  have new (T) (f) (hf : f ∈ nodeSums p' T) : g * f ∈ nodeSums q (S + T) := mul_mem_of_mem_span hf <| by
    rintro _ ⟨_ | v, hv, rfl⟩
    · rw [h'.start, mul_one]; exact old le_rfl (by omega) hg
    · rw [← late]; exact mem_nodeSums (by omega)
  refine ⟨q, ⟨(ite_eq_left S.zero_le).trans h.start, fun v => ?_⟩, late, fun T => ⟨old le_rfl (by omega), new T⟩⟩
  obtain early | later := Nat.lt_or_ge v S
  · rw [show q (v + 1) = p (v + 1) from ite_eq_left early]
    exact mul_le_mul' (old early.le le_rfl) le_rfl (h.step v)
  · obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le later
    rw [late]
    refine Submodule.mul_induction_on (h'.step v) (fun a ha b hb => ?_) fun a b ha hb => ?_
    · rw [← mul_assoc]; exact mul_mem_mul (new v a ha) hb
    · rw [mul_add]; exact add_mem ha hb

theorem areNodes_pow (hf : f ∈ affine (inputBits X)) : AreNodes fun v => f ^ v :=
  ⟨pow_zero f, fun v => (pow_succ f v).symm ▸ mul_mem_mul (mem_nodeSums (p := fun v => f ^ v) le_rfl) hf⟩

/-- The nodes are the path sums for suitable labels. -/
theorem AreNodes.hasBranchingProgram (h : AreNodes p) (S : ℕ) : HasBranchingProgram S (p S) := by
  have edges (v) : ∃ a : ℕ → BoolFun X, (∀ u, a u ∈ affine (inputBits X)) ∧
      ∑ u : Fin (v + 1), p u * a u = p (v + 1) := by
    refine Submodule.mul_induction_on (h.step v) (fun g hg b hb => ?_) ?_
    · obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun 𝔽₂ (v := fun u : Fin (v + 1) => p u)).1
        (nodeSums_le (p := p) (fun u hu => subset_span (Set.mem_range.2 ⟨Fin.mk u (Nat.lt_succ_of_le hu), rfl⟩)) hg)
      exact ⟨fun u => (if hu : u < v + 1 then c ⟨u, hu⟩ else 0) • b, fun u => smul_mem _ _ hb, by
        simp only [Fin.is_lt, dite_eq_left, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]⟩
    · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      exact ⟨fun u => a u + b u, fun u => add_mem (ha u) (hb u), by simp only [mul_add, Finset.sum_add_distrib]⟩
  choose a isAffine sum using edges
  refine ⟨fun u v => a (v - 1) u, fun u v => isAffine _ _, ?_⟩
  induction S using Nat.strong_induction_on with | _ S ih =>
  obtain _ | v := S
  · rw [pathSum, h.start]
  · rw [pathSum, ← sum]
    exact Finset.sum_congr rfl fun u _ => by rw [ih u u.2]; rfl

namespace IsNodeSum

theorem hasBranchingProgram (h : IsNodeSum S f) (lt : S < T) : HasBranchingProgram T f := by
  obtain ⟨p, nodes, mem⟩ := h
  obtain ⟨q, nodes', last, -⟩ := nodes.append (areNodes_pow one_mem_affine) mem
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_lt lt
  simpa [last] using nodes'.hasBranchingProgram (S + v + 1)

theorem mono (h : IsNodeSum S f) (le : S ≤ T) : IsNodeSum T f :=
  h.imp fun _ h => ⟨h.1, nodeSums_le (fun _ hv => mem_nodeSums (hv.trans le)) h.2⟩

theorem of_affine (hf : f ∈ affine (inputBits X)) : IsNodeSum 1 f :=
  ⟨_, areNodes_pow hf, subset_span ⟨1, le_rfl, pow_one f⟩⟩

theorem const (b : 𝔽₂) : IsNodeSum S fun _ : X → 𝔽₂ => b := by
  refine ⟨_, areNodes_pow one_mem_affine, ?_⟩
  obtain rfl | rfl := bit_cases b
  exacts [zero_mem _, subset_span ⟨0, S.zero_le, pow_zero _⟩]

theorem add (hf : IsNodeSum S f) (hg : IsNodeSum T g) : IsNodeSum (S + T) (f + g) := by
  obtain ⟨p, nodes, hf⟩ := hf
  obtain ⟨p', nodes', hg⟩ := hg
  obtain ⟨q, both, -, h⟩ := nodes.append (g := 1) (S := S) nodes' (subset_span ⟨0, S.zero_le, nodes.start⟩)
  exact ⟨q, both, add_mem ((h T).1 hf) (one_mul g ▸ (h T).2 g hg)⟩

theorem mul (hf : IsNodeSum S f) (hg : IsNodeSum T g) : IsNodeSum (S + T) (f * g) := by
  obtain ⟨p, nodes, hf⟩ := hf
  obtain ⟨p', nodes', hg⟩ := hg
  obtain ⟨q, both, -, h⟩ := nodes.append nodes' hf
  exact ⟨q, both, (h T).2 g hg⟩

theorem sum {n : ℕ} {x : Fin n → BoolFun X} (h : ∀ i, IsNodeSum S (x i)) : IsNodeSum (n * S) (∑ i, x i) := by
  induction n with
  | zero => rw [Fin.sum_univ_zero]; exact const 0
  | succ n ih => rw [Fin.sum_univ_succ, Nat.succ_mul, add_comm]; exact (h 0).add (ih fun i => h i.succ)

theorem prod {n : ℕ} {x : Fin n → BoolFun X} (h : ∀ i, IsNodeSum S (x i)) : IsNodeSum (n * S) (∏ i, x i) := by
  induction n with
  | zero => rw [Fin.prod_univ_zero]; exact const 1
  | succ n ih => rw [Fin.prod_univ_succ, Nat.succ_mul, add_comm]; exact (h 0).mul (ih fun i => h i.succ)

/-- Any function of `m` bits, by expanding in the first. -/
theorem comp {m : ℕ} (φ : BoolFun (Fin m)) {x : Fin m → BoolFun X} (h : ∀ i, IsNodeSum S (x i)) :
    IsNodeSum ((2 ^ m - 1) * S) fun y => φ fun i => x i y := by
  induction m with
  | zero => simpa only [Subsingleton.elim (α := Fin 0 → 𝔽₂) _ 0] using const (φ 0)
  | succ m ih =>
    have expand (a : Fin (m + 1) → 𝔽₂) : φ a =
        φ (Fin.cons 0 (Fin.tail a)) + a 0 * (φ (Fin.cons 1 (Fin.tail a)) - φ (Fin.cons 0 (Fin.tail a))) := by
      conv_lhs => rw [← Fin.cons_self_tail a]
      obtain eq | eq := bit_cases (a 0) <;> simp [eq]
    rw [funext fun y => expand fun i => x i y]
    refine ((ih (fun a => φ (Fin.cons 0 a)) fun i => h i.succ).add
      ((h 0).mul (ih (fun a => φ (Fin.cons 1 a) - φ (Fin.cons 0 a)) fun i => h i.succ))).mono (le_of_eq ?_)
    rw [show 2 ^ (m + 1) - 1 = 2 * (2 ^ m - 1) + 1 by have := m.one_le_two_pow; omega]
    ring

end IsNodeSum

/-- Lemma 9.3(d), (e). Once the messages are fixed, a `j`-sum on a view is computed from any bits `y` that span the view
by a branching program. -/
theorem exists_program_of_mem_sums {Ω : Type} [Fintype X] {y : Ω → X → 𝔽₂} {U : Space Ω} {𝒦 : Set (Ω → 𝔽₂)}
    {j D m s : ℕ} (spans : U ≤ affine (Set.range fun i ω => y ω i)) (ω₀ : Ω) {q : Ω → 𝔽₂} (hq : q ∈ sums j D m s 𝒦 U) :
    ∃ g, IsNodeSum ((s * 2 ^ m) ^ j * ((Fintype.card X + 1) ^ D * D)) g ∧
      ∀ ω, (∀ k ∈ 𝒦, k ω = k ω₀) → q ω = g (y ω) := by
  have sum {N S : ℕ} {𝒜 : Set (Ω → 𝔽₂)} {q} (hq : q ∈ sumsOf N 𝒜)
      (h : ∀ a ∈ 𝒜, ∃ g, IsNodeSum S g ∧ ∀ ω, (∀ k ∈ 𝒦, k ω = k ω₀) → a ω = g (y ω)) :
      ∃ g, IsNodeSum (N * S) g ∧ ∀ ω, (∀ k ∈ 𝒦, k ω = k ω₀) → q ω = g (y ω) := by
    obtain ⟨n, few, a, mem, rfl⟩ := exists_terms hq
    choose g program agrees using fun i => h _ (mem i)
    exact ⟨∑ i, g i, (IsNodeSum.sum program).mono (Nat.mul_le_mul_right S few),
      fun ω same => by simp only [Finset.sum_apply, agrees _ ω same]⟩
  induction j generalizing q with
  | zero =>
    rw [pow_zero, one_mul]
    refine sum (polys_subset_sumsOf (.range le_rfl fun _ => Set.mem_univ _) (polys_le_polys le_rfl spans hq)) ?_
    rintro _ ⟨x, rfl⟩
    have factor (i) : ∃ g ∈ affine (inputBits X), ∀ ω, (x i).1 ω = g (y ω) := by
      obtain eq | ⟨k, eq⟩ := (x i).2
      exacts [⟨1, one_mem_affine, congrFun eq⟩, ⟨_, subset_affine ⟨k, rfl⟩, congrFun eq.symm⟩]
    choose g isAffine agrees using factor
    exact ⟨∏ i, g i, (IsNodeSum.prod fun i => .of_affine (isAffine i)).mono (by omega),
      fun ω _ => by simp only [Finset.prod_apply, agrees]⟩
  | succ j ih =>
    rw [pow_succ', mul_assoc, mul_assoc]
    refine sum hq fun a ⟨Γ, arguments, depends⟩ => ?_
    obtain ⟨x, mem, listed⟩ := arguments.exists_tuple zero_mem_sums
    choose g program agrees using fun i => ih (mem i)
    have all : 𝒦 ∪ Γ ⊆ Set.range (Sum.elim (Subtype.val : 𝒦 → _) x) :=
      Set.union_subset (fun k hk => ⟨.inl ⟨k, hk⟩, rfl⟩) fun _ h => (listed h).elim fun i eq => ⟨.inr i, eq⟩
    obtain ⟨φ, eq⟩ := exists_comp_of_mem_determined (determined_mono all depends)
    refine ⟨_, (IsNodeSum.comp (fun b => φ (Sum.elim (fun k => k.1 ω₀) b)) program).mono
      (Nat.mul_le_mul_right _ (Nat.sub_le _ _)), fun ω same => (eq ω).trans (congrArg φ (funext ?_))⟩
    rintro (k | i)
    exacts [same k k.2, agrees i ω same]

end SumsOfProducts
