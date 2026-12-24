import AnyHardCode.Advice.Groups.Basic
import AnyHardCode.Advice.Groups.LocalActions
import AnyHardCode.Advice.Groups.Primitive

/-! # A normal series that is cut out by small actions and giants

By Maróti's theorem, a nontrivial subgroup of `M` moves a point in one of the small actions or giants of `M`. So if we pass from
a normal subgroup to its kernel on all of them, again and again, we reach the trivial group. This series takes the place of the
paper's structure forest. -/

noncomputable section
namespace AnyHardCode.Advice
open Complexity Equiv Finset PermGroups
open scoped Pointwise

section
variable {V : Type} [Fintype V] [DecidableEq V] {s : Scale V} {M N : Subgroup (Perm V)} {T : Finset (LocalAction s M)}

open Classical in
/-- The kernel of `N` on those of the actions `T` in which all of `N` takes part. -/
def kernelOn (N : Subgroup (Perm V)) (T : Finset (LocalAction s M)) : Subgroup (Perm V) :=
  fixing N ({a ∈ T | N ≤ a.group}.biUnion fun a => a.points)

open Classical in
theorem invariant_points : Invariant N ({a ∈ T | N ≤ a.group}.biUnion fun a => a.points) := by
  simp only [Invariant, mem_biUnion, mem_filter]
  exact fun g mem p ⟨a, acts, point⟩ => ⟨a, acts, a.invariant g (acts.2 mem) p point⟩

theorem mem_kernelOn {g : Perm V} : g ∈ kernelOn N T ↔ g ∈ N ∧ ∀ a ∈ T, N ≤ a.group → ∀ p ∈ a.points, g • p = p := by
  simp only [kernelOn, mem_fixing, mem_biUnion, mem_filter]
  grind

/-- The kernel of a normal subgroup on all the actions is again normal. -/
theorem normal_kernelOn (normal : M ≤ .normalizer N) : M ≤ .normalizer (kernelOn N (univ : Finset (LocalAction s M))) := by
  simp only [Subgroup.le_normalizer_iff, mem_kernelOn, mem_univ, true_imp_iff] at normal ⊢
  refine fun m mem g ⟨inside, fixes⟩ => ⟨normal m mem g inside, fun a le p point => ?_⟩
  have acts : N ≤ MulAut.conj m⁻¹ • a.group := fun n hn => ⟨_, le (normal m mem n hn), by simp [mul_assoc]⟩
  rw [mul_smul, mul_smul, fixes (a.conj (M.inv_mem mem)) acts _ (smul_mem_smul_finset point), smul_inv_smul]

/-- It is smaller, unless there is nothing left. -/
theorem kernelOn_lt (maroti : Maroti) (le : N ≤ M) (nontrivial : N ≠ ⊥) : kernelOn N (univ : Finset (LocalAction s M)) < N := by
  obtain ⟨L, A, isLocal, between, below, acts, moves, kind⟩ := exists_small_or_giant maroti s le nontrivial
  let a : LocalAction s M := ⟨L, cosets L A, isLocal.mono between below,
    ⟨A, isLocal, A, self_mem_cosets, Finset.ext fun _ => mem_orb.trans mem_cosets.symm⟩, kind⟩
  exact lt_of_le_not_ge fixing_le fun all => moves fun g mem =>
    fixing_cosets_le (mem_fixing.2 ⟨mem, (mem_kernelOn.1 (all mem)).2 a (mem_univ a) acts⟩)

/-- The terms of the series. -/
def series (s : Scale V) (M : Subgroup (Perm V)) : ℕ → Subgroup (Perm V)
  | 0 => M
  | k + 1 => kernelOn (series s M k) (univ : Finset (LocalAction s M))

theorem series_le : ∀ k, series s M k ≤ M
  | 0 => le_rfl
  | k + 1 => fixing_le.trans (series_le k)

theorem normal_series : ∀ k, M ≤ .normalizer (series s M k)
  | 0 => Subgroup.le_normalizer
  | k + 1 => normal_kernelOn (normal_series k)

/-- Each step at least halves the order. -/
theorem series_eq_bot (maroti : Maroti) : series s M (Fintype.card V ^ 2) = ⊥ := by
  have halves (k : ℕ) (nontrivial : series s M k ≠ ⊥) : k + Nat.log 2 (Nat.card (series s M k)) ≤ Fintype.card V ^ 2 := by
    induction k with
    | zero => simpa using log_card_le (series s M 0)
    | succ k ih =>
      have before : series s M k ≠ ⊥ := ne_bot_of_le_ne_bot nontrivial fixing_le
      have smaller : series s M (k + 1) < series s M k := kernelOn_lt maroti (series_le k) before
      linarith [ih before, log_card_lt smaller]
  by_contra nontrivial
  linarith [halves _ nontrivial, (log_card_lt (bot_lt_iff_ne_bot.2 nontrivial)).pos]

end

variable {α : Type} {e : α → Tree} {V : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
  {s : ∀ a, Scale (V a)} {M N : ∀ a, Subgroup (Perm (V a))}

@[ptime] theorem ptime_kernelOn {T : ∀ a, Finset (LocalAction (s a) (M a))} (hN : PTime e N) (hT : PTime e T) :
    PTime e fun a => kernelOn (N a) (T a) :=
  .fixing_of_invariant .cosets hN (by polytime) fun _ => invariant_points

@[ptime] theorem ptime_series {k : α → ℕ} (hs : PTime e s) (hM : PTime e M) (hk : PTime e k) :
    PTime e fun a => series (s a) (M a) (k a) :=
  .recurrence (σ := fun a => series (s a) (M a)) (f := fun a _ N => kernelOn N (univ : Finset (LocalAction (s a) (M a))))
    (.subgroups hM.coeSubgroup.points) (fun _ _ _ => rfl) hk hM (by polytime)

end AnyHardCode.Advice
