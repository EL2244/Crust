import ReversibleCircuits.Gates
import Shared.Probability.Fourier.Cube
/-!
# The slow biases

A bit does not change until a gate touches its wire, and then it becomes uniform. So the bias of one bit of the first string
fades at exactly the rate at which that wire is touched, which gives the upper bounds on the gaps. And since all gates are even,
with `2ⁿ - 1` strings or more there is a bias that does not fade at all.
-/
noncomputable section
namespace ReversibleCircuits
open Equiv Function Finset Matrix

variable {n t : ℕ} {μ : RandomPerm n} {u : Fin n} {q : ℝ}

theorem card_str (n : ℕ) : Fintype.card (Str n) = 2 ^ n := by simp

theorem exists_distinct (h : t ≤ 2 ^ n) : ∃ x : Tuple n t, Injective x :=
  let ⟨x⟩ := Embedding.nonempty_of_card_le (α := Fin t) (β := Str n) (by rwa [card_str, Fintype.card_fin])
  ⟨x, x.injective⟩

/-- The NOT gate on the wire `u`. -/
def notGate (u : Fin n) : Perm (Str n) := .addRight (Pi.single u 1)

theorem notGate_apply (u : Fin n) (x : Str n) : notGate u x = x + Pi.single u 1 := rfl

theorem notGate_mem {S : Finset (Fin n)} (h : u ∈ S) : notGate u ∈ actingOn S :=
  ⟨fun x v hv => by simp [notGate_apply, (ne_of_mem_of_not_mem h hv).symm], fun x d _ => add_right_comm ..⟩

/-- Some bias loses exactly the fraction `q` of itself at each step. -/
def HasSlowBias (μ : RandomPerm n) (t : ℕ) (q : ℝ) : Prop := ∃ f, IsBias f ∧ f ≠ 0 ∧ transition μ t *ᵥ f = (1 - q) • f

theorem HasSlowBias.spectralGap_le : HasSlowBias μ t q → spectralGap μ t ≤ q :=
  fun ⟨_, hf, nonzero, eigen⟩ => hf.spectralGap_le nonzero eigen

open Classical in
/-- The paper's `χ`: the sign of the bit `u` of the first string, on tuples of distinct strings. -/
def signAt (pos : 0 < t) (u : Fin n) (x : Tuple n t) : ℝ := if Injective x then bitSign (x ⟨0, pos⟩ u) else 0

theorem signAt_notGate (pos : 0 < t) (u : Fin n) (x : Tuple n t) : signAt pos u (notGate u • x) = -signAt pos u x := by
  simp only [signAt, injective_smul_iff]
  split_ifs <;> simp [notGate_apply, bitSign_add]

theorem isBias_signAt (pos : 0 < t) (u : Fin n) : IsBias (signAt pos u) := by
  refine ⟨fun x hx => ite_eq_right hx, ?_⟩
  have := sum_smul_tuple (notGate u) (signAt pos u)
  simp only [signAt_notGate, sum_neg_distrib] at this
  linarith

theorem signAt_ne_zero (pos : 0 < t) (ht : t ≤ 2 ^ n) (u : Fin n) : signAt pos u ≠ 0 := fun zero => by
  obtain ⟨x, hx⟩ := exists_distinct ht
  exact bitSign_ne_zero _ ((ite_eq_left hx).symm.trans (congrFun zero x))

/-- Let each group of a walk either touch the wire `u`, and contain its NOT gate, or leave that bit alone. Then the sign `χ` of
that bit in the first string fades at the rate at which the wire is touched. -/
theorem hasSlowBias_of_touches {ι : Type} (ν : Law ι) {X : ι → Subgroup (Perm (Str n))} (pos : 0 < t) (ht : t ≤ 2 ^ n)
    (u : Fin n) (touches : ι → Prop) (flips : ∀ i, touches i → notGate u ∈ X i)
    (keeps : ∀ i, ¬touches i → ∀ π ∈ X i, ∀ x, π x u = x u) : HasSlowBias (groupWalk ν X) t (ν.pr touches) := by
  classical
  let χ := signAt pos u
  have odd (x) : χ (notGate u • x) = -χ x := signAt_notGate pos u x
  refine ⟨χ, isBias_signAt pos u, signAt_ne_zero pos ht u, funext fun x => ?_⟩
  have each (i) : (average (X i) t *ᵥ χ) x = if touches i then 0 else χ x := by
    split_ifs with h
    · have := ex_unif_comp (law_mul_left (⟨_, flips i h⟩ : X i)) fun π => χ (π.1 • x)
      simp only [Subgroup.coe_mul, mul_smul, odd, Law.ex_neg] at this
      rw [average_mulVec, uniformIn, ex_law]
      linarith
    · refine congrFun (average_eq_self_iff.2 fun π hπ => mem_symmetries.2 fun y => ?_) x
      simp only [χ, signAt, injective_smul_iff]
      simp [keeps i h π hπ]
  calc (transition (groupWalk ν X) t *ᵥ χ) x = ν.ex fun i => (average (X i) t *ᵥ χ) x := transition_groupWalk ..
    _ = _ := by simp [each, Law.ex_ite]

/-! ## How often a wire is touched -/

/-- Each wire of a uniform triple is uniform. -/
theorem pr_wire_eq [Nonempty (Triple n)] (k : Fin 3) (u : Fin n) : (unif (Triple n)).pr (· k = u) = 1 / n := by
  have : Nonempty (Fin n) := ⟨u⟩
  simpa using pr_eq_of_unif (Y := fun w : Triple n => w k) (law_eq_unif_of_symm fun a b =>
    ⟨MulAction.toPerm (Equiv.swap a b), fun w => swap_apply_eq_iff.trans (by rw [swap_apply_left])⟩) u

theorem pr_mem_wires [Nonempty (Triple n)] (u : Fin n) : (unif (Triple n)).pr (u ∈ wires ·) = 3 / n := by
  simp only [mem_wires, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false]
  rw [Law.pr_or_of_disjoint _ (by rintro w rfl; simp), Law.pr_or_of_disjoint _ (by rintro w rfl; simp)]
  simp only [pr_wire_eq]
  ring

/-- Only one triple of adjacent wires contains the first wire. -/
theorem pr_mem_wires_adjacent [Nonempty (Fin (n - 2))] (first : u.val = 0) :
    ((unif (Fin (n - 2))).pr fun i => u ∈ wires (adjacent i)) = 1 / (n - 2) := by
  obtain ⟨i⟩ := ‹Nonempty (Fin (n - 2))›
  have pos := i.pos
  rw [Law.pr_congr _ (F := (· = ⟨0, pos⟩)) fun i => by simp [mem_wires_adjacent, first, Fin.ext_iff], pr_unif_eq,
    Fintype.card_fin, Nat.cast_sub (by omega), Nat.cast_ofNat]

section
variable (hn : 3 ≤ n) (pos : 0 < t) (ht : t ≤ 2 ^ n)
include hn pos ht

theorem hasSlowBias_allToAll : HasSlowBias (allToAll n) t (3 / n) := by
  have := nonempty_triple hn
  rw [allToAll_eq, ← pr_mem_wires ⟨0, by omega⟩]
  exact hasSlowBias_of_touches _ pos ht _ _ (fun _ => notGate_mem) fun _ h _ hπ x => hπ.1 x _ h

theorem hasSlowBias_nearestNeighbour : HasSlowBias (nearestNeighbour n) t (1 / (n - 2)) := by
  have : Nonempty (Fin (n - 2)) := ⟨⟨0, by omega⟩⟩
  rw [nearestNeighbour_eq, ← pr_mem_wires_adjacent (u := ⟨0, by omega⟩) rfl]
  exact hasSlowBias_of_touches _ pos ht _ _ (fun _ => notGate_mem) fun _ h _ hπ x => hπ.1 x _ h

/-- A width-2 simple permutation changes only its target wire. -/
theorem hasSlowBias_widthTwo : HasSlowBias (widthTwo n) t (1 / n) := by
  have := nonempty_triple hn
  have u : Fin n := ⟨0, by omega⟩
  rw [widthTwo_eq, ← pr_wire_eq 0 u]
  refine hasSlowBias_of_touches _ pos ht u _ ?_ fun w h π hπ x => ?_
  · rintro w rfl
    exact ⟨_, ⟨.ofAdd fun _ _ => 1, rfl⟩, Equiv.ext (gate_controlledFlip w _)⟩
  · obtain ⟨g, hg⟩ := exists_of_mem_controlledFlips hπ
    simp [hg, Ne.symm h]

end

/-! ## Too many strings -/

/-- A tuple of `2ⁿ - 1` distinct strings or more determines the permutation that produced it. The sign of that permutation is a
bias that no even permutation disturbs. -/
theorem exists_bias_fixed_by_even (hn : 1 ≤ n) (many : 2 ^ n ≤ t + 1) (ht : t ≤ 2 ^ n) :
    ∃ f : Tuple n t → ℝ, IsBias f ∧ f ≠ 0 ∧ alternatingGroup (Str n) ≤ symmetries f := by
  obtain ⟨x, hx⟩ := exists_distinct ht
  let sgn (π : Perm (Str n)) : ℝ := (Perm.sign π : ℤ)
  have determined {π : Perm (Str n)} (h : π • x = x) : π = 1 := by
    have few : #(univ.image x)ᶜ ≤ 1 := by rw [card_compl, card_image_of_injective _ hx, card_str, card_univ, Fintype.card_fin]; omega
    refine Perm.card_support_le_one.1 ((card_le_card fun a moved => ?_).trans few)
    simpa using fun j (e : x j = a) => Perm.mem_support.1 moved (e ▸ congrFun h j)
  refine ⟨fun y => ∑ π, if π • x = y then sgn π else 0, ⟨fun y hy => ?_, ?_⟩, fun zero => ?_,
    fun σ even => mem_symmetries.2 fun y => ?_⟩
  · exact sum_eq_zero fun π _ => ite_eq_right fun e => hy (by rwa [← e, injective_smul_iff])
  · have odd : Perm.sign (Equiv.swap (0 : Str n) 1) = -1 := Perm.sign_swap fun e => zero_ne_one (congrFun e ⟨0, hn⟩)
    have cancels : -∑ π, sgn π = ∑ π, sgn π := by simpa [sgn, odd] using Equiv.sum_comp (.mulLeft (Equiv.swap 0 1)) sgn
    rw [sum_comm]
    simp only [sum_ite_eq, mem_univ, ite_true]
    linarith
  · have := congrFun zero x
    rw [Fintype.sum_eq_single 1 fun π ne => ite_eq_right (mt determined ne)] at this
    simp [sgn] at this
  · refine (Equiv.sum_comp (.mulLeft σ) _).symm.trans ?_
    simp [sgn, mul_smul, Perm.mem_alternatingGroup.1 even]

theorem hasSlowBias_allToAll_zero (hn : 4 ≤ n) (many : 2 ^ n ≤ t + 1) (ht : t ≤ 2 ^ n) : HasSlowBias (allToAll n) t 0 := by
  have := nonempty_triple (n := n) (by omega)
  obtain ⟨f, hf, nonzero, fixed⟩ := exists_bias_fixed_by_even (by omega) many ht
  refine ⟨f, hf, nonzero, funext fun x => ?_⟩
  simp [allToAll_eq, transition_groupWalk, average_eq_self_iff.2 ((actingOn_le_alternatingGroup hn _).trans fixed)]

end ReversibleCircuits
