import DepthHierarchy.Sequents
import DepthHierarchy.Definitions.OtherSystems
import DepthHierarchy.Arithmetic
import DepthHierarchy.Simulation.Res
import DepthHierarchy.Simulation.Frege
import Shared.ProofSystems.Resolution.Basic
import Shared.ProofSystems.Frege.Shoenfield
/-!
# Checks on the definitions

All the propositional systems refute exactly the unsatisfiable CNFs, so the lower bounds speak of refutations that exist. The
sequent calculi contain one another as the paper says, and their limits exclude formulas. Frege systems exist, the theories are
nested and prove only what is true, and reductions exist. No other file depends on this one.
-/
namespace DepthHierarchy
open ProofSystems Complexity
variable {V : Type} {τ : CNF V}

namespace LK

def Formula.eval (x : V → Bool) : Formula V → Bool
  | .lit l => x l.1 == l.2
  | .or Θ => (Θ.map (eval x)).any id
  | .and Θ => (Θ.map (eval x)).all id

theorem Formula.eval_neg (x : V → Bool) (φ : Formula V) : φ.neg.eval x = !φ.eval x := by
  induction φ using Formula.induction with
  | lit l => rcases l with ⟨v, _ | _⟩ <;> simp [eval]
  | or Θ ih | and Θ ih =>
    rw [Bool.eq_iff_iff]
    simp [eval]
    grind

theorem Refutation.sound {Allowed lines} (R : Refutation Allowed τ lines) : ¬τ.Satisfiable := by
  rintro ⟨x, hx⟩
  suffices ∃ φ ∈ ([] : Line V), φ.eval x = true by simp at this
  refine R.derivation.forall_mem (P := fun Γ => ∃ φ ∈ Γ, Formula.eval x φ = true) (fun premises Γ step holds => ?_) _ R.empty
  cases step with
  | clause hC =>
    obtain ⟨l, hl, e⟩ := hx _ hC
    exact ⟨_, List.mem_map_of_mem hl, by simpa [Formula.eval] using e⟩
  | excludedMiddle y => simp [Formula.eval]
  | weaken sub => exact (holds _ (.head _)).imp fun _ h => ⟨sub h.1, h.2⟩
  | cut φ => simp [Formula.eval_neg] at holds; grind
  | or Γ hθ => simp [Formula.eval] at holds ⊢; grind
  | and Θ Γ => simp [Formula.eval] at holds ⊢; grind

/-- `LK_0` imitates resolution. -/
theorem of_resolution {lines} (R : Resolution.Refutation τ lines) : ∃ lines', Refutation (Depth 0) τ lines' := by
  let Flat (premises : List (Line V)) (Γ : Line V) := Infers τ premises Γ ∧ ∀ φ ∈ Γ, Depth 0 φ
  have infer {premises} {C : Clause V} (h : Infers τ premises (C.map .lit)) :
      (∀ p ∈ premises, Derivable Flat p) → Derivable Flat (C.map .lit) :=
    Derivable.infer ⟨h, List.forall_mem_map.2 fun l _ => .lit l⟩
  have weaken {A C : Clause V} (sub : A ⊆ C) (h : Derivable Flat (A.map .lit)) : Derivable Flat (C.map .lit) :=
    infer (.weaken (List.map_subset _ sub)) (List.forall_mem_singleton.2 h)
  obtain ⟨lines', derivation, empty⟩ := R.1.forall_mem (P := fun C => Derivable Flat (C.map .lit)) (by
    intro premises C step derived
    cases step with
    | clause hA sub => exact weaken sub (infer (.clause hA) (by simp))
    | weaken sub => exact weaken sub (derived _ (.head _))
    | resolve v hA hB =>
      exact infer (.cut (.lit (v, true)) _) (by
        simpa using And.intro (weaken hA (derived _ (by simp))) (weaken hB (derived _ (by simp))))) _ R.2
  exact ⟨lines', derivation.mono fun _ _ h => h.1, empty, derivation.forall_mem fun _ _ h _ => h.2⟩

/-- Every system between `LK_0` and the whole of LK is sound and complete. -/
theorem refutable_iff {Allowed : Formula V → Prop} (literals : ∀ l, Allowed (.lit l)) :
    (∃ lines, Refutation Allowed τ lines) ↔ ¬τ.Satisfiable := by
  refine ⟨fun ⟨_, R⟩ => R.sound, fun h => ?_⟩
  obtain ⟨_, R⟩ := Resolution.refutable_iff.2 h
  obtain ⟨lines, R⟩ := of_resolution R
  exact ⟨lines, R.mono fun _ h => by cases h; exact literals _⟩

/-- `LK_d ⊆ LK_{d,k} ⊆ LK_{d,k+1} ⊆ LK_{d+1}`. -/
theorem inclusions (d k : ℕ) (φ : Formula V) : (Depth d φ → DepthFanIn d k φ) ∧ (DepthFanIn d k φ → DepthFanIn d (k + 1) φ) ∧
    (DepthFanIn d (k + 1) φ → Depth (d + 1) φ) :=
  ⟨Depth.depthFanIn, fun h => h.mono le_rfl k.le_succ, DepthFanIn.depth⟩

/-- A gate is too deep for `LK_0`, a gate of a gate for `LK_1`, and a gate with `k + 1` inputs is too wide for `LK_{0,k}`. -/
theorem limits_exclude (Θ : List (Formula V)) (ls : List (Literal V)) :
    ¬Depth 0 (.and Θ) ∧ ¬Depth 1 (.or [.and Θ]) ∧ ∀ k < ls.length, ¬DepthFanIn 0 k (.and (ls.map .lit)) := by
  have first : ¬Depth 0 (.and Θ) := nofun
  refine ⟨first, fun h => ?_, fun k lt h => ?_⟩
  · cases h with | or h => exact first (h _ (.head _))
  · generalize e : ls.map Formula.lit = Θ at h
    cases h with
    | bottomAnd short =>
      have := congrArg List.length e
      simp only [List.length_map] at this
      omega

end LK

theorem Res.Refutation.sound {k lines} (R : Res.Refutation k τ lines) : ¬τ.Satisfiable := by
  rintro ⟨x, hx⟩
  let Holds (F : DNF V) := ∃ t ∈ F, ∀ l ∈ t, x l.1 = l.2
  suffices Holds [] by simp [Holds] at this
  refine R.derivation.forall_mem (P := Holds) (fun premises F step holds => ?_) _ R.empty
  cases step with
  | clause hC =>
    obtain ⟨l, hl, e⟩ := hx _ hC
    exact ⟨[l], List.mem_map.2 ⟨l, hl, rfl⟩, List.forall_mem_singleton.2 e⟩
  | excludedMiddle y => exact ⟨[(y, x y)], by cases x y <;> simp, by simp⟩
  | weaken sub => exact (holds _ (.head _)).imp fun _ h => ⟨sub h.1, h.2⟩
  | and F sub =>
    obtain ⟨s, _ | ⟨_, mem⟩, hs⟩ := holds _ (.head _)
    · obtain ⟨t, _ | ⟨_, mem⟩, ht⟩ := holds _ (.tail _ (.head _))
      · exact ⟨_, .head _, fun l hl => (List.mem_append.1 (sub hl)).elim (hs l) (ht l)⟩
      · exact ⟨t, .tail _ mem, ht⟩
    · exact ⟨s, .tail _ mem, hs⟩
  | cut t =>
    obtain ⟨s, _ | ⟨_, mem⟩, hs⟩ := holds _ (.head _)
    · obtain ⟨u, mem, hu⟩ := holds _ (.tail _ (.head _))
      refine ⟨u, (List.mem_append.1 mem).resolve_left fun mem => ?_, hu⟩
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 mem
      simpa [negate, hs l hl] using hu _ (.head _)
    · exact ⟨s, mem, hs⟩

/-- Res(k) is sound and complete. -/
theorem Res.refutable_iff {τ : CNF ℕ} {k} (hk : 1 ≤ k) : (∃ lines, Res.Refutation k τ lines) ↔ ¬τ.Satisfiable := by
  refine ⟨fun ⟨_, R⟩ => R.sound, fun h => ?_⟩
  obtain ⟨c, simulates⟩ := res_simulates
  obtain ⟨lines, R⟩ := (LK.refutable_iff (Allowed := LK.DepthFanIn 0 k) .lit).2 h
  exact (simulates k τ lines hk R).imp fun _ R => R.1

/-- From some depth on, which depends only on the rules, a Frege system is sound and complete. -/
theorem frege_refutable_iff {F : Frege.System} (hF : F.Complete fregeBasis) :
    ∃ c, ∀ d, c ≤ d → ∀ τ : CNF ℕ, (∃ lines, FregeRefutation F d τ lines) ↔ ¬τ.Satisfiable := by
  obtain ⟨c, simulates⟩ := frege_simulates hF
  refine ⟨c, fun d hd τ => ⟨fun ⟨_, R⟩ => R.refutation.unsatisfiable, fun h => ?_⟩⟩
  obtain ⟨lines, R⟩ := (LK.refutable_iff (Allowed := LK.Depth 0) .lit).2 h
  obtain ⟨lines, R, -⟩ := simulates 0 τ lines R
  exact ⟨lines, R.refutation, R.basis, fun A hA => (R.depth A hA).trans (by omega)⟩

theorem exists_frege_system : ∃ F : Frege.System, F.Complete fregeBasis := ⟨_, Frege.shoenfield_complete (by decide) (by decide)⟩

namespace Arithmetic
open FirstOrder Language Provable
variable {i n : ℕ}

/-- Σᵇᵢ(α) is closed under ∧, ∨, bounded ∃ and sharply bounded ∀, and contains the negations of Πᵇᵢ(α) formulas. -/
theorem sigma_closed {φ ψ χ : Formula n} {θ : Formula (n + 1)} (t : Term n) (hφ : IsSigma (i + 1) φ) (hψ : IsSigma (i + 1) ψ)
    (hθ : IsSigma (i + 1) θ) (hχ : InClass (i + 1) false χ) :
    [φ ⊓ ψ, φ ⊔ ψ, ∼(allLE t ∼θ), allLE t.len θ, ∼χ].Forall (IsSigma (i + 1)) :=
  ⟨.not (.imp hφ (.not hψ)), .imp (.not hφ) hψ, .not (.all t (.not hθ)), .sharp t hθ, .not hχ⟩

/-- But it is not closed under bounded ∀: the formula ∀ x ≤ a, α(x) is not Σᵇ₁(α). -/
theorem not_sigma_all : ¬IsSigma 1 (allLE (&0 : Term 1) (.rel .oracle ![&1])) := fun h => by
  simpa [allLE, Unprovable.rank, Unprovable.Sharp, Term.len, Functions.apply₁] using Unprovable.rank_le_of_isSigma h

/-- Each theory contains the one before it, and so does its class of search problems. -/
theorem inclusions (i : ℕ) : T₂ i ⊆ T₂ (i + 1) ∧ ∀ Q, ProvesTotal i Q → ProvesTotal (i + 1) Q := by
  have sub : T₂ i ⊆ T₂ (i + 1) := Set.union_subset_union_right _ fun _ ⟨n, φ, sigma, e⟩ => ⟨n, φ, sigma.up, e⟩
  exact ⟨sub, fun _ h M => h (M.subtheoryModel sub)⟩

/-- A provably total problem has a solution for every input and oracle. -/
theorem ProvesTotal.sound {Q} (h : ProvesTotal i Q) (α : ℕ → Prop) (b : ℕ) : ∃ y, Holds α Q ![b, y] :=
  let := standard α
  have := standard_model i α
  h.exists_solution b

/-- Every problem reduces to itself, with logarithmic complexity. -/
theorem reduction_self (P : Formula 2) (a : ℕ) : Nonempty (Reduction P a P (a.size + 1)) := ⟨.refl P (Nat.le_succ _)⟩

/-- Level 1 contains local search. The oracle marks points `(x, z)` of a triangle and gives each a step to the next row. If the
apex is marked, find a marked point in row `b`, or one whose step leads to an unmarked point. -/
theorem provesTotal_walk : ∃ Q : Formula 2, IsSigma 1 Q ∧ ProvesTotal 1 Q ∧ ∀ α b y, Holds α Q ![b, y] ↔
    ¬α (2 * pair 0 0) ∨ ∃ x ≤ b, ∃ z ≤ x, y = pair x z ∧ α (2 * y) ∧
      (x = b ∨ α (2 * y + 1) ∧ ¬α (2 * pair (x + 1) (z + 1)) ∨ ¬α (2 * y + 1) ∧ ¬α (2 * pair (x + 1) z)) := by
  obtain ⟨Q, hQ, means⟩ : Definable (n := 2) 1 true fun _ _ α v => ¬α (2 * pair 0 0) ∨ ∃ x ≤ v 0, ∃ z ≤ x, v 1 = pair x z ∧
      α (2 * v 1) ∧ (x = v 0 ∨ α (2 * v 1 + 1) ∧ ¬α (2 * pair (x + 1) (z + 1)) ∨ ¬α (2 * v 1 + 1) ∧ ¬α (2 * pair (x + 1) z)) := by
    definable
  refine ⟨Q, hQ, proves_of_sat fun M _ α T v b none => ?_, fun α b y => holds_iff_sat.trans (means ℕ α _)⟩
  have none (y) := mt (means M α _).2 (none y)
  have start : α (2 * pair 0 0) := by_contra fun h => none 0 (.inl h)
  have stuck {x z} (hx : x ≤ b) (hz : z ≤ x) (h : α (2 * pair x z)) := fun h' => none (pair x z) (.inr ⟨x, hx, z, hz, rfl, h, h'⟩)
  obtain ⟨z, hz, h⟩ := sigma_induction_to T (fun _ _ α _ x => ∃ z ≤ x, α (2 * pair x z)) ![b] (by intro _ _ _; definable)
    ⟨0, le_rfl, start⟩ fun x hx ⟨z, hz, h⟩ => by
      by_cases turn : α (2 * pair x z + 1)
      · exact ⟨z + 1, by gcongr, by_contra fun no => stuck hx.le hz h (.inr (.inl ⟨turn, no⟩))⟩
      · exact ⟨z, hz.trans (le_add x 1), by_contra fun no => stuck hx.le hz h (.inr (.inr ⟨turn, no⟩))⟩
  exact stuck le_rfl hz h (.inl rfl)

/-- The problem of finding a member of the oracle is not provably total, and its solutions are too large. -/
theorem oracle_member_fails : let Q : Formula 2 := .rel .oracle ![&1]
    IsSigma 1 Q ∧ ¬ProvesTotal i Q ∧ ¬EasyToCheck Q := by
  refine ⟨.atomic (.rel (L := language) .oracle ![&1]), fun h => ?_, fun ⟨c, h⟩ => ?_⟩
  · obtain ⟨y, hy⟩ := h.sound (fun _ => False) 0
    exact hy
  · exact Nat.not_succ_le_self _ ((h 0 (2 ^ c + 1)).1 (fun _ => True) trivial)

/-- Trying all solutions is a reduction of complexity `a^O(1)` to any problem. So the bound `a^ε` of `SearchSeparation` concerns
reductions that exist, and has the right form. -/
theorem exists_reduction {P : Formula 2} (easy : EasyToCheck P) (total : ProvesTotal i P) :
    ∃ c, ∀ a Q, Nonempty (Reduction P a Q ((a + 2) ^ c)) := by
  classical
  obtain ⟨c, easy⟩ := easy
  refine ⟨2 * c + 1, fun a Q => ?_⟩
  have search (m : ℕ) : ∃ f : (ℕ → Bool) → ℕ, HasDecisionTree f (m * c) ∧
      ∀ α : ℕ → Bool, (∃ y < m, Holds (fun v => α v) P ![a, y]) → Holds (fun v => α v) P ![a, f α] := by
    induction m with
    | zero => exact ⟨fun _ => 0, .const 0, by simp⟩
    | succ m ih =>
      obtain ⟨f, shallow, finds⟩ := ih
      refine ⟨fun α => if Holds (fun v => α v) P ![a, m] then m else f α,
        (((easy a m).2.bind (g := fun p α => if p then m else f α) (e := m * c) fun p => ?_)).mono
          (by rw [Nat.succ_mul, Nat.add_comm]), fun α ⟨y, lt, h⟩ => ?_⟩
      · by_cases hp : p
        · simpa only [ite_eq_left hp] using .const m
        · simpa only [ite_eq_right hp] using shallow
      · dsimp only
        split
        · assumption
        · exact finds α ⟨y, lt_of_le_of_ne (Nat.le_of_lt_succ lt) (by rintro rfl; contradiction), h⟩
  obtain ⟨f, shallow, finds⟩ := search ((a + 2) ^ c + 1)
  refine ⟨fun _ => 0, fun _ _ => false, fun _ => f, by simp, .const 0, fun _ => .const false, fun _ => shallow.mono ?_,
    fun α _ _ => finds α ?_⟩
  · have pos : 0 < (a + 2) ^ c := by positivity
    have small : c ≤ (a + 2) ^ c := (Nat.lt_pow_self (by omega)).le
    calc ((a + 2) ^ c + 1) * c ≤ ((a + 2) ^ c * (a + 2)) * (a + 2) ^ c := Nat.mul_le_mul (by nlinarith) small
      _ = _ := by ring
  · obtain ⟨y, hy⟩ := total.sound (fun v => α v) a
    exact ⟨y, Nat.lt_succ_of_le ((easy a y).1 _ hy), hy⟩

/-- One level higher than in Theorem 17.5, the search for a false clause of `η_d(a)` has a reduction of logarithmic complexity. -/
theorem exists_searchReduction (d : ℕ) : ∃ Q, IsSigma 1 Q ∧ ProvesTotal (d + 2) Q ∧
    ∀ a ≠ 0, Nonempty (SearchReduction (eta d a) Q (a.size + 1)) :=
  let ⟨P, _, H⟩ := exists_falseClauseProblem d
  ⟨P, H.problem_sigma, H.total _ H.proves, fun _ pos => H.searchReduction pos (.refl P (Nat.le_succ _))⟩

end Arithmetic
end DepthHierarchy
