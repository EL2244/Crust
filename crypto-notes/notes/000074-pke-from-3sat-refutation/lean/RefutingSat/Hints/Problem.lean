import RefutingSat.Definitions.PartTwo
import RefutingSat.Forger.Minimax
import RefutingSat.Hints.Encoding
import Shared.Complexity.Bits.Renaming
import Shared.Probability.Sampling

/-!
# The hint problem, without its encoding

The circuit of an instance is handed to the solver in one fixed encoding. We use the problem in two forms that do not mention
the encoding. In both, the labels are a fixed function `g` of public data and of the secret.
-/

noncomputable section
namespace RefutingSat
open Complexity Cryptography

/-- What a solver is shown, when the public data and the secret are drawn from `μ`. -/
def puzzle {R ι L : Type} [Finite ι] [Finite L] [Nonempty L] (g : R × (ι → F2) → ι → L) (μ : Law (R × (ι → F2))) :
    Law (R × (ι → F2 → L)) :=
  μ.bind fun p => (hints (g p) p.2).map fun Y => (p.1, Y)

/-- One may as well draw noise for both positions. -/
theorem hints_eq {ι L : Type} [Finite ι] [Finite L] [Nonempty L] (label : ι → L) (x : ι → F2) :
    hints label x = law fun (noise : ι → F2 → L) i b => if b = x i then label i else noise i b := by
  have pick : (law fun (noise : ι → F2 → L) i => noise i (x i + 1)) = unif _ := by
    rw [law_pi_eq_pi fun i (pair : F2 → L) => pair (x i + 1), unif_fun]
    exact congrArg Law.pi (funext fun i => by rw [law, unif_fun, Law.pi_map_apply])
  have other : ∀ a b : F2, b ≠ a → a + 1 = b := by decide
  rw [hints, ← law_comp pick]
  exact law_congr fun noise => funext₂ fun i b => by by_cases h : b = x i <;> simp [h, other (x i) b]

/-! ## Solvers from tests -/

section Encoded
variable (M : ℕ) [NeZero M]

/-- The probability that the random circuit `solver` answers `b` on the instance at `p`. -/
def answers (solver : Law (PublicCircuit M × (Fin M → F2 → Str M) → F2)) (p : PublicCircuit M × Str M) (b : F2) : ℝ :=
  solver.ex fun A => (hints (labels p.1 p.2) p.2).pr fun Y => A (p.1, Y) = b

/-- A random circuit with any distribution will do, if its advantage is a little larger. -/
theorem hintSolved_of_law {Z : ℕ} {gain : ℝ} (solver) (circ : ∀ A ∈ Law.support solver, HasCirc A Z)
    (more : 1 / Z < gain) (wins : ∀ p, 1 / 2 + gain ≤ answers M solver p (p.2 0)) : HintSolved M Z := by
  obtain ⟨r, large⟩ := exists_nat_gt (solver.support.card / (gain - 1 / Z))
  obtain ⟨A, mem, close⟩ := solver.exists_law_close (Fin (r + 1))
  suffices ∀ p, 1 / 2 + 1 / Z ≤ answers M (law A) p (p.2 0) from ⟨r, A, fun ω => circ _ (mem ω), fun ρ x => this (ρ, x)⟩
  intro p
  have small : (solver.support.card : ℝ) / Fintype.card (Fin (r + 1)) ≤ gain - 1 / Z := by
    rw [div_lt_iff₀ (sub_pos.2 more)] at large
    rw [Fintype.card_fin, div_le_iff₀ (by positivity)]
    push_cast
    linarith
  have near : |answers M (law A) p (p.2 0) - answers M solver p (p.2 0)| ≤ gain - 1 / Z :=
    (close.mono small).abs_ex_sub_le (fun _ => Law.pr_nonneg ..) fun _ => Law.pr_le_one ..
  linarith [(abs_le.1 near).1, wins p]

/-- A random test that separates the instances with different first bits gives a solver. Half of the time it ignores the
instance and tosses a coin that makes up for the bias of the test. -/
theorem hintSolved_of_gap {Z : ℕ} {low high : ℝ} (test) (circ : ∀ A ∈ Law.support test, HasCirc A Z)
    (nonneg : 0 ≤ low) (le_one : high ≤ 1) (gap : 4 * (1 / Z) < high - low)
    (zero : ∀ p, p.2 0 = 0 → answers M test p 1 ≤ low) (one : ∀ p, p.2 0 = 1 → high ≤ answers M test p 1) :
    HintSolved M Z := by
  have : (0 : ℝ) ≤ 1 / Z := by positivity
  obtain ⟨toss, tossed⟩ := (Law.pure (0 : F2)).exists_mixture (.pure 1) (a := (low + high) / 2)
    (b := 1 - (low + high) / 2) (by linarith) (by linarith) (by ring)
  let solver := (unif Bool).bind fun run => bif run then test else toss.map fun b _ => b
  have mean (p) : answers M solver p 1 = (1 - (low + high) / 2 + answers M test p 1) / 2 := by
    simp [answers, solver, Law.ex_bind, ex_unif_bool, Law.ex_map, tossed, Law.pr_true, Law.pr_false]
  refine hintSolved_of_law M (gain := (high - low) / 4) solver (fun A hA => ?_) (by linarith) fun p => ?_
  · obtain ⟨_ | _, -, hA⟩ := Law.mem_support_bind.1 hA
    · obtain ⟨b, -, rfl⟩ := Law.mem_support_map.1 hA
      exact (IsProj.const b).hasCirc
    · exact circ A hA
  · rcases F2.eq_zero_or_one (p.2 0) with h | h <;> rw [h]
    · have : answers M solver p 0 = 1 - answers M solver p 1 := by
        simp only [answers, ← F2.ne_one_iff, ne_eq, Law.pr_not, Law.ex_sub, Law.ex_const]
      linarith [zero p h, mean p]
    · linarith [one p h, mean p]

omit [NeZero M]

theorem few_wires : M + M ^ 3 + M * M ≤ budget M 0 := by rw [budget_zero]; ring_nf; omega

theorem len_publicCircuit_le : len (PublicCircuit M) ≤ budget M 2 := by
  simp only [len_fun, len_F2, Fintype.card_fin, ZMod.card]
  exact mul_le_budget ((few_wires M).trans (budget_mono le_rfl zero_le_one))
    (mul_le_budget (few_wires M) (le_trans (by omega) (sixteen_le_budget ..)))

theorem cheap_labels : Cheap M 9 (labels (M := M)).uncurry :=
  (IsProj.comp_circ (g := fun (w : Str _) (i j : Fin M) => w ((finProdFinEquiv (i, j)).natAdd (M + M ^ 3)))
    (.pi fun _ => .pi fun _ => .apply _) (cheap_wires M _ _)).mono (budget_le_budget (few_wires M) 7)

end Encoded

variable {u L L' : ℕ}

theorem HintIsHard.mono (h : HintIsHard u L) (le : L' ≤ L) : HintIsHard u L' := fun ⟨r, A, small, finds⟩ =>
  have size : 2 ^ L' ≤ 2 ^ L := Nat.pow_le_pow_right two_pos le
  h ⟨r, A, fun ω => (small ω).mono size, fun ρ x => le_trans (by gcongr _ + 1 / (?_ : ℕ)) (finds ρ x)⟩

/-! ## The two forms -/

/-- If the hint problem is hard in the worst case, then by the minimax theorem some random instances whose secrets begin
with 0 look like some whose secrets begin with 1. -/
theorem HintIsHard.exists_instances (hard : HintIsHard u (L + 2)) :
    ∃ μ : F2 → Law (PublicCircuit (2 ^ u) × Str (2 ^ u)), (∀ τ, ∀ p ∈ (μ τ).support, p.2 0 = τ) ∧
      puzzle labels.uncurry (μ 0) ≈[2 ^ L, 1 / 2 ^ L] puzzle labels.uncurry (μ 1) := by
  classical
  let first (τ : F2) := Finset.univ.filter fun p : PublicCircuit (2 ^ u) × Str (2 ^ u) => p.2 0 = τ
  have mem {τ p} : p ∈ first τ ↔ p.2 0 = τ := by simp [first]
  have some (τ) : (first τ).Nonempty := ⟨(0, fun _ => τ), mem.2 rfl⟩
  rcases minimax_on (first 0 ×ˢ first 1) ((some 0).product (some 1)) (HasCirc · (2 ^ L + 1))
    (fun p D => answers (2 ^ u) (.pure D) p.2 1 - answers (2 ^ u) (.pure D) p.1 1) (1 / 2 ^ L)
    with ⟨μ, legal, fools⟩ | ⟨test, circ, wins⟩
  · refine ⟨fun τ => μ.map fun p => if τ = 0 then p.1 else p.2, fun τ p hp => ?_, indist_of_one_side fun D hD => ?_⟩
    · obtain ⟨q, hq, rfl⟩ := Law.mem_support_map.1 hp
      obtain ⟨h₀, h₁⟩ := Finset.mem_product.1 (legal hq)
      rcases F2.eq_zero_or_one τ with rfl | rfl
      exacts [mem.1 h₀, mem.1 h₁]
    · exact (μ.ex_sub ..).ge.trans (fools D hD)
  · obtain ⟨p₀, h₀, highest⟩ := (first 0).exists_max_image (answers _ test · 1) (some 0)
    obtain ⟨p₁, h₁, lowest⟩ := (first 1).exists_min_image (answers _ test · 1) (some 1)
    refine absurd (hintSolved_of_gap _ test (fun A hA => (circ A hA).mono ?_)
      (test.ex_nonneg _ fun _ => Law.pr_nonneg ..) (test.ex_le_const fun _ => Law.pr_le_one ..) ?_
      (fun p h => highest p (mem.2 h)) fun p h => lowest p (mem.2 h)) hard
    · exact Nat.pow_lt_pow_right one_lt_two (by omega)
    · refine lt_of_eq_of_lt ?_ ((wins (p₀, p₁) (Finset.mem_product.2 ⟨h₀, h₁⟩)).trans_eq (test.ex_sub ..))
      push_cast
      ring

/-- All that we keep of the encoding is that its length is polynomial, and so is the size of a circuit that evaluates it. -/
theorem exists_hard_puzzles : ∃ c, ∀ u L, 0 < u → HintIsHard u (L + 2) →
    ∃ (r : ℕ) (g : Str r × Str (2 ^ u) → Fin (2 ^ u) → Str (2 ^ u)) (μ : F2 → Law (Str r × Str (2 ^ u))),
      r ≤ 2 ^ (c * u) ∧ HasCirc g (2 ^ (c * u)) ∧ (∀ τ, ∀ p ∈ (μ τ).support, p.2 0 = τ) ∧
        puzzle g (μ 0) ≈[2 ^ L, 1 / 2 ^ L] puzzle g (μ 1) := by
  obtain ⟨c, poly⟩ := exists_budget_le_two_pow 9
  refine ⟨c, fun u L pos hard => ?_⟩
  have bound := poly u pos _ le_rfl
  obtain ⟨μ, begins, alike⟩ := hard.exists_instances
  obtain ⟨write, free⟩ := exists_isRenaming (PublicCircuit (2 ^ u))
  refine ⟨_, fun p => labels (write.symm p.1) p.2, fun τ => (μ τ).map (Prod.map write id),
    ((len_publicCircuit_le _).trans (budget_mono le_rfl (by omega))).trans bound,
    (HasCirc.mono (cheap_labels _) bound).comp_proj (free.proj_symm.prodMap .id), fun τ p hp => ?_, ?_⟩
  · obtain ⟨q, hq, rfl⟩ := Law.mem_support_map.1 hp
    exact begins τ q hq
  · simpa [puzzle, Law.map_bind, Law.bind_map, Function.uncurry] using alike.map_proj (free.proj.prodMap .id)

/-- A solver for the hint problem solves the puzzles of any `g` with `M ^ 3` gates, where the secret has `M` bits. -/
theorem exists_solver : ∃ d, ∀ u L, ¬HintIsHard u L →
    ∀ (R : Type) [Bits R] (g : R × Str (2 ^ u) → Fin (2 ^ u) → Str (2 ^ u)), HasCirc g ((2 ^ u) ^ 3) →
      ∃ solver : Law (R × (Fin (2 ^ u) → F2 → Str (2 ^ u)) → F2),
        (∀ A ∈ solver.support, HasCirc A (2 ^ L + budget (2 ^ u) d)) ∧
        ∀ ρ x, 1 / 2 + 1 / 2 ^ L ≤ solver.ex fun A => (hints (g (ρ, x)) x).pr fun Y => A (ρ, Y) = x 0 := by
  refine ⟨3, fun u L solved R _ g circ => ?_⟩
  obtain ⟨r, A, small, wins⟩ := not_not.1 solved
  obtain ⟨code, easy, describes⟩ := exists_description (IsProj.comp_circ
    (g := fun (y : Fin (2 ^ u) → Str (2 ^ u)) o => y (finProdFinEquiv.symm o).1 (finProdFinEquiv.symm o).2)
    (.pi fun _ => (IsProj.apply _).comp (.apply _)) circ) (2 ^ u)
  have same (ρ x) : labels (code ρ) x = g (ρ, x) := funext₂ fun i j => by
    simp only [labels, describes, Equiv.symm_apply_apply]
  have writes : HasCirc code (budget (2 ^ u) 3) := (HasCirc.of_bits fun j => (easy j).hasCirc).mono
    (mul_le_budget (len_publicCircuit_le _) (budget_mono le_rfl (by omega)))
  refine ⟨law fun ω q => A ω (code q.1, q.2), fun B hB => ?_, fun ρ x => ?_⟩
  · obtain ⟨ω, rfl⟩ := mem_support_law.1 hB
    exact ((small ω).comp ((writes.comp_proj IsProj.id.fst).prodMk (IsProj.id.snd.hasCirc (s := 0)))).mono
      (Nat.add_le_add_left (Nat.add_zero _).le _)
  · exact le_trans (by push_cast; rfl) (same ρ x ▸ wins (code ρ) x)

end RefutingSat
