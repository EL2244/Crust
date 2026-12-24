import ConstantNoise.Coins.ReadingProgram
import ConstantNoise.Decoding.Patterns
import ConstantNoise.Decoding.Stern

/-!
# The lightest solution

The solver goes through many iterations, and outputs the lightest solution that any of them finds. If one iteration
covers the hidden rows, then this output is right unless another vector happens to have the same sum: either another
vector of that iteration, or another light vector.
-/

noncomputable section
namespace ConstantNoise.Decoding
open Complexity Finset
variable {C : Type} [Fintype C] [Nonempty C] {N M : ℕ}

/-- Solutions score higher than other vectors, and light solutions higher than heavy ones. -/
def merit (H : Fin N → Str M) (y : Str M) (v : Str N) : ℕ := if combine v H = y then #{i | v i = 0} else 0

theorem merit_le (H : Fin N → Str M) (y : Str M) (v : Str N) : merit H y v ≤ N := by
  unfold merit
  split
  exacts [(card_le_univ _).trans (Fintype.card_fin N).le, Nat.zero_le _]

theorem lighter_of_merit_le {H : Fin N → Str M} {x v : Str N} (lt : hammingNorm x < N)
    (h : merit H (combine x H) x ≤ merit H (combine x H) v) : hammingNorm v ≤ hammingNorm x ∧ combine v H = combine x H := by
  have := (card_zero_add_hammingNorm x).trans (Fintype.card_fin N)
  have := (card_zero_add_hammingNorm v).trans (Fintype.card_fin N)
  rw [merit, ite_eq_left rfl, merit] at h
  split at h
  exacts [⟨by omega, ‹_›⟩, by omega]

/-- The lightest solution among the results of all choices. -/
def lightest (H : Fin N → Str M) (y : Str M) (result : C → Str N) : Str N :=
  result (argmaxIn univ univ_nonempty fun c => merit H y (result c))

/-- Other vectors seldom have the same sum. -/
theorem pr_same_sum_le {ι : Type} (S : Finset ι) (v : ι → Str N) (x : Str N) :
    ((unif (Fin N → Str M)).pr fun H => ∃ i ∈ S, v i ≠ x ∧ combine (v i) H = combine x H) ≤ #S / 2 ^ M := by
  rw [div_eq_mul_one_div]
  refine Law.pr_exists_mem_le_card_mul _ S fun i _ => ?_
  by_cases same : v i = x
  · rw [Law.pr_eq_zero _ fun _ h => h.1 same]; positivity
  refine (Law.pr_mono _ fun H h => ?_).trans
    ((pr_eq_of_unif (law_sum_smul (V := Str M) (c := v i + x) (mt LinearBits.add_eq_zero.1 same)) 0).le.trans (by simp))
  exact (add_combine _ _ H).trans (LinearBits.add_eq_zero.2 h.2)

/-- **One iteration that covers the hidden rows is enough.** Here it is the iteration for the choice `c`. -/
theorem pr_lightest_ne_le {ι τ κ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [Fintype κ]
    {find : (τ × κ → Str M × Fin N × Fin N) × (κ × κ → Str M × Fin N × Fin N) → Four N} (finds : FindsCollision find)
    {lists : Lists ι τ κ N} {x : Str N} (covers : ∃ p, lists.vector p = x) (lt : hammingNorm x < N)
    (result : (Fin N → Str M) → C → Str N) (c : C) (right : ∀ H, result H c = iteration find H (combine x H) lists) :
    ((unif (Fin N → Str M)).pr fun H => lightest H (combine x H) (result H) ≠ x) ≤
      (Fintype.card ((τ × κ) × κ × κ) * 2 ^ Fintype.card ι : ℕ) / 2 ^ M + #(patterns N (hammingNorm x)) / 2 ^ M := by
  have vectors := pr_same_sum_le (M := M) univ lists.vector x
  rw [card_univ, Fintype.card_prod, Fintype.card_fun, ZMod.card] at vectors
  refine (Law.pr_le_add _ fun H wrong => ?_).trans (add_le_add vectors (pr_same_sum_le (patterns N (hammingNorm x)) id x))
  obtain ⟨q, found, valid⟩ := iteration_solves finds (H := H) (y := combine x H) (covers.imp fun _ h => by rw [h])
  by_cases same : lists.vector q = x
  · have best := le_argmaxIn univ_nonempty (fun c => merit H (combine x H) (result H c)) (mem_univ c)
    rw [right, found, same] at best
    obtain ⟨light, solves⟩ := lighter_of_merit_le lt best
    exact .inr ⟨_, mem_patterns.2 light, wrong, solves⟩
  · exact .inl ⟨q, mem_univ q, same, valid⟩

/-! ## The cost -/

theorem hasCirc_merit (b : ℕ) : HasCirc (fun p : ((Fin N → Str M) × Str M) × Str N => bin b (merit p.1.1 p.1.2 p.2))
    ((N + 2) * (2 * M + 2 * b + 1)) := by
  let X := ((Fin N → Str M) × Str M) × Str N
  have solves := (hasCirc_combine (wires fun p : X => p.2) (wires fun p : X => p.1.1)).eqTest (wires fun p : X => p.1.2)
  have zeros := Binary.hasCirc_count (E := fun (p : X) i => p.2 i = 0) univ
    (fun i => (hasCirc_eq_const (0 : F2)).comp_proj (f := fun p : X => p.2 i) (by is_proj)) b
  refine ((solves.ite zeros (wires fun _ : X => bin b 0)).congr fun p => ?_).mono ?_
  · by_cases h : combine p.2 p.1.1 = p.1.2 <;> simp [merit, h]
  · simp only [len_bits, len_F2, card_univ, Fintype.card_fin]
    nlinarith

/-- The iterations take 4% of the solver's time. -/
theorem readsOnly_lightest {α : Type} [Bits α] [Bits C] {result : α × C → Str N} (input : α → (Fin N → Str M) × Str M)
    (wiring : IsProj input) (h : ReadsOnly (fun (_ : Unit) p => .pure (result p)) ⟨741 * 10 ^ 10, 2 ^ 168, 2 ^ 44, 2 ^ 44⟩)
    (hN : N = 1368000) (hM : M = 4520) (size : Fintype.card C = 332 ^ 3 * 24 ^ 24) (short : len C ≤ 147) :
    ReadsOnly (fun (_ : Unit) a => .pure (lightest (input a).1 (input a).2 fun c => result (a, c)))
      ⟨365 * 10 ^ 51, 2 ^ 169 + 2 ^ 150, 2 ^ 46, 2 ^ 46⟩ := by
  have score := h.map ((hasCirc_merit 21).comp_proj (f := fun p => (input p.1.1, p.2)) (by is_proj))
  refine ((ReadsOnly.argmaxIn (w := 136) (score := fun _ p => merit (input p.1).1 (input p.1).2 (result p)) score
    (fun _ _ => (merit_le _ _ _).trans_lt (by omega)) univ_nonempty (by rw [card_univ]; omega) (by decide)).bind h).mono ?_
  count_costs
  rw [card_univ, size, hN, hM]
  omega

end ConstantNoise.Decoding
