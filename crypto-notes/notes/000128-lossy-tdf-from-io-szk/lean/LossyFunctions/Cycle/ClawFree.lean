import LossyFunctions.Cycle.Compile
import LossyFunctions.Cycle.Necessity
import LossyFunctions.Meter.Program

/-!
# Claw-free functions and the collision problem
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter Function Regime

/-- The obfuscated programs of Proposition 9.1 are a dual-mode claw-free function as soon as their modes are
indistinguishable. The trapdoor consists of the three keys. -/
theorem exists_dualModeClawFree (O : PerfectObfuscator) {P : PermutableFamily} {S : Sizes}
    (C : Bool → ∀ n, (Str (S.k n) × Str (S.k n)) × Str (S.k n) → Gates (Fin (S.size n)) (Fin (S.size n)) (S.size n))
    (hC : ∀ mode, Efficient (C mode)) (runs : ∀ mode n K, (C mode n K).run = widen (S.size n) (clawProgram P mode n (S.k n) K))
    (fits : ∀ n, clawLength n ≤ S.size n)
    (hidden : Indistinguishable (fun n => (unif _).bind fun K => (O.scheme (S.size n)).obf (C false n K))
      fun n => (unif _).bind fun K => (O.scheme (S.size n)).obf (C true n K)) : ∃ F, IsDualModeClawFree F := by
  have hk := S.k_polyTime.ptime
  have hsize := S.size_polyTime.ptime
  have hlength : PTime enc clawLength := by unfold clawLength; ptime
  have room (n) : n + 1 ≤ clawLength n := (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
  let draw (mode n) := (unif _).bind fun K =>
    ((O.scheme (S.size n)).obf (C mode n K)).map fun key => (key, Fin.append (Fin.append K.1.1 K.1.2) K.2)
  let eval (n key) (b : Bool) (x : Str n) := O.run (S.size n) (n + 1) (clawLength n) key (Fin.cons (F2.ofBool b) x)
  let invert (n) (t : Str (S.k n + S.k n + S.k n)) (b : Bool) (y : Str (clawLength n)) : Str n :=
    (P.perm (S.k n) n (if b then right (left t) else left (left t))).symm (Fin.tail (fit (n + 1) (P.perm _ _ (right t) y)))
  have samplable (mode) : Samplable (draw mode) := by
    dsimp only [draw]
    efficient [O.efficient.obf.call, (hC mode).call]
  have drawn {mode n p} (mem : p ∈ (draw mode n).support) : ∃ K₀ K₁ K : Str (S.k n), p.2 = Fin.append (Fin.append K₀ K₁) K ∧
      ∀ b x, eval n p.1 b x = (P.perm _ _ K).symm (fit (clawLength n)
        (Fin.cons (if mode then F2.ofBool b else 0) (P.perm _ n (if b then K₁ else K₀) x) : Str (n + 1))) := by
    obtain ⟨K, -, given⟩ := Law.mem_support_bind.1 mem
    obtain ⟨key, drawn, rfl⟩ := Law.mem_support_map.1 given
    refine ⟨_, _, _, rfl, fun b x => ?_⟩
    simp only [eval, O.run_of_mem_support (runs mode n K) ((room n).trans (fits n)) (fits n) drawn]
    cases b <;> simp [clawProgram, pairOfPermutations, F2.ofBool]
  refine ⟨fun n => ⟨_, _, _, draw false n, draw true n, eval n, invert n⟩, samplable false, samplable true, fun b => ?_, fun b => ?_,
    fun n p mem b x => ?_, fun n p mem => ?_, fun n p mem x x' => ?_, hidden⟩
  · show Efficient fun n => uncurry fun key => eval n key b
    dsimp only [eval, PerfectObfuscator.run]
    efficient [O.efficient.eval.call₂]
  · show Efficient fun n => uncurry fun t => invert n t b
    dsimp only [invert]
    efficient
  · rcases mem with mem | mem <;>
    · obtain ⟨K₀, K₁, K, trapdoor, same⟩ := drawn mem
      simp [invert, trapdoor, same, fit_fit (.inl (room n))]
  · obtain ⟨K₀, K₁, K, -, same⟩ := drawn mem
    have subset (b b' : Bool) : Set.range (eval n p.1 b) ⊆ Set.range (eval n p.1 b') := Set.range_subset_iff.2 fun x =>
      ⟨(P.perm _ n (if b' then K₁ else K₀)).symm (P.perm _ n (if b then K₁ else K₀) x), by simp [same]⟩
    exact (subset _ _).antisymm (subset _ _)
  · obtain ⟨K₀, K₁, K, -, same⟩ := drawn mem
    intro (h : eval n p.1 false x = eval n p.1 true x')
    rw [same, same] at h
    simpa [F2.ofBool] using congrFun (fit_injective (room n) (Equiv.injective _ h)) 0

/-- **(ii) implies (iii).** As a function of both arguments, the pair is one-to-one in one mode and two-to-one in the
other. -/
theorem IsDualModeClawFree.hardOnAverage {F : ∀ n, TwoModePair n} (h : IsDualModeClawFree F) : HardOnAverage collisionProblem := by
  have lossy : PSample enc fun n => (F n).lossy.map Prod.fst := by ptime [h.lossy_samplable.call]
  have disjoint : PSample enc fun n => (F n).disjoint.map Prod.fst := by ptime [h.disjoint_samplable.call]
  have keyLength := lossy.length
  have outputLength := (h.eval_efficient false).length (x := fun _ => (fun _ => 0, fun _ => 0)) (by ptime)
  let both (n key) (x : Str (n + 1)) := (F n).eval key (F2.toBool (x 0)) (Fin.tail x)
  have both_eq (n key x) : both n key x = if x 0 = 1 then (F n).eval key true (Fin.tail x) else (F n).eval key false (Fin.tail x) := by
    by_cases e : x 0 = 1 <;> simp [both, F2.toBool, e]
  obtain ⟨N, hN, runs⟩ := PTime.exists_netlist (e := ext enc fun n => Str (F n).keyLength) (f := fun p => both p.1 p.2)
    (by simp only [both_eq]; ptime [(h.eval_efficient false).call₂, (h.eval_efficient true).call₂])
  obtain ⟨circuit, hcircuit, regular⟩ : ∃ circuit : ∀ n, Str (F n).keyLength → AnyCircuit, Efficient circuit ∧
      ∀ n key d, Regular d (both n key) → Regular d (circuit n key).run :=
    ⟨fun n key => ⟨n + 1, _, N ⟨n, key⟩⟩, efficient_iff.2 (PTree.node
      (by ptime : PTime (ext enc fun n => Str (F n).keyLength) fun p => p.1 + 1) (PTree.node outputLength.weaken hN)),
      fun n key d h => by rwa [AnyCircuit.run, runs]⟩
  obtain ⟨s, hs, short⟩ := (by ptime [hcircuit.call] : PSample enc fun n => law (circuit n)).exists_codeLength_le
  have same_half {n p} (mem : p ∈ (F n).lossy.support ∨ p ∈ (F n).disjoint.support) {x y} (e : both n p.1 x = both n p.1 y)
      (first : x 0 = y 0) : x = y := by
    have := congrArg ((F n).invert p.2 (F2.toBool (y 0))) e
    simp only [both, first, h.inverts n p mem] at this
    rw [← Fin.cons_self_tail x, first, this, Fin.cons_self_tail]
  refine ⟨fun n => (F n).disjoint.map fun p => circuit n p.1, fun n => (F n).lossy.map fun p => circuit n p.1, s,
    by efficient [h.disjoint_samplable.call, hcircuit.call], by efficient [h.lossy_samplable.call, hcircuit.call], hs.polyTime,
    fun n a drawn => ?_, fun n a drawn => ?_,
    h.hidden.symm.map (f := fun n key => input (s n) (circuit n key)) (Efficient.polySize (by efficient [hcircuit.call]))⟩
  all_goals
    obtain ⟨p, mem, rfl⟩ := Law.mem_support_map.1 drawn
    refine ⟨regular _ _ _ ?_, short n _ (mem_support_law.2 ⟨_, rfl⟩)⟩
  · refine regular_one_iff.2 fun x y e => same_half (.inr mem) e ?_
    have apart := h.disjoint_images n p mem
    rw [both_eq, both_eq] at e
    rcases F2.eq_zero_or_one (x 0) with hx | hx <;> rcases F2.eq_zero_or_one (y 0) with hy | hy <;> rw [hx, hy] at e ⊢
    exacts [absurd e (apart _ _), absurd e.symm (apart _ _)]
  -- Each value has exactly one preimage in each half.
  · refine fun x => (Nat.card_eq_of_bijective (fun y : {y // both n p.1 y = both n p.1 x} => y.1 0)
      ⟨fun y z e => Subtype.ext (same_half (.inl mem) (y.2.trans z.2.symm) e), fun c => ?_⟩).trans (by simp)
    have images (b b') : Set.range ((F n).eval p.1 b) = Set.range ((F n).eval p.1 b') := by
      cases b <;> cases b' <;> simp only [h.same_images n p mem]
    obtain ⟨y, hy⟩ : both n p.1 x ∈ Set.range ((F n).eval p.1 (F2.toBool c)) := images (F2.toBool (x 0)) _ ▸ ⟨_, rfl⟩
    exact ⟨⟨Fin.cons c y, by simpa [both] using hy⟩, by simp⟩

end LossyFunctions
