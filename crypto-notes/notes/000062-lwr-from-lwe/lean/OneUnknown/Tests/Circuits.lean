import OneUnknown.NumericalCases
import OneUnknown.Tests.Gates

/-!
# Reductions carry hardness against Boolean circuits

If the solver is a circuit, then a program that calls it is a mixture of circuits: draw all the coins in advance, and
wire them in. A mixture has no more advantage than its best member.
-/

noncomputable section
namespace OneUnknown
open Complexity Cryptography

attribute [local instance low] Data.bits

variable {α β X Y : Type} [Data α] [Data β] [Data X] [Data Y] {S q G k c : ℕ} {ε : ℝ}

/-- The randomized map `W` draws a circuit of size `S`, and evaluates it. -/
def IsMixture (W : α → Law β) (S : ℕ) : Prop :=
  ∃ μ : Law (α → β), (∀ f ∈ μ.support, HasCirc f S) ∧ ∀ x, W x = μ.map (· x)

theorem IsMixture.of_circuit {f : α → β} (h : HasCirc f S) : IsMixture (fun x => .pure (f x)) S :=
  ⟨.pure f, by simpa using h, fun _ => rfl⟩

theorem IsMixture.of_law (μ : Law β) : IsMixture (fun _ : α => μ) S :=
  ⟨μ.map fun y _ => y, by simpa using fun y _ => (IsProj.const y).hasCirc, fun _ => rfl⟩

theorem Program.isMixture (gates : ∀ {α β : Type} [Data α] [Data β] {f : α → β}, Operation q f → HasCirc f G)
    {D : X → Y} (solver : HasCirc D S) {W : Solver X Y → α → Law β} (h : Program q W k c) :
    IsMixture (W fun x => .pure (D x)) (k * S + c * G) := by
  induction h with
  | call => exact .of_circuit (solver.mono (by omega))
  | operation h => exact .of_circuit ((gates h).mono (by omega))
  | flip μ => exact .of_law μ
  | draw μ => exact .of_law μ
  | input => exact .of_circuit IsProj.id.hasCirc
  | @fst α β => exact .of_circuit (IsProj.id (α := α × β)).fst.hasCirc
  | @snd α β => exact .of_circuit (IsProj.id (α := α × β)).snd.hasCirc
  | @entry ι α _ _ i => exact .of_circuit (IsProj.apply (δ := fun _ => α) i).hasCirc
  | andThen _ _ first second =>
    obtain ⟨μ, small, first⟩ := first
    obtain ⟨μ', small', second⟩ := second
    refine ⟨(μ.prod μ').map fun f x => f.2 (f.1 x), ?_, fun x => by simp only [first, funext second]; rfl⟩
    simp only [Law.mem_support_map, Law.mem_support_prod]
    rintro _ ⟨f, ⟨mem, mem'⟩, rfl⟩
    exact ((small' _ mem').comp (small _ mem)).mono (le_of_eq (by ring))
  | pair _ _ first second =>
    obtain ⟨μ, small, first⟩ := first
    obtain ⟨μ', small', second⟩ := second
    refine ⟨(μ.prod μ').map fun f x => (f.1 x, f.2 x), ?_, fun x => by simp only [first, second]; rfl⟩
    simp only [Law.mem_support_map, Law.mem_support_prod]
    rintro _ ⟨f, ⟨mem, mem'⟩, rfl⟩
    exact ((small _ mem).prodMk (small' _ mem')).mono (le_of_eq (by ring))
  | @array ι α β _ _ _ _ _ _ _ each =>
    choose μ small each using each
    refine ⟨(Law.pi μ).map fun f x i => f i x, ?_, fun x => by simp only [each, Law.pi_map]; rfl⟩
    simp only [Law.mem_support_map, Law.mem_support_pi]
    rintro _ ⟨f, mem, rfl⟩
    exact (HasCirc.pi_const (δ := fun _ => β) fun i => small i _ (mem i)).mono (le_of_eq (by ring))
  | mono _ calls steps h =>
    obtain ⟨μ, small, same⟩ := h
    exact ⟨μ, fun f mem => (small f mem).mono (by gcongr), same⟩

theorem IsMixture.distinguish_le {W : Solver α Bool} (h : IsMixture W S) {real random : Law α}
    (hard : real ≈[S, ε] random) :
    distinguish real random W ≤ ε := by
  obtain ⟨μ, small, same⟩ := h
  have mean (ρ : Law α) : (ρ.bind W).mass true = 𝔼 f ← μ, ρ.pr (f · = true) := funext same ▸ Law.ex_comm ρ μ _
  rw [distinguish, mean, mean, ← Law.ex_sub]
  exact (μ.abs_ex_le _).trans (μ.ex_le_const_support fun f mem => by simpa using hard _ (HasCirc.ofBool (small f mem)))

theorem IsMixture.find_le {W : Solver α β} (h : IsMixture W S) {planted : Law (α × β)}
    (hard : Unpredictable planted S ε) :
    find planted W ≤ ε := by
  obtain ⟨μ, small, same⟩ := h
  rw [funext same]
  exact (Law.ex_comm planted μ _).trans_le (μ.ex_le_const_support fun f mem => hard f (small f mem))

theorem reductions_preserve_hardness : ReductionsPreserveHardness := by
  refine fun budget bound S ε => ⟨?_, ?_⟩
  · rintro real' random' real random ⟨W, efficient, advantage⟩ hard D solver
    simpa [distinguish, Law.bind_pure_comp, Law.mass_map] using
      advantage _ ε fun i => ((efficient i).isMixture operation_circuit solver.toBool).distinguish_le hard
  · rintro Y' Y _ _ source target ⟨W, efficient, advantage⟩ hard D solver
    exact advantage _ ε fun i => ((efficient i).isMixture operation_circuit solver).find_le hard

theorem rounding_for_circuits : Rounding.ForCircuits := by
  intro n m q k p S _ _ _ o ε hq hard
  rw [NoisyEquations.DecisionHard, show (lwe q n m _).matrix = unif _ from rfl, unif_prod_unif, ← one_mul S] at hard
  rw [← roundLabels_unif hq o]
  exact (reductions_preserve_hardness (X' := Samples (Fin m) (Fin n) q)
    (X := Matrix (Fin m) (Fin (n + 1)) (ZMod q) × (Fin m → ZMod p)) _ _ S ε).1 _ _ _ _ (rounding n m q k p o hq).1 hard

theorem rounded_both_sides_for_circuits : RoundedBothSides.ForCircuits := by
  intro M S ε hard
  rw [NoisyEquations.DecisionHard, show (lwe (2 ^ 15) 976 1985 _).matrix = unif _ from rfl, unif_prod_unif] at hard
  have cost : 1 * S + 2 ^ 40 * gatesPerStep (2 ^ 15) ≤ S + 2 ^ 59 := by
    rw [gatesPerStep, Nat.clog_pow 2 15 one_lt_two]
    omega
  exact (reductions_preserve_hardness (X' := Samples (Fin 1985) (Fin 976) (2 ^ 15)) _ _ S ε).1 _ _ _ _
    (rounded_both_sides_numerical M) fun D small => hard D (small.mono cost)

end OneUnknown
