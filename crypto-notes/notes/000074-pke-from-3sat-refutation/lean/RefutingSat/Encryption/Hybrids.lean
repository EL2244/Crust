import RefutingSat.Circuits.Bitwise

/-!
# Hybrid arguments

Every step of the reduction loses a polynomial factor in size and advantage, so we measure both by a `budget`.
-/

noncomputable section
namespace RefutingSat
open Complexity Cryptography Function

variable {X Y ι Ω : Type} [Bits X] [Bits Y] {N d e S : ℕ} {ε : ℝ}

/-- Circuits of size `budget N d` tell the two laws apart with advantage at most the inverse of that size. -/
def Alike (N d : ℕ) (μ ν : Law X) : Prop := μ ≈[budget N d, 1 / budget N d] ν

theorem budget_pos (N d : ℕ) : (0 : ℝ) < budget N d := Nat.cast_pos.2 (by have := sixteen_le_budget N d; omega)

theorem indist_bind_support (ρ : Law Ω) {f g : Ω → Law X} (h : ∀ ω ∈ ρ.support, f ω ≈[S, ε] g ω) :
    ρ.bind f ≈[S, ε] ρ.bind g := fun D circ => by
  rw [Law.pr_bind, Law.pr_bind, ← Law.ex_sub]
  exact (ρ.abs_ex_le _).trans (ρ.ex_le_const_support fun ω mem => h ω mem D circ)

namespace Alike
variable {μ ν π μ' ν' : Law X}

theorem mono (h : Alike N e μ ν) (le : d ≤ e := by omega) : Alike N d μ ν :=
  Indist.mono h (budget_mono le_rfl le)
    (one_div_le_one_div_of_le (budget_pos N d) (Nat.cast_le.2 (budget_mono le_rfl le)))

theorem congr (h : Alike N d μ ν) (left : μ' = μ) (right : ν' = ν) : Alike N d μ' ν' := left ▸ right ▸ h

theorem symm (h : Alike N d μ ν) : Alike N d ν μ := Indist.symm h

/-- Polynomially many steps of a hybrid argument cost one level. -/
theorem of_steps {n : ℕ} (few : n ≤ N + 2) (h : μ ≈[budget N (d + 1), n * (1 / budget N (d + 1))] ν) :
    Alike N d μ ν := by
  refine h.mono (budget_mono le_rfl d.le_succ) ?_
  rw [mul_one_div, div_le_div_iff₀ (budget_pos _ _) (budget_pos _ _), one_mul]
  exact_mod_cast mul_le_budget (le_budget few) le_rfl

theorem trans (h : Alike N (d + 1) μ ν) (h' : Alike N (d + 1) ν π) : Alike N d μ π :=
  of_steps (n := 2) (by omega) ((Indist.trans h h').mono le_rfl (by push_cast; linarith))

theorem map {f : X → Y} (h : Alike N (d + 1) μ ν) (easy : Bitwise N d f) : Alike N d (μ.map f) (ν.map f) :=
  (Indist.map_local (s' := budget N d) h (fun j => (easy j).hasCirc)
    (by nlinarith [sq_le_budget_succ N d, sixteen_le_budget N d])).mono le_rfl
    (one_div_le_one_div_of_le (budget_pos N d) (Nat.cast_le.2 (budget_mono le_rfl d.le_succ)))

theorem bind (ρ : Law Ω) {f g : Ω → Law X} (h : ∀ ω ∈ ρ.support, Alike N d (f ω) (g ω)) :
    Alike N d (ρ.bind f) (ρ.bind g) := indist_bind_support ρ h

/-- A reduction may have coins of any distribution. -/
theorem reduce (h : Alike N (d + 1) μ ν) (coins : Law Ω) {f : Ω → X → Y} (easy : ∀ ω, Bitwise N d (f ω)) :
    Alike N d (μ.bind fun x => coins.map (f · x)) (ν.bind fun x => coins.map (f · x)) :=
  (bind coins fun ω _ => h.map (easy ω)).congr (Law.bind_comm ..) (Law.bind_comm ..)

end Alike

variable [Fintype ι]

/-- Let each block have its own coins, and otherwise depend only on the coins of blocks of higher rank. If each block
looks like a sample from `ideal i` when all other coins are fixed, then the blocks look like independent samples. -/
theorem indist_triangular (μ : Law Ω) (rank : ι → ℕ) {block : (ι → Ω) → ι → Ω → X} {ideal : ι → Law X}
    (acyclic : ∀ i ω ω', (∀ j, rank i < rank j → ω j = ω' j) → block ω i = block ω' i)
    (each : ∀ ω i, μ.map (block ω i) ≈[S, ε] ideal i) :
    ((μ.iid ι).map fun ω i => block ω i (ω i)) ≈[S, Fintype.card ι * ε] Law.pi ideal := by
  classical
  let mix (U : Finset ι) (ω : ι → Ω) (y : ι → X) : ι → X := U.piecewise (fun i => block ω i (ω i)) y
  have top (i : ι) : rank i ≤ ∑ j, rank j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have chain := Indist.chain_insert (s := S) (fun i => ∑ j, rank j - rank i) (e := fun _ => ε)
    (H := fun U => (μ.iid ι).bind fun ω => (Law.pi ideal).map (mix U ω)) ?_ Finset.univ
  · simpa [mix, Law.bind_pure_comp] using chain
  intro a U new lowest
  have real (ω y c) : mix (insert a U) (update ω a c) y = update (mix U ω y) a (block ω a c) := by
    have same (i) (le : rank a ≤ rank i) : block (update ω a c) i = block ω i :=
      acyclic i _ _ fun j lt => update_of_ne (by rintro rfl; omega) ..
    funext i
    by_cases eq : i = a
    · simp [mix, eq, same a le_rfl]
    by_cases mem : i ∈ U
    · simp [mix, eq, mem, same i (by have := lowest i mem; have := top a; omega)]
    · simp [mix, eq, mem]
  have step := Indist.bind (μ.iid ι) fun ω => Indist.bind (Law.pi ideal) fun y =>
    (each ω a).map_proj (f := update (mix U ω y) a) (.update a (.const _) .id)
  refine (congrArg₂ (Indist S ε) (Law.ext' fun φ => ?_) (Law.ext' fun φ => ?_)).mpr step
  · rw [Law.ex_bind, Law.ex_pi_update _ a]
    simp only [Law.ex_bind, Law.ex_map, real]
    exact Law.ex_congr _ fun ω => Law.ex_comm ..
  · simp only [Law.ex_bind, Law.ex_map, mix, U.update_piecewise_of_notMem _ _ new]
    exact Law.ex_congr _ fun ω => Law.ex_pi_update _ a _

/-- If a random function looks uniform at one more uniform seed, whatever its values at given seeds, then it looks
uniform at many independent seeds. -/
theorem indist_rows [Finite Ω] [Nonempty Ω] [Finite X] [Nonempty X] (programs : Law (Ω → X))
    (next : ∀ seeds : ι → Ω, (programs.bind fun G => law fun seed => (G ∘ seeds, G seed)) ≈[S, ε]
      programs.bind fun G => law fun y : X => (G ∘ seeds, y)) :
    (programs.bind fun G => law fun seeds : ι → Ω => G ∘ seeds) ≈[S, Fintype.card ι * ε] unif (ι → X) := by
  classical
  have chain := Indist.chain_insert (s := S) (fun _ : ι => 0) (e := fun _ => ε)
    (H := fun U => programs.bind fun G => ((unif Ω).iid ι).bind fun ω => ((unif X).iid ι).map (U.piecewise (G ∘ ω) ·))
    ?_ Finset.univ
  · simpa [Law.bind_pure_comp, law, unif_fun, Function.comp_def] using chain
  intro a U new _
  have real (G : Ω → X) (ω y c) :
      (insert a U).piecewise (G ∘ update ω a c) y = update (U.piecewise (G ∘ ω) y) a (G c) := by
    funext i
    by_cases eq : i = a <;> simp [Finset.piecewise, eq]
  have step := Indist.bind (((unif Ω).iid ι).prod ((unif X).iid ι)) fun c =>
    (next c.1).map_proj (f := fun p => update (U.piecewise p.1 c.2) a p.2)
      (.update a (.pi fun i => .ite _ ((IsProj.apply i).comp IsProj.id.fst) (.const _)) IsProj.id.snd)
  simp only [Law.bind_map, Law.bind_comm _ programs] at step
  refine (congrArg₂ (Indist S ε) (programs.bind_congr fun G => Law.ext' fun φ => ?_)
    (programs.bind_congr fun G => Law.ext' fun φ => ?_)).mpr step
  · rw [Law.ex_bind, Law.ex_pi_update _ a]
    simp only [Law.ex_bind, Law.ex_map, Law.ex_prod, ex_law, real]
    exact Law.ex_congr _ fun ω => Law.ex_comm ..
  · simp only [Law.ex_bind, Law.ex_map, Law.ex_prod, ex_law, U.update_piecewise_of_notMem _ _ new]
    exact Law.ex_congr _ fun ω => Law.ex_pi_update _ a _

end RefutingSat
