import PlantedXor.Hybrids.Many

/-!
# Randomness spreads from gate to gate (Lemma 15.3, Step 7)

Each gate holds a pad for its own generator, and spills some of its secrets onto the generators of earlier gates. Once
those look uniform, its secrets are invisible and its own pad takes effect. So we move forwards through the circuit.
-/

noncomputable section
namespace PlantedXor.Garbling
open Complexity Cryptography Filter Function

section
variable {G B V O Y : Type} [Finite G] [DecidableEq G] [AddCommGroup V]

/-- Gate `g` has the secret data `ω g`. It shows its pad plus what was spilt on it, and something else besides. -/
def shown (view : G → B → V × O) (spill : (G → B) → G → V) (ω : G → B) : G → V × O :=
  fun g => ((view g (ω g)).1 + spill ω g, (view g (ω g)).2)

/-- What the gates in `U` show is replaced by independent samples of `ideal`. -/
def partlyIdeal (real : Law (G → Y)) (ideal : Law Y) (U : Finset G) : Law (G → Y) :=
  real.bind fun y => (ideal.iid G).map fun y' g => if g ∈ U then y' g else y g

/-- The same, with `y` in place of the view of the gate `g`. -/
def plugIn (all : G → V × O) (spilt : V) (ideals : G → V × O) (U : Finset G) (g : G) (y : V × O) : G → V × O :=
  fun g' => if g' = g then (y.1 + spilt, y.2) else if g' ∈ U then ideals g' else all g'

variable (ρ : Law B) (view : G → B → V × O) (spill : (G → B) → G → V) {U : Finset G} {g : G}

/-- If the gate `g` has spilt only on `U`, then its data enter only through its view. -/
theorem partlyIdeal_eq (ideal : Law (V × O)) (new : g ∉ U)
    (hidden : ∀ ω b, ∀ g' ∉ U, spill (update ω g b) g' = spill ω g') :
    partlyIdeal ((ρ.iid G).map (shown view spill)) ideal U = ((ρ.iid G).prod (ideal.iid G)).bind fun z =>
      (ρ.map (view g)).bind fun y => .pure (plugIn (shown view spill z.1) (spill z.1 g) z.2 U g y) := by
  refine Law.ext' fun φ => ?_
  simp only [partlyIdeal, Law.ex_bind, Law.ex_map, Law.ex_prod, Law.ex_pure]
  refine (Law.ex_pi_update _ g _).trans (Law.ex_congr _ fun ω => (Law.ex_comm _ _ _).trans ?_)
  refine Law.ex_congr _ fun ideals => Law.ex_congr _ fun b => congrArg φ (funext fun g' => ?_)
  by_cases eq : g' = g
  · simp [plugIn, shown, eq, new, hidden ω b g new]
  · by_cases mem : g' ∈ U
    · simp [plugIn, eq, mem]
    · simp [plugIn, shown, eq, mem, hidden ω b g' mem]

/-- A uniform pad hides what was spilt on it. -/
theorem partlyIdeal_insert [Finite V] (rest : Law O) :
    partlyIdeal ((ρ.iid G).map (shown view spill)) ((unif V).prod rest) (insert g U) =
      ((ρ.iid G).prod (((unif V).prod rest).iid G)).bind fun z =>
        ((unif V).prod rest).bind fun y => .pure (plugIn (shown view spill z.1) (spill z.1 g) z.2 U g y) := by
  refine Law.ext' fun φ => ?_
  simp only [partlyIdeal, Law.ex_bind, Law.ex_map, Law.ex_prod, Law.ex_pure]
  refine Law.ex_congr _ fun ω => (Law.ex_pi_update _ g _).trans (Law.ex_congr _ fun ideals => ?_)
  refine (Law.ex_prod _ _ _).trans ((ex_unif_comp (law_add_right (spill ω g)) _).symm.trans ?_)
  refine Law.ex_congr _ fun v => Law.ex_congr _ fun o => congrArg φ (funext fun g' => ?_)
  by_cases eq : g' = g <;> simp [plugIn, eq]

end

variable {D : ℕ} {α : Type} [Setting D α] {X G B V O : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (G a)]
  [∀ a, Fintype (G a)] [∀ a, Coded (B a)] [∀ a, Coded (O a)] [∀ a, Coded (V a)] [∀ a, AddCommGroup (V a)]
  [∀ a, Finite (V a)]

/-- If the view of each gate, taken alone, looks like a uniform pad and an independent sample of `rest`, and gates spill
only on gates of lower rank, then all of them together look like that. -/
theorem cascade {ρ : ∀ a, Law (B a)} {rest : ∀ a, Law (O a)} (view : ∀ a, X a → G a → B a → V a × O a)
    (spill : ∀ a, X a → (G a → B a) → G a → V a) (rank : ∀ a, G a → ℕ)
    (backwards : ∀ a x ω ω' g, (∀ g', rank a g < rank a g' → ω g' = ω' g') → spill a x ω g = spill a x ω' g)
    (one : Hybrid (fun a (p : X a × G a) => (ρ a).map (view a p.1 p.2)) fun a _ => (unif (V a)).prod (rest a))
    (hG : Listed code G) (add : PAdd code V) (uniform : PUniform code V) (hρ : PApprox code ρ) (hrest : PApprox code rest)
    (hview : Fast₃ view) (hspill : Fast₃ spill) (hrank : Fast rank) :
    Hybrid (fun a x => ((ρ a).iid (G a)).map (shown (view a x) (spill a x)))
      fun a _ => ((unif (V a)).prod (rest a)).iid (G a) := by
  classical
  refine (Hybrid.one_by_one hG rank hrank (fun a x =>
    partlyIdeal (((ρ a).iid (G a)).map (shown (view a x) (spill a x))) ((unif (V a)).prod (rest a))) ?_).congr
    (fun a x => by simp only [partlyIdeal, Finset.notMem_empty, ite_false, Law.map_const]; rfl)
    fun a x => by simp only [partlyIdeal, Finset.mem_univ, ite_true, Law.bind_const, Law.map_id]
  refine one.reduce (fun a _ => ((ρ a).iid (G a)).prod (((unif (V a)).prod (rest a)).iid (G a)))
    (fun _ p _ => (p.1, p.2.1.2))
    (fun a p z y => .pure (plugIn (shown (view a p.1) (spill a p.1) z.1) (spill a p.1 z.1 p.2.1.2) z.2 p.2.1.1 p.2.1.2 y))
    (.of_forall fun a p => partlyIdeal_eq _ _ _ _ p.2.2.1 fun ω b g later => ?_)
    (.of_forall fun a p => partlyIdeal_insert _ _ _ _)
  exact backwards a _ _ _ g fun g' lt => update_of_ne (fun eq : g' = p.2.1.2 => later (p.2.2.2 g (eq ▸ lt))) _ _

end PlantedXor.Garbling
