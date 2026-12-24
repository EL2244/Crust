import CipherToDecoding.Cipher.Basic

/-!
# The attacker's view as a function of the instance and the plaintexts
-/

noncomputable section
namespace CipherToDecoding.Search
open Complexity Cryptography

variable {E : Cipher} {q : ℕ}

/-- The matrices, and the plaintexts `P` with their ciphertexts. -/
def view (ω : E.Instance) (P : Fin q → Block E.n) : E.View q := (E.entries ω.2, fun i => (P i, E.encrypt ω (P i)))

theorem keyRecovery_eq (𝓛 : E.Ensemble) (q : ℕ) : E.keyRecovery 𝓛.matrices q =
    (𝓛.instances.prod (unif (Fin q → Block E.n))).map fun x => (view x.1 x.2, x.1.1) := Law.ext' fun φ => by
  simp only [Cipher.keyRecovery, Cipher.knownPairs, examples, Cipher.Ensemble.instances, view, Law.ex_bind, Law.ex_map,
    Law.ex_prod, ex_law]

variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] (μ : Law E.Instance)

/-- An event of the instance alone has the same probability when plaintexts are drawn too. -/
theorem pr_ignore_plaintexts (A : E.Instance → Prop) : ((μ.prod (unif X)).pr fun x => A x.1) = μ.pr A :=
  (Law.pr_prod' _ _ _).trans (Law.ex_const _ (μ.pr A))

/-- The plaintexts may be selected or rearranged in any way that leaves them uniform. -/
theorem pr_select_plaintexts {select : Y → X} (uniform : law select = unif X) (A : E.Instance × X → Prop) :
    ((μ.prod (unif Y)).pr fun x => A (x.1, select x.2)) = (μ.prod (unif X)).pr A := by
  rw [Law.pr_prod, Law.pr_prod]
  exact Law.ex_congr _ fun ω => pr_unif_comp uniform fun P => A (ω, P)

end CipherToDecoding.Search
