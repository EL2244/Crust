import Shared.Cryptography.Indist

/-! # Replacing columns by random strings, one at a time -/

noncomputable section
namespace AlekhnovichSize
open Complexity Cryptography
open Fintype (card)

variable {Ω X Y J : Type} [Bits X] [Bits Y] [Fintype J] {S T t : ℕ} {ε : ℝ} {μ : Law X} {f : X → Ω → Y}

private theorem hybrid {ρ ρ' : J → Law Ω}
    (h : ∀ j, ((ρ j).bind fun ω => μ.map fun x => (x, f x ω)) ≈[T, ε] (ρ' j).bind fun ω => μ.map fun x => (x, f x ω))
    (small : ∀ ω, HasCirc (f · ω) t) (size : S + card J * t ≤ T) :
    ((Law.pi ρ).bind fun ω => μ.map fun x => (x, fun j => f x (ω j))) ≈[S, card J * ε]
      (Law.pi ρ').bind fun ω => μ.map fun x => (x, fun j => f x (ω j)) := by
  classical
  let mixed (U : Finset J) (j : J) := if j ∈ U then ρ j else ρ' j
  let world (κ : J → Law Ω) := (Law.pi κ).bind fun ω => μ.map fun x => (x, fun j => f x (ω j))
  have one (κ : J → Law Ω) (a : J) (ν : Law Ω) : world (Function.update κ a ν) = (Law.pi κ).bind fun ω =>
      (ν.bind fun w => μ.map fun x => (x, f x w)).map fun p => (p.1, fun j => if j = a then p.2 else f p.1 (ω j)) := by
    simp only [world, Law.pi_update, Law.bind_bind, Law.map_bind, Law.bind_map, Law.map_map, Function.update_apply,
      apply_ite (f _)]
  have step (a : J) (U : Finset J) (out : a ∉ U) : world (mixed (insert a U)) ≈[S, ε] world (mixed U) := by
    rw [show mixed (insert a U) = Function.update (mixed U) a (ρ a) by
      funext j; by_cases same : j = a <;> simp [mixed, same]]
    conv_rhs => rw [← Function.update_eq_self a (mixed U), show mixed U a = ρ' a from ite_eq_right out]
    rw [one, one]
    refine Indist.bind _ fun ω => (h a).map ((IsProj.id.fst.hasCirc (s := 0)).prodMk (HasCirc.pi_const (s := t) fun j => ?_))
      (by omega)
    split_ifs
    exacts [IsProj.id.snd.hasCirc, (small _).comp_proj IsProj.id.fst]
  simpa [mixed, world] using
    Indist.chain_insert (fun _ => 0) (H := fun U => world (mixed U)) (fun a U out _ => step a U out) Finset.univ

/-- **The hybrid argument.** Each column is computed from a public `x` and from coins of its own. If each looks like a sample
from `ν`, then together they look like independent samples. -/
theorem indist_columns {ρ : J → Law Ω} {ν : Law Y}
    (h : ∀ j, (μ.bind fun x => (ρ j).map fun ω => (x, f x ω)) ≈[T, ε] μ.prod ν)
    (small : ∀ ω, HasCirc (f · ω) t) (size : S + card J * t ≤ T) :
    ((Law.pi ρ).bind fun ω => μ.map fun x => (x, fun j => f x (ω j))) ≈[S, card J * ε] μ.prod (ν.iid J) := by
  have swap {A B : Type} (κ : Law A) (g : X → A → B) : (κ.bind fun a => μ.map (g · a)) = μ.bind fun x => κ.map (g x) :=
    Law.bind_comm ..
  have := hybrid (μ := μ) (f := fun x => Sum.elim (f x) id) (ρ := fun j => (ρ j).map .inl) (ρ' := fun _ => ν.map .inr)
    (ε := ε) (fun j => by rw [swap, swap]; exact h j) (by rintro (ω | y); exacts [small ω, (IsProj.const y).hasCirc]) size
  rw [Law.pi_map, Law.pi_map, Law.map_bind, Law.map_bind, swap (ν.iid J)] at this
  exact this

end AlekhnovichSize
