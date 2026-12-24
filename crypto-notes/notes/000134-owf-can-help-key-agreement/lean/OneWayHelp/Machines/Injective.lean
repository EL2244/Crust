import OneWayHelp.Definitions.Helper

/-!
# An oracle shows the whole object

`BlackBox F` says that a machine answers the queries to `F O`. That would say too little if some part of `F O` could not
be queried. Here we check that each kind of oracle in the statements is determined by its answers.
-/

noncomputable section
namespace OneWayHelp
open Complexity Cryptography Function

theorem eq_of_sumMap_eq {X X' Y Y' : Type} {f f' : X → Y} {g g' : X' → Y'} (h : Sum.map f g = Sum.map f' g') :
    f = f' ∧ g = g' := by simpa [funext_iff] using h

theorem ask_injective_pair {Ω Ω' : Type} [Oracle Ω] [Oracle Ω'] (h : Injective (ask (Ω := Ω)))
    (h' : Injective (ask (Ω := Ω'))) : Injective (ask (Ω := Ω × Ω')) := fun _ _ eq =>
  Prod.ext (h (eq_of_sumMap_eq eq).1) (h' (eq_of_sumMap_eq eq).2)

theorem ask_injective_family {ι : Type} [Coded ι] {Θ : ι → Type} [∀ i, Oracle (Θ i)]
    (h : ∀ i, Injective (ask (Ω := Θ i))) : Injective (ask (Ω := ∀ i, Θ i)) := fun _ _ eq =>
  funext fun i => h i (funext fun q => eq_of_heq (Sigma.mk.inj (congrFun eq ⟨i, q⟩)).2)

theorem ask_injective_bool : Injective (ask (Ω := Bool)) := fun _ _ eq => congrFun eq ()

theorem ask_injective_function {ℓ : ℕ} : Injective (ask (Ω := Str ℓ → Str ℓ)) := injective_id

theorem ask_injective_eavesdropper : Injective (ask (Ω := Eavesdropper)) := injective_id

theorem ask_injective_exchange : Injective (ask (Ω := Exchange)) := by
  rintro ⟨_, _, ⟨_, _⟩, ⟨_, _⟩⟩ ⟨_, _, ⟨_, _⟩, ⟨_, _⟩⟩ eq
  obtain ⟨numbers, parties⟩ := eq_of_sumMap_eq eq
  obtain ⟨alice, bob⟩ := eq_of_sumMap_eq parties
  obtain ⟨size, messages⟩ := Prod.mk.inj (congrFun numbers ())
  simp only [Exchange.mk.injEq, Party.mk.injEq]
  exact ⟨size, messages, eq_of_sumMap_eq alice, eq_of_sumMap_eq bob⟩

theorem ask_injective_attack {κ : Param} : Injective (ask (Ω := Attack κ)) := fun _ _ eq =>
  congrArg₂ Attack.mk (eq_of_sumMap_eq eq).1 (eq_of_sumMap_eq eq).2

theorem ask_injective_helper {κ : Param} : Injective (ask (Ω := Helper κ)) := by
  rintro ⟨⟩ ⟨⟩ eq
  obtain ⟨alice, bob⟩ := eq_of_sumMap_eq eq
  obtain ⟨genA, alice⟩ := eq_of_sumMap_eq alice
  obtain ⟨row, alice⟩ := eq_of_sumMap_eq alice
  obtain ⟨list, dec⟩ := eq_of_sumMap_eq alice
  obtain ⟨genB, bob⟩ := eq_of_sumMap_eq bob
  obtain ⟨col, bob⟩ := eq_of_sumMap_eq bob
  rw [Helper.mk.injEq]
  exact ⟨genA, row, list, dec, genB, col, eq_of_sumMap_eq bob⟩

end OneWayHelp
