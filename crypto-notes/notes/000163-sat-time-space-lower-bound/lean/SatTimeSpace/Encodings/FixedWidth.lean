import SatTimeSpace.Definitions.Formulas
/-!
# A text of fixed width determines its formula
-/
namespace SatTimeSpace
open ProofSystems (CNF)

variable {la la' : ℕ} {φ ψ : CNF ℕ}

theorem fixedWidth_eq (la : ℕ) (φ : CNF ℕ) :
    fixedWidth la φ = φ.flatMap fun C => C.flatMap fun l => l.2 :: binary la l.1 := by
  rw [fixedWidth, ← List.flatMap_id, List.flatMap_assoc]
  rfl

theorem length_literals (la : ℕ) (C : ProofSystems.Clause ℕ) :
    (C.flatMap fun l => l.2 :: binary la l.1).length = C.length * (la + 1) := by
  simp [binary, List.map_const']

theorem IsFixedSize.length (h : IsFixedSize la φ) :
    (fixedWidth la φ).length = 2 ^ la * (3 * (la + 1)) := by
  rw [fixedWidth_eq, List.length_flatMap, List.map_congr_left (g := fun _ => 3 * (la + 1))
    fun C hC => by rw [length_literals, (h.2 C hC).1]]
  simp [List.map_const', h.1]

/-- The length gives λ. -/
theorem IsFixedSize.width_eq (hφ : IsFixedSize la φ) (hψ : IsFixedSize la' ψ)
    (same : (fixedWidth la φ).length = (fixedWidth la' ψ).length) : la = la' := by
  have grows : StrictMono fun la => 2 ^ la * (3 * (la + 1)) := fun a b less =>
    Nat.mul_lt_mul'' (Nat.pow_lt_pow_right (by decide) less) (by omega)
  exact grows.injective (hφ.length.symm.trans (same.trans hψ.length))

/-- Items with codes of one length can be read back one by one. -/
theorem eq_of_flatMap_eq {α : Type} {f : α → List Bool} : ∀ {l m : List α}, l.length = m.length →
    (∀ a ∈ l, ∀ b ∈ m, (f a).length = (f b).length ∧ (f a = f b → a = b)) →
    l.flatMap f = m.flatMap f → l = m
  | [], [], _, _, _ => rfl
  | a :: l, b :: m, length, codes, same => by
    obtain ⟨equal, injective⟩ := codes a (.head _) b (.head _)
    obtain ⟨first, rest⟩ := List.append_inj same equal
    rw [injective first, eq_of_flatMap_eq (Nat.succ.inj length)
      (fun a ha b hb => codes a (.tail _ ha) b (.tail _ hb)) rest]

theorem eq_of_binary_eq {v w : ℕ} (hv : v < 2 ^ la) (hw : w < 2 ^ la)
    (same : binary la v = binary la w) : v = w := by
  rw [← Nat.mod_eq_of_lt hv, ← Nat.mod_eq_of_lt hw]
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases low : i < la
  · rw [List.map_inj_left.1 same i (List.mem_reverse.2 (List.mem_range.2 low))]
  · rw [decide_eq_false low, Bool.false_and, Bool.false_and]

theorem IsFixedSize.eq (hφ : IsFixedSize la φ) (hψ : IsFixedSize la' ψ)
    (same : fixedWidth la φ = fixedWidth la' ψ) : φ = ψ := by
  obtain rfl := hφ.width_eq hψ (congrArg _ same)
  rw [fixedWidth_eq, fixedWidth_eq] at same
  refine eq_of_flatMap_eq (hφ.1.trans hψ.1.symm) (fun C hC D hD => ?_) same
  have three := (hφ.2 C hC).1.trans (hψ.2 D hD).1.symm
  refine ⟨by rw [length_literals, length_literals, three],
    eq_of_flatMap_eq three fun l hl l' hl' => ⟨by simp [binary], fun same => ?_⟩⟩
  obtain ⟨sign, index⟩ := List.cons.inj same
  exact Prod.ext (eq_of_binary_eq ((hφ.2 C hC).2 l hl) ((hψ.2 D hD).2 l' hl') index) sign

theorem SAT₀.wellPosed {x : List Bool} (yes : SAT₀ x true) (no : SAT₀ x false) : False := by
  obtain ⟨_, φ, hφ, rfl, satisfiable⟩ := yes
  obtain ⟨_, ψ, hψ, same, unsatisfiable⟩ := no
  exact Bool.noConfusion (unsatisfiable.2 (hφ.eq hψ same ▸ satisfiable.1 rfl))

theorem xSAT₀.wellPosed {x : List Bool} (yes : xSAT₀ x true) (no : xSAT₀ x false) : False := by
  obtain ⟨_, φ, φ', hφ, hφ', rfl, satisfiable, -⟩ := yes
  obtain ⟨_, ψ, ψ', hψ, hψ', same, unsatisfiable, -⟩ := no
  -- The first formula is the first half of the text.
  have halves := congrArg List.length same
  rw [List.length_append, List.length_append, hφ'.length, hψ'.length, ← hφ.length,
      ← hψ.length] at halves
  have first := List.append_inj_left same (by omega)
  exact Bool.noConfusion (unsatisfiable.2 (hφ.eq hψ first ▸ satisfiable.1 rfl))

end SatTimeSpace
