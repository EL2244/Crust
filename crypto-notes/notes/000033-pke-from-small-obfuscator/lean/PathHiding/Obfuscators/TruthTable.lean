import PathHiding.Obfuscators.FromMaps

/-!
# The trivial obfuscator

Printing the truth table is correct and perfectly secure, and it takes one universal circuit for each entry.
-/

noncomputable section
namespace PathHiding
open Complexity Cryptography

theorem truthTable_obfuscator (L : Level) [L.IsStandard] : ObfuscatorWithExponent 1 L := by
  obtain ⟨t, ht, entry⟩ : ∃ t, PBound enc t ∧
      UCirc enc (fun (a : ℕ × ℕ) (p : Description a.1 a.2 × Str a.1) => Description.run p.1 p.2) t := by
    have hl : PTime enc fun a : ℕ × ℕ => a.1 := PTime.self.fst
    have hs : PTime enc fun a : ℕ × ℕ => a.2 := PTime.self.snd
    exact PTime.uCirc (by ptime) (by ptime) (by ptime)
  have hl := tableBudget_inputs
  have hs := tableBudget_gates
  have inputs : Listed tableBudget fun a => Str a.1 := .cube hl tableBudget_table.pbound
  have table : UCirc tableBudget (fun a (p : Description a.1 a.2 × Str 0) => Description.run p.1)
      fun a => Fintype.card (Str a.1) * t a :=
    .pi_const inputs <| (entry.pull (fun p : Σ a : ℕ × ℕ, Str a.1 => p.1) tableBudget_self.weaken).comp_proj
      (f := fun (p : Σ a : ℕ × ℕ, Str a.1) (q : Description p.1.1 p.1.2 × Str 0) => (q.1, p.2)) (by ptime)
  refine .intro (R := fun _ => Str 0) (Θ := fun a => Str a.1 → Str a.2) zero_le_one (fun _ c _ => c.run)
    (fun _ T x => T x) (.cube (.const 0)) (.arrow inputs (.cube hs)) table (by ptime) (ht.add PTime.self.snd.pbound)
    (fun a => by simp [mul_add]) (fun _ _ _ => rfl) fun k =>
      Level.of_exponential (.of_forall fun s l _ c c' same => (Indist.of_eq (by rw [same])).mono le_rfl (by positivity))
        fun _ _ _ _ _ h hS hε l hl c c' same => (h l hl c c' same).mono hS hε

end PathHiding
