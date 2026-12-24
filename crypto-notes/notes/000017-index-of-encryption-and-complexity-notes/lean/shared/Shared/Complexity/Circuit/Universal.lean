import Shared.Complexity.PolyTime.Circuit.Netlist
import Shared.Complexity.Classes.Recognized

/-! Descriptions of a fixed length, and universal circuits of polynomial size. -/

noncomputable section

namespace Complexity

variable {α : Type} {e : α → Tree} {β ι κ : α → Type} [∀ a, Coded (β a)] [∀ a, Coded (ι a)] [∀ a, Coded (κ a)]

/-- Values with short codes can be written on a fixed number of bits, and read back. -/
theorem Recognized.exists_fixed_length (h : Recognized e β) {b : α → ℕ} (hb : PBound e b) :
    ∃ (ℓ : α → ℕ) (write : ∀ a, β a → Fin (ℓ a) → F2) (read : ∀ a, (Fin (ℓ a) → F2) → Option (β a)), PTime e ℓ ∧
      (PTime (ext e β) fun p => write p.1 p.2) ∧ (PTime (ext e fun a => Fin (ℓ a) → F2) fun p => read p.1 p.2) ∧
      ∀ a x, codeLength x ≤ b a → read a (write a x) = some x := by
  obtain ⟨ℓ, hℓ, le⟩ := hb.exists_ptime
  refine ⟨ℓ, fun a x i => F2.ofBool ((encode x).getD i false), fun a y => ofPrefix (β a) (List.ofFn fun i => F2.toBool (y i)),
    hℓ, by ptime, by ptime, fun a x hx => ?_⟩
  have fits : (encode x).length ≤ ℓ a := hx.trans (le a)
  refine (congrArg _ (List.ext_getElem (by simp; omega) fun i _ _ => ?_)).trans
    (ofPrefix_append x (List.replicate (ℓ a - (encode x).length) false))
  by_cases hi : i < (encode x).length <;> simp [List.getElem_append, hi]

/-- **Universal circuits.** One circuit, written down in polynomial time, evaluates every circuit of at most `s` gates from a
description of a fixed length. -/
theorem exists_universal_netlist [∀ a, Finite (ι a)] [∀ a, Finite (κ a)] {s : α → ℕ} (hι : Listed e ι) (hκ : Listed e κ)
    (hs : PTime e s) : ∃ (ℓ : α → ℕ) (describe : ∀ a, Netlist (ι a) (κ a) → Fin (ℓ a) → F2) (U : ∀ a, Netlist (Fin (ℓ a) ⊕ ι a) (κ a)),
      PTime e ℓ ∧ (PTime (ext e fun a => Netlist (ι a) (κ a)) fun p => describe p.1 p.2) ∧ PTime e U ∧
      ∀ a (C : Netlist (ι a) (κ a)), C.1 ≤ s a → ∀ x, (U a).run (Sum.elim (describe a C) x) = C.run x := by
  have short : Bounded e fun a => Σ k : Fin (s a + 1), Gates (ι a) (κ a) k :=
    .sigma (Listed.fin hs.succ) (.gates (hι.pull _ ptree_ext).bounded (hκ.pull _ ptree_ext) (.finVal .var))
  obtain ⟨b, hb, le⟩ := short
  have known : Recognized e fun a => Netlist (ι a) (κ a) :=
    .sigma .nat (.gates (.of_listed (hι.pull _ ptree_ext)) (hκ.pull _ ptree_ext) .var)
  obtain ⟨ℓ, write, read, hℓ, hwrite, hread, back⟩ := known.exists_fixed_length hb
  obtain ⟨U, hU, run⟩ := PTime.exists_netlist (e := e) (ι := fun a => Fin (ℓ a) ⊕ ι a) (κ := κ)
    (f := fun a z => (read a fun i => z (.inl i)).elim (fun _ => 0) fun C => C.run fun i => z (.inr i)) (by ptime)
  refine ⟨ℓ, write, U, hℓ, hwrite, hU, fun a C hC x => ?_⟩
  have := back a C ((codeLength_eq C).trans_le (le a ⟨⟨C.1, Nat.lt_succ_of_le hC⟩, C.2⟩))
  exact (congrFun (run a) _).trans (congrArg (Option.elim · _ _) this)

end Complexity
