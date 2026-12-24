import AndGates.Circuits.Wires

/-!
# The early gates, and what the rest of the circuit reads

The input of a circuit is a key `ω` and a string `x`. We write out the early gates with their coefficients, and show that
the output is a function of some wires `ψ` of these gates: two for each late gate, and one more.
-/

namespace AndGates.Average

/-- A wire after `i` gates: a function of the key, plus a linear function of the string and of the gates. -/
structure Wire (Ω : Type) (q i : ℕ) where
  key : Ω → 𝔽₂
  input : Vec q →ₗ[𝔽₂] 𝔽₂
  gates : Vec i

/-- A sequence of AND gates, each with its two incoming wires. -/
inductive Gates (Ω : Type) (q : ℕ) : ℕ → Type
  | nil : Gates Ω q 0
  | gate {i : ℕ} (G : Gates Ω q i) (u v : Wire Ω q i) : Gates Ω q (i + 1)

variable {Ω : Type} {q M t : ℕ}

/-- The value of a wire, given the values `g` of the gates. -/
def Wire.eval (w : Wire Ω q M) (ω : Ω) (x : Vec q) (g : Vec M) : 𝔽₂ := w.key ω + w.input x + ∑ j, w.gates j * g j

/-- The values of the gates, with the last gate first. -/
def Gates.values : ∀ {M}, Gates Ω q M → Ω → Vec q → Vec M
  | _, nil, _, _ => 0
  | _, gate G u v, ω, x => Fin.cons (u.eval ω x (G.values ω x) * v.eval ω x (G.values ω x)) (G.values ω x)

/-- The function on a wire. -/
def Gates.wire (G : Gates Ω q M) (w : Wire Ω q M) (ω : Ω) (x : Vec q) : 𝔽₂ := w.eval ω x (G.values ω x)

/-- Some `2 t` early wires `ψ` determine the `t` late gates, one after another. With one more early wire, they determine
any given wire of the circuit. -/
theorem late_gates_read {X : Type} {W₀ W : Submodule 𝔽₂ (X → 𝔽₂)} (late : Reaches W₀ t W) :
    ∃ ψ : Fin (2 * t) → W₀, ∀ w ∈ W, ∃ w₀ : W₀, ∀ x y, (∀ j, (ψ j).1 x = (ψ j).1 y) → w₀.1 x = w₀.1 y → w x = w y := by
  induction late with
  | start => exact ⟨0, fun w hw => ⟨⟨w, hw⟩, fun _ _ _ h => h⟩⟩
  | @gate t W u v _ hu hv ih =>
    obtain ⟨ψ, ih⟩ := ih
    obtain ⟨u₀, hu⟩ := ih u hu
    obtain ⟨v₀, hv⟩ := ih v hv
    refine ⟨Fin.cons (α := fun _ => W₀) u₀ (Fin.cons v₀ ψ), fun w hw => ?_⟩
    obtain ⟨w, old, c, rfl⟩ := exists_eq_add_smul hw
    refine (ih w old).imp fun w₀ hw x y (same : ∀ j : Fin (2 * t + 1 + 1), _) h => ?_
    have rest (j : Fin (2 * t)) : (ψ j).1 x = (ψ j).1 y := same j.succ.succ
    simp [hw x y rest h, hu x y rest (same 0), hv x y rest (same (.succ 0))]

variable [AddCommGroup Ω] [Module 𝔽₂ Ω]

/-- A circuit can be written out with its coefficients. -/
theorem exists_gates {W : Submodule 𝔽₂ (Ω × Vec q → 𝔽₂)} (early : Reaches (affine (Ω × Vec q)) M W) :
    ∃ G : Gates Ω q M, ∀ f ∈ W, ∃ w, ∀ ω x, f (ω, x) = G.wire w ω x := by
  induction early with
  | start =>
    refine ⟨.nil, ?_⟩
    rintro _ ⟨l, c, rfl⟩
    exact ⟨⟨fun ω => l (ω, 0) + c, l ∘ₗ .inr .., 0⟩, fun ω x => by
      simp [Gates.wire, Wire.eval, add_right_comm _ c, ← map_add]⟩
  | gate _ hu hv ih =>
    obtain ⟨G, ih⟩ := ih
    obtain ⟨u, hu⟩ := ih _ hu
    obtain ⟨v, hv⟩ := ih _ hv
    refine ⟨G.gate u v, fun f hf => ?_⟩
    obtain ⟨f, old, c, rfl⟩ := exists_eq_add_smul hf
    obtain ⟨w, hw⟩ := ih f old
    refine ⟨⟨w.key, w.input, Fin.cons c w.gates⟩, fun ω x => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, hu, hv, hw, Gates.wire, Gates.values, Wire.eval,
      Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    ring

/-- The output of a circuit with `M + t` gates is a function of `2 t + 1` wires of its first `M` gates. -/
theorem exists_early_gates {g : Ω × Vec q → 𝔽₂} (h : HasAnds g (M + t)) :
    ∃ (G : Gates Ω q M) (ψ : Fin (2 * t + 1) → Wire Ω q M) (rest : Vec (2 * t + 1) → 𝔽₂),
      ∀ ω x, g (ω, x) = rest fun j => G.wire (ψ j) ω x := by
  obtain ⟨W, circuit, output⟩ := hasAnds_iff.1 h
  obtain ⟨W₀, early, late⟩ := circuit.split
  obtain ⟨read, determines⟩ := late_gates_read late
  obtain ⟨last, determines⟩ := determines g output
  obtain ⟨G, written⟩ := exists_gates early
  choose ψ hψ using fun j => written _ (Fin.cons (α := fun _ => W₀) last read j).2
  have factors : g.FactorsThrough fun p j => G.wire (ψ j) p.1 p.2 := fun p p' same =>
    have same (j) := (hψ j p.1 p.2).trans ((congrFun same j).trans (hψ j p'.1 p'.2).symm)
    determines p p' (fun j => same j.succ) (same 0)
  exact ⟨G, ψ, _, fun ω x => (factors.extend_apply 0 (ω, x)).symm⟩

end AndGates.Average
