import PathHiding.Obfuscators.Exponent
import PathHiding.Obfuscators.Universal
import Shared.Complexity.PolyTime.Bits.Renaming
import Shared.Complexity.PolyTime.Calculus.Budget
import Shared.Complexity.PolyTime.Circuit.Sized

/-!
# Giving an obfuscator by two maps

An obfuscator is most easily described by its two maps, with coins and programs in any spaces of strings. This file
numbers the positions of these spaces and writes the two circuits. The parameter `a` is the pair `(l, s)`.
-/

noncomputable section
namespace PathHiding
open Complexity Cryptography

private theorem exists_netlist_of_uCirc {α : Type} {e : α → Tree} {ι ι' κ : α → Type} [∀ a, Coded (ι a)]
    [∀ a, Finite (ι a)] [∀ a, Coded (ι' a)] [∀ a, Finite (ι' a)] [∀ a, Coded (κ a)] [∀ a, Finite (κ a)] {t : α → ℕ}
    {f : ∀ a, (ι a → F2) × (ι' a → F2) → κ a → F2} (h : UCirc e f t) (hκ : Listed e κ) :
    ∃ C : ∀ a, Netlist (ι a ⊕ ι' a) (κ a), PTime e C ∧ (∀ a, (C a).1 ≤ t a) ∧
      ∀ a x y, (C a).run (Sum.elim x y) = f a (x, y) := by
  obtain ⟨g, C, hC, run⟩ := h
  let φ (a) : (Σ _ : ι a, Idx F2) ⊕ (Σ _ : ι' a, Idx F2) → ι a ⊕ ι' a := Sum.elim (fun i => .inl i.1) fun j => .inr j.1
  obtain ⟨size, op, left, right, out⟩ := hC.relabel (φ := φ) (ψ := fun a (j : κ a) => ⟨j, ()⟩) (by unfold φ; ptime)
    (PTime.var.sigmaMk (δ := fun _ _ => Idx F2) (.const ()))
  refine ⟨fun a => ⟨g a, (C a).rename (φ a) fun j => ⟨j, ()⟩⟩,
    PTree.node size (ptime_gates (.lam (.fin size) op) (.lam (.fin size) left) (.lam (.fin size) right) (.lam hκ out)),
    fun a => (run a).1, fun a x y => ((C a).run_rename _ _ _).trans (funext fun j => ?_)⟩
  have input : (fun i => Sum.elim x y (φ a i)) = bits (x, y) := funext fun i => by cases i <;> rfl
  exact congrFun ((congrArg _ input).trans ((run a).2 _)) ⟨j, ()⟩

/-- Time polynomial in this code is time polynomial in `s` and `2 ^ l`. -/
abbrev tableBudget : ℕ × ℕ → Tree := budgetOn enc Prod.fst

theorem tableBudget_self : PTime tableBudget fun a => a := ptree_budgetOn
theorem tableBudget_inputs : PTime tableBudget fun a => a.1 := tableBudget_self.fst
theorem tableBudget_gates : PTime tableBudget fun a => a.2 := tableBudget_self.snd
theorem tableBudget_table : PTime tableBudget fun a => 2 ^ a.1 := ptime_budgetOn

variable {R Θ : ℕ × ℕ → Type} [∀ a, Bits (R a)] [∀ a, Coded (R a)] [∀ a, Coded (Idx (R a))] [∀ a, AddCommGroup (R a)]
  [∀ a, LinearBits (R a)] [∀ a, Finite (R a)] [∀ a, Bits (Θ a)] [∀ a, Coded (Θ a)] [∀ a, Coded (Idx (Θ a))]
  [∀ a, AddCommGroup (Θ a)] [∀ a, LinearBits (Θ a)]

/-- The map `obf` has a circuit of size `t` that can be written down. Its coins, gates and outputs number `2 ^ (γ l)` times
a polynomial `w`. -/
theorem ObfuscatorWithExponent.intro {γ : ℝ} {L : Level} [L.IsStandard] {t w : ℕ × ℕ → ℕ} (nonneg : 0 ≤ γ)
    (obf : ∀ a : ℕ × ℕ, Description a.1 a.2 → R a → Θ a) (eval : ∀ a : ℕ × ℕ, Θ a → Str a.1 → Str a.2)
    (hR : PSpace tableBudget R) (hΘ : PSpace tableBudget Θ)
    (circuit : UCirc tableBudget (fun a (p : Description a.1 a.2 × R a) => obf a p.1 p.2) t)
    (time : PTime (ext tableBudget fun a => Θ a × Str a.1) fun p => eval p.1 p.2.1 p.2.2) (hw : PBound enc w)
    (work : ∀ a, (len (R a) + t a + len (Θ a) : ℕ) ≤ (2 : ℝ) ^ (γ * a.1) * w a)
    (correct : ∀ a c ρ, eval a (obf a c ρ) = Description.run c)
    (secure : ∀ k, L fun s S ε => ∀ l ≤ k * Nat.log 2 s, ∀ c c' : Description l s, c.run = c'.run →
      law (obf (l, s) c) ≈[S, ε] law (obf (l, s) c')) : ObfuscatorWithExponent γ L := by
  have hl := tableBudget_inputs
  have hs := tableBudget_gates
  have coins := PTime.len hR.idx
  have length := PTime.len hΘ.idx
  obtain ⟨φ, -, hφ, -⟩ := hR.idx.exists_isRenaming
  obtain ⟨write, read, hwrite, hread, inverse⟩ : ∃ (write : ∀ a, Θ a → Str (len (Θ a))) (read : ∀ a, Str (len (Θ a)) → Θ a),
      UProj tableBudget write ∧ PTime (ext tableBudget fun a => Str (len (Θ a))) (fun p => read p.1 p.2) ∧
        ∀ a θ, read a (write a θ) = θ :=
    let ⟨ψ, hψ, hψ', _⟩ := hΘ.idx.exists_isRenaming
    ⟨fun a => ψ a, fun a => (ψ a).symm, hψ, (hψ'.uCirc (s := fun _ => 0)).ptime (.cube length) hΘ,
      fun a => (ψ a).symm_apply_apply⟩
  obtain ⟨C, hC, size, runC⟩ := exists_netlist_of_uCirc
    (f := fun a (p : Description a.1 a.2 × Str (len (R a))) => write a (obf a p.1 ((φ a).symm p.2)))
    (hwrite.comp_circ (circuit.comp_proj (UProj.id.fst.prodMk (hφ.comp UProj.id.snd)))) (.fin length)
  obtain ⟨D, hD, runD⟩ := exists_netlist (e := tableBudget) (fun a (z : Fin (len (Θ a)) ⊕ Fin a.1 → F2) =>
    eval a (read a fun i => z (.inl i)) fun i => z (.inr i)) (by ptime) (by ptime) (by ptime)
  obtain ⟨c, hc⟩ := exists_le_pow_of_pbound
    (((PBound.const 4).mul (((PTime.self.fst.addNat PTime.self.snd).addNat PTime.self.snd).pbound.pow 2)).add hw)
  refine ⟨c, fun l s => ⟨_, _, C (l, s), D (l, s)⟩,
    (polyTimeIn_pow_iff (.const 2) PTime.self.fst).2 (CircuitObfuscator.ptime_mk coins length hC hD),
    fun l s => ⟨?_, fun c ρ => funext fun x => ?_⟩, fun k => Level.imp (secure k)
      (fun _ _ _ _ _ h hS hε l hl c c' same => (h l hl c c' same).mono hS hε)
      (.of_forall fun s S ε h l hl c c' same => ?_)⟩
  · have one : (1 : ℝ) ≤ 2 ^ (γ * l) := Real.one_le_rpow one_le_two (mul_nonneg nonneg l.cast_nonneg)
    calc _ ≤ ((4 * (l + s + s) ^ 2 : ℕ) : ℝ) + (len (R (l, s)) + t (l, s) + len (Θ (l, s)) : ℕ) := by
          rw [← Nat.cast_add, Nat.cast_le]
          have := size (l, s)
          simp only [CircuitObfuscator.work]
          omega
      _ ≤ (2 : ℝ) ^ (γ * l) * (4 * (l + s + s) ^ 2 + w (l, s) : ℕ) := by
          rw [Nat.cast_add _ (w (l, s)), mul_add]
          exact add_le_add (le_mul_of_one_le_left (Nat.cast_nonneg _) one) (work (l, s))
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hc l s) (by linarith)
  · exact (congrFun (runD (l, s)) _).trans <|
      (congrArg (eval (l, s) · x) ((congrArg _ (runC (l, s) c ρ)).trans (inverse _ _))).trans
        (congrFun (correct (l, s) c _) x)
  · have output (c) : (law fun ρ => (C (l, s)).run (Sum.elim c ρ)) = (law (obf (l, s) c)).map (write (l, s)) :=
      (law_congr (runC (l, s) c)).trans (law_equiv (φ (l, s)).symm fun ρ => write (l, s) (obf (l, s) c ρ))
    have alike := (h l hl c c' same).map_proj (hwrite.isProj (l, s))
    rwa [← output, ← output] at alike

end PathHiding
