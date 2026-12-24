import ThreeXors.Background.Probability.HybridOverSubspaces
import ThreeXors.IndependentFactors.Rows.CombinationsOfColumns
import ThreeXors.IndependentFactors.ShallowCircuit.AffineFormsInWires

/-! # Embedding the hint problem into columns

The first half of Proposition 16.22. The reduction turns an instance of the hint problem into a program with selection
tables, and these into a tuple of forms. The coefficients of the forms are the columns, and the values of the wires are
the unknown multipliers. The security of the selection lets us assume that the inactive tables are uniform. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.Keys

variable {X V Car W J Rh P K Θ : Type} [Fintype X] [Fintype V] [Fintype Car] [Fintype W] [Fintype J] [Bits Rh]
  [Bits P] [Finite P] [Nonempty P] [Finite K] [Nonempty K] [Bits K] [Finite Θ] [Nonempty Θ]

/-- The columns of a tuple of forms, together with its value: the left side of (16.2). -/
def Form.view (val : W → Table X) (θ : J → Form X W) : (W → J → Table X) × (J → Table X) :=
  (fun u j => θ j (some u), fun j => Form.eval val (θ j))

omit [Fintype X] [Fintype J] in
/-- The value of a tuple of forms is its constant term plus a combination of its columns. -/
theorem Form.view_eq (val : W → Table X) (θ : J → Form X W) :
    view val θ = (fun u j => θ j (some u), (fun j => θ j none) + comb val fun u j => θ j (some u)) := by
  refine Prod.ext rfl (funext fun j => ?_)
  simp [view, eval, comb, mul_comm]

/-- The view has a small circuit if the forms are affine in the input and the values have degree at most 4 in it. -/
private theorem hasCirc_view {α : Type} [Bits α] {val : α → W → Table X} {θ : α → J → Form X W} {n : ℕ}
    (hval : DegLE val 4) (hθ : DegLE θ 1) (lenIn : len α < n) (lenOut : len (J → Form X W) ≤ n) (hn : 8 ≤ n) :
    HasCirc (fun x => Form.view (val x) (θ x)) (n ^ 7) := by
  have coef (j u) : DegLE (fun x => θ x j u) 1 := degLE_pi.1 (degLE_pi.1 hθ j) u
  have cols : DegLE (fun x u j => θ x j (some u)) 5 :=
    degLE_pi.2 fun u => degLE_pi.2 fun j => (coef j _).mono (by omega)
  have value : DegLE (fun x j => Form.eval (val x) (θ x j)) 5 := degLE_pi.2 fun j =>
    (((coef j none).mono (by omega)).add (.sum Finset.univ fun u _ => (coef j (some u)).mul (degLE_pi.1 hval u))).congr
      fun _ => rfl
  have total : len (W → J → Table X) + len (J → Table X) = len (J → Form X W) := by
    simp only [len_fun (ι := W), len_fun (ι := J), len_fun (ι := Option W), Fintype.card_option]
    ring
  have size : len (J → Form X W) * ((len α + 1) ^ 5 * 7) ≤ n * (n ^ 5 * n) := by gcongr <;> omega
  rw [← total, Nat.add_mul] at size
  exact ((hasCirc_of_degLE cols).prodMk (hasCirc_of_degLE value)).mono (size.trans_eq (by ring : _ = n ^ 7))

/-- To find the distribution of a small function `F` of a sample `R`, one may replace `R` by an indistinguishable `R'`
and then fix a part `ξ` of its coins. -/
private theorem onSet_of_ideal {Ω U Ξ Z α M : Type} [Finite Ω] [Nonempty Ω] [Finite U] [Nonempty U] [Finite Ξ]
    [Nonempty Ξ] [Finite Z] [Nonempty Z] [Bits α] [AddCommGroup M] [Module (Table X) M] [Bits M]
    [Pointwise (Table X) M] {A : K → Table X} {R : Ω × U → α} {R' : Ξ × Z → α} {F : Θ → α → M} {ν : Law M}
    {s s' t : ℕ} {ε δ : ℝ} (close : law R ≈[s, ε] law R') (small : ∀ θ, HasCirc (F θ) t) (hs : s' + t ≤ s)
    (ideal : ∀ ξ, onSet A (law fun p : Z × Θ => F p.2 (R' (ξ, p.1))) ≈[s', δ] onSet A ν) :
    onSet A (law fun p : U × Ω × Θ => F p.2.2 (R (p.2.1, p.1))) ≈[s', ε + δ] onSet A ν := by
  have pass : (law fun p : (Ω × U) × Θ => F p.2 (R p.1)) ≈[s', ε] law fun p : (Ξ × Z) × Θ => F p.2 (R' p.1) :=
    Indist.law_prod' fun θ => close.map (small θ) hs
  have fixed := onSet_bind (unif Ξ) ideal
  rw [Law.bind_const, ← law_prod fun p : Ξ × Z × Θ => F p.2.2 (R' (p.1, p.2.1)),
    ← law_equiv (Equiv.prodAssoc ..)] at fixed
  rw [law_left_comm, ← law_equiv (Equiv.prodAssoc ..)]
  exact (indist_onSet pass A).trans fixed

/-- Forms `θ` that are affine in the program and its selection tables embed the hint problem into columns. The main
hypothesis, `ideal`, is (16.2): if the inactive tables are uniform, then the columns look uniform next to the value,
which looks like a sample of `D`. The forms may have wires of their own, whose `value` is a polynomial of degree at most
4 in the wires and coefficients of the program. -/
theorem Carries.embedding {φ : Rh × (V → F2) → V → P} {win : Car → Finset X} {pair : Car → V × V} {w : Wiring Car}
    {n s s' : ℕ} {ε δ : ℝ} (h : Carries φ win pair w n s ε) (v₀ : V) (C : Columns (Table X) (J → Table X) W)
    {D : Law (J → Table X)} {A : K → Table X}
    (θ : Θ → w.Coef X V × (Car → F2 × F2 → Table X) → J → Form X W) (hθ : ∀ ω, DegLE (θ ω) 1)
    (value : (w.Wire V → Table X) × w.Coef X V → W → Table X) (hvalue : DegLE value 4)
    (mem : ∀ κ c val out, Wiring.Runs win κ c val out →
      (∀ u, value (val, κ) u ∈ C.coeff u) ∧ value (val, κ) C.main = c v₀ • 1)
    (ideal : ∀ κ c val out, Wiring.Runs win κ c val out →
      onSet A (law fun p : (∀ i, F2 × F2 → Bl (win i)) × Θ =>
        Form.view (value (val, κ)) (θ p.2 (κ, plantPair pair c out fun i b => p.1 i b))) ≈[s', δ]
        onSet A ((unifOn C.ranges).prod D))
    (lenIn : len ((w.Wire V → Table X) × w.Coef X V × (Car → F2 × F2 → Table X)) < n)
    (lenOut : len (J → Form X W) ≤ n) (hn : 8 ≤ n) (hs : s' + n ^ 7 ≤ s) :
    ∃ (Θ' : Type) (_ : Finite Θ') (_ : Nonempty Θ'), Nonempty (C.Embedding D A
      (fun (i : Rh × (V → F2)) u => (i.1, plant₂ (φ i) i.2 u)) (·.2 v₀) Θ' (n ^ 7) s' (ε + δ)) := by
  obtain ⟨Ω, _, _, make, circ, h⟩ := h
  choose val Ξ _ _ κ val' live real runs close using h
  -- The reduction runs the selecting circuit `make` and applies `θ` to its output.
  refine ⟨Ω × Θ, inferInstance, inferInstance, ⟨{
    cols := fun p y u j => θ p.2 (make p.1 y) j (some u)
    const := fun p y j => θ p.2 (make p.1 y) j none
    value := fun i u p => value (val i.1 i.2 (p.1, u), (make p.1 (i.1, plant₂ (φ i) i.2 u)).1)
    circ := fun p => ?_
    value_mem := fun i u p => let ⟨_, run⟩ := real i.1 i.2 (p.1, u); (mem _ _ _ _ run).1
    value_main := fun i u p => let ⟨_, run⟩ := real i.1 i.2 (p.1, u); (mem _ _ _ _ run).2
    hidden := fun ⟨ρ, c⟩ => ?_ }⟩⟩
  -- Its size: `make` is followed by an affine map.
  · have forms := (hasCirc_of_degLE (hθ p.2)).comp (circ p.1)
    refine (IsProj.comp_circ (g := fun f : J → Form X W => (fun u j => f j (some u), fun j => f j none))
      (by fun_prop) forms).mono ?_
    rw [len_prod] at lenIn
    calc _ ≤ n * (n ^ 1 * 3) + n := by gcongr; omega
      _ ≤ n ^ 2 * 8 := by nlinarith
      _ ≤ n ^ 2 * n ^ 5 := Nat.mul_le_mul_left _ (hn.trans (Nat.le_self_pow (by omega) n))
      _ = n ^ 7 := by ring
  -- The view is a small function of the values of the wires, the program and the selection tables.
  let F (t : Θ) (z : (w.Wire V → Table X) × w.Coef X V × (Car → F2 × F2 → Table X)) :=
    Form.view (value (z.1, z.2.1)) (θ t z.2)
  have small (t : Θ) : HasCirc (F t) (n ^ 7) :=
    hasCirc_view (hvalue.comp_affine (by fun_prop)) ((hθ t).comp_affine (by fun_prop)) lenIn lenOut hn
  -- So we may make the inactive tables uniform, fix the program, and use the hypothesis `ideal`.
  have hidden := onSet_of_ideal (A := A) (close ρ c) small hs fun ξ => by
    simpa only [F] using ideal _ _ _ _ (runs ρ c ξ)
  simpa only [F, Form.view_eq] using hidden

end Pke.Keys
