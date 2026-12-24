import BeyondAlekhnovich.Garbling.Form
import BeyondAlekhnovich.Garbling.Hiding
import BeyondAlekhnovich.Garbling.Pads

/-!
# The reduction and what it outputs

The reduction is given a circuit, but not the key `c` or the bit `τ`. It builds the garbled form and outputs the list
`T` of its coefficients together with its constant term plus `T(s')`, for a uniform `s'`. Here we show that this output
is `(T, T(s) + E + τ K)`, where the noise `E` can be drawn before the pads that make `T` look uniform. Everything in
this file is an identity between laws.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity Cryptography Filter Shared

/-- The public list after garbling: `wires` uniform elements, followed by the lists of `gates` independent gate pads. -/
def garbledList {κ V : Type} [Finite V] [Nonempty V] (wires gates : ℕ) (lists : Law (κ → V)) :
    Law (Fin wires ⊕ Fin gates × κ → V) :=
  (unif (Fin wires → V)).bind fun T => (lists.iid (Fin gates)).map fun G => Sum.elim T fun p => G p.1 p.2

namespace Garbling
open PadData (view)

variable {κ κ' V V₁ V₂ : Type} {a s : ℕ}

/-- Whatever the key is, the selected pads and the others are two independent lists of independent pads. -/
theorem ex_selected {I A : Type} [Finite I] (μ : Law A) (c : I → F2) (φ : (I → A) → (I → A) → ℝ) :
    ((μ.iid (I × F2)).ex fun x => φ (fun v => x (v, c v)) fun v => x (v, c v + 1)) =
      (μ.iid I).ex fun x => (μ.iid I).ex fun y => φ x y := by
  have ne (b : F2) : b ≠ b + 1 := by rcases F2.eq_zero_or_one b with rfl | rfl <;> decide
  have inj : Function.Injective (Sum.elim (fun v => (v, c v)) fun v => (v, c v + 1)) := by
    rintro (v | v) (v' | v') h <;> obtain ⟨rfl, h⟩ := Prod.mk.inj h
    exacts [rfl, absurd h (ne _), absurd h.symm (ne _), rfl]
  exact congrArg (·.ex fun x => φ (fun v => x (.inl v)) fun v => x (.inr v))
    ((Law.pi_map_comp (fun _ : I × F2 => μ) inj).trans (Law.pi_sumElim _))

/-- The lists of the gate pads and the coefficients of the wires, as one list. -/
def assemble (p : (Fin s → κ' → V) × (Fin a ⊕ Fin s → V)) : Fin (a + s) ⊕ Fin s × κ' → V :=
  Sum.elim (fun i => p.2 (finSumFinEquiv.symm i)) fun q => p.1 q.1 q.2

theorem assemble_affine [Finite κ'] [Bits V] : IsAffine (assemble (a := a) (s := s) (κ' := κ') (V := V)) :=
  affine_sumElim (.pi fun _ => (IsAffine.apply _).comp IsAffine.id.snd)
    (.pi fun q => (IsAffine.apply q.2).comp ((IsAffine.apply q.1).comp IsAffine.id.fst))

theorem map_assemble [Finite V] [Nonempty V] (lists : Law (κ' → V)) :
    ((lists.iid (Fin s)).prod (unif (Fin a ⊕ Fin s → V))).map assemble = garbledList (a + s) s lists := by
  refine Law.ext' fun φ => ?_
  rw [Law.ex_map, Law.ex_prod', garbledList, Law.ex_bind, ← ex_unif_equiv (finSumFinEquiv.arrowCongr (.refl V))]
  rfl

variable [Fintype κ] [Fintype κ'] [AddCommGroup V] [Module F2 V] [AddCommGroup V₁] [Module F2 V₁] [AddCommGroup V₂]
  [Module F2 V₂]

/-- A uniform secret absorbs any combination of the list. -/
theorem ex_absorb {T : κ → V} {e e' : V} (h : e - e' ∈ Submodule.span F2 (Set.range T)) (φ : V → ℝ) :
    ((unif (κ → F2)).ex fun r => φ (combine T r + e)) = (unif (κ → F2)).ex fun r => φ (combine T r + e') := by
  obtain ⟨r₀, h⟩ := (Fintype.range_linearCombination F2 T).ge h
  refine Eq.trans (Law.ex_congr _ fun r => congrArg φ ?_) (ex_unif_comp (law_add_right r₀) fun r => φ (combine T r + e'))
  show Fintype.linearCombination F2 T r + e = Fintype.linearCombination F2 T (r + r₀) + e'
  rw [map_add, h]
  abel

/-- What garbling starts from, at one value of the security parameter. The circuit has `a` inputs and `s` gates. -/
structure Parts (a s : ℕ) (κ κ' : Type) (B : V₁ →ₗ[F2] V₂ →ₗ[F2] V) where
  /-- The input pads `(G, ψ, E)`. -/
  input : Law (PadData κ V)
  /-- The gate pads `(G, Y)`. -/
  gate : Law ((κ' → V) × V)
  /-- The factors `(P, Q)` of the noise of a gate pad. -/
  factors : (κ' → V) × V → V₁ × V₂
  /-- The encryption scheme whose ciphertexts are circuits. -/
  encrypt : Str a → (Output (Fin a) κ → F2) → Law (AndCircuit (Fin a) s (Output (Fin a) κ))

namespace Parts
variable {B : V₁ →ₗ[F2] V₂ →ₗ[F2] V} (S : Parts a s κ κ' B) (K : V) (c : Str a) (g : AndCircuit (Fin a) s (Output (Fin a) κ))
  (selected other : Fin a → PadData κ V)

/-- The garbled form for the gate pads `y` and the masks `R`. -/
def garble (y : Fin s → (κ' → V) × V) (R : Fin s → V₁ × V₂) : Wire (Fin a) s → V :=
  form B g K c (fun v => view (selected v)) (fun v => view (other v)) (fun w => (y w).2) (fun w => S.factors (y w)) R

/-- The public list `T`. -/
def list (y : Fin s → (κ' → V) × V) (R : Fin s → V₁ × V₂) : Fin (a + s) ⊕ Fin s × κ' → V :=
  assemble (fun w => (y w).1, fun x => S.garble K c g selected other y R (some x))

/-- The law of `T` when the *shifted* masks `R` are given. They are the factors of the gates' noise. -/
def listGiven (z : Wire (Fin a) s → F2) (R : Fin s → V₁ × V₂) : Law (Fin (a + s) ⊕ Fin s × κ' → V) :=
  (S.gate.iid (Fin s)).bind fun y => (S.input.iid (Fin a)).map fun other =>
    S.list K c g selected other y (R - shift g (fun w => S.factors (y w)) z)

variable {c g selected} in
/-- Up to a combination of `T`, the constant term is the noise plus `τ K`. -/
theorem constant_term {τ : F2} {z : Wire (Fin a) s → F2} (run : IsRun g c (message τ c fun v => (selected v).2.1) z)
    {y : Fin s → (κ' → V) × V} (pads : ∀ w, ∃ ψ, (y w).2 = combine (y w).1 ψ + B (S.factors (y w)).1 (S.factors (y w)).2)
    {R R' : Fin s → V₁ × V₂} (shifted : R' + shift g (fun w => S.factors (y w)) z = R) :
    S.garble K c g selected other y R' none - (∑ v, (selected v).2.2 + ∑ w, B (R w).1 (R w).2 + τ • K) ∈
      Submodule.span F2 (Set.range (S.list K c g selected other y R')) := by
  choose ψ pads using pads
  have true_value : value z (S.garble K c g selected other y R') = ∑ w, z (some (.inr w)) • combine (y w).1 (ψ w) +
      (∑ v, (selected v).2.2 + ∑ w, B (R w).1 (R w).2 + τ • K) := by
    rw [garble, value_form (run := run), shifted]
    simp only [view, add_add_cancel_left, fun w => sub_eq_of_eq_add (pads w)]
  have expand (A : Wire (Fin a) s → V) : A none = value z A - ∑ x, z (some x) • A (some x) :=
    eq_sub_of_add_eq (by rw [show value z A = ∑ x, z x • A x from rfl, Fintype.sum_option, run.one, one_smul])
  rw [expand (S.garble K c g selected other y R'), true_value, sub_right_comm, add_sub_cancel_right]
  exact sub_mem
    (sum_mem fun w _ => Submodule.smul_mem _ _ (sum_mem fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr (w, i), rfl⟩)))
    (sum_mem fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl (finSumFinEquiv x), by
      simp only [list, assemble, Sum.elim_inl, Equiv.symm_apply_apply]⟩))

variable [Finite V₁] [Finite V₂]

/-- The gate pads, the masks and the vector `s'`. -/
def coins : Law ((Fin s → (κ' → V) × V) × (Fin s → V₁ × V₂) × (Fin (a + s) ⊕ Fin s × κ' → F2)) :=
  (S.gate.iid (Fin s)).prod ((unif _).prod (unif _))

/-- The output `(T, T(s') + A₀)`. -/
def output (ω : (Fin s → (κ' → V) × V) × (Fin s → V₁ × V₂) × (Fin (a + s) ⊕ Fin s × κ' → F2)) :=
  (S.list K c g selected other ω.1 ω.2.1,
    combine (S.list K c g selected other ω.1 ω.2.1) ω.2.2 + S.garble K c g selected other ω.1 ω.2.1 none)

/-- The whole experiment. The key `c` and the bit `τ` are used only to make the circuit `g`. -/
def experiment (τ : F2) : Law ((Fin (a + s) ⊕ Fin s × κ' → V) × V) :=
  (S.input.iid (Fin a × F2)).bind fun x =>
    ((unif (Str a)).bind fun c => S.encrypt c (message τ c fun v => (x (v, c v)).2.1)).bind fun g =>
      S.coins.map (S.output K 0 g (fun v => x (v, 0)) fun v => x (v, 1))

/-- The pads that are not selected may be drawn after the circuit. -/
theorem experiment_eq (τ : F2) : S.experiment K τ =
    (unif (Str a)).bind fun c => (S.input.iid (Fin a)).bind fun selected =>
      (S.encrypt c (message τ c fun v => (selected v).2.1)).bind fun g =>
        (S.input.iid (Fin a)).bind fun other => S.coins.map (S.output K c g selected other) := by
  refine Law.ext' fun φ => ?_
  simp only [experiment, Law.ex_bind]
  refine (Law.ex_comm ..).trans (Law.ex_congr _ fun c => ?_)
  have same (x : Fin a × F2 → PadData κ V) (g) :
      S.output K 0 g (fun v => x (v, 0)) (fun v => x (v, 1)) =
        S.output K c g (fun v => x (v, c v)) fun v => x (v, c v + 1) := by
    have forms (y R) : S.garble K c g (fun v => x (v, c v)) (fun v => x (v, c v + 1)) y R =
        S.garble K 0 g (fun v => x (v, 0)) (fun v => x (v, 1)) y R := form_without_key B g K c _ _ R fun p => view (x p)
    funext ω
    simp only [output, list, forms]
  simp only [same]
  exact (ex_selected S.input c fun x y => (S.encrypt c (message τ c fun v => (x v).2.1)).ex fun g =>
    (S.coins.map (S.output K c g x y)).ex φ).trans (Law.ex_congr _ fun _ => Law.ex_comm ..)

variable {c g selected} in
/-- **Step 2.** The output is a noisy combination of `T` with a uniform secret, and its noise can be drawn first. -/
theorem output_eq {τ : F2} {z : Wire (Fin a) s → F2} (run : IsRun g c (message τ c fun v => (selected v).2.1) z)
    (pads : ∀ y ∈ S.gate.support, ∃ ψ, y.2 = combine y.1 ψ + B (S.factors y).1 (S.factors y).2) :
    ((S.input.iid (Fin a)).bind fun other => S.coins.map (S.output K c g selected other)) =
      (unif (Fin s → V₁ × V₂)).bind fun R =>
        noisy (S.listGiven K c g selected z R) (Law.pure (∑ v, (selected v).2.2 + ∑ w, B (R w).1 (R w).2 + τ • K)) := by
  refine Law.ext' fun φ => ?_
  simp only [coins, noisy, listGiven, Law.ex_bind, Law.ex_map, Law.ex_prod, Law.ex_pure]
  rw [Law.ex_comm (S.input.iid (Fin a)), Law.ex_comm (unif (Fin s → V₁ × V₂))]
  refine Law.ex_congr_support _ fun y hy => Eq.trans (Law.ex_congr _ fun other => ?_) (Law.ex_comm ..)
  refine Eq.trans (Law.ex_congr _ fun R => ?_) (ex_unif_comp (law_add_right (shift g (fun w => S.factors (y w)) z)) _)
  simp only [add_sub_cancel_right]
  exact ex_absorb (S.constant_term K other run (fun w => pads _ (Law.mem_support_pi.1 hy w)) (R' := R) rfl)
    fun Y => φ (S.list K c g selected other y R, Y)

omit [Finite V₁] [Finite V₂] in
theorem output_affine [Bits V] [LinearBits V] (ω) : IsAffine fun g => S.output K c g selected other ω :=
  have garble : IsAffine fun g => S.garble K c g selected other ω.1 ω.2.1 := form_affine B K c _ _ _ _ _
  have list : IsAffine fun g => S.list K c g selected other ω.1 ω.2.1 :=
    assemble_affine.comp (.prodMk (.const _) (.pi fun x => (IsAffine.apply (some x)).comp garble))
  list.prodMk (.add (.sum _ fun i => .const_smul _ ((IsAffine.apply i).comp list)) ((IsAffine.apply none).comp garble))

end Parts
end Garbling

end BeyondAlekhnovich
