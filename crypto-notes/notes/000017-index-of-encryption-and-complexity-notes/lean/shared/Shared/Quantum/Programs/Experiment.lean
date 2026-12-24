import Shared.Quantum.Programs.Measuring
import Shared.Probability.Uniform

/-! # Circuits as random functions

A circuit reads a classical input and has a classical outcome. To amplify it, we run it, act on the outcome, run it backwards,
and reflect about its starting state. Only the qubits that this does not restore need take part in the reflection. They form its
work register, whose length is counted beside the gates. -/

noncomputable section
namespace Shared.Quantum
open Matrix Complexity Assertion
open scoped Kronecker
variable [Model] {X Y O O' J W W' T T' : Type} [Register X] [Register Y] [Register O] [Register O'] [Register J] [Register W]
  [Register W'] [Register T] [Register T'] {c g g' q q' : ℝ}

/-- A circuit of `g` gates reads `x` and measures the register `W` with the projectors `N H x`. -/
def Measures (g : ℝ) (N : Oracle → X → O → Op W) : Prop :=
  ∃ (J : Type) (_ : Register J) (V : Oracle → X → Matrix (O × J) W ℂ), Reads g V ∧
    ∀ H x o y w, (V H x * N H x o) y w = if y.1 = o then V H x y w else 0

namespace Measures
variable {N : Oracle → X → O → Op W}

theorem mono : Measures g N → g ≤ g' → Measures g' N
  | ⟨J, _, V, reads, h⟩, le => ⟨J, _, V, reads.mono le, h⟩

theorem nonneg : Measures g N → 0 ≤ g
  | ⟨_, _, _, reads, _⟩ => Runs.nonneg reads

theorem isResolution (h : Measures g N) (H : Oracle) (x : X) : IsResolution (N H x) := by
  obtain ⟨J, _, V, reads, h⟩ := h
  have move o : V H x * N H x o = proj (·.1 = o) * V H x := by ext y w; simp [h, proj]
  have cancel {A B : Op W} (e : V H x * A = V H x * B) : A = B := by
    simpa only [← Matrix.mul_assoc, (reads.isIsometry H x).conjTranspose_mul, Matrix.one_mul] using congrArg ((V H x)ᴴ * ·) e
  have mul o o' : N H x o * N H x o' = if o = o' then N H x o else 0 := cancel (by
    rw [← Matrix.mul_assoc, move, Matrix.mul_assoc, move, ← Matrix.mul_assoc, proj_mul_proj]
    split_ifs with e
    · simp only [e, move, and_self]
    · have never (y : O × J) : ¬(y.1 = o ∧ y.1 = o') := fun both => e (both.1.symm.trans both.2)
      simp [proj, never])
  refine ⟨fun o => .of_isHermitian ?_ (by rw [mul, ite_eq_left rfl]), fun o o' ne => by rw [mul, ite_eq_right ne], cancel ?_⟩
  · have : N H x o = (V H x)ᴴ * (proj (·.1 = o) * V H x) := by
      rw [← move, ← Matrix.mul_assoc, (reads.isIsometry H x).conjTranspose_mul, Matrix.one_mul]
    rw [this]; simp [IsHermitian, Matrix.mul_assoc]
  · ext y w; simp [Matrix.mul_sum, Matrix.sum_apply, h]

/-- Measuring and then acting on the outcome is the same as acting first. -/
theorem commute {V : Matrix (O × J) W ℂ} {N : O → Op W} (h : ∀ o y w, (V * N o) y w = if y.1 = o then V y w else 0)
    (S : O → Matrix T' T ℂ) : V ⊗ₖ (1 : Op T') * ∑ o, N o ⊗ₖ S o = controlled (fun y : O × J => S y.1) * V ⊗ₖ (1 : Op T) := by
  ext y z
  simp only [Matrix.mul_sum, ← mul_kronecker_mul, Matrix.sum_apply, kroneckerMap_apply, h, Matrix.one_mul]
  simp [mul_apply, controlled_apply, Fintype.sum_prod_type, one_apply, mul_comm]

/-- Compute the outcome, use it, and uncompute it. -/
theorem use {S : Oracle → X × O → Matrix T' T ℂ} (h : Measures g N) (hS : Reads c S) :
    Reads (2 * g + c) fun H x => ∑ o, N H x o ⊗ₖ S H (x, o) := by
  obtain ⟨J, _, V, reads, h⟩ := h
  have forward := (reads.kronecker (runs_one (α := T)).reads).andThen
    (((hS.fst (Y := J)).wire IsWiring.assoc.symm).uncurry)
  exact ((reads.kronecker (runs_one (α := T')).reads).cancel
    (forward.congr fun H x => (commute (h H x) fun o => S H (x, o)).symm)).mono (by linarith)

/-- Two measurements, of which the second reads the outcome of the first. -/
theorem pair {N' : Oracle → X × O → O' → Op W'} (h : Measures g N) (h' : Measures g' N') :
    Measures (g + g') fun H x (o : O × O') => N H x o.1 ⊗ₖ N' H (x, o.1) o.2 := by
  obtain ⟨J, _, V, reads, h⟩ := h
  obtain ⟨J', _, V', reads', h'⟩ := h'
  have both := (reads.kronecker (runs_one (α := W')).reads).andThen (((reads'.fst (Y := J)).wire IsWiring.assoc.symm).uncurry)
  refine ⟨J × J', _, fun H x => of fun y w => V H x (y.1.1, y.2.1) w.1 * V' H (x, y.1.1) (y.1.2, y.2.2) w.2,
    ((both.rewire IsWiring.exchange .refl).mono (by linarith)).congr fun H x => ?_, fun H x o y w => ?_⟩
  · ext y w; simp [mul_apply, controlled_apply, Fintype.sum_prod_type (α₁ := O × J), one_apply, mul_comm]
  · trans (V H x * N H x o.1) (y.1.1, y.2.1) w.1 * (V' H (x, y.1.1) * N' H (x, o.1) o.2) (y.1.2, y.2.2) w.2
    · simp only [mul_apply, Finset.sum_mul_sum, Fintype.sum_prod_type, of_apply, kroneckerMap_apply]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · by_cases e : y.1.1 = o.1 <;> simp [h, e, h', Prod.ext_iff]

/-- Forgets a part of the outcome. -/
theorem forget (h : Measures g N) {e : O' × Y ≃ O} (he : IsWiring e) : Measures g fun H x o => ∑ r, N H x (e (o, r)) := by
  obtain ⟨J, _, V, reads, h⟩ := h
  refine ⟨Y × J, _, _, reads.rewire (IsWiring.assoc.symm.trans (he.prod .refl)) .refl, fun H x o y w => ?_⟩
  rw [Matrix.mul_sum, Matrix.sum_apply]
  refine (Finset.sum_congr rfl fun r _ => h H x (e (o, r)) (e (y.1, y.2.1), y.2.2) w).trans ?_
  by_cases same : y.1 = o <;> simp [same]

/-- A unitary, and then a measurement of the whole register. -/
theorem of_unitary {U : Oracle → X → Op W} (h : Reads g U) : Measures g fun H x o => (U H x)ᴴ * (proj (· = o) * U H x) := by
  refine ⟨Unit, _, _, h.rewire IsWiring.withUnit.symm .refl, fun H x o y w => ?_⟩
  change (U H x * _) y.1 w = _
  rw [← Matrix.mul_assoc, (h.isIsometry H x).mul_conjTranspose]
  simp [proj]

end Measures

/-- A circuit of `g` gates with a work register of `q` qubits reads `x`, and its outcome has the law `K H x`. -/
def Gives (g q : ℝ) (K : Oracle → X → Law O) : Prop :=
  ∃ (W : Type) (_ : Register W) (start : W) (N : Oracle → X → O → Op W), Measures g N ∧ len W ≤ q ∧
    ∀ H x o, N H x o start start = (K H x).mass o

namespace Gives
variable {K : Oracle → X → Law O}

theorem mono : Gives g q K → g ≤ g' → q ≤ q' → Gives g' q' K
  | ⟨W, _, w, N, h, short, law⟩, hg, hq => ⟨W, _, w, N, h.mono hg, short.trans hq, law⟩

theorem congr {K' : Oracle → X → Law O} (h : Gives g q K) (e : ∀ H x, K H x = K' H x) : Gives g q K' := funext₂ e ▸ h

theorem nonneg : Gives g q K → 0 ≤ g ∧ 0 ≤ q
  | ⟨_, _, _, _, h, short, _⟩ => ⟨h.nonneg, (Nat.cast_nonneg _).trans short⟩

theorem pair {K' : Oracle → X × O → Law O'} : Gives g q K → Gives g' q' K' →
    Gives (g + g') (q + q') fun H x => (K H x).bind fun o => (K' H (x, o)).map (o, ·)
  | ⟨W, _, w, N, h, short, law⟩, ⟨W', _, w', N', h', short', law'⟩ =>
    ⟨W × W', _, (w, w'), _, h.pair h', by rw [len_prod]; push_cast; linarith, fun H x o => by
      rw [Law.mass_bind, Law.ex_eq_sum_mass, Finset.sum_eq_single o.1 (fun a _ ne => by simp [Law.mass_map, Prod.ext_iff, ne]) (by simp),
        Law.mass_map_of_injective _ (f := (o.1, ·)) (fun _ _ e => congrArg Prod.snd e) o.2]
      simp [law, law']⟩

theorem forget {e : O ≃ O' × Y} (he : IsWiring e) : Gives g q K → Gives g q fun H x => (K H x).map fun o => (e o).1
  | ⟨W, _, w, N, h, short, law⟩ => ⟨W, _, w, _, h.forget he.symm, short, fun H x o => by
      rw [Law.mass_map, Law.pr_eq_sum_fiber _ _ fun o => (e o).2, Matrix.sum_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun r _ => (law _ _ _).trans (congrArg _ (Law.pr_congr _ fun a => ?_))
      rw [Equiv.eq_symm_apply, Prod.ext_iff, and_comm]⟩

/-- Reads only a part of a longer input. -/
theorem ignore {e : Y ≃ X × T} (he : IsWiring e) : Gives g q K → Gives g q fun H y => K H (e y).1
  | ⟨W, _, w, N, ⟨J, _, _, reads, h⟩, short, law⟩ =>
    ⟨W, _, w, fun H y => N H (e y).1, ⟨J, _, _, (reads.fst (Y := T)).wire he, fun H _ => h H _⟩, short, fun H _ => law H _⟩

/-- A classical computation restores all its qubits, whatever garbage it leaves on the way. -/
theorem of_classical {f : Oracle → X → O × J} (h : Reads g fun H x => (basisMap fun _ => f H x : Matrix (O × J) Unit ℂ)) :
    Gives g 0 fun H x => .pure (f H x).1 := by
  refine ⟨Unit, _, (), fun H x o => if (f H x).1 = o then 1 else 0, ⟨J, _, _, h, fun H x o y w => ?_⟩, by simp [len_unit],
    fun H x o => ?_⟩
  · by_cases e : y = f H x <;> by_cases e' : (f H x).1 = o <;> simp [e, e', basisMap_apply]
  · by_cases e : (f H x).1 = o <;> simp [Law.mass_pure, e]

theorem of_circuit {f : X → O} {s : ℕ} (h : HasCirc f s) : Gives (8 * s + 2 ^ 9 * len O) 0 fun _ x => .pure (f x) :=
  (of_classical (f := fun _ x => (f x, ())) (((reads_copy.comap h).rewire IsWiring.withUnit.symm .refl).congr fun _ x => by
    ext y w; simp [basisMap_apply, Prod.ext_iff])).mono (by linarith [Nat.cast_nonneg (α := ℝ) (len O)]) le_rfl

theorem of_computes {f : X → O} : Computes c f → Gives (2 * c) 0 fun _ x => .pure (f x)
  | ⟨s, h, cost⟩ => (of_circuit h).mono (by linarith [Nat.cast_nonneg (α := ℝ) s, Nat.cast_nonneg (α := ℝ) (len X)]) le_rfl

theorem bind {K' : Oracle → X × O → Law O'} (h : Gives g q K) (h' : Gives g' q' K') :
    Gives (g + g') (q + q') fun H x => (K H x).bind fun o => K' H (x, o) :=
  ((h.pair h').forget .comm).congr fun H x => by simp [Law.bind_map, Law.map_map, Law.map_id]

theorem map {f : O → O'} (h : Gives g q K) (hf : Computes c f) : Gives (g + 2 * c) q fun H x => (K H x).map f :=
  (h.bind ((of_computes hf).ignore .comm)).mono le_rfl (add_zero q).le

/-- A unitary on a basis state, and then a measurement of the whole register. -/
theorem of_unitary {U : Oracle → X → Op W} (h : Reads g U) (start : W) :
    ∃ K : Oracle → X → Law W, Gives g (len W) K ∧ ∀ H x E, (K H x).pr E = outcomeProb (U H x *ᵥ ket start) E := by
  have total H x : ∑ a, ‖(U H x *ᵥ ket start) a‖ ^ 2 = 1 := (h.isIsometry H x).isState_mulVec (isState_ket start)
  refine ⟨fun H x => .ofMass _ (fun _ => sq_nonneg _) (total H x),
    ⟨W, _, start, _, .of_unitary h, le_rfl, fun H x o => ?_⟩, fun H x E => ?_⟩
  · rw [Law.mass_ofMass, mul_apply]
    simp [proj, Complex.conj_mul']
  · classical
    rw [Law.pr_eq, Law.ex_ofMass, outcomeProb_eq]
    simp

/-- Fair coins. -/
theorem coins (ι : Type) [Fintype ι] [DecidableEq ι] : Gives (Fintype.card ι) (Fintype.card ι) fun _ (_ : X) => unif (ι → Bool) := by
  obtain ⟨K, h, law⟩ := of_unitary (X := X) (Runs.pi fun _ : ι => runs_hadamard).reads fun _ => false
  refine (h.mono (by simp) (by simp [len_fun, len_bool])).congr fun H x => Law.eq_unif_of_mass_eq fun a b => ?_
  have flat (c : Bool) : hadamardOp c false = hadamardOp false false := by cases c <;> rfl
  simp [Law.mass_def, law, outcomeProb_single, tensorPi_apply, flat (a _), flat (b _)]

/-- The circuit, run once. -/
theorem program (h : Gives g q K) : ∃ p : Program X O, p.cost ≤ g + q ∧
    ∀ H x E, outcomeProb (p.op H *ᵥ ket x) (fun y => E y.1) = (K H x).pr E := by
  classical
  obtain ⟨W, _, w, N, ⟨J, _, V, reads, h⟩, short, law⟩ := h
  refine ⟨.withOutput (((creates_ket w).append X).andThen reads) _ (IsWiring.assoc.symm.trans .comm),
    (add_comm _ _).trans_le (by linarith), fun H x E => ?_⟩
  have one o : outcomeProb (V H x *ᵥ ket w) (·.1 = o) = (K H x).mass o := by
    have := congrFun₂ (congrArg (· * N H x o) (reads.isIsometry H x).conjTranspose_mul) w w
    simp only [Matrix.one_mul, law, Matrix.mul_assoc] at this
    rw [← Complex.ofReal_inj, ← this, mul_apply, outcomeProb_eq, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun y _ => by by_cases e : y.1 = o <;> simp [h, e, Complex.conj_mul']
  rw [Law.pr_eq_sum, Finset.sum_filter]
  simp only [← one]
  rw [← outcomeProb_comp]
  refine (outcomeProb_comp_equiv ((controlled (V H) * append X (ket w)) *ᵥ ket x) (fun y => E y.2.1)
    ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodComm _ _))).trans ?_
  have : (controlled (V H) * append X (ket w)) *ᵥ ket x = tensor (ket x) (V H x *ᵥ ket w) := by
    rw [← mulVec_mulVec, append_mulVec, tensor_ket]
    ext y
    by_cases e : y.1 = x <;> simp [controlled_apply, ket_apply, e]
  simpa only [this, true_and, outcomeProb_true, normSq_ket, one_mul] using
    outcomeProb_tensor (ket x) (V H x *ᵥ ket w) (fun _ => True) fun y => E y.1

end Gives
end Shared.Quantum
