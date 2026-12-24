import AddingPhases.Circuits.Registers
import AddingPhases.Circuits.Runs

/-!
# Unitaries between registers

From here on the qubits have no names. Circuits are combined by products and tensor products, and wiring is free.
-/

noncomputable section
namespace AddingPhases
open Complexity Matrix Function Shared.Quantum
open scoped Kronecker

variable {N X X' Y Y' Z W : Type} [Register X] [Register X'] [Register Y] [Register Y'] [Register Z] [Register W]

/-- A circuit of `s` gates in `d` layers, with no ancillas, applies `U o` when the oracles are `o`. Its qubits are read as the
register `X` at the start and as `Y` at the end. -/
def Applies (kind : N → OracleKind) (U : Tables kind → Matrix Y X ℂ) (s d : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (inp : ι ≃ Idx X) (out : ι ≃ Idx Y) (V : Tables kind → Op (ι → Bool)),
    Runs kind V s d ∧ ∀ o y x, U o y x = V o (toQubits y ∘ out) (toQubits x ∘ inp)

theorem toQubits_comp_bijective {ι : Type} (e : ι ≃ Idx X) : Bijective fun x : X => toQubits x ∘ e :=
  (e.symm.arrowCongr (.refl Bool)).bijective.comp toQubits_bijective

namespace Applies
variable {kind : N → OracleKind} {U U' : Tables kind → Matrix Y X ℂ} {s s' d d' : ℕ}

theorem congr (h : Applies kind U s d) (e : ∀ o, U o = U' o) : Applies kind U' s d := funext e ▸ h

theorem mono (h : Applies kind U s d) (hs : s ≤ s') (hd : d ≤ d') : Applies kind U s' d' :=
  let ⟨ι, _, _, inp, out, V, runs, e⟩ := h
  ⟨ι, _, _, inp, out, V, runs.mono hs hd, e⟩

theorem len_eq (h : Applies kind U s d) : len Y = len X :=
  let ⟨_, _, _, inp, out, _⟩ := h
  Nat.card_congr (out.symm.trans inp)

theorem isIsometry (h : Applies kind U s d) (o : Tables kind) : IsIsometry (U o) := by
  obtain ⟨ι, _, _, inp, out, V, runs, e⟩ := h
  ext x x'
  have entry := congrFun₂ (runs.isUnitary o).conjTranspose_mul (toQubits x ∘ inp) (toQubits x' ∘ inp)
  rw [Matrix.mul_apply, ← (toQubits_comp_bijective out).sum_comp] at entry
  simpa only [Matrix.mul_apply, conjTranspose_apply, e, Matrix.one_apply, (toQubits_comp_bijective inp).1.eq_iff] using entry

theorem one : Applies kind (fun _ => (1 : Op X)) 0 d :=
  ⟨Idx X, inferInstance, inferInstance, .refl _, .refl _, _, .one, fun _ _ _ => if_congr toQubits_bijective.1.eq_iff.symm rfl rfl⟩

/-- A unitary on at most three qubits is one gate. -/
theorem gate (small : len X ≤ 3) {M : Op X} (h : IsUnitary M) : Applies kind (fun _ => M) 1 1 := by
  let w : Fin (len X) ≃ Idx X := (Fintype.equivFinOfCardEq card_idx).symm
  let e := Equiv.ofBijective _ (toQubits_comp_bijective w)
  refine ⟨_, inferInstance, inferInstance, w, w, _, .gate small (M := M.submatrix e.symm e.symm) ?_, fun _ y x => ?_⟩
  · rw [IsUnitary, IsIsometry, conjTranspose_submatrix, submatrix_mul_equiv, h.conjTranspose_mul, submatrix_one_equiv]
  · exact (congrArg₂ M (e.symm_apply_apply y) (e.symm_apply_apply x)).symm

theorem conjTranspose (h : Applies kind U s d) : Applies kind (fun o => (U o)ᴴ) s d :=
  let ⟨ι, _, _, inp, out, _, runs, e⟩ := h
  ⟨ι, _, _, out, inp, _, runs.conjTranspose, fun o x y => congrArg star (e o y x)⟩

theorem rewire (h : Applies kind U s d) {g : Y' → Y} {f : X' → X} (hg : IsWiring g) (hf : IsWiring f) :
    Applies kind (fun o => (U o).submatrix g f) s d := by
  obtain ⟨ι, _, _, inp, out, V, runs, e⟩ := h
  obtain ⟨u, hu⟩ := hf.selects.exists_equiv hf.bijective
  obtain ⟨v, hv⟩ := hg.selects.exists_equiv hg.bijective
  exact ⟨ι, _, _, inp.trans u, out.trans v, V, runs, fun o y x => by dsimp only [submatrix_apply]; rw [e, hu, hv]; rfl⟩

theorem mul {T : Tables kind → Matrix Z Y ℂ} (hT : Applies kind T s d) (hU : Applies kind U s' d') :
    Applies kind (fun o => T o * U o) (s + s') (d + d') := by
  obtain ⟨κ, _, _, mid', out, V', runs', e'⟩ := hT
  obtain ⟨ι, _, _, inp, mid, V, runs, e⟩ := hU
  refine ⟨ι, _, _, inp, (mid.trans mid'.symm).trans out, _, (runs'.reindex (mid'.trans mid.symm)).mul runs, fun o z x => ?_⟩
  simp only [Matrix.mul_apply]
  rw [← (toQubits_comp_bijective mid).sum_comp]
  simp [e, e', comp_def]

theorem kronecker {T : Tables kind → Matrix Y' X' ℂ} (hU : Applies kind U s d) (hT : Applies kind T s' d) :
    Applies kind (fun o => U o ⊗ₖ T o) (s + s') d := by
  obtain ⟨ι, _, _, inp, out, V, runs, e⟩ := hU
  obtain ⟨κ, _, _, inp', out', V', runs', e'⟩ := hT
  exact ⟨ι ⊕ κ, _, _, inp.sumCongr inp', out.sumCongr out', _, runs.sum runs',
    fun o y x => congrArg₂ (· * ·) (e o y.1 x.1) (e' o y.2 x.2)⟩

theorem pi {J : Type} [Fintype J] [DecidableEq J] {X Y : J → Type} [∀ j, Register (X j)] [∀ j, Register (Y j)]
    {U : ∀ j, Tables kind → Matrix (Y j) (X j) ℂ} {s : J → ℕ} (h : ∀ j, Applies kind (U j) (s j) d) :
    Applies kind (fun o => tensorPi (U · o)) (∑ j, s j) d := by
  choose ι _ _ inp out V runs e using h
  exact ⟨Σ j, ι j, _, _, Equiv.sigmaCongrRight inp, Equiv.sigmaCongrRight out, _, .sigma runs,
    fun o y x => Finset.prod_congr rfl fun j _ => e j o (y j) (x j)⟩

end Applies
end AddingPhases
