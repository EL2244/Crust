import AddingPhases.Circuits.Applies

/-!
# The block of a circuit

A circuit starts with a clean workspace. Its block is the matrix of the amplitudes with which it also ends with a clean
workspace. Blocks multiply when circuits with separate workspaces are combined, in sequence or in parallel.
-/

noncomputable section
namespace AddingPhases
open Complexity Matrix Function Shared.Quantum
open scoped Kronecker

variable {N X X' Y Y' Z W W' : Type} [Register X] [Register X'] [Register Y] [Register Y'] [Register Z] [Register W] [Register W']

/-- The part of `U` in which the second register starts and ends as 0. -/
def block (U : Matrix (Y × W') (X × W) ℂ) : Matrix Y X ℂ := of fun y x => U (y, 0) (x, 0)

/-- When the oracles are `o`, `B o` is the block of a circuit of depth `d`, whose gates and qubits of workspace number at
most `s`. -/
def Encodes (kind : N → OracleKind) (B : Tables kind → Matrix Y X ℂ) (s d : ℕ) : Prop :=
  ∃ (W W' : Type) (_ : Register W) (_ : Register W') (U : Tables kind → Matrix (Y × W') (X × W) ℂ) (gates : ℕ),
    Applies kind U gates d ∧ gates + len W ≤ s ∧ ∀ o, B o = block (U o)

variable {kind : N → OracleKind} {B B' : Tables kind → Matrix Y X ℂ} {s s' d d' : ℕ}

theorem Applies.encodes (h : Applies kind B s d) : Encodes kind B s d :=
  ⟨Unit, Unit, _, _, _, _, h.kronecker .one, by simp, fun o => by ext; simp [block]⟩

theorem isWiring_assoc : IsWiring fun p : X × Y × Z => ((p.1, p.2.1), p.2.2) := wiring _ fun q => (q.1.1, q.1.2, q.2)

namespace Encodes

theorem congr (h : Encodes kind B s d) (e : ∀ o, B o = B' o) : Encodes kind B' s d := funext e ▸ h

theorem mono (h : Encodes kind B s d) (hs : s ≤ s') (hd : d ≤ d') : Encodes kind B s' d' :=
  let ⟨W, W', _, _, U, gates, applies, size, e⟩ := h
  ⟨W, W', _, _, U, gates, applies.mono le_rfl hd, size.trans hs, e⟩

theorem one : Encodes kind (fun _ => (1 : Op X)) 0 d := Applies.one.encodes

theorem gate (small : len X ≤ 3) {M : Op X} (h : IsUnitary M) : Encodes kind (fun _ => M) 1 1 := (Applies.gate small h).encodes

/-- Running backwards. -/
theorem conjTranspose (h : Encodes kind B s d) : Encodes kind (fun o => (B o)ᴴ) (s + len X) d := by
  obtain ⟨W, W', _, _, U, gates, applies, size, e⟩ := h
  have qubits : len Y + len W' = len X + len W := by simpa using applies.len_eq
  exact ⟨W', W, _, _, _, gates, applies.conjTranspose, by omega, fun o => congrArg _ (e o)⟩

/-- One circuit after another. -/
theorem mul {A : Tables kind → Matrix Z Y ℂ} (hA : Encodes kind A s d) (hB : Encodes kind B s' d') :
    Encodes kind (fun o => A o * B o) (s + s') (d + d') := by
  obtain ⟨V, V', _, _, T, g, hT, size, eA⟩ := hA
  obtain ⟨W, W', _, _, U, g', hU, size', eB⟩ := hB
  have first := (hU.kronecker (.one (X := V))).rewire .id isWiring_assoc
  have second := (hT.kronecker (.one (X := W'))).rewire isWiring_assoc
    (wiring (fun p : (Y × W') × V => ((p.1.1, p.2), p.1.2)) fun p => ((p.1.1, p.2), p.1.2))
  refine ⟨W × V, V' × W', _, _, _, _, second.mul first, by rw [len_prod]; omega, fun o => ?_⟩
  ext z x
  simp [eA, eB, block, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

/-- Wiring is free. -/
theorem rewire (h : Encodes kind B s d) {g : Y' → Y} {f : X' → X} (hg : IsWiring g) (hf : IsWiring f) :
    Encodes kind (fun o => (B o).submatrix g f) s d := by
  refine ((((Applies.one (d := 0)).rewire hg .id).encodes.mul
    (h.mul ((Applies.one (d := 0)).rewire .id hf).encodes)).congr fun o => ?_).mono (by omega) (by omega)
  ext y x
  simp [Matrix.mul_apply, Matrix.one_apply]

/-- Two circuits side by side. -/
theorem kronecker {A : Tables kind → Matrix Y' X' ℂ} (hB : Encodes kind B s d) (hA : Encodes kind A s' d) :
    Encodes kind (fun o => B o ⊗ₖ A o) (s + s') d := by
  obtain ⟨W, W', _, _, U, g, hU, size, eB⟩ := hB
  obtain ⟨V, V', _, _, T, g', hT, size', eA⟩ := hA
  have swap {X X' W V : Type} [Register X] [Register X'] [Register W] [Register V] :
      IsWiring fun p : (X × X') × W × V => ((p.1.1, p.2.1), p.1.2, p.2.2) := wiring _ fun p => ((p.1.1, p.2.1), p.1.2, p.2.2)
  exact ⟨W × V, W' × V', _, _, _, _, (hU.kronecker hT).rewire swap swap, by rw [len_prod]; omega,
    fun o => by dsimp only; rw [eA, eB]; rfl⟩

/-- Any number of circuits side by side. -/
theorem pi {J : Type} [Fintype J] [DecidableEq J] {X Y : J → Type} [∀ j, Register (X j)] [∀ j, Register (Y j)]
    {B : ∀ j, Tables kind → Matrix (Y j) (X j) ℂ} (h : ∀ j, Encodes kind (B j) s d) :
    Encodes kind (fun o => tensorPi (B · o)) (Fintype.card J * s) d := by
  choose W W' _ _ U gates applies size e using h
  have zip {X W : J → Type} [∀ j, Register (X j)] [∀ j, Register (W j)] :
      IsWiring fun (p : (∀ j, X j) × ∀ j, W j) j => (p.1 j, p.2 j) := wiring _ fun q => (fun j => (q j).1, fun j => (q j).2)
  refine ⟨∀ j, W j, ∀ j, W' j, _, _, _, _, (Applies.pi applies).rewire zip zip, ?_, fun o => by simp only [e]; rfl⟩
  rw [len_pi, ← Finset.sum_add_distrib]
  exact (Finset.sum_le_sum fun j _ => size j).trans (by simp)

/-- A second register can be counted as workspace. -/
protected theorem block {T : Tables kind → Matrix (Y × W') (X × W) ℂ} (h : Encodes kind T s d) :
    Encodes kind (fun o => block (T o)) (s + len W) d := by
  obtain ⟨V, V', _, _, U, gates, applies, size, e⟩ := h
  exact ⟨W × V, W' × V', _, _, _, _, applies.rewire isWiring_assoc isWiring_assoc, by rw [len_prod]; omega,
    fun o => by dsimp only; rw [e]; rfl⟩

variable (W) in
/-- New qubits in the state 0. -/
theorem fresh : Encodes kind (fun _ => basisMap fun x : X => (x, (0 : W))) (len W) 0 :=
  ((one.rewire (wiring (fun p : (X × W) × Unit => p.1) (·, ())) .id).block).mono (zero_add _).le le_rfl

/-- One gate writes any function of two bits on a new qubit. -/
theorem record (small : len X ≤ 2) (f : X → F2) : Encodes kind (fun _ => basisMap fun x => (x, f x)) 2 1 := by
  have reversible : Injective fun p : X × F2 => (p.1, p.2 + f p.1) := by
    rintro ⟨x, a⟩ ⟨y, b⟩ h
    obtain ⟨rfl, h⟩ := Prod.mk.inj h
    exact congrArg _ (add_right_cancel h)
  refine (((gate (by rw [len_prod, len_F2]; omega) (isIsometry_basisMap reversible)).mul (fresh F2)).congr fun _ => ?_).mono
    (by simp) le_rfl
  simp [basisMap_mul_basisMap, comp_def]

/-- A layer of CNOT gates duplicates a register. -/
theorem duplicate : Encodes kind (fun _ => basisMap fun x : X => (x, x)) (2 * len X) 1 := by
  have input : IsWiring fun (x : X) i => bit i x := ⟨by selects, Register.bijective⟩
  have output : IsWiring fun (p : X × X) i => (bit i p.1, bit i p.2) :=
    wiring _ (fun b => ((bits X).symm fun i => (b i).1, (bits X).symm fun i => (b i).2))
      (gf := fun p => Prod.ext ((bits X).symm_apply_apply _) ((bits X).symm_apply_apply _)) (fg := fun b => by simp)
  refine (((pi fun _ : Idx X => record (X := F2) (by simp) id).rewire output input).congr fun _ => ?_).mono
    (by rw [card_idx, mul_comm]) le_rfl
  ext p x
  simp only [submatrix_apply, tensorPi_apply, basisMap_apply, Finset.prod_ite_zero, Finset.prod_const_one]
  refine if_congr ⟨fun h => ?_, by rintro rfl _ _; rfl⟩ rfl rfl
  exact output.bijective.1 (funext fun i => h i (Finset.mem_univ i))

end Encodes
end AddingPhases
