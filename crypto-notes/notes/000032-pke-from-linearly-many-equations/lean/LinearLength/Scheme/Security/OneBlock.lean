import LinearLength.Background.Conditioning
import LinearLength.Definitions.Scheme
import LinearLength.Scheme.Security.Blockwise

/-!
# What an eavesdropper sees of one block

The public key of a block consists of the six equations of its corners. If that key is uniform, then the key and the
ciphertext together can be made from the nine equations of its lines, because each of the eighteen elements of the key
is a coefficient in exactly one of them.
-/

noncomputable section

namespace LinearLength
open Complexity Finset

/-- The part of the public key and the part of the ciphertext that belong to one block. -/
abbrev BlockView (K : Type) := (Fin 6 → KeyEntry K) × (Line → K)

variable {K : Type}

/-- The elements of the key are the second and third coefficients of the nine lines. -/
def coefficients : (Fin 6 → KeyEntry K) ≃ (Line → K × K) where
  toFun key
    | .inl i => ((key i).r, (key (i + 1)).r')
    | .inr k => ((key (nearEnd k)).b, (key (farEnd k)).b)
  invFun c i := ((c (.inl i)).1, (c (.inl (i - 1))).2, Fin.append (fun k => (c (.inr k)).1) (fun k => (c (.inr k)).2) i)
  left_inv key := funext fun i => by fin_cases i <;> rfl
  right_inv c := funext fun l => by obtain i | i := l <;> fin_cases i <;> rfl

variable [Field K] [Finite K]

/-- A key, together with an encryption of `0` under it. -/
def withCiphertext (η : ℝ) (x : Fin 15 → K) (key : Fin 6 → KeyEntry K) : Law (BlockView K) :=
  (encryptBlock η 0 x key).map (key, ·)

/-- An encryption of `1` is an encryption of `0` at the noise rate `1`. -/
theorem encryptBlock_eq (η : ℝ) (message : F2) (x : Fin 15 → K) (key : Fin 6 → KeyEntry K) :
    encryptBlock η message x key = encryptBlock (if message = 0 then η else 1) 0 x key := by
  by_cases zero : message = 0 <;> simp [encryptBlock, zero, unif_fun]

/-- The public key of a block is an instance of 3LIN on the triples of its corners. -/
theorem key_eq_blockEquations (η : ℝ) (A : Fin 15 → K) :
    ((Law.pi (drawEntry η A)).map fun drawn i => (drawn i).1) = blockEquations cornerTriple η A :=
  (Law.pi_map _ fun _ => Prod.fst).symm

/-! ## Under a uniform key -/

variable (K) in
/-- The key of a block when all its `b` are uniform. -/
def uniformKey : Law (Fin 6 → KeyEntry K) := ((nonzero K).prod ((nonzero K).prod (unif K))).iid (Fin 6)

/-- At the noise rate `1`, the key does not depend on the secret. -/
theorem blockEquations_one (A : Fin 15 → K) : blockEquations cornerTriple 1 A = uniformKey K := by
  simp only [blockEquations, monicEquation, corrupt_one]
  rfl

/-- A uniform key that is usable consists of eighteen independent nonzero elements. -/
theorem uniformKey_cond_usable :
    (uniformKey K).cond Usable = ((nonzero K).prod ((nonzero K).prod (nonzero K))).iid (Fin 6) := by
  have possible : 0 < (unif K).pr (· ≠ 0) := pr_unif_pos ⟨1, one_ne_zero⟩
  refine (Law.pi_cond (E := fun _ (entry : KeyEntry K) => entry.2.2 ≠ 0) fun _ => ?_).trans ?_
  · simpa [Law.pr_prod] using possible
  · rw [prod_cond_right _ (fun rest : K × K => rest.2 ≠ 0) (by simpa [Law.pr_prod] using possible),
      prod_cond_right _ _ possible, unif_cond_ne_zero]

/-- So under such a key, the equations of the ciphertext have random coefficients. -/
theorem coefficients_uniform :
    ((uniformKey K).cond Usable).map coefficients = ((nonzero K).prod (nonzero K)).iid Line := by
  refine (Law.eq_map_of_mass_equiv coefficients fun key => ?_).symm
  -- Both probabilities are products of the same eighteen factors.
  simp [uniformKey_cond_usable, Law.mass_pi, Law.mass_prod, Fin.prod_univ_six, Fin.prod_univ_three, coefficients,
    nearEnd, farEnd]
  ring

/-- The key whose elements are the coefficients of nine equations, with their right-hand sides as the ciphertext. -/
def readOff (equations : Line → K × K × K) : BlockView K :=
  (coefficients.symm fun l => ((equations l).1, (equations l).2.1), fun l => (equations l).2.2)

/-- An instance of 3LIN on the triples of the lines is a usable uniform key together with an encryption of `0`. -/
theorem readOff_blockEquations (η : ℝ) (x : Fin 15 → K) :
    (blockEquations lineTriple η x).map readOff = ((uniformKey K).cond Usable).bind (withCiphertext η x) := by
  let value (l : Line) (c : K × K) := x (lineTriple l 0) + c.1 * x (lineTriple l 1) + c.2 * x (lineTriple l 2)
  have coefficients_first : blockEquations lineTriple η x = (((nonzero K).prod (nonzero K)).iid Line).bind fun c =>
      Law.pi fun l => (corrupt η (value l (c l))).map ((c l).1, (c l).2, ·) :=
    Law.pi_bind (fun _ => (nonzero K).prod (nonzero K)) fun l c => (corrupt η (value l c)).map (c.1, c.2, ·)
  rw [coefficients_first, ← coefficients_uniform, Law.map_bind, Law.bind_map]
  refine Law.bind_congr_support _ fun key drawn => ?_
  have usable : Usable key := fun i => by
    simp_all [uniformKey_cond_usable, Law.mem_support_pi, Law.mem_support_prod]
  have values (l : Line) : value l (coefficients key l) = lineValue key x l := by cases l <;> rfl
  simp [withCiphertext, encryptBlock, readOff, Law.pi_map, usable, values]

open Classical in
/-- The reduction draws a uniform key, and only if that is usable does it use the given equations in its place. -/
def simulate (equations : Line → K × K × K) : Law (BlockView K) :=
  (uniformKey K).map fun key => if Usable key then readOff equations else (key, 0)

/-- From an instance of 3LIN on the triples of the lines, the reduction makes a uniform key and an encryption of `0`. -/
theorem simulate_blockEquations (η : ℝ) (x : Fin 15 → K) :
    (blockEquations lineTriple η x).bind simulate = (uniformKey K).bind (withCiphertext η x) := by
  classical
  rw [bind_redraw (uniformKey K) Usable, ← readOff_blockEquations]
  refine (Law.bind_comm ..).trans (Law.bind_congr _ fun key => ?_)
  by_cases usable : Usable key <;> simp [usable, withCiphertext, encryptBlock, Law.bind_pure_comp]

end LinearLength
