import ConstantNoise.Background.Halves
import ConstantNoise.Coins.Reading
import ConstantNoise.Definitions.Problems

/-!
# Operations on samples

The solver only ever adds equations to samples. This leaves their vectors uniform and adds a bit to all their labels, so
it is convenient to work with samples that are off by a bit `c`.
-/

noncomputable section
namespace ConstantNoise.LPN
variable {a d R : ℕ}

def noiseBit : Law F2 := bernoulliBit (1 / 16)

/-- A sample for the secret `s`, with `c` added to its label. -/
def sampleOff (s : Str d) (c : F2) : Law (Equation d) :=
  (unif (Str d)).bind fun v => noiseBit.map fun e => (v, v ⬝ᵥ s + e + c)

theorem lpnSample_eq (s : Str d) : lpnSample s = sampleOff s 0 := by simp only [lpnSample, sampleOff, noiseBit, add_zero]

/-- This is 0 if `s` satisfies the equation, and 1 if not. -/
def errorOf (s : Str d) : Equation d →ₗ[F2] F2 where
  toFun x := x.2 - x.1 ⬝ᵥ s
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add, add_dotProduct]; ring
  map_smul' c x := by simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul, RingHom.id_apply]; ring

theorem errorOf_apply (s : Str d) (x : Equation d) : errorOf s x = x.2 - x.1 ⬝ᵥ s := rfl

theorem sampleOff_add (s : Str d) (c : F2) (x : Equation d) :
    (sampleOff s c).map (· + x) = sampleOff s (c + errorOf s x) := Law.ext' fun φ => by
  simp only [sampleOff, Law.ex_map, Law.ex_bind]
  conv_rhs => rw [← ex_unif_comp (law_add_right x.1)]
  refine Law.ex_congr _ fun v => Law.ex_congr _ fun e => congrArg φ (Prod.ext rfl ?_)
  simp only [Prod.snd_add, errorOf_apply, add_dotProduct]
  ring

/-- A sample that is off by a uniform bit is uniform. -/
theorem sampleOff_unif (s : Str d) : (unif F2).bind (sampleOff s) = unif (Equation d) := Law.ext' fun φ => by
  simp only [sampleOff, Law.ex_map, Law.ex_bind, ex_unif_pair]
  rw [Law.ex_comm]
  refine Law.ex_congr _ fun v => ?_
  rw [Law.ex_comm, noiseBit.ex_congr fun e => ex_unif_comp (law_add_left (v ⬝ᵥ s + e)) fun y => φ (v, y), Law.ex_const]

/-- Add `s'` to the secret and `χ` to the label. -/
def relabel (s' : Str d) (χ : F2) (x : Equation d) : Equation d := (x.1, x.2 + (x.1 ⬝ᵥ s' + χ))

theorem sampleOff_relabel (s s' : Str d) (c χ : F2) : (sampleOff s c).map (relabel s' χ) = sampleOff (s + s') (c + χ) := by
  simp only [sampleOff, Law.bind_map, Law.map_map, relabel, dotProduct_add]
  exact Law.bind_congr _ fun v => Law.map_congr _ fun e => Prod.ext rfl (by ring)

theorem unif_relabel (s' : Str d) (χ : F2) : (unif (Equation d)).map (relabel s' χ) = unif _ := Law.ext' fun φ => by
  simp only [Law.ex_map, ex_unif_pair, relabel]
  exact Law.ex_congr _ fun v => ex_unif_comp (law_add_right _) fun y => φ (v, y)

theorem dotProduct_split (v s : Str (a + d)) : v ⬝ᵥ s = front v ⬝ᵥ front s + back v ⬝ᵥ back s := Fin.sum_univ_add _

/-- Given the first part `u` of its vector, a sample is one for the rest of the secret that is off by a fixed bit. -/
theorem sampleOff_split (s : Str (a + d)) (c : F2) :
    sampleOff s c =
      (unif (Str a)).bind fun u => (sampleOff (back s) (c + u ⬝ᵥ front s)).map fun x => (Fin.append u x.1, x.2) :=
  Law.ext' fun φ => by
  simp only [sampleOff, Law.ex_map, Law.ex_bind]
  rw [ex_unif_append]
  refine Law.ex_congr _ fun u => Law.ex_congr _ fun v => Law.ex_congr _ fun e => congrArg φ (Prod.ext rfl ?_)
  simp only [dotProduct_split, front_append, back_append]
  ring

/-- An array of independent entries may be drawn by rows or by columns. -/
theorem pi_transpose {ι κ V : Type} [Fintype ι] [Fintype κ] (μ : κ → Law V) :
    (Law.pi fun key => (μ key).iid ι) = ((Law.pi μ).iid ι).map fun x key i => x i key :=
  Law.eq_map_of_mass_equiv (Equiv.piComm _) fun x => by simp only [Law.mass_pi]; exact Finset.prod_comm

/-- A bucket gives `R` samples that are all off by one and the same noise bit. -/
def bucket (R : ℕ) (s : Str d) : Law (Fin R → Equation d) := noiseBit.bind fun c => (sampleOff s c).iid (Fin R)

/-- **Cancelling the first part.** Samples with the same first part are off by the same unknown bit. Adding one of them
to the others replaces this bit by a noise bit. -/
theorem bucket_eq (s : Str d) (c : F2) :
    ((sampleOff s c).bind fun first => ((sampleOff s c).iid (Fin R)).map fun x i => x i + first) = bucket R s := by
  have added (first : Equation d) : (((sampleOff s c).iid (Fin R)).map fun x i => x i + first) =
      (sampleOff s (c + errorOf s first)).iid (Fin R) := by rw [← sampleOff_add, Law.iid, Law.iid, Law.pi_map]
  have cancels : ∀ c e y : F2, c + (y + e + c - y) = e := by decide
  rw [Law.bind_congr _ added, sampleOff]
  simp only [Law.bind_bind, Law.map_bind, errorOf_apply, cancels, Law.bind_const, bucket]

end ConstantNoise.LPN
