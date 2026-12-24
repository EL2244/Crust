import QuantumLubyRackoff.FourRounds.Orthogonality
import QuantumLubyRackoff.FourRounds.Place

/-! # What Ψ does with the entry at x

Ψ turns the entry at x = (ℓ, r) into the three cells D₂(a), D₃(b) and D₄(c), where a = ℓ + f₁(r). The last of them is just
the half d of the entry, up to the translation by b. So C₄ corresponds exactly to the second step of F_x, and only C₂ and C₃
can cause an error. -/

noncomputable section
namespace QuantumLubyRackoff.Four
open Matrix Finset Function Shared.Quantum
open Database (size)
variable {G : Type}

/-! Each of the next four predicates says what all databases in the support of `ψ` hold at `x`. -/

def HasEntry (x : G × G) (ψ : Ket (Table G)) : Prop := ∀ I, I x = none → ψ I = 0

def HasPartialEntry (x : G × G) (ψ : Ket (Table G)) : Prop := HasEntry x ψ ∧ ∀ I c d, I x = some (c, some d) → ψ I = 0

def HasCompleteEntry (x : G × G) (ψ : Ket (Table G)) : Prop := HasEntry x ψ ∧ ∀ I c, I x = some (c, none) → ψ I = 0

def HasNoEntry (x : G × G) (ψ : Ket (Table G)) : Prop := ∀ I y, I x = some y → ψ I = 0

variable [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The failure of Ψ to turn the first step of F_x into C₃ C₂. -/
def mismatch (f : G → G) (ℓ r : G) (ψ : Ket (Table G)) : Ket (Triple G) :=
  (cell₃ false (ℓ + f r) r).compress *ᵥ (cell₂ false (ℓ + f r)).compress *ᵥ toTriples f *ᵥ ψ -
    toTriples f *ᵥ onCell (ℓ, r) decompressLeft *ᵥ ψ

theorem mismatch_add (f : G → G) (ℓ r : G) (φ ψ : Ket (Table G)) :
    mismatch f ℓ r (φ + ψ) = mismatch f ℓ r φ + mismatch f ℓ r ψ := by
  simp only [mismatch, mulVec_add, add_sub_add_comm]

variable [Module (ZMod 2) G] {f : G → G} {ℓ r b c : G} {ψ : Ket (Table G)} {I : Table G} {D : Triple G}

omit [Fintype G] in
theorem Reading.exists_chain_at {S : Finset (Chain G)} (h : Reading S (relabel f I) D) {d : Option G}
    (entry : I (ℓ, r) = some (c, d)) : ∃ b, ⟨ℓ + f r, r, b, c, d⟩ ∈ S ∧ D (side false, ℓ + f r) = some (r + b) ∧
      D (middle, b) = some (ℓ + f r + c) ∧ D (side true, c) = d.map (b + ·) := by
  obtain ⟨b, mem⟩ := h.exists_chain (a := ℓ + f r) (r := r) (c := c) (d := d) (by simpa [relabel] using entry)
  exact ⟨b, mem, h.two.value _ mem, h.three.value _ mem, h.four.value _ mem⟩

/-- Equation (12.4): the network finds in the triple every complete answer of the ideal database. -/
theorem lookupInner_toTriples {y : G × G} (ne : toTriples f D I ≠ 0) (entry : I (ℓ, r) = complete y) :
    lookupInner D (false, ℓ + f r, r) = some y := by
  obtain ⟨S, h, -⟩ := exists_of_triplesOf_ne_zero ne
  obtain ⟨b, -, h₂, h₃, h₄⟩ := h.exists_chain_at entry
  simp [lookupInner, h₂, h₃, h₄]

/-- Every triple in the image of such a vector contains a chain for `x`. -/
theorem HasEntry.exists_chain (has : HasEntry (ℓ, r) ψ) (ne : (toTriples f *ᵥ ψ) D ≠ 0) :
    ∃ I b c d, ψ I ≠ 0 ∧ I (ℓ, r) = some (c, d) ∧ D (side false, ℓ + f r) = some (r + b) ∧
      D (middle, b) = some (ℓ + f r + c) ∧ D (side true, c) = d.map (b + ·) := by
  obtain ⟨I, hI, S, h, -⟩ := exists_reading ne
  obtain ⟨⟨c, d⟩, entry⟩ := Option.ne_none_iff_exists'.1 (mt (has I) hI)
  obtain ⟨b, -, cells⟩ := h.exists_chain_at entry
  exact ⟨I, b, c, d, hI, entry, cells⟩

theorem HasEntry.toTriples_eq_zero (has : HasEntry (ℓ, r) ψ) (missing : (cell₄ false (ℓ + f r) r).find D = none) :
    (toTriples f *ᵥ ψ) D = 0 := by
  by_contra ne
  obtain ⟨I, b, c, d, -, -, h₂, h₃, -⟩ := has.exists_chain ne
  simp [cell₄, h₂, h₃] at missing

/-- A triple that contains the chain of `x` comes from the triple without it, by the readings into which this chain fits. -/
theorem HasEntry.toTriples_apply (has : HasEntry (ℓ, r) ψ) (h₂ : D (side false, ℓ + f r) = some (r + b))
    (h₃ : D (middle, b) = some (ℓ + f r + c)) :
    (toTriples f *ᵥ ψ) D = amplitude G * (toTriplesIf (FitsC (ℓ + f r) r b c) f *ᵥ
      remove (ℓ, r) (c, (D (side true, c)).map (b + ·)) *ᵥ ψ) (erased D (ℓ + f r) b c) := by
  generalize hd : (D (side true, c)).map (b + ·) = d
  have h₄ : D (side true, c) = d.map (b + ·) := by cases hd; cases D (side true, c) <;> simp
  -- The triple shows what the entry at `x` is.
  have shown (I : Table G) : triplesOf (fun _ => True) (relabel f I) D * ψ I =
      if I (ℓ, r) = some (c, d) then triplesOf (fun _ => True) (relabel f I) D * ψ I else 0 := by
    rw [eq_comm, ite_eq_left_iff, eq_comm (a := (0 : ℂ)), not_imp_comm]
    intro ne
    obtain ⟨S, h, -⟩ := exists_of_triplesOf_ne_zero (left_ne_zero_of_mul ne)
    obtain ⟨⟨c', d'⟩, entry⟩ := Option.ne_none_iff_exists'.1 (mt (has I) (right_ne_zero_of_mul ne))
    obtain ⟨b', -, h₂', h₃', h₄'⟩ := h.exists_chain_at entry
    obtain rfl : b = b' := by simpa [h₂] using h₂'
    obtain rfl : c = c' := by simpa [h₃] using h₃'
    rw [entry, Option.map_injective (add_right_injective b) (h₄'.symm.trans h₄)]
  rw [toTriplesIf_mulVec, sum_congr rfl fun I _ => shown I, sum_cell_eq (ℓ, r) _ none, toTriplesIf_mulVec, mul_sum]
  refine sum_congr rfl fun J _ => ?_
  rw [remove_mulVec]
  split_ifs with blank
  swap
  · simp
  let i : Chain G := ⟨ℓ + f r, r, b, c, d⟩
  have inserted {S} (new : i ∉ S) : Reading (insert i S) (relabel f (update J (ℓ, r) (some (c, d)))) D ↔
      Reading S (relabel f J) (erased D (ℓ + f r) b c) ∧ FitsC (ℓ + f r) r b c S := by
    rw [relabel_update, reading_insert new (update_self ..) h₂ h₃ h₄, update_idem, ← relabel_update, ← blank, update_eq_self]
  have readings : (∃ S, Reading S (relabel f (update J (ℓ, r) (some (c, d)))) D ∧ True) ↔
      ∃ S, Reading S (relabel f J) (erased D (ℓ + f r) b c) ∧ FitsC (ℓ + f r) r b c S := by
    refine ⟨fun ⟨S, h, _⟩ => ?_, fun ⟨S, h⟩ => ⟨_, (inserted fun mem => h.2.1.1 i mem rfl).2 h, trivial⟩⟩
    obtain ⟨b', mem, h₂', -⟩ := h.exists_chain_at (update_self ..)
    obtain rfl : b = b' := by simpa [h₂] using h₂'
    exact ⟨S.erase i, (inserted (notMem_erase i S)).1 (by rwa [insert_erase mem])⟩
  classical
  simp only [triplesOf, readings, size_relabel, size_update_some blank]
  split_ifs <;> ring

/-- Ψ writes a partial entry into D₂(a) and D₃(b). -/
theorem HasPartialEntry.toTriples_eq (has : HasPartialEntry (ℓ, r) ψ) (f : G → G) :
    toTriples f *ᵥ ψ = place (side false, ℓ + f r) r fun b => place (middle, b) (ℓ + f r) fun c =>
      toTriplesIf (FitsC (ℓ + f r) r b c) f *ᵥ ((amplitude G)⁻¹ • remove (ℓ, r) (c, none) *ᵥ ψ) := by
  ext D
  rcases h₂ : D (side false, ℓ + f r) with _ | u
  · simpa [place, h₂] using has.1.toTriples_eq_zero (by simp [cell₄, h₂])
  rcases h₃ : D (middle, r + u) with _ | v
  · simpa [place, h₂, h₃] using has.1.toTriples_eq_zero (by simp [cell₄, h₂, h₃])
  rw [has.1.toTriples_apply (b := r + u) (c := ℓ + f r + v) (by simpa using h₂) (by simpa using h₃), place, h₂,
    Option.elim_some, place, update_of_ne (by simp), h₃, Option.elim_some, mulVec_smul, Pi.smul_apply, smul_eq_mul,
    mul_inv_cancel_left₀ amplitude_ne_zero]
  rcases h₄ : D (side true, ℓ + f r + v) with _ | w
  · rw [erased, update_eq_self_iff.2 (by simp [h₄]), Option.map_none]
  · -- Neither side has a value in D₄(c).
    refine congrArg _ ((not_not.1 fun ne => ?_ : _ = (0 : ℂ)).trans (not_not.1 fun ne => ?_ : _ = (0 : ℂ)).symm)
    · obtain ⟨J, hJ, -⟩ := exists_reading ne
      exact hJ (by rw [remove_mulVec, Option.map_some, has.2 _ _ _ (update_self ..), ite_self])
    · obtain ⟨J, -, S, h, fits⟩ := exists_reading ne
      obtain ⟨j, hj, same⟩ := h.four.source (ℓ + f r + v) w (by simpa using h₄)
      exact fits.2 j hj same

/-- Decompressing D₄(c) is the same as decompressing the half d of the ideal entry. -/
theorem HasEntry.cell₄_toTriples (has : HasEntry (ℓ, r) ψ) (f : G → G) :
    (cell₄ false (ℓ + f r) r).compress *ᵥ toTriples f *ᵥ ψ = toTriples f *ᵥ onCell (ℓ, r) decompressRight *ᵥ ψ := by
  have has' : HasEntry (ℓ, r) (onCell (ℓ, r) decompressRight *ᵥ ψ) := fun I blank => by
    rw [onCell_mulVec, blank, decompressRight_none, has _ (update_self ..)]
  have removed (c d) : remove (ℓ, r) (c, d) *ᵥ onCell (ℓ, r) decompressRight *ᵥ ψ =
      ∑ d', compression G d d' • remove (ℓ, r) (c, d') *ᵥ ψ := by
    ext J
    simp only [Finset.sum_apply, Pi.smul_apply, remove_mulVec, onCell_mulVec_update, decompressRight_some]
    split_ifs <;> simp only [smul_eq_mul, mul_zero, sum_const_zero]
  ext D
  rcases found : (cell₄ false (ℓ + f r) r).find D with _ | cell
  · rw [Address.compress, Address.act_of_none found, has.toTriples_eq_zero found, has'.toTriples_eq_zero found]
  rw [Address.compress, Address.act_of_some found]
  simp only [cell₄, Option.bind_eq_some_iff, Option.map_eq_some_iff, Bool.not_false] at found
  obtain ⟨u, h₂, v, h₃, rfl⟩ := found
  have translate (d d' : Option G) : compression G (d.map (r + u + ·)) (d'.map (r + u + ·)) = compression G d d' := by
    cases d <;> cases d' <;> simp [compression, ketbra_apply, Matrix.one_apply, ket_apply, uniformKet]
  have involutive : Involutive (Option.map (r + u + ·)) := by rintro (_ | _) <;> simp
  rw [has'.toTriples_apply (b := r + u) (c := ℓ + f r + v) (by simpa using h₂) (by simpa using h₃), removed, mulVec_sum,
    Finset.sum_apply, mul_sum]
  refine Fintype.sum_bijective _ involutive.bijective _ _ fun d => ?_
  dsimp only
  rw [has.toTriples_apply (b := r + u) (c := ℓ + f r + v) (by simpa using h₂) (by simpa using h₃), translate, mulVec_smul,
    Pi.smul_apply, smul_eq_mul, mul_left_comm, update_self, erased_update]

end QuantumLubyRackoff.Four
