import EitherKEM.Circuits.Shannon.Sampler
import EitherKEM.Circuits.Shannon.Slots
import EitherKEM.Circuits.Shannon.Streams
/-!
# ShannonKEM's encryption

The whole matrix would take too many gates and too many calls. The sender's vectors are sparse, so the circuit reads
only the rows that they select.
-/
noncomputable section
namespace EitherKEM.Circuits.Shannon
open Sum ShannonKEM.KEM
open Complexity (F2 HasCirc IsProj)
open ShannonKEM (Bits)
open scoped Matrix

/-- The product with the matrix may be taken term by term. -/
theorem syndrome_sum {P : Params} {t : ℕ} (H : P.Hash) (pk : P.PublicKey) (e : Fin t → P.SecretVector) :
    syndrome (Params.extendedMatrix H pk) (∑ l, e l) =
      ((∑ l, e l) ∘ inl + ∑ l, (Params.matrix H (pk ∘ inl))ᵀ *ᵥ (e l ∘ inr)) ⧺
        fun i => 0 + (pk ∘ fun c => inr (i, c)) ⬝ᵥ ((∑ l, e l) ∘ inr) := by
  have half : ∑ l, e l ∘ inr = (∑ l, e l) ∘ inr := by ext; simp
  rw [← Matrix.mulVec_sum, half]
  ext (_ | _) <;> rfl

variable {α : Type} [Wired α] {L : Level} (listed : L ∈ levels) {pk : α → L.code.PublicKey}
include listed

/-- The product of the transposed matrix with a unit vector is one row, or zero if the one lies in the other half. -/
theorem hashCircuit_selectedRow {seed : α → Seed} {p : α → ℕ} (hseed : IsProj seed) (hp : HasNumber 19 p 0) :
    HashCircuit (fun (H : L.Hash) x => (Params.matrix H (seed x))ᵀ *ᵥ (unitVector (p x) ∘ inr))
      (4 * L.code.k) ((L.code.k + L.code.ℓA) / 1088 + 1) := by
  have size : 0 < L.code.k ∧ L.code.k < 2 ^ 19 := by count_at listed
  let i x := (p x + (2 ^ 32 - L.code.k)) % 2 ^ 32
  have index : HasNumber 32 i _ := ((hp.widen 32).add (.const (c := 2 ^ 32 - L.code.k) (by omega))).mod_pow 32
  have inside : Decides (i · < L.code.k) _ := (index.le_const (L.code.k - 1)).weaken le_rfl fun x => by omega
  refine (((hashCircuit_row L.code hseed index).andThen ((inside.comp_proj IsProj.id.fst).ite
    ((isProj_comp IsProj.id.snd inl).hasCirc (s := 0)) ((IsProj.const 0).hasCirc (s := 0)))).mono
    (by count_at listed) le_rfl).congr fun H x => funext fun r => ?_
  have shift (c : Fin L.code.k) : p x = L.code.k + c ↔ i x = c := by have := hp.lt x; unfold i; omega
  simp only [Matrix.mulVec, dotProduct, Function.comp_apply, unitVector, finSumFinEquiv_apply_right, Fin.val_natAdd,
    shift]
  split_ifs with found
  · rw [Finset.sum_eq_single ⟨i x, found⟩ ?others (by simp), ite_eq_left rfl, mul_one]
    case others => exact fun c _ other => by rw [ite_eq_right fun same => other (Fin.ext same.symm), mul_zero]
    rfl
  · exact Finset.sum_eq_zero fun c _ => by rw [ite_eq_right (by omega), mul_zero]

/-- Sampling one of the sender's vectors, and computing its syndrome. -/
theorem hashCircuit_syndrome {bits : α → Bits (Fin (64 * (L.code.ℓB * L.code.t)))} (hpk : IsProj pk)
    (hbits : IsProj bits) (j : Fin L.code.ℓB) :
    HashCircuit (fun H x => syndrome (Params.extendedMatrix H (pk x))
        (ShannonKEM.Slots.sampleVectors L.code.k L.code.ℓB L.code.t (bits x) j))
      (L.code.t * (80 * L.code.k + 2 ^ 21)) (L.code.t * ((L.code.k + L.code.ℓA) / 1088 + 1)) := by
  obtain ⟨positions, circuit, sparse⟩ := exists_positions (k := L.code.k) (t := L.code.t) (by count_at listed) j
  have given := IsProj.id (α := α × (Fin L.code.t → Fin 19 → F2))
  have position (l) := HasNumber.wires (isProj_at given.snd l)
  have vector := (hasCirc_sum_unitVectors L.code.k L.code.t).comp_proj given.snd
  have product := (HashCircuit.pi fun l =>
    hashCircuit_selectedRow listed (isProj_comp (hpk.comp given.fst) inl) (position l)).map
      (HasCirc.sum Finset.univ fun l _ => (isProj_at IsProj.id l).hasCirc (s := 0))
  -- The last rows of the extended matrix come from the public key, and are read in full.
  have all := IsProj.id (α := α × L.code.SecretVector × Bits (Fin L.code.k))
  have upper := ((isProj_comp all.snd.fst inl).hasCirc (s := 0)).add (all.snd.snd.hasCirc (s := 0))
  have lower := HasCirc.pi_const fun i : Fin L.code.ℓA =>
    hasCirc_add_dot (.const 0) (isProj_comp (hpk.comp all.fst) fun c => inr (i, c)) (isProj_comp all.snd.fst inr)
  refine ((((HashCircuit.circuit (circuit.comp_proj hbits)).share ((HashCircuit.circuit vector).prodMk product)).share
    ((HashCircuit.circuit upper).append (.circuit lower))).mono (by count_at listed) (by count_at listed)).congr
    fun H x => ?_
  rw [sparse]
  exact syndrome_sum H (pk x) _

/-- The string and the mask of the slot that the message selects. -/
theorem hashCircuit_slot {seed : α → Seed} {masks : α → L.code.code.Masks} {μ : α → Bits (Fin L.code.m)}
    (hseed : IsProj seed) (hmasks : IsProj masks) (hμ : IsProj μ) (j : Fin L.code.ℓB) :
    HashCircuit (fun (H : L.Hash) x =>
        let slot := L.code.code.selectedSlot (L.code.code.read (masks x)) (μ x) j
        let mask : Bits (Fin L.code.k ⊕ Fin L.code.ℓA) := 0 ⧺ slice (L.code.code.read (masks x) slot) 0
        Params.row H (seed x) (L.code.k + slot) + mask)
      (2 ^ 31 + 2 ^ 25) ((L.code.k + L.code.ℓA) / 1088 + 1) := by
  have read (s p : ℕ) : IsProj fun x => L.code.code.read (masks x) s p := isProj_flat hmasks _
  have slot := hasNumber_selectedSlot listed read hμ j
  have index := (HasNumber.const (b := 31) (c := L.code.k) (by count_at listed)).add (slot.widen 31)
  have mask := ((IsProj.const (0 : Bits (Fin L.code.k))).sumElim .id).comp_circ
    (slot.cases fun s => (isProj_slice (k := L.code.ℓA) (read s) 0).hasCirc (s := 0))
  exact ((hashCircuit_row L.code hseed index).andThen
    ((IsProj.id.snd.hasCirc (s := 0)).add (mask.comp_proj IsProj.id.fst))).mono (by count_at listed) le_rfl

/-- **Encrypt**, with the pre-key. -/
theorem hashCircuit_encrypt :
    HashCircuit (fun (H : L.Hash) (p : L.code.PublicKey × L.code.Point) =>
      (Params.preKey H p.1 p.2, Params.encrypt H p.1 p.2)) (3 * L.d / 4) (5 * L.d / 2 ^ 20) := by
  obtain ⟨table, masks, read⟩ := exists_masks L.code
  have given := IsProj.id (α := L.code.PublicKey × L.code.Point)
  have coins := hashCircuit_coins (isProj_comp given.fst inl) given.snd
  have all := IsProj.id
    (α := (L.code.PublicKey × L.code.Point) × Bits (Fin (64 * (L.code.ℓB * L.code.t))) × L.code.code.Masks)
  have component (j) := ((hashCircuit_syndrome listed all.fst.fst all.snd.fst j).prodMk
    (hashCircuit_slot listed (isProj_comp all.fst.fst inl) all.snd.snd (isProj_comp all.fst.snd inr) j)).map
    ((IsProj.id.fst.hasCirc (s := 0)).add (IsProj.id.snd.hasCirc (s := 0)))
  have body := ((coins 2176 _).prodMk (masks.comp (coins 320 1856))).share
    ((HashCircuit.pi component).select isProj_uncurry)
  refine (((coins 0 320).prodMk <| (HashCircuit.wires (isProj_comp given.snd inl)).append <| (coins 320 1856).append <|
    body.append (coins (2176 + 64 * (L.code.ℓB * L.code.t) + (8 - L.code.fill)) L.code.fill)).mono
    (by count_at listed) (by count_at listed)).congr fun H p => ?_
  simp only [Params.encrypt, Params.encryptWith, Params.mask, read]
  rfl

end EitherKEM.Circuits.Shannon
