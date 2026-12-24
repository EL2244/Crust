import OneHardCode.Hinting.Grid
import Shared.Probability.LeftoverHash

/-!
# Messages that open only if a long sum has the claimed value (Section 13.9)

This is the heart of the paper's second tool. The encryptor has an affine function `g` on grids and a claim `∑ β j = e`. It draws
a grid `X`, and encrypts two versions of `g` with the cipher of low degree: the constant `g X`, and all of `g`. The family's value
at `z` hashes the columns of `z` to a key and a version, and decrypts. The bits `β j` shift the hash in such a way that `X` leads
to the key of the constant if the claim is true, and to the key of the other version if it is false.

In the first case the family reveals `g X` only. In the second case nothing else depends on `X`, so the hash of `X` is a uniform
key, and the family reveals nothing.

The affine function `g` stands for the paper's two matrices of labels.
-/

noncomputable section
namespace OneHardCode.Hinting
open Complexity Fintype

variable {𝒦 Ω Row J V Z : Type} [Fintype 𝒦] [AddCommGroup Row] [Module F2 Row] [Fintype Row] [Fintype J] [DecidableEq J]
  [AddCommGroup V] [Module F2 V] [Finite V] {k d : ℕ} {ε δ : ℝ}

/-- A family of messages, each depending on one bit `β j`, gives `g X` for a random grid `X` if `∑ β j = e`, and nothing
otherwise. -/
structure SumFamily (Row J M V : Type) [AddCommGroup Row] [Finite Row] [Fintype J] [AddCommGroup M] [Module F2 M] [AddCommGroup V]
    {k : ℕ} (read : (Fin k × Fin k → M) × (Fin k → Row) → V) (ε : ℝ) where
  sim : (Fin k → Row) → Law (V → Place Row k → M)
  dummy : Law (Place Row k → M)
  valid : ∀ X, ∀ s ∈ (sim X).support, Affine s ∧ ∀ v, read (selected (s v) X, X) = v
  encrypt : ∀ (e : F2) (g : (Fin k → Row) → V), Affine g → ∃ μ : Law (Place Row k → J × M × M), ∀ β : J → F2,
    μ.map (pick β) ∼[ε] if ∑ j, β j = e then (unif _).bind fun X => (sim X).map fun s => s (g X) else dummy

/-- Decrypt the version that the last bit of `η` selects, with the key in `η`, and evaluate it at `z`. -/
def openVersion (first : F2) (p p' : (𝒦 → F2) → AffineTable (Fin k → Row) V) (η : (𝒦 → F2) × F2) (z : Fin k → Row) : V :=
  valueAt (if η.2 = first then p η.1 else p' η.1) z

namespace PolyCipher
variable {M : Type} [AddCommGroup M] [Module F2 M] (C : PolyCipher 𝒦 M d ε)

/-- An encryption of `m` under the key `ζ`. -/
def enc (ζ : 𝒦 → F2) (m : M) : Law ((𝒦 → F2) → M) := (C.pad ζ).map fun p ζ' => p ζ' + m

/-- An encryption under a uniform key that is used nowhere else. -/
abbrev locked (m : M) : Law ((𝒦 → F2) → M) := (unif _).bind fun ζ => C.enc ζ m

/-- A ciphertext without a message. -/
abbrev dummy : Law ((𝒦 → F2) → M) := (unif _).bind C.pad

theorem enc_poly (ζ : 𝒦 → F2) (m : M) : ∀ p ∈ (C.enc ζ m).support, Poly d p ∧ p ζ = m :=
  always_map fun p mem => ⟨(C.poly ζ p mem).1.add (.const m), by simp [(C.poly ζ p mem).2]⟩

/-- Given the key of version `b`, the key of the other version is uniform. -/
theorem two_versions (η : (𝒦 → F2) × F2) (b : F2) (m : F2 → M) (F : F2 → ((𝒦 → F2) → M) → ((𝒦 → F2) → M) → Z)
    (swap : ∀ s p p', F (s + 1) p p' = F s p' p) :
    ((unif (𝒦 → F2)).bind fun Δ => (C.enc (η + b • (Δ, 1)).1 (m 0)).bind fun p =>
      (C.enc ((η + b • (Δ, 1)).1 + Δ) (m 1)).map fun p' => F (η + b • (Δ, 1)).2 p p') =
    (C.enc η.1 (m b)).bind fun p => ((unif _).bind fun ζ => C.enc ζ (m (b + 1))).map fun p' => F η.2 p p' := by
  rw [← bind_shift η.1 fun ζ => C.enc ζ _]
  rcases F2.eq_zero_or_one b with rfl | rfl <;>
    simp only [zero_smul, one_smul, add_zero, zero_add, Prod.fst_add, Prod.snd_add, add_add_cancel_right, swap, add_comm _ η.1,
      F2.module_add_self (1 : F2)] <;> rearrange

end PolyCipher

namespace RowCode
variable (code : RowCode Row J k)

/-- A sum of one table entry for each column. -/
def hash {K : Type} [AddCommGroup K] (μ : J × (Fin k → J) → K) (z : Fin k → Row) : K := ∑ j, μ (j, code.column z j)

/-- Different grids differ in some column, so the hash with a uniform table is universal. -/
theorem hash_universal (K : Type) [AddCommGroup K] [Finite K] : (law (code.hash (K := K))).IsUniversalHash := by
  refine isUniversalHash_of_law_sub fun z z' ne => law_onto (fun η => ?_) (by unfold hash; affine)
  obtain ⟨i, ne⟩ := Function.ne_iff.1 ne
  obtain ⟨j, ne⟩ := Function.ne_iff.1 (code.injective.ne ne)
  have differ : code.column z' j ≠ code.column z j := fun e => ne (congrFun e i).symm
  exact ⟨fun p => if p.1 = j then if p.2 = code.column z j then η else 0 else 0, by simp [hash, differ]⟩

/-- Hashing, choosing a version, decrypting and evaluating is a polynomial of low degree in the columns. -/
theorem deg_openVersion (first : F2) {p p' : (𝒦 → F2) → AffineTable (Fin k → Row) V} (h : Poly d p) (h' : Poly d p')
    (μ : J × (Fin k → J) → (𝒦 → F2) × F2) (shift : (𝒦 → F2) × F2) :
    Deg code.quantities (d + 2) fun z => openVersion first p p' (code.hash μ z + shift) z := by
  have η : Deg code.quantities 1 fun z => code.hash μ z + shift :=
    (Deg.sum _ fun j => code.deg_column j fun col => μ (j, col)).add (.const _)
  have at_key {p : (𝒦 → F2) → AffineTable (Fin k → Row) V} (h : Poly d p) :=
    h.comp (fun z => (code.hash μ z + shift).1) fun i => η.additive (·.1 i)
  have table := ((at_key h).mono d.le_succ).add (((η.additive Prod.snd).add (.const first)).smul ((at_key h).add (at_key h')))
  refine (code.deg_valueAt table).congr fun z => congrArg (valueAt · z) ?_
  split_ifs with same
  · rw [same, F2.module_add_self first, zero_smul, add_zero]
  · rw [F2.add_eq_one_iff.2 same, one_smul, add_add_cancel_left]

/-! ## Families that show nothing but their value -/

/-- The family `a`, corrected so that its value is `F`. If `a` is uniform, this is a uniform family with that value. -/
def withValue (d : ℕ) (F : (Fin k → Row) → V) (a : Place Row k → Message Row J V k d) : Place Row k → Message Row J V k d :=
  a + (exists_section (code.value (V := V) (d := d))).choose (code.value a + F)

theorem value_withValue (pos : 0 < k) {F : (Fin k → Row) → V} (h : Deg code.quantities d F)
    (a : Place Row k → Message Row J V k d) : code.value (code.withValue d F a) = F := by
  obtain ⟨b, rfl⟩ := code.exists_family pos h
  rw [withValue, ← map_add, map_add, (exists_section (code.value (V := V) (d := d))).choose_spec, map_add, add_add_cancel_left]

theorem affine_withValue (a : Place Row k → Message Row J V k d) : Affine fun F => code.withValue d F a := by
  unfold withValue
  affine

/-- A uniform family whose value is drawn from `ν`. -/
abbrev familyOf (d : ℕ) (ν : Law ((Fin k → Row) → V)) : Law (Place Row k → Message Row J V k d) :=
  ν.bind fun F => law (code.withValue d F)

/-- Without knowing the bits `β`, one can draw a family with one bit in each message, whose value has the law `ν β`. -/
def Encodable (d : ℕ) (ν : (J → F2) → Law ((Fin k → Row) → V)) : Prop :=
  ∃ μ : Law (Place Row k → J × Message Row J V k d × Message Row J V k d), ∀ β, μ.map (pick β) = code.familyOf d (ν β)

variable {code} in
theorem Encodable.congr {ν ν' : (J → F2) → Law ((Fin k → Row) → V)} (h : code.Encodable d ν) (eq : ∀ β, ν β = ν' β) :
    code.Encodable d ν' := funext eq ▸ h

variable {code} in
theorem Encodable.bind (coins : Law Ω) {ν : Ω → (J → F2) → Law ((Fin k → Row) → V)}
    (h : ∀ ω ∈ coins.support, code.Encodable d (ν ω)) : code.Encodable d fun β => coins.bind fun ω => ν ω β := by
  have : Nonempty (Law (Place Row k → J × Message Row J V k d × Message Row J V k d)) :=
    let ⟨ω, mem⟩ := coins.support_nonempty; ⟨(h ω mem).choose⟩
  choose! μ eq using h
  exact ⟨coins.bind μ, fun β => by unfold familyOf; flatten; exact coins.bind_congr_support fun ω mem => eq ω mem β⟩

/-- Of two polynomials that agree at `X`, the sum of the bits at the columns shared with `X` can choose one. -/
theorem encodable_choice [Nonempty J] (pos : 0 < k) (X : Fin k → Row) {F : F2 → (Fin k → Row) → V}
    (h : ∀ b, Deg code.quantities d (F b)) (same : F 0 X = F 1 X) :
    code.Encodable (d + 1) fun β => .pure fun z => F (code.agreement X β z) z := by
  obtain ⟨t, value⟩ := code.exists_pick pos X h same
  refine ⟨law fun a q => ((t q).1, code.withValue (d + 1) 0 a q + (t q).2.1, (t q).2.2), fun β => ?_⟩
  rw [law_map, familyOf, Law.pure_bind]
  refine Eq.trans (law_congr fun a => ?_) (law_shift (pick β t) _)
  simp only [withValue, ← value β, map_add code.value, add_add_cancel_right, add_zero]
  exact funext fun q => (add_assoc ..).trans (add_right_comm ..)

/-! ## The value -/

/-- The value of the family, for a hash table `μ` and two ciphertexts. -/
def view (μ : J × (Fin k → J) → (𝒦 → F2) × F2) (first : F2) (p p' : (𝒦 → F2) → AffineTable (Fin k → Row) V)
    (z : Fin k → Row) : V := openVersion first p p' (code.hash μ z) z

variable (C : PolyCipher 𝒦 (AffineTable (Fin k → Row) V) d ε)

/-- The grid `X` hashes to the key of a ciphertext of `m`. The second ciphertext is drawn from `other`. -/
def leadsTo (X : Fin k → Row) (m : AffineTable (Fin k → Row) V) (other : Law ((𝒦 → F2) → AffineTable (Fin k → Row) V)) :
    Law ((Fin k → Row) → V) :=
  (unif _).bind fun μ => (C.enc (code.hash μ X).1 m).bind fun p => other.map (code.view μ (code.hash μ X).2 p)

/-- Both ciphertexts are dummies. -/
def leadsNowhere : Law ((Fin k → Row) → V) :=
  (unif _).bind fun μ => (unif F2).bind fun first => C.dummy.bind fun p => C.dummy.map (code.view μ first p)

/-- **The sum of the bits chooses the version that `X` leads to.** The two keys differ by `Δ`, and each bit `β j` adds `Δ` to the
entry of the hash table for column `j` of `X`. The shifted table is uniform again. -/
theorem encodable_leadsTo [Nonempty J] (pos : 0 < k) (X : Fin k → Row) (version : F2 → AffineTable (Fin k → Row) V)
    (agree : valueAt (version 0) X = valueAt (version 1) X) :
    code.Encodable (d + 2 + 1) fun β => code.leadsTo C X (version (∑ j, β j)) (C.locked (version (∑ j, β j + 1))) := by
  let shift (β : J → F2) (Δ : 𝒦 → F2) (q : J × (Fin k → J)) := (β q.1 * if q.2 = code.column X q.1 then 1 else 0) • (Δ, (1 : F2))
  have shifted (β Δ μ z) : code.hash (μ + shift β Δ) z = code.hash μ z + code.agreement X β z • (Δ, 1) :=
    Finset.sum_add_distrib.trans (congrArg _ Finset.sum_smul.symm)
  have real : code.Encodable (d + 2 + 1) fun β => (unif _).bind fun Δ => (unif _).bind fun μ =>
      (C.enc (code.hash μ X).1 (version 0)).bind fun p => (C.enc ((code.hash μ X).1 + Δ) (version 1)).bind fun p' =>
        .pure (code.view (μ + shift β Δ) (code.hash μ X).2 p p') := by
    refine .bind _ fun Δ _ => .bind _ fun μ _ => .bind _ fun p hp => .bind _ fun p' hp' => ?_
    obtain ⟨poly, opens⟩ := C.enc_poly _ _ p hp
    obtain ⟨poly', opens'⟩ := C.enc_poly _ _ p' hp'
    exact (code.encodable_choice pos X (fun b => code.deg_openVersion (code.hash μ X).2 poly poly' μ (b • (Δ, 1)))
      (by simp [openVersion, opens, opens', agree])).congr fun β => congrArg _ (funext fun z => by rw [view, shifted])
  refine real.congr fun β => (Law.bind_congr _ fun Δ => (bind_shift (shift β Δ) _).symm).trans (Draws.second fun μ => ?_)
  have total : code.agreement X β X = ∑ j, β j := by simp [agreement, quantities]
  simp only [add_add_cancel_right, shifted, total]
  refine C.two_versions _ _ version (code.view μ) fun s p p' => funext fun z => ?_
  simp only [view, openVersion, (by decide : ∀ a b : F2, a = b + 1 ↔ ¬a = b), ite_not]

/-- The version that `X` does not lead to stays hidden. -/
theorem leadsTo_locked (X : Fin k → Row) (m m' : AffineTable (Fin k → Row) V) :
    code.leadsTo C X m (C.locked m') ∼[ε] code.leadsTo C X m C.dummy :=
  .bind _ fun μ _ => .bind _ fun p _ =>
    (C.hides m').map (fun p' => code.view μ (code.hash μ X).2 p p') (by unfold view openVersion valueAt; affine)

/-- If the message does not depend on the uniform grid, then by the leftover hash lemma its key is uniform too. -/
theorem leadsTo_unif [DecidableEq 𝒦] (entropy : √(card ((𝒦 → F2) × F2) * (1 / card (Fin k → Row))) / 2 ≤ δ)
    (m : AffineTable (Fin k → Row) V) : ((unif _).bind fun X => code.leadsTo C X m C.dummy) ∼[δ + ε] code.leadsNowhere C := by
  have extract := (leftover_hash (code.hash_universal ((𝒦 → F2) × F2))
    ((unif (Fin k → Row)).collision_le fun X => (mass_unif X).le)).mono entropy
  have hidden := Near.bind (unif _) fun μ _ => .bind (unif F2) fun first _ =>
    (C.hides m).process' C.dummy (code.view μ first) (by unfold view openVersion valueAt; affine)
  refine ((Near.of_close (extract.bind_left fun q =>
    (C.enc q.2.1 m).bind fun p => C.dummy.map (code.view q.1 q.2.2 p))).congr ?_ ?_).trans hidden
  · unfold leadsTo
    flatten
    exact Law.bind_comm (unif _) (unif _) _
  · unfold PolyCipher.enc
    rearrange

/-! ## The simulator -/

/-- The simulator lets `X` lead to a constant `v`, and has a dummy for the other version. -/
def familySim (X : Fin k → Row) : Law (V → Place Row k → Message Row J V k (d + 2 + 1)) :=
  (unif _).bind fun μ => (C.pad (code.hash μ X).1).bind fun p => C.dummy.bind fun p' =>
    law fun a v => code.withValue _ (code.view μ (code.hash μ X).2 (fun ζ => p ζ + (v, 0)) p') a

theorem familySim_valid (pos : 0 < k) (X : Fin k → Row) :
    ∀ s ∈ (code.familySim C X).support, Affine s ∧ ∀ v, code.read (selected (s v) X, X) = v := by
  refine always_bind fun μ _ => always_bind fun p hp => always_bind fun p' hp' => always_map fun a _ =>
    ⟨by unfold withValue view openVersion valueAt; affine, fun v => ?_⟩
  obtain ⟨ζ, -, hp'⟩ := Law.mem_support_bind.1 hp'
  have degree := code.deg_openVersion (code.hash μ X).2 ((C.poly _ p hp).1.add (.const (v, 0))) (C.poly _ p' hp').1 μ 0
  simp only [add_zero] at degree
  refine (congrFun (code.value_withValue pos (degree.mono (Nat.le_succ _)) a) X).trans ?_
  simp [openVersion, (C.poly _ p hp).2]

open Classical in
/-- **Lemma 13.13.** The family exists, if a grid has many more bits than a key. -/
theorem sumFamily [Nonempty J] (pos : 0 < k) (C : PolyCipher 𝒦 (AffineTable (Fin k → Row) V) d ε)
    (entropy : √(card ((𝒦 → F2) × F2) * (1 / card (Fin k → Row))) / 2 ≤ δ) :
    Nonempty (SumFamily Row J _ V (code.read (d := d + 2 + 1)) (ε + δ + ε)) := by
  refine ⟨code.familySim C, code.familyOf _ (code.leadsNowhere C), code.familySim_valid C pos, fun e g hg => ?_⟩
  obtain ⟨table, htable⟩ := exists_table hg
  let version (X : Fin k → Row) (b : F2) : AffineTable (Fin k → Row) V := if b = e then (g X, 0) else table
  have agree (X b) : valueAt (version X b) X = g X := by unfold version; split_ifs <;> simp [htable]
  obtain ⟨μ, eq⟩ := Encodable.bind (unif _) fun X _ => code.encodable_leadsTo C pos X (version X) (by rw [agree, agree])
  refine ⟨μ, fun β => ?_⟩
  have unused := Near.bind (unif _) fun X _ => code.leadsTo_locked C X (version X (∑ j, β j)) (version X (∑ j, β j + 1))
  have hδ : 0 ≤ δ := (div_nonneg (Real.sqrt_nonneg _) zero_le_two).trans entropy
  rw [eq]
  split_ifs with claim
  · refine ((unused.process' (unif _) (code.withValue _) code.affine_withValue).congr rfl ?_).mono (by linarith [unused.nonneg])
    simp only [version, ite_eq_left claim]
    rfl
  · have nothing := (unused.congr rfl (by simp only [version, ite_eq_right claim])).trans (code.leadsTo_unif C entropy table)
    exact (nothing.process' (unif _) (code.withValue _) code.affine_withValue).mono (add_assoc ..).ge

end RowCode
end OneHardCode.Hinting
