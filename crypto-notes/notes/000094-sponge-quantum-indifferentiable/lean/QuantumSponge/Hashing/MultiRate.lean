import QuantumSponge.Hashing.Sponge
import QuantumSponge.Hashing.Padding

/-! # Sponges that share a permutation (Corollary 10.7)

A block of a smaller rate is a full block that ends in zeros. With the padding 10*1, a path shows at which rate it was padded, so
the whole family is one sponge of the largest rate. -/

noncomputable section
namespace QuantumSponge
open Shared.Quantum
variable {b r r' c : ℕ}

theorem Word.bit_resize (le : r' ≤ r) (m : Word r') (i : ℕ) : (m.resize r).bit i = m.bit i := by
  by_cases h : i < r
  exacts [bit_of_lt _ h, by rw [bit_of_le _ (not_lt.1 h), bit_of_le _ (by omega)]]

theorem Word.resize_zero : Word.resize r (0 : Word r') = 0 := funext fun i => by simp [resize, bit]

theorem pathBit_resize (le : r' ≤ r) (p : List (Word r')) : pathBit (p.map (Word.resize r)) = pathBit p := by
  funext j i
  rw [pathBit, pathBit, ← Word.bit_resize le, ← List.getD_map p 0 (Word.resize r), Word.resize_zero]

theorem absorb_resize (le : r' ≤ r) (φ : Word b → Word b) (iv : Word b) (p : List (Word r')) :
    absorb φ iv (p.map (Word.resize r)) = absorb φ iv p := by
  unfold absorb addBlock
  simp only [List.foldl_map, Word.bit_resize le]

theorem absorb_squeeze_resize (le : r' ≤ r) (φ : Word b → Word b) (iv : Word b) (p : List (Word r')) (j : ℕ) :
    absorb φ iv (p.map (Word.resize r) ++ List.replicate j 0) = absorb φ iv (p ++ List.replicate j 0) := by
  rw [← absorb_resize le φ iv (p ++ _), List.map_append, List.map_replicate, Word.resize_zero]

section
variable {ι Msg : Type} (wide : 8 ≤ r) (fits : r + c ≤ b) (iv : Word b) (rate : ι → ℕ) (hrate : ∀ i, 0 < rate i ∧ rate i ≤ r)
  (encode : ι → Msg → List Bit) (length : ι → ℕ∞)
  (apart : ∀ i i' M M', rate i = rate i' → encode i M = encode i' M' → i = i' ∧ M = M')
include hrate apart

/-- The last 1 of a path shows the rate at which it was padded. -/
theorem spongeCompliant_family : SpongeCompliant fun x : ι × Msg => (pad101 (rate x.1) (encode x.1 x.2)).map (Word.resize r) := by
  refine ⟨fun x e => (spongeCompliant_pad101 (hrate x.1).1).ne_nil _ (List.map_eq_nil_iff.1 e), fun x x' j e => ?_⟩
  have bits := congrArg pathBit e
  rw [pathBit_append_zeros, pathBit_resize (hrate _).2, pathBit_resize (hrate _).2] at bits
  exact Prod.ext_iff.2 ((eq_of_pathBit_pad101 (hrate _).1 (hrate _).1 bits).elim (apart _ _ _ _))

variable [DecidableEq ι] [DecidableEq Msg]
include wide fits

/-- The simulator of that one sponge serves the family. -/
theorem family_simulates :
    letI C := Scheme.sponge fits iv (.permutation _) affine_id (spongeCompliant_family rate hrate encode apart)
      (rate ·.1) (hrate ·.1) (length ·.1)
    Simulates bothWays (.family fun i => permutationSponge iv (fun M => pad101 (rate i) (encode i M)) (length i))
      (C.simulator (C.three_queries affine_id)) c 3 :=
  (Scheme.sponge_simulates wide fits iv (spongeCompliant_family rate hrate encode apart) (rate ·.1) (hrate ·.1) (length ·.1)).map id
    (fun _ => rfl) (fun _ => rfl) (fun φ x i _ => congrArg (Word.bit · (i % rate x.1)) (absorb_squeeze_resize (hrate x.1).2 _ _ _ _).symm)
    fun _ => by simp [sponge]

/-- Members of the family that have the same rate are kept apart by the way in which they encode their messages, for instance by
suffixes. cSHAKE and TurboSHAKE have this form too. -/
theorem family_indifferentiable :
    Indifferentiable bothWays (.family fun i => permutationSponge iv (fun M => pad101 (rate i) (encode i M)) (length i)) c 3 :=
  ⟨_, family_simulates wide fits iv rate hrate encode length apart⟩

end

theorem encoded_family : EncodedFamily := fun _ _ _ _ _ _ iv rate encode d wide rates apart =>
  family_indifferentiable wide le_rfl iv rate (fun i => Finset.mem_Icc.1 (rates i)) encode d apart

theorem multi_rate : MultiRate := fun r _ iv wide =>
  family_indifferentiable (ι := Finset.Icc 1 r) wide le_rfl iv (·) (fun i => Finset.mem_Icc.1 i.2) (fun _ M => M) (fun _ => ⊤)
    fun _ _ _ _ rate message => ⟨Subtype.ext rate, message⟩

/-- Only SHA3-256 and SHAKE256 have the same rate, and their suffixes differ. -/
theorem SHA3.apart {f g : SHA3} {M M' : List Bit} (rate : 1600 - f.capacity = 1600 - g.capacity) (e : M ++ f.suffix = M' ++ g.suffix) :
    f = g := by
  have ends := congrArg List.reverse e
  cases f <;> cases g <;> first | rfl | exact absurd rate (by decide) | simp [suffix] at ends

theorem sha3_family : SHA3Family := fun inUse f _ least => by
  have small (g : SHA3) : g.capacity ≤ 1024 := by cases g <;> decide
  refine family_indifferentiable (ι := inUse) (r := 1600 - f.capacity) (by have := small f; omega) (by have := small f; omega) 0
    (fun g => 1600 - g.val.capacity) (fun g => by have := small g; have := least g g.2; omega) (fun g M => M ++ g.val.suffix)
    (fun g => g.val.length) fun g g' M M' rate e => ?_
  obtain rfl : g = g' := Subtype.ext (SHA3.apart rate e)
  exact ⟨rfl, List.append_cancel_right e⟩

end QuantumSponge
