import EitherKEM.Circuits.Sampling
import EitherKEM.Circuits.Transform
import EitherKEM.Definitions.Scheme
import Shared.Cryptography.Noise.Circuits
/-!
# The cost of the LWE component (Lemma 10.3)

Most of the gates go to the products with the matrix. We use a general multiplier where the paper has one for small
entries, and we expand the matrix afresh for each encryption. The allowance `d` has room for both.
-/
noncomputable section
namespace EitherKEM
open Sum ShannonKEM.KEM Circuits
open Complexity (HasCirc IsProj len bin binDigit)
open Cryptography.Noise (isProj_entry isProj_matrix)
open ShannonKEM (Bit Bits)
open OneInstance (Zq ℓB)
variable {α ι : Type} [Wired α] {P : Params} {L : Level} {k : ℕ} {v : α → Bits (Fin k)}

/-! ## Streams -/

@[fun_prop] theorem isProj_hashInput (h : IsProj v) (domain block : ℕ) :
    IsProj fun x => hashInput (P := P) domain (v x) block := by
  have bit (p : ℕ) := IsProj.ite (p < 8) (.const (binDigit domain p))
    (IsProj.ite (p < 8 + k) (isProj_bitAt h (p - 8)) (.const (binDigit block (p - (8 + k)))))
  exact (((isProj_slice bit 0).sumElim (isProj_slice bit 64)).sumElim (isProj_slice bit 384)).sumElim
    ((isProj_slice bit 640).sumElim (isProj_slice bit 896))

theorem hashCircuit_stream [Finite ι] (P : Params) (domain : ℕ) (h : IsProj v) (position : ι → ℕ) (blocks : ℕ)
    (inside : ∀ i, position i < 1088 * blocks) :
    HashCircuit (fun (H : P.Hash) x i => stream H domain (v x) (position i)) 0 blocks :=
  HashCircuit.blocks (fun b => (isProj_hashInput h domain b).hasCirc (s := 0)) position 0 blocks fun i => by
    have := inside i
    omega

theorem hashCircuit_slice (P : Params) (domain : ℕ) (h : IsProj v) (start length blocks : ℕ)
    (inside : start + length ≤ 1088 * blocks := by omega) :
    HashCircuit (fun (H : P.Hash) x => (slice (stream H domain (v x)) start : Bits (Fin length))) 0 blocks :=
  hashCircuit_stream P domain h (fun i : Fin length => start + i) blocks fun i => by omega

variable (listed : L ∈ levels)
include listed

theorem hashCircuit_matrix : HashCircuit L.matrix (3 * L.d / 32) (L.n * L.blocks) := by
  have column (j : Fin L.n) :=
    (hashCircuit_stream L.code 58 ((IsProj.id (α := Seed)).append (.const (bin 32 j)))
      (fun p : Fin (68 * L.blocks) × Fin 13 => 16 * p.1 + p.2) L.blocks fun p => by omega).map
    (hasCirc_column L.n 127 (N := 68 * L.blocks) (by count_at listed)
      fun p => HasNumber.wires (isProj_comp IsProj.id (Prod.mk p)))
  have transpose : IsProj fun c : Fin L.n → Fin L.n → Zq => (.of fun i j => c j i : L.SquareMatrix) :=
    isProj_matrix fun i j => isProj_at (isProj_at IsProj.id j) i
  refine (((HashCircuit.pi column).select transpose).mono ?_ ?_).congr fun _ _ => rfl
  all_goals count_at listed

theorem hasCirc_sample : HasCirc L.sample (2 ^ 16 * (L.n + L.n)) := by
  have small (p : ℕ) : L.lwe.L.getD p 0 < 2 ^ 2 := by
    rw [List.getD_eq_getElem?_getD]
    cases found : L.lwe.L[p]? with
    | none => decide
    | some a =>
      obtain ⟨b, -, copies⟩ := List.mem_flatMap.1 (List.mem_of_getElem? found)
      exact (List.eq_of_mem_replicate copies).trans_lt (b.2.trans_le (by count_at listed))
  have entries := hasCirc_shuffled (k := L.n + L.n) (b := 32) (by decide) L.lwe.L small (by count_at listed)
  have halves := (isProj_comp (IsProj.id (α := Fin (L.n + L.n) → Zq)) finSumFinEquiv).comp_circ entries
  exact halves.congr fun _ => funext fun _ => by simp only [Level.sample, Function.comp_apply]

theorem hashCircuit_secretVectors (domain : ℕ) (h : IsProj v) (start ℓ : ℕ) (early : start ≤ 2176) (few : ℓ ≤ L.ℓA) :
    HashCircuit (fun (H : L.Hash) x (i : Fin ℓ) => L.secretVectors (stream H domain (v x)) start i)
      (L.d / 64) 8000 := by
  have bytes := hashCircuit_stream L.code domain h
    (fun p : (Fin ℓ × Fin (L.n + L.n)) × Fin 32 => start + 32 * (finProdFinEquiv p.1).val + p.2) 8000 fun p => by
      have : ℓ * (L.n + L.n) ≤ 256000 := (Nat.mul_le_mul_right _ few).trans (by count_at listed)
      have := (finProdFinEquiv p.1).2
      omega
  have one (i : Fin ℓ) := (hasCirc_sample listed).comp_proj
    (f := fun (r : Bits ((Fin ℓ × Fin (L.n + L.n)) × Fin 32)) p b => r ((i, p), b)) (by fun_prop)
  refine ((bytes.map (HasCirc.pi_const one)).mono ?_ le_rfl).congr fun _ _ => rfl
  rw [Nat.zero_add, Fintype.card_fin]
  exact (Nat.mul_le_mul_right _ few).trans (by count_at listed)

/-! ## Construction 7.2 -/

private theorem short : L.n ≤ 2 ^ 13 := by count_at listed

theorem hasCirc_syndromes :
    HasCirc (fun p : L.SquareMatrix × (Fin L.ℓA → L.SecretVector) => L.syndromes p.1 p.2) L.d := by
  have given := IsProj.id (α := L.SquareMatrix × (Fin L.ℓA → L.SecretVector))
  have entry (p : Fin L.ℓA × Fin L.n) :=
    have e := isProj_at given.snd p.1
    hasCirc_add_dotProduct (short listed) (isProj_at e (inl p.2)) (.pi (isProj_entry given.fst p.2)) (isProj_comp e inr)
  exact ((HasCirc.pi_const entry).mono (by count_at listed)).congr fun _ => rfl

theorem hasCirc_body :
    HasCirc (fun p : L.SquareMatrix × (Fin L.ℓA × Fin L.n → Zq) × (Fin ℓB → L.SecretVector) × L.Message =>
      L.body p.1 p.2.1 p.2.2.1 p.2.2.2) (Fintype.card L.BodyPosition * (L.n * 1222 + 2000)) := by
  have given := IsProj.id (α := L.SquareMatrix × (Fin L.ℓA × Fin L.n → Zq) × (Fin ℓB → L.SecretVector) × L.Message)
  have f (j) := isProj_at given.snd.snd.fst j
  refine HasCirc.pi_const ?_
  rintro ⟨j, r | i⟩
  · exact hasCirc_add_dotProduct (short listed) (isProj_at (f j) (inl r)) (.pi fun c => isProj_entry given.fst c r)
      (isProj_comp (f j) inr)
  · have mask := hasCirc_dotProduct (short listed) (isProj_comp given.snd.fst (Prod.mk i)) (isProj_comp (f j) inr)
    have bit := (Decides.eq_const ((isProj_at given.snd.snd.snd (j, i)).hasCirc (s := 0)) 1).ite
      ((IsProj.const (4096 : Zq)).hasCirc (s := 0)) ((IsProj.const 0).hasCirc (s := 0))
    exact (hasCirc_residue_add mask bit).mono (by simp only [Complexity.len_F2, len_residue]; omega)

theorem hasCirc_decode :
    HasCirc (fun p : (Fin L.ℓA → L.SecretVector) × (L.BodyPosition → Zq) => L.decode p.1 p.2) (L.d / 256) := by
  have given := IsProj.id (α := (Fin L.ℓA → L.SecretVector) × (L.BodyPosition → Zq))
  have bit (p : Fin ℓB × Fin L.ℓA) :=
    have mask := hasCirc_dotProduct (short listed) (isProj_comp given.snd fun r => (p.1, inl r))
      (isProj_comp (isProj_at given.fst p.2) inr)
    have noisy := hasCirc_residue_add ((isProj_at given.snd (p.1, inr p.2)).hasCirc (s := 0))
      ((HasNumber.val mask).table fun a => -(a : Zq))
    (HasNumber.val noisy).table fun a => if a ∈ Finset.Icc 2048 6143 then (1 : Bit) else 0
  refine ((HasCirc.pi_const bit).mono (by count_at listed)).congr fun _ => funext fun (j, i) => ?_
  simp only [Level.decode, ZMod.natCast_zmod_val, sub_eq_add_neg, Function.comp_def]

/-! ## Figure 2 -/

theorem hashCircuit_encrypt :
    HashCircuit (fun (H : L.Hash) (p : Bits L.KeyPosition₂ × L.Point) => L.encrypt H p.1 p.2)
      (9 * L.d / 20) (2 ^ 19 - 2 ^ 14) := by
  have given := IsProj.id (α := Bits L.KeyPosition₂ × L.Point)
  have seed := isProj_comp given.fst inl
  have salt := isProj_comp given.snd inl
  have input := (seed.append salt).append (isProj_comp given.snd (inr ∘ finProdFinEquiv.symm))
  have vectors := hashCircuit_secretVectors listed 49 input 2176 ℓB le_rfl (by count_at listed)
  have body := (((hashCircuit_matrix listed).comp_proj seed).prodMk <|
    (HashCircuit.circuit (hasCirc_unpack.comp_proj (isProj_comp given.fst inr))).prodMk <|
    vectors.prodMk (.wires (isProj_comp given.snd inr))).map (hasCirc_body listed)
  have core := (HashCircuit.wires salt).append
    ((hashCircuit_slice L.code 49 input 320 1856 2).append (body.select (isProj_pack IsProj.id)))
  refine (((hashCircuit_slice L.code 49 input 0 320 1).prodMk core).mono ?_ ?_).congr fun _ _ => rfl
  all_goals count_at listed

theorem hashCircuit_vectors (σ : MasterSeed) :
    HashCircuit (fun (H : L.Hash) (_ : α) => (L.expand H σ).vectors) (L.d / 64) 8001 :=
  (((hashCircuit_secretVectors listed 48 IsProj.id 1088 L.ℓA (by omega) le_rfl).comp
    (hashCircuit_slice L.code 53 (.const σ) 0 640 1)).mono (by omega) le_rfl).congr fun _ _ => rfl

theorem hashCircuit_publicKey (σ : MasterSeed) :
    HashCircuit (fun (H : L.Hash) (_ : Unit) => L.publicKey H (L.expand H σ)) (2 * L.d) (2 ^ 19) := by
  have seed := (hashCircuit_slice L.code 48 IsProj.id 0 320 1).comp
    (hashCircuit_slice L.code 53 (IsProj.const (α := Unit) σ) 0 640 1)
  have syndromes :=
    (((hashCircuit_matrix listed).comp seed).prodMk (hashCircuit_vectors listed σ)).map (hasCirc_syndromes listed)
  refine ((seed.append (syndromes.select (isProj_pack IsProj.id))).mono ?_ ?_).congr fun _ _ => rfl
  all_goals count_at listed

theorem hashCircuit_decrypt (σ : MasterSeed) :
    HashCircuit (fun H : L.Hash => L.decrypt (L.expand H σ)) (L.d / 64 + L.d / 200) 8001 := by
  have core := IsProj.id (α := Bits L.CiphertextPosition₂)
  have message := ((hashCircuit_vectors listed σ).prodMk
    (.circuit (hasCirc_unpack.comp_proj (isProj_comp core (inr ∘ inr))))).map (hasCirc_decode listed)
  refine (((HashCircuit.wires (isProj_comp core inl)).append message).mono ?_ ?_).congr fun _ _ => rfl
  all_goals count_at listed

variable (X : L.Implementation)

theorem hasCirc_relabel :
    HasCirc (fun p : Bits L.KeyPosition₂ × Bits L.CiphertextPosition₂ => X.relabel p.1 p.2) (2 ^ 33) := by
  have : len (Bits L.CiphertextPosition₂) ≤ 2 ^ 32 := by count_at listed
  exact (hasCirc_add_tagPad X.pkh).mono (Nat.add_le_add (b := 2 ^ 32) (by have := X.small.2; omega) this)

theorem hashCircuit_derive :
    HashCircuit (fun (H : L.Hash) (p : Bits L.KeyPosition₂ × Seed × Bits L.CiphertextPosition₂) =>
      X.derive H p.1 p.2.1 p.2.2) (2 ^ 32) 1 := by
  have given := IsProj.id (α := Bits L.KeyPosition₂ × Seed × Bits L.CiphertextPosition₂)
  have all := IsProj.id (α := (Bits L.KeyPosition₂ × Seed × Bits L.CiphertextPosition₂) × Bits (Fin 448))
  have salt := isProj_slice (k := 256) (isProj_bitAt (isProj_comp all.fst.snd.snd inl)) 0
  have key := hashCircuit_slice L.code 52 ((all.fst.snd.fst.append salt).append all.snd) 0 L.κ 1 (by count_at listed)
  exact (((HashCircuit.circuit (hasCirc_digest X.pkh X.digest given.fst given.snd.snd)).share key).mono
    (by have := X.small.2; omega) le_rfl).congr fun _ _ => rfl

/-- A decapsulation samples the secret vectors again, so only the public key and ζ are stored. -/
theorem hashCircuit_decaps (σ : MasterSeed) :
    HashCircuit (fun (H : L.Hash) (p : Bits (L.KeyPosition₂ ⊕ Fin 320) × Bits L.CiphertextPosition₂) =>
      let pk := p.1 ∘ inl
      let core := X.relabel pk p.2
      let again := L.encrypt H pk (L.decrypt (L.expand H σ) core)
      if again.2 = core then ((1 : Bits Unit), X.derive H pk again.1 core) else (0, X.derive H pk (p.1 ∘ inr) core))
      (L.d / 2) (2 ^ 19 - 1) := by
  have given := IsProj.id (α := Bits (L.KeyPosition₂ ⊕ Fin 320) × Bits L.CiphertextPosition₂)
  have pk := isProj_comp given.fst inl
  have core := (given.fst.hasCirc (s := 0)).prodMk ((hasCirc_relabel listed X).comp_proj (pk.prodMk given.snd))
  have again := (hashCircuit_encrypt listed).comp
    ((HashCircuit.wires pk).prodMk ((hashCircuit_decrypt listed σ).comp_proj given.snd))
  have derive := (hashCircuit_derive listed X).comp_proj
    ((pk.comp IsProj.id.fst).prodMk (IsProj.id.snd.prodMk IsProj.id.fst.snd))
  have whole := (hashCircuit_compare given.snd (isProj_comp given.fst inr) again derive).comp (.circuit core)
  refine (whole.mono ?_ ?_).congr fun _ _ => ?_
  · count_at listed
  · count_at listed
  · dsimp only

/-- **Lemma 10.3, for the LWE component.** -/
theorem lwe_costs : X.lweKEM.Costs (L.d / 2) (2 ^ 19 - 1) where
  encaps x := by
    have all := IsProj.id (α := Bits L.KeyPosition₂ × Seed × Bits L.CiphertextPosition₂)
    have encrypt := (hashCircuit_encrypt listed).comp_proj (IsProj.id.prodMk (.const x))
    have relabel := (hasCirc_relabel listed X).comp_proj (all.fst.prodMk all.snd.snd)
    refine ((encrypt.share ((HashCircuit.circuit relabel).prodMk (hashCircuit_derive listed X))).mono ?_ ?_).congr
      fun _ _ => rfl
    all_goals count_at listed
  decaps σ := by
    have pk := hashCircuit_publicKey listed σ
    have ζ : HashCircuit (fun H (_ : Unit) => (L.expand H σ).ζ) 0 1 :=
      (hashCircuit_slice L.code 53 (.const σ) 640 320 1).congr fun _ _ => rfl
    have setup := (HashCircuit.wires (.const true)).prodMk (pk.prodMk (ζ.prodMk (pk.append ζ)))
    refine ⟨_, inferInstance, fun H => L.publicKey H (L.expand H σ) ⧺ (L.expand H σ).ζ, _, ?_,
      (setup.mono ?_ ?_).congr fun _ _ => rfl, hashCircuit_decaps listed X σ, fun _ _ _ => ?same⟩
    case same =>
      simp only [Level.Implementation.lweKEM, elim_comp_inl, elim_comp_inr]
      exact if_congr .rfl rfl rfl
    all_goals count_at listed

end EitherKEM
