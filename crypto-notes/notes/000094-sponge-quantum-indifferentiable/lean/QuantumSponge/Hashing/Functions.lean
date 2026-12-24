import QuantumSponge.Hashing.Transfer
import QuantumSponge.Hashing.SpongeScheme
import QuantumSponge.Statements
import Shared.Quantum.Permutation.Functions

/-! # Constructions over a random function (Theorem 11.2)

The constants need an outer part of eight bits. A random function can be given eight more output bits that are never used or shown,
so here any rate will do. -/

noncomputable section
namespace QuantumSponge
open Shared.Quantum Word
variable {M Ω G Msg : Type} {b r c : ℕ}

theorem Word.affine_part : Affine (part r c : Word b → Word c) := fun x y z => funext fun _ => affine_bit _ x y z

theorem Word.bit_part {i : ℕ} (h : i < c) (s : Word b) : (part 0 c s).bit i = s.bit i := by rw [bit_of_lt _ h, part, Nat.zero_add]

namespace Scheme
variable [DecidableEq Ω] (C : Scheme (Ω → Word b) Ω M Ω G Msg b)

theorem part_setPart_wide (s : Word (b + 8)) (g : Word b) : part 0 b (setPart 0 s g) = g := part_setPart (by omega) s g

/-- The same construction, with eight more bits at the end of the state. -/
@[reducible] def widen : Scheme (Ω → Word (b + 8)) Ω M Ω G Msg (b + 8) where
  iv := setPart 0 0 C.iv
  input s := C.input (part 0 b s)
  input_injective _ := C.input_injective _
  inner s := C.inner (part 0 b s)
  setInner s g := setPart 0 s (C.setInner (part 0 b s) g)
  inner_setInner _ _ := by rw [part_setPart_wide, C.inner_setInner]
  setInner_inner _ := by rw [C.setInner_inner, setPart_part]
  setInner_setInner _ _ _ := by rw [part_setPart_wide, C.setInner_setInner, setPart_setPart]
  innerOfInput := C.innerOfInput
  innerOfInput_input _ := C.innerOfInput_input _
  Terminal := C.Terminal
  not_terminal_nil := C.not_terminal_nil
  prim := .function Ω (b + 8)
  of_inverse := nofun
  length := C.length
  rate := C.rate
  rate_pos := C.rate_pos
  rate_le m := Nat.le_add_right_of_le (C.rate_le m)
  path := C.path
  path_ne_nil := C.path_ne_nil
  path_prefix := C.path_prefix
  path_injective := C.path_injective
  not_terminal := C.not_terminal
  outer {m _ i} inner shown s g := by
    have inside := shown.trans_le (C.rate_le m)
    rw [setPart, ite_eq_left (by omega), Nat.sub_zero, bit_of_lt _ inside, C.outer inner shown, part, Nat.zero_add, bit_val]
  affine_setInner g x y z := funext fun i => by
    simp only [setPart, Pi.add_apply, Pi.sub_apply]
    split_ifs
    exacts [(affine_bit _).comp ((C.affine_setInner g).comp affine_part) x y z, rfl]
  affine_input _ := affine_const 0

variable [Fintype Ω] [Fintype M] [DecidableEq M] [Fintype G] [DecidableEq G] [Inhabited G] [DecidableEq Msg]

theorem indifferentiable_of_function {n : ℕ} (capacity : Fintype.card G = 2 ^ c) (fits : c ≤ b)
    (uses : ∀ t, UsesQueries (C.widen.access (t + 1)) (C.widen.call (part 0 b) · t) n) {hash : (Ω → Word b) → Hash Msg}
    {evaluations : Msg × ℕ → ℕ} (hashes : ∀ φ m (i : ℕ), i < C.length m → hash φ (m, i) = C.hashOf (C.walk φ) (m, i))
    (costs : ∀ x, evaluations x = C.mode.evaluations x) : Indifferentiable id ⟨hash, C.length, evaluations⟩ c n := by
  obtain ⟨e, exact⟩ := IdealOracle.exists_function_embedding Ω (Word (b + 8))
  let narrow (φ : Ω → Word (b + 8)) (x : Ω) : Word b := part 0 b (φ x)
  have walk (φ p) : C.walk (narrow φ) p = part 0 b (C.widen.walk φ p) := by
    rw [Iteration.walk, ← part_setPart_wide 0 C.iv]
    exact List.foldl_hom (part 0 b) fun _ _ => rfl
  have uniform := ex_comp_of_additive narrow (fun _ _ => funext fun _ => funext fun i => by
    simp only [narrow, part, Pi.add_apply, bit_of_lt _ (by omega : 0 + i < b + 8)])
    fun φ => ⟨fun x => setPart 0 0 (φ x), funext fun _ => part_setPart_wide _ _⟩
  refine ⟨_, (C.widen.simulates capacity (by omega) e (fun t _ z ψ hψ => (exact t z ψ hψ).trans ?_) uses).map narrow uniform
    (fun _ => rfl) (fun φ m i inside => ?_) costs⟩
  · exact mul_le_mul_of_nonneg_right (by positivity) (norm₂_nonneg _)
  · rw [hashes _ m i inside, hashOf, walk]
    exact bit_part ((mod_lt_rate (C := C) inside).trans_le (C.rate_le m)) _

end Scheme

theorem sponge_over_function : SpongeOverFunction := fun r _ iv _ d pos compliant =>
  (Scheme.sponge le_rfl iv (.function _ _) (affine_const 0) compliant (fun _ => r)
    (fun _ => ⟨pos, le_rfl⟩) fun _ => d).indifferentiable_of_function (by simp) (by omega) (Scheme.three_queries _ affine_part)
    (fun _ _ _ _ => rfl) fun _ => by simp [sponge]

/-! ## Merkle–Damgård -/

/-- The inner part is the `c` bits after the first `r`. A hash that shows some of it must come from a terminal path. -/
@[reducible] def Scheme.merkleDamgard [DecidableEq M] (fits : r + c ≤ b) (iv : Word b) {pad : Msg → List M} (ne_nil : ∀ m, pad m ≠ [])
    (injective : pad.Injective) {d : ℕ} (short : d ≤ b) (Terminal : List M → Prop) (nil : ¬Terminal [])
    (final : ∀ {m p a}, p ++ [a] <+: pad m → ¬Terminal p) (hidden : ∀ m, ¬Terminal (pad m) → d ≤ r) :
    Scheme (M × Word b → Word b) (M × Word b) M (M × Word b) (Word c) Msg b where
  iv := iv
  input s m := (m, s)
  input_injective _ _ _ := congrArg Prod.fst
  inner := part r c
  setInner := setPart r
  inner_setInner := part_setPart fits
  setInner_inner := setPart_part
  setInner_setInner := setPart_setPart
  innerOfInput x := part r c x.2
  innerOfInput_input _ _ := rfl
  Terminal := Terminal
  not_terminal_nil := nil
  prim := .function _ b
  of_inverse := nofun
  length _ := d
  rate _ := d
  rate_pos _ h := by exact_mod_cast h
  rate_le _ := short
  path m _ := pad m
  path_ne_nil m _ := ne_nil m
  path_prefix _ _ _ _ := List.prefix_refl _
  path_injective h h' e :=
    have first {j : ℕ} (h : (j * d : ℕ) < (d : ℕ∞)) : j = 0 := by nlinarith [Nat.cast_lt.1 h]
    ⟨injective e, (first h).trans (first h').symm⟩
  not_terminal := final
  outer inner shown := setPart_of_lt (shown.trans_le (hidden _ inner))
  affine_setInner := affine_setPart
  affine_input _ := affine_const 0

theorem chopped_merkle_damgard : ChoppedMerkleDamgard := fun _ _ _ r c iv _ ne_nil injective =>
  (Scheme.merkleDamgard le_rfl iv ne_nil injective (Nat.le_add_right r c) (fun _ => False) id (fun _ => id)
    fun _ _ => le_rfl).indifferentiable_of_function (by simp) (by omega) (Scheme.three_queries _ affine_part)
    (fun _ _ _ inside => congrArg (Word.bit _) (Nat.mod_eq_of_lt (Nat.cast_lt.1 inside)).symm) fun _ => rfl

theorem prefix_free_merkle_damgard : PrefixFreeMerkleDamgard := fun _ _ _ _ _ c iv pad ne_nil prefixFree => by
  refine (Scheme.merkleDamgard (Nat.zero_add c).le iv ne_nil (fun _ _ e => prefixFree _ _ (e ▸ List.prefix_refl _)) le_rfl
    (· ∈ Set.range pad) (fun ⟨m, e⟩ => ne_nil m e) ?_ fun m inner => (inner ⟨m, rfl⟩).elim).indifferentiable_of_function
    (by simp) le_rfl (Scheme.one_query _ affine_part ⟨fun x => ⟨x, rfl⟩, fun s s' g => ?_⟩)
    (fun _ _ _ inside => congrArg (Word.bit _) (Nat.mod_eq_of_lt (Nat.cast_lt.1 inside)).symm) fun _ => rfl
  · rintro m _ a longer ⟨m', rfl⟩
    obtain rfl := prefixFree m' m ((List.prefix_append _ _).trans longer)
    simpa using longer.length_le
  · simp only [Scheme.part_setPart_wide]
    exact funext fun m => congrArg (m, ·) (funext fun i => by simp [setPart])

/-- Instance (iv), which includes NMAC: the last block goes to a compression function of its own. -/
theorem independent_finalization (M₁ M₂ : Type) [Fintype M₁] [DecidableEq M₁] [Fintype M₂] [DecidableEq M₂] (iv : Word c) :
    Indifferentiable id (merkleDamgard iv (fun x : List M₁ × M₂ => x.1.map Sum.inl ++ [Sum.inr x.2]) c)
      (capacity := c) (queries := 1) := by
  refine prefix_free_merkle_damgard _ _ c iv _ (fun _ => by simp) fun ⟨p, m⟩ ⟨p', m'⟩ => ?_
  induction p generalizing p' with
  | nil => cases p' <;> simp
  | cons a p ih => cases p' with
    | nil => simp
    | cons a' p' =>
      intro h
      obtain ⟨first, rest⟩ := List.cons_prefix_cons.1 h
      simpa [Sum.inl.inj first] using ih p' rest

end QuantumSponge
