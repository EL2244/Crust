import LearningDnf.Identity.Tools

/-! # One digest for many pointers

A referee sees all the blocks y, but in place of the pointers only a digest. A merge lets the referee do any single
lookup, up to a sum of cylinder intersections. Merges compose, because digests can be treated as pointers. -/

noncomputable section
namespace LearningDnf.Identity
open Pke Finset Function

/-- A merge of pointers q c ∈ X, for c ∈ A, into a digest in D. Every lookup is a sum of at most 2^a pieces and a
remainder. A piece reads the pointers only through the digest and a extra bits of its own, and all these bits are linear
in the pointers. The remainders lie in one space, whose members are short sums of cylinder intersections. -/
structure Merge (A X B Y D : Type) [Fintype B] [AddCommGroup X] [Module F2 X] [AddCommGroup D] [Module F2 D] (a : ℕ) :
    Type 1 where
  Piece : Type
  [fintype : Fintype Piece]
  [nonempty : Nonempty Piece]
  few : Fintype.card Piece ≤ 2 ^ a
  digest : (B → Y) → (A → X) →ₗ[F2] D
  extra : Piece → (B → Y) → (A → X) →ₗ[F2] V a
  remainders : Submodule F2 ((B → Y) → F2)
  cylinders : ∀ {ψ}, ψ ∈ remainders → IsCylinderSum (Fintype.card B * 2 ^ a) ψ
  serves : ∀ (c : A) (S : X → (B → Y) → F2), ∃ W : Piece → (B → Y) → V a → D → F2,
    ∀ q, (fun y => S (q c) y + ∑ i, W i y (extra i y q) (digest y q)) ∈ remainders

attribute [instance] Merge.fintype Merge.nonempty

namespace Merge
variable {A A' X X' B B' Y D D' : Type} [Fintype B] [Fintype B'] [AddCommGroup X] [Module F2 X] [AddCommGroup X'] [Module F2 X']
  [AddCommGroup D] [Module F2 D] [AddCommGroup D'] [Module F2 D'] {a a' : ℕ}

/-- A single pointer is its own digest. -/
def single : Merge Unit X B Y X a where
  Piece := Unit
  few := by simpa using Nat.one_le_two_pow
  digest _ := .proj ()
  extra _ _ := 0
  remainders := ⊥
  cylinders h := IsCylinderSum.zero.congr (congrFun h)
  serves _ S := ⟨fun _ y _ d => S d y, fun q =>
    (Submodule.mem_bot F2).2 <| funext fun y => by simpa using ZModModule.add_self (S (q ()) y)⟩

/-- Pointers may be left out or padded, and so may the digest be padded. -/
def pad (M : Merge A X B Y D a) (embed : (A' → X') →ₗ[F2] A → X)
    (recover : ∀ c', ∃ (c : A) (g : X → X'), ∀ q, g (embed q c) = q c') (pack : D →ₗ[F2] D') (unpack : D' → D)
    (inverse : ∀ d, unpack (pack d) = d) : Merge A' X' B Y D' a where
  Piece := M.Piece
  few := M.few
  digest y := pack ∘ₗ M.digest y ∘ₗ embed
  extra i y := M.extra i y ∘ₗ embed
  remainders := M.remainders
  cylinders := M.cylinders
  serves c' S := by
    obtain ⟨c, g, hg⟩ := recover c'
    obtain ⟨W, hW⟩ := M.serves c fun x => S (g x)
    exact ⟨fun i y e d => W i y e (unpack d), fun q => by simpa only [LinearMap.comp_apply, hg, inverse] using hW (embed q)⟩

/-- Merge each group of pointers with the blocks B, and then merge the digests of the groups with the blocks B'. -/
theorem comp [Fintype A'] [Nonempty A'] [Nonempty B] [Nonempty B'] (M : Merge A X B Y D a) (M' : Merge A' D B' Y D' a')
    {j b : ℕ} (groups : Fintype.card A' ≤ 2 ^ j) (room : j + (a + a') ≤ b) : Nonempty (Merge (A' × A) X (B ⊕ B') Y D' b) := by
  classical
  obtain ⟨pack, unpack, inverse⟩ := exists_packing (V a × V a') (m := b) (by simp; omega)
  let left (y : B ⊕ B' → Y) : B → Y := fun j => y (.inl j)
  let right (y : B ⊕ B' → Y) : B' → Y := fun j => y (.inr j)
  have whole (y) : Sum.elim (left y) (right y) = y := Sum.elim_comp_inl_inr y
  let group (g : A') : (A' × A → X) →ₗ[F2] A → X := .funLeft F2 X (g, ·)
  let digests (u : B → Y) : (A' × A → X) →ₗ[F2] A' → D := .pi fun g => M.digest u ∘ₗ group g
  -- A new remainder is a remainder of M in the blocks B, plus a remainder of M' in the blocks B'.
  let R := ⨅ u' : B' → Y, M.remainders.comap (LinearMap.funLeft F2 F2 (Sum.elim · u'))
  let R' := ⨅ u : B → Y, M'.remainders.comap (LinearMap.funLeft F2 F2 (Sum.elim u ·))
  refine ⟨{
    Piece := A' × M.Piece × M'.Piece
    few := ?few
    digest y := M'.digest (right y) ∘ₗ digests (left y)
    extra i y := pack ∘ₗ (M.extra i.2.1 (left y) ∘ₗ group i.1).prod (M'.extra i.2.2 (right y) ∘ₗ digests (left y))
    remainders := R ⊔ R'
    cylinders := ?cylinders
    serves := ?serves }⟩
  case few =>
    refine le_trans ?_ (two_pow_le room)
    rw [Fintype.card_prod, Fintype.card_prod, pow_add, pow_add]
    exact Nat.mul_le_mul groups (Nat.mul_le_mul M.few M'.few)
  case cylinders =>
    intro _ mem
    obtain ⟨ψ, h, ψ', h', rfl⟩ := Submodule.mem_sup.1 mem
    have first := IsCylinderSum.of_part Sum.inl_injective (rest := right)
      (fun _ _ _ same => funext fun _ => same _ Sum.inr_ne_inl) fun u' => M.cylinders ((Submodule.mem_iInf _).1 h u')
    have second := IsCylinderSum.of_part Sum.inr_injective (rest := left)
      (fun _ _ _ same => funext fun _ => same _ Sum.inl_ne_inr) fun u => M'.cylinders ((Submodule.mem_iInf _).1 h' u)
    refine ((first.add second).congr fun y => (congrArg (ψ + ψ') (whole y)).symm).mono ?_
    rw [Fintype.card_sum, add_mul]
    gcongr <;> omega
  case serves =>
    rintro ⟨g, c⟩ S
    -- The lookup becomes a sum of lookups at the digest of its group, and the second merge serves each of these.
    choose W hW using fun u' : B' → Y => M.serves c fun x u => S x (Sum.elim u u')
    choose W' hW' using fun i u e => M'.serves g fun d u' => W u' i u e d
    refine ⟨fun i y e d => if i.1 = g then W' i.2.1 (left y) (unpack e).1 i.2.2 (right y) (unpack e).2 d else 0, fun q => ?_⟩
    have first {ψ : (B' → Y) → _} (h : ∀ u', ψ u' ∈ M.remainders) : (fun y => ψ (right y) (left y)) ∈ R :=
      (Submodule.mem_iInf _).2 h
    have second {ψ : (B → Y) → _} (h : ∀ u, ψ u ∈ M'.remainders) : (fun y => ψ (left y) (right y)) ∈ R' :=
      (Submodule.mem_iInf _).2 h
    refine Submodule.mem_sup.2 ⟨_, first fun u' => hW u' (group g q), _,
      R'.sum_mem (t := univ) fun i _ => second fun u => hW' i u (M.extra i u (group g q)) (digests u q), funext fun y => ?_⟩
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single g fun g' ne => sum_eq_zero fun _ _ => ite_eq_right ne]
    simp only [ite_true, LinearMap.comp_apply, inverse, Pi.add_apply, Finset.sum_apply, whole, Fintype.sum_prod_type,
      sum_add_distrib]
    exact (add_assoc ..).trans (congrArg _ (add_add_cancel_left ..))

/-- The new tables can be chosen as fixed linear functions of the old one. -/
theorem exists_weights [Fintype X] [Fintype Y] [DecidableEq B] (M : Merge A X B Y D a) (c : A) :
    ∃ w : X × (B → Y) → M.Piece → (B → Y) → V a → D → F2, ∀ (S : X × (B → Y) → F2) q,
      IsCylinderSum (Fintype.card B * 2 ^ a) fun y => S (q c, y) + ∑ i, ∑ p, S p * w p i y (M.extra i y q) (M.digest y q) := by
  classical
  choose w hw using fun p : X × (B → Y) => M.serves c fun x y => if (x, y) = p then 1 else 0
  refine ⟨w, fun S q => (M.cylinders (M.remainders.sum_smul_mem (t := univ) S fun p _ => hw p q)).congr fun y => ?_⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, mul_sum, mul_ite, mul_one, mul_zero,
    sum_ite_eq, mem_univ, ite_true]
  rw [sum_comm]

end Merge
end LearningDnf.Identity
