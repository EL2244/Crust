import NoisyXor.Notions
import NoisyXor.Pads.Remainder
import NoisyXor.Pads.Source

/-! # One round

A noisy lookup matrix is the sum of its errors, a part that is simple in `T` new blocks, and a remainder. We let the
remainder read a matrix that already has three parts, and get such a matrix with longer addresses (equation 8.2). -/

noncomputable section
namespace NoisyXor.Pads
open Complexity Cryptography Finset
open LpnObfuscation (LooksUniform two_pow_le inv_two_pow_le inv_two_pow_add_self)

variable {G : GateSet} {P : Type} [Fintype P] [Nonempty P] {N l K ν H T f m B c r L L' : ℕ} [NeZero T] {δ δ' : ℝ}
  (M : NoisyMatrix N l K ν H) (I : Identity K T l f m B)

/-- A new slab is made from a key for each value `y` of all blocks, and an old slab for each value of the new blocks. -/
theorem exists_slab (w : M.Public) (key : (Fin T ⊕ P → Str f) → M.Key) :
    ∃ (V : (Fin T → Str f) → (P → Str f) → ShortAddress ν B m → F2)
      (slab : ((Fin T → Str f) → Slab P f (ShortAddress ν B m) c r) →
        Slab (Fin T ⊕ P) f (Str N) (ν * 2 ^ B * (2 ^ H + c)) r),
    ∀ old y α,
      (slab old).error y α = M.entry w (key y) α + M.ideal w (key y) α +
        I.remainder (M.pointer w α) (y ∘ .inl) ((old (y ∘ .inl)).error (y ∘ .inr)) ∧
      ∀ vector, (slab old).entry (fun y j α => I.remainder (M.pointer w α) (y ∘ .inl) (vector (y ∘ .inr) j)) y α =
        M.entry w (key y) α + I.remainder (M.pointer w α) (y ∘ .inl)
          fun a => V (y ∘ .inl) (y ∘ .inr) a + (old (y ∘ .inl)).entry vector (y ∘ .inr) a := by
  choose V words using fun y₂ => I.exists_remainder fun y₁ => M.table (key (Sum.elim y₁ y₂))
  refine ⟨fun y₁ y₂ => V y₂ y₁, fun old => ?_, ?_⟩
  · exact
    { error y α := M.entry w (key y) α + M.ideal w (key y) α +
        I.remainder (M.pointer w α) (y ∘ .inl) ((old (y ∘ .inl)).error (y ∘ .inr))
      simple y α := M.ideal w (key (Sum.elim (y ∘ .inl) (y ∘ .inr))) α +
        I.remainder (M.pointer w α) (y ∘ .inl) (V (y ∘ .inr) (y ∘ .inl)) +
        I.remainder (M.pointer w α) (y ∘ .inl) ((old (y ∘ .inl)).simple (y ∘ .inr))
      isSimple α := ((IsSimple.of_left fun y₂ => words y₂ (M.pointer w α)).add <| IsSimple.of_right fun y₁ =>
        IsSimple.sum fun i : Fin ν × Fin (2 ^ B) => ((old y₁).isSimple (i, I.address (M.pointer w α i.1) y₁)).const_mul
          (I.coeff i.2 (M.pointer w α i.1) y₁)).mono (le_of_eq (by simp only [Fintype.card_prod, Fintype.card_fin]; ring))
      weight y := (old (y ∘ .inl)).weight (y ∘ .inr) }
  refine fun old y α => ⟨rfl, fun vector => ?_⟩
  simp only [Slab.entry, I.remainder_add, I.remainder_sum, Sum.elim_comp_inl_inr]
  exact (by decide : ∀ θ ideal e V s v : F2, θ + ideal + e + (ideal + V + s) + v = θ + (V + (e + s + v))) _ _ _ _ _ _

/-- The cost of a remainder whose terms are looked up in tables on `a` bits. -/
theorem remainder_cost {a : ℕ} (hν : ν ≤ 2 ^ B) (level : L + 2 * B + 2 * a + 4 ≤ L') :
    2 ^ L + (2 * 2 ^ L + 1) * (ν * 2 ^ B * (2 ^ a * (a + 2) + 1) + 1) ≤ 2 ^ L' := by
  have := Nat.lt_two_pow_self (n := a)
  have term : 2 ^ a * (a + 2) + 1 < 4 * (2 ^ a * 2 ^ a) := by nlinarith
  have sum : ν * 2 ^ B * (2 ^ a * (a + 2) + 1) + 1 ≤ 2 ^ B * 2 ^ B * (4 * (2 ^ a * 2 ^ a)) :=
    Nat.mul_lt_mul_of_le_of_lt (Nat.mul_le_mul_right _ hν) term (by positivity)
  generalize ν * 2 ^ B * (2 ^ a * (a + 2) + 1) = t at sum
  calc _ ≤ 4 * 2 ^ L * (t + 1) := by have := Nat.two_pow_pos L; clear sum term; nlinarith
    _ ≤ 4 * 2 ^ L * (2 ^ B * 2 ^ B * (4 * (2 ^ a * 2 ^ a))) := Nat.mul_le_mul_left _ sum
    _ = 2 ^ (L + 2 * B + 2 * a + 4) := by ring
    _ ≤ _ := two_pow_le level

variable {M} in
include I in
/-- **One round.** The numbers of products and of errors grow by the number of entries that a remainder reads. -/
theorem HasThreeParts.round (short : HasThreeParts G P f (ShortAddress ν B m) c r δ L') (secure : M.Secure G L' δ')
    (hν : ν ≤ 2 ^ B) (level : L + 2 * B + 2 * (K * l) + 4 ≤ L') (rows : L + f * (T + Fintype.card P) ≤ L') :
    HasThreeParts G (Fin T ⊕ P) f (Str N) (ν * 2 ^ B * (2 ^ H + c)) r (δ' + (ν * 2 ^ B : ℕ) * δ) L := by
  classical
  obtain ⟨S, old⟩ := short
  choose V slab spec using exists_slab (P := P) (c := c) (r := r) M I
  let new : Source (Fin T ⊕ P) f (Str N) (ν * 2 ^ B * (2 ^ H + c)) r :=
    { Public := M.Public × S.Public
      pub := M.pub.prod S.pub
      vector w y j α := I.remainder (M.pointer w.1 α) (y ∘ .inl) (S.vector w.2 (y ∘ .inr) j)
      slab w := ((M.key.iid _).prod ((S.slab w.2).iid _)).map fun k => slab w.1 k.1 k.2 }
  refine ⟨new, fun O _ few => ?_, fun w y α => ?_⟩
  · have few_rows (Q : Type) [Fintype Q] [DecidableEq Q] (h : Fintype.card Q ≤ T + Fintype.card P) :
        Fintype.card (O × (Q → Str f)) ≤ 2 ^ L' := by
      simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul]
      exact (Nat.mul_le_mul few (two_pow_le (Nat.mul_le_mul_left f h))).trans ((pow_add ..).ge.trans (two_pow_le rows))
    have hidden := replace_remainder (keys := M.pub.prod (M.key.iid (O × (Fin T ⊕ P → Str f))))
      (pointers := fun ω => M.pointer ω.1) (θ := fun ω row => M.entry ω.1 (ω.2 row))
      (remainder := fun p Ξ row α => I.remainder (p α) (row.2 ∘ .inl) (Ξ ((row.1, row.2 ∘ .inl), row.2 ∘ .inr)))
      (fun ω row => V ω.1 (fun y => ω.2 (row.1.1, y)) row.1.2 row.2)
      (secure.pseudorandom _ (few_rows (Fin T ⊕ P) (by simp))) (old.pseudorandom _ (few_rows (Fin T) (by simp)))
      (fun p v => .pi fun row => .pi fun α => I.hasCirc_remainder _ fun i => ?_)
      (fun Ξ => .pi fun row => .pi fun α => I.hasCirc_remainder _ fun i => ?_) (remainder_cost hν level)
    · refine ((IndistWith.of_eq ?_).trans hidden).mono le_rfl ?_
      · simp only [Source.matrix, new, Law.iid, Law.pi_map, Law.pi_prod, Law.pi_uncurry]
        refine Law.ext' fun φ => ?_
        simp only [Law.ex_bind, Law.ex_map, Law.ex_prod]
        refine Law.ex_congr _ fun w => (Law.ex_comm _ _ _).trans <| Law.ex_congr _ fun key => Law.ex_congr _ fun w' =>
          Law.ex_congr _ fun slabs => congrArg φ (funext₂ fun row α => (spec w _ _ row.2 α).2 (S.vector w'))
      · linarith [inv_two_pow_le (show L + 1 ≤ L' by omega), inv_two_pow_add_self L]
    · exact (IsProj.op (fun b _ => I.coeff i.2 (p α i.1) (row.2 ∘ .inl) * (v _ _ + b)) (by fun_prop)
        (IsProj.const 0)).mono (Nat.mul_pos (Nat.two_pow_pos _) (by omega))
    · exact ((HasCirc.table fun q => I.coeff i.2 q (row.2 ∘ .inl) * Ξ _ (i, I.address q (row.2 ∘ .inl))).comp_proj
        (f := fun p : Str N → Fin ν → Fin K → Str l => p α i.1) (by fun_prop)).mono
        (le_of_eq (by simp [len_fun, ← pow_mul, mul_comm l K]))
  · let μ := (M.key.iid (Fin T ⊕ P → Str f)).prod ((S.slab w.2).iid (Fin T → Str f))
    have own : (μ.pr fun k => M.entry w.1 (k.1 y) α ≠ M.ideal w.1 (k.1 y) α) ≤ δ' := by
      rw [Law.pr_prod']
      exact Law.ex_le_const _ fun _ =>
        (Law.pr_pi_apply (fun _ => M.key) y fun k => M.entry w.1 k α ≠ M.ideal w.1 k α).trans_le (secure.rare_error w.1 α)
    have inherited := I.pr_remainder_ne_zero (M.pointer w.1 α) (y ∘ .inl) μ
      (Ξ := fun k => (k.2 (y ∘ .inl)).error (y ∘ .inr)) (δ := δ) fun a => by
        rw [Law.pr_prod]
        exact Law.ex_le_const _ fun _ =>
          (Law.pr_pi_apply (fun _ => S.slab w.2) (y ∘ .inl) (·.error (y ∘ .inr) a ≠ 0)).trans_le (old.rare_error w.2 _ a)
    refine (μ.pr_le_add (E := fun k => (slab w.1 k.1 k.2).error y α ≠ 0) fun k errs => ?_).trans (add_le_add own inherited)
    by_contra neither
    rw [not_or, not_not, not_not] at neither
    exact errs (by rw [(spec ..).1, neither.1, neither.2, add_zero]; exact LinearBits.add_self _)

end NoisyXor.Pads
