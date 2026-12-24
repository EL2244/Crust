import ApproximateObfuscation.Pseudorandom.Generator.Column

/-!
# The hybrid argument over the columns

The library's generator `Hill.staircase` arranges independent copies of the stream like a staircase and hashes each column.
All that it outputs before a column can be computed from the views in that column and from the copies that miss it. The
reduction draws these copies itself.
-/

set_option synthInstance.maxSize 2048

noncomputable section

namespace ApproximateObfuscation.Generator

open Complexity Cryptography Hill Function

section OneLength
variable {Z X : Type} {L C r ℓ : ℕ} (g : Z × X → Str L)

/-- The public part of the output and the hashes of the columns. -/
abbrev Output (Z : Type) (L C r ℓ : ℕ) : Type := (Hash L r ℓ × (Fin (C + L) × Fin r → Z)) × (Fin C → Str ℓ)

/-- The output in which only the first `t` columns are hashed, and the others are taken from `u`. Each copy is given as its public
part and its stream. -/
def outputUpTo (t : ℕ) (H : Hash L r ℓ) (copy : Fin (C + L) × Fin r → Z × Str L) (u : Fin C → Str ℓ) : Output Z L C r ℓ :=
  ((H, fun b => (copy b).1), fun c => if c.val < t then fun a => H a ⬝ᵥ fun p => (copy (copyAt c p)).2 p.1 else u c)

/-- Of the copies that meet the column `c`, the output before it needs only the views. -/
theorem outputUpTo_view (c : Fin C) (H : Hash L r ℓ) (w : Fin L × Fin r → Z × X) (rest : Fin (C + L) × Fin r → Z × X)
    (u : Fin C → Str ℓ) :
    outputUpTo c H (extend (copyAt c) (fun p => view g p.1 (w p)) fun b => ((rest b).1, g (rest b))) u =
      outputUpTo c H (fun b => ((extend (copyAt c) w rest b).1, g (extend (copyAt c) w rest b))) u := by
  generalize eq : (extend (copyAt c) (fun p => view g p.1 (w p)) fun b => ((rest b).1, g (rest b))) = copy
  have known (b : Fin (C + L) × Fin r) : (copy b).1 = (extend (copyAt c) w rest b).1 ∧
      ∀ i : Fin L, b.1.val + i < c + L → (copy b).2 i = g (extend (copyAt c) w rest b) i := by
    by_cases h : ∃ p, copyAt c p = b
    · obtain ⟨p, rfl⟩ := h
      simp only [← eq, (copyAt_injective c).extend_apply]
      exact ⟨rfl, fun i hi => ite_eq_left (by simp only [copyAt] at hi; omega)⟩
    · simp [← eq, extend_apply' _ _ _ h]
  refine Prod.ext (Prod.ext rfl (funext fun b => (known b).1)) (funext fun c' => ite_congr rfl (fun lt => ?_) fun _ => rfl)
  exact funext fun a => congrArg (H a ⬝ᵥ ·) (funext fun p => (known _).2 p.1 (by simp only [copyAt]; omega))

theorem outputUpTo_succ (c : Fin C) (H : Hash L r ℓ) (copy : Fin (C + L) × Fin r → Z × Str L) (u : Fin C → Str ℓ) :
    outputUpTo (c + 1) H copy u = outputUpTo c H copy (update u c fun a => H a ⬝ᵥ fun p => (copy (copyAt c p)).2 p.1) := by
  refine Prod.ext rfl (funext fun c' => ?_)
  simp only [outputUpTo, update_apply]
  split_ifs <;> first | rfl | omega | (subst_vars; rfl)

variable [Finite Z] [Nonempty Z] [Finite X] [Nonempty X]

/-- The generator's output, with coins in place of all but the first `t` hashes. -/
def hybrid (C r ℓ t : ℕ) : Law (Output Z L C r ℓ) :=
  (unif (Fin (C + L) × Fin r → Z × X)).bind fun w => (unif (Hash L r ℓ)).bind fun H =>
    law (outputUpTo t H fun b => ((w b).1, g (w b)))

/-- The reduction puts its challenge into the column `c`. -/
def embed (c : Fin C) (q : (Hash L r ℓ × (Fin L × Fin r → Z × Str L)) × Str ℓ) : Law (Output Z L C r ℓ) :=
  (unif (Fin (C + L) × Fin r → Z × X)).bind fun rest => law fun u : Fin C → Str ℓ =>
    outputUpTo c q.1.1 (extend (copyAt c) q.1.2 fun b => ((rest b).1, g (rest b))) (update u c q.2)

/-- The copies that meet a given column can be drawn first. -/
theorem hybrid_eq (c : Fin C) (t : ℕ) : hybrid g C r ℓ t =
    (unif (Fin L × Fin r → Z × X)).bind fun w => (unif (Hash L r ℓ)).bind fun H => (unif _).bind fun rest =>
      law (outputUpTo t H fun b => ((extend (copyAt c) w rest b).1, g (extend (copyAt c) w rest b))) := by
  conv_lhs => rw [hybrid, ← unif_bind_extend (W := Z × X) (copyAt_injective (L := L) (r := r) c)]
  simp only [Law.bind_bind, law_bind]
  exact (Law.bind_comm _ _ _).trans (Law.bind_congr _ fun _ => Law.bind_comm _ _ _)

theorem hybrid_eq_withCoins (c : Fin C) : hybrid g C r ℓ c = ((column g r).bind (withCoins ℓ)).bind (embed g c) := by
  simp only [hybrid_eq g c, column, withCoins, embed, Law.bind_bind, law_bind, outputUpTo_view]
  refine Law.bind_congr _ fun w => Law.bind_congr _ fun H => .trans (Law.bind_congr _ fun rest => ?_) (Law.bind_comm _ _ _)
  exact (unif_bind_update c _).trans (Law.bind_comm _ _ _)

theorem hybrid_eq_withHash (c : Fin C) : hybrid g C r ℓ (c + 1) = ((column g r).bind (withHash ℓ)).bind (embed g c) := by
  simp only [hybrid_eq g c, column, withHash, embed, Law.bind_bind, law_bind, outputUpTo_view, funext (outputUpTo_succ c _ _),
    (copyAt_injective c).extend_apply]

theorem hybrid_zero : hybrid g C r ℓ 0 = unif (Output Z L C r ℓ) := by
  have part : (law fun (w : Fin (C + L) × Fin r → Z × X) b => (w b).1) = unif _ :=
    (law_pi_eq_pi fun _ (w : Z × X) => w.1).trans (by rw [unif_fun]; exact congrArg _ (funext fun _ => law_fst id))
  rw [unif_prod, unif_prod, ← part, hybrid, Law.bind_comm]
  rfl

theorem hybrid_last : hybrid g C r ℓ C = law (staircase g C r ℓ) := by
  unfold hybrid outputUpTo
  simp only [Fin.is_lt, ite_true, law_const]
  exact (law_prod' (staircase g C r ℓ)).symm

end OneLength

section Time
variable {α : Type} {e : α → Tree} {L C r ℓ t : α → ℕ} {Z : α → Type} [∀ a, Coded (Z a)]

@[ptime] theorem ptime_extend_copyAt {c : ∀ a, Fin (C a)} {w : ∀ a, Fin (L a) × Fin (r a) → Z a}
    {rest : ∀ a, Fin (C a + L a) × Fin (r a) → Z a} (hL : PTime e L) (hr : PTime e r) (hc : PTime e c) (hw : PTime e w)
    (hrest : PTime e rest) : PTime e fun a => extend (copyAt (c a)) (w a) (rest a) :=
  .extend (by unfold copyAt; ptime) (fun _ => copyAt_injective _) hw hrest

@[ptime] theorem ptime_outputUpTo {H : ∀ a, Hash (L a) (r a) (ℓ a)} {copy : ∀ a, Fin (C a + L a) × Fin (r a) → Z a × Str (L a)}
    {u : ∀ a, Fin (C a) → Str (ℓ a)} (hL : PTime e L) (hC : PTime e C) (hr : PTime e r) (hℓ : PTime e ℓ) (ht : PTime e t)
    (hH : PTime e H) (hcopy : PTime e copy) (hu : PTime e u) : PTime e fun a => outputUpTo (t a) (H a) (copy a) (u a) := by
  unfold outputUpTo copyAt
  ptime

end Time

/-- **The staircase.** If the hash of a column is pseudorandom, then so is the whole output. -/
theorem indist_staircase {𝒜 : Attackers} {m C r ℓ : ℕ → ℕ} {g : ∀ n, Rows n (m n) × Str n → Str (3 * n + 1)}
    (hm : PTime enc m) (hC : PTime enc C) (hr : PTime enc r) (hℓ : PTime enc ℓ) (hg : Efficient g)
    (h : 𝒜.Indist (fun n => (column (g n) (r n)).bind (withHash (ℓ n))) fun n => (column (g n) (r n)).bind (withCoins (ℓ n))) :
    𝒜.Indist (fun n => law (staircase (g n) (C n) (r n) (ℓ n))) fun _ => unif _ := by
  refine (h.symm.hybrid (fun n => hybrid (g n) (C n) (r n) (ℓ n)) hC (fun n => embed (g n)) ?_
    (fun n => hybrid_eq_withCoins (g n)) fun n => hybrid_eq_withHash (g n)).symm.congr
    (fun n => (hybrid_last (g n)).symm) fun n => (hybrid_zero (g n)).symm
  unfold embed
  efficient [hg.call]

end ApproximateObfuscation.Generator
