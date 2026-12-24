import EitherKEM.Hashing.Hiding
/-!
# Second preimages

The attacker knows the hash values of `J` targets, and looks for another input with one of these values. We draw the
values of the targets first. A value elsewhere is then bad if it is one of them, and bad values are not found.
-/
noncomputable section
namespace EitherKEM.Combiner
open Classical Function ShannonKEM.KEM
open ShannonKEM (Bits)
variable {P : Params} {α ι Q A : Type} [Finite α] {J k : ℕ} {u : Usage}

theorem pr_string_eq (v : Bits (Fin k)) : (unif (Bits (Fin k))).pr (· = v) = 1 / 2 ^ k := by
  rw [pr_unif_eq]
  simp

/-- A union bound over the challenges. -/
theorem pr_some_challenge {μ : Law ι} {E : Fin J → ι → Prop} {a b : ℝ} (each : ∀ c, μ.pr (E c) ≤ a / b) :
    μ.pr (fun ω => ∃ c, E c ω) ≤ J * a / b :=
  (μ.pr_exists_le_card_mul_const each).trans_eq (by rw [Fintype.card_fin, mul_div_assoc])

variable (target : Fin J → α) (z : Bits (Fin k))

/-- Different targets have different values, and none has the value `z`. The input `none` stands for that value. -/
def Apart (F : α → Bits (Fin k)) : Prop :=
  ∀ c (o : Option α), (∀ a, o = some a → ∃ c', target c' = a) → o.elim z F = F (target c) → o = some (target c)

theorem pr_not_apart : (unif (α → Bits (Fin k))).pr (¬ Apart target z ·) ≤ J ^ 2 / 2 ^ k := by
  have one (o : Option α) (a : α) :
      (unif (α → Bits (Fin k))).pr (fun F => o ≠ some a ∧ o.elim z F = F a) ≤ 1 / 2 ^ k := by
    refine (isPart_update (K := fun _ : α => Bits (Fin k)) a).pr_le fun F =>
      le_trans (Law.pr_mono _ ?_) (pr_string_eq (o.elim z F)).le
    rintro y ⟨other, same⟩
    cases o with
    | none => simpa using same.symm
    | some b => simpa [show b ≠ a from fun h => other (congrArg _ h)] using same.symm
  have all := pr_some_challenge fun c => pr_some_challenge fun c' =>
    one (if c' = c then none else some (target c')) (target c)
  refine le_trans (Law.pr_mono _ fun F close => ?_) (all.trans_eq (by ring))
  by_contra none
  refine close fun c o known same => by_contra fun other => none ⟨c, ?_⟩
  cases o with
  | none => exact ⟨c, by rw [ite_eq_left rfl]; exact ⟨other, same⟩⟩
  | some a =>
    obtain ⟨c', rfl⟩ := known a rfl
    exact ⟨c', by rw [ite_eq_right fun h : c' = c => other (h ▸ rfl)]; exact ⟨other, same⟩⟩

/-- **Second preimages are not found.** A decapsulation query `q` uses the hash value at the input `reads q`, or else
the constant `z`. Two oracles agree unless this is the value of a target that is not that input. Then the attacker
cannot tell them apart, even if everything depends on the values `v` of the targets. -/
theorem second_preimages (R : Region P α (Fin k)) (H : P.Hash) (few : J < 2 ^ k) (reads : Q → Option α)
    (f : (Fin J → Bits (Fin k)) → P.Hash → (Q → A) → ℝ) (observer : ∀ v, Observer u (f v))
    (D D' : (Fin J → Bits (Fin k)) → Q → Bits (Fin k) → A)
    (agree : ∀ v q y, (∀ c, y = v c → reads q = some (target c)) → D v q y = D' v q y) :
    let game (D : (Fin J → Bits (Fin k)) → Q → Bits (Fin k) → A) := (unif (α → Bits (Fin k))).ex fun F =>
      f (F ∘ target) (R.write H F) fun q => D (F ∘ target) q ((reads q).elim z F)
    |game D - game D'| ≤ 2 * u.notices (J / 2 ^ k) + J ^ 2 / 2 ^ k := by
  intro game
  let Free := {a // ¬ ∃ c, target c = a}
  have distinct : Injective (Subtype.val : Free → α) := Subtype.val_injective
  have fixed (G : Free → Bits (Fin k)) (F) : extend Subtype.val G F ∘ target = F ∘ target :=
    funext fun c => extend_apply' G F (target c) fun ⟨a, same⟩ => a.2 ⟨c, same.symm⟩
  have targets_first (D) : game D = (unif (α → Bits (Fin k))).ex fun F => (unif (Free → Bits (Fin k))).ex fun G =>
      f (F ∘ target) ((R.comap _ distinct).write (R.write H F) G) fun q =>
        D (F ∘ target) q ((reads q).elim z (extend Subtype.val G F)) := by
    refine (ex_extend distinct _).trans (Law.ex_congr _ fun F => Law.ex_congr _ fun G => ?_)
    rw [Region.write_comap, Region.read_write, Region.write_write, fixed]
  have nonneg : (0 : ℝ) ≤ J / 2 ^ k := by positivity
  have small : (J / 2 ^ k : ℝ) < 1 := (div_lt_one (by positivity)).2 (by exact_mod_cast few)
  rw [targets_first, targets_first]
  refine le_trans (abs_ex_sub_le_of_bad _ (¬ Apart target z ·) (mul_nonneg zero_le_two (u.notices_nonneg nonneg))
    (fun _ => ex_mem_Icc fun _ => (observer _).isProb _ _) (fun _ => ex_mem_Icc fun _ => (observer _).isProb _ _)
    fun F apart => ?_) (add_le_add le_rfl (pr_not_apart target z))
  refine (observer _).bad_values _ _ (fun _ y => ∃ c, y = F (target c)) nonneg small
    (fun _ => (pr_some_challenge fun c => (pr_string_eq (F (target c))).le).trans_eq (by rw [mul_one])) _ _
    (fun q (a : Free) => reads q = some a.1) (fun _ _ _ h h' => distinct (Option.some.inj (h.symm.trans h')))
    fun q G G' good => ?_
  by_cases free : ∃ a : Free, reads q = some a.1
  · obtain ⟨a, read⟩ := free
    obtain ⟨same, fresh⟩ := good a read
    have value (G : Free → Bits (Fin k)) : (reads q).elim z (extend Subtype.val G F) = G a := by
      rw [read]
      exact distinct.extend_apply G F a
    rw [value, value, ← same]
    exact agree _ _ _ fun c h => (fresh ⟨c, h⟩).elim
  · have known (a) (read : reads q = some a) : ∃ c, target c = a := by_contra fun h => free ⟨⟨a, h⟩, read⟩
    have value (G : Free → Bits (Fin k)) : (reads q).elim z (extend Subtype.val G F) = (reads q).elim z F := by
      cases read : reads q with
      | none => rfl
      | some a => exact extend_apply' G F a fun ⟨b, h⟩ => free ⟨b, h ▸ read⟩
    rw [value, value]
    exact agree _ _ _ fun c => not_not.1 apart c _ known

end EitherKEM.Combiner
