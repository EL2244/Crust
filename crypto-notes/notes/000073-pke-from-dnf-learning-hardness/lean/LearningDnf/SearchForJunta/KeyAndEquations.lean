import LearningDnf.Equations.Defs
import LearningDnf.Equations.ShortKeys

/-! # A junta as a short key, and as the solution of a constant number of equations -/

noncomputable section
set_option synthInstance.maxSize 2048
namespace LearningDnf.SearchForJunta
open Pke Finset Chance Distinguishers Equations
open CircuitMinimization (Generator)

variable {K b L N G g : ℕ}

theorem exists_descriptions (d : HardLabels (IsJunta K N) L) :
    ∃ (P : d.Ω → V K → F2) (position : d.Ω → Fin K → Fin N), ∀ ω x, d.f ω x = P ω fun a => x (position ω a) := by
  choose P position eq using d.mem
  exact ⟨P, position, eq⟩

/-- **The description of a hard junta is a short key.** Each pointer holds a position and the truth table of the
predicate. -/
theorem short_key {ℓ lam : ℕ} (d : HardLabels (IsJunta K (2 ^ b)) L) (pos : 0 < K) (large : K + 2 ^ K + 1 ≤ b) (level : ℓ ≤ L)
    (long : K * (b + b) ≤ lam) (short : lam ≤ 2 ^ b) : Nonempty (Generator lam (2 ^ ((b + b) * 20)) ℓ) := by
  have up {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  have rows : 0 < 2 ^ K := K.two_pow_pos
  obtain ⟨P, position, eq⟩ := exists_descriptions d
  let tables (X : Fin (2 ^ ℓ) → V (2 ^ b)) (r : Fin (2 ^ ℓ)) (j : Fin K ⊕ V K) (q : Fin (2 ^ b) × (V K → F2)) : F2 :=
    j.elim (fun _ => X r q.1) q.2
  have wiring : IsProj tables := .pi fun r => .pi fun j => .pi fun q => by cases j <;> simp only [tables, Sum.elim] <;> fun_prop
  have random := (Indist.map_proj (d.random (Fin (2 ^ ℓ)) (by simpa using up level))
    ((wiring.comp IsProj.id.fst).prodMk IsProj.id.snd)).mono (up level)
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two level))
  simp only [eq] at random
  rw [pow_mul]
  exact generator_of_lookups (Ω := d.Ω × (Fin (2 ^ ℓ) → d.Ξ)) (b := b + b) (fun c a => (position c.1 a, P c.1))
    (fun c => tables fun r => d.point c.1 (c.2 r)) (Sum.elim id fun _ => ⟨0, pos⟩)
    ((HasProg.table_two_pow fun z : Fin K ⊕ V K → F2 => z (.inr fun a => z (.inl a))).mono (up (by simp; omega))) random
    (by simpa [pow_add] using up (show 2 ^ K ≤ b by omega)) (by simpa using long) (up (i := 1) (by omega))
    (le_trans (by simp; omega) Nat.lt_two_pow_self.le) le_rfl (short.trans (up (by omega)))

/-- The positions are the unknowns, and there is one equation for each group of g examples. It has a product for each way w
of filling in the bits of these examples at the positions. The coefficient checks w against the labels, and lookup a checks
it against position a. -/
def system (P : V K → F2) (e : Fin G × Fin g → Example N) : System (Fin G) Unit (Fin K → V g) K (Fin N) :=
  fun i _ w => (∏ r, ((e (i, r)).2 + P (fun a => w a r) + 1), fun a v => ∏ r, ((e (i, r)).1 v + w a r + 1))

theorem solves_system (P : V K → F2) (e : Fin G × Fin g → Example N) (j : Fin K → Fin N) :
    Solves j (system P e) ↔ ∀ r, (e r).2 = P fun a => (e r).1 (j a) := by
  have one_product (i u) : value (system P e i u) j = ∏ r, ((e (i, r)).2 + P (fun a => (e (i, r)).1 (j a)) + 1) := by
    rw [value, Fintype.sum_eq_single (fun a r => (e (i, r)).1 (j a)) fun w ne => ?_]
    · simp [system, CharTwo.add_self_eq_zero]
    · obtain ⟨a, differs⟩ := Function.ne_iff.1 ne
      exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ a) ((F2.prod_add_add_one _ _).trans (ite_eq_right differs.symm)))
  simp only [Solves, one_product, exists_const, prod_bits_eq_one, Prod.forall, (by decide : ∀ x y : F2, x + y + 1 = 1 ↔ x = y)]

theorem system_is_cheap (P : V K → F2) : LocalCirc (system (G := G) (g := g) (N := N) P) g := by
  have compare {f : Fin g → (Fin G × Fin g → Example N) → F2} (wire : ∀ r, IsProj (f r)) (c : V g) :
      LocalCirc (fun e => ∏ r, (f r e + c r + 1)) g :=
    ((HasCirc.prod_unary univ (fun r z => z + c r + 1) fun r _ => (wire r).hasCirc (s := 0)).mono (by simp)).localCirc
  exact .pi fun i => .pi fun _ => .pi fun w => .prodMk (compare (f := fun r e => (e (i, r)).2) (fun r => by fun_prop) _)
    (.pi fun a => .pi fun v => compare (f := fun r e => (e (i, r)).1 v) (fun r => by fun_prop) _)

/-- **In place of Lemma 11.5.** Counting is hard even for a number of equations that depends on K alone. We guess the predicate. -/
theorem counting_juntas_is_hard {S : ℕ} (d : HardLabels (IsJunta K (2 ^ b)) L) (pos : 0 < K) (large : K + 2 ^ K + 2 ≤ b)
    (larger : (K + 1) * (2 * K) ≤ b) (size : S + 2 * b + 2 ≤ L) : ¬CountingIsEasy K ((K + 1) * (2 * K)) b (2 ^ S) := by
  classical
  have rows : 0 < 2 ^ K := K.two_pow_pos
  have group_le : b / K ≤ 2 ^ b := (Nat.div_le_self ..).trans Nat.lt_two_pow_self.le
  have examples : b * K + (K + 2 ^ K + 2) ≤ (K + 1) * (2 * K) * (b / K) := by
    have := Nat.mul_le_mul_left (K + 1) (lt_two_mul_mul_div (Nat.div_pos (show K ≤ b by omega) pos)).le
    linarith
  refine counting_is_hard (p := 2 ^ K) d (system (G := (K + 1) * (2 * K)) (g := b / K))
    (fun P => (system_is_cheap P).mono group_le) (Law.const_le_ex _ fun ω => ?_) (fun ω P j => ?_) (by simp)
    (by simpa using Nat.succ_le_of_lt (by positivity : 0 < (K + 1) * (2 * K))) ?_ (by simp) ?_ (by omega) (by omega)
  · -- With the right predicate, the true positions are a solution.
    obtain ⟨P, position, eq⟩ := exists_descriptions d
    have guess : (unif (V K → F2)).pr (· = P ω) = 1 / 2 ^ 2 ^ K := by simp [pr_unif_eq]
    rw [← guess, (unif (V K → F2)).pr_eq]
    refine Law.ex_mono _ fun P' => ?_
    split_ifs with right
    swap; exact Law.pr_nonneg ..
    rw [right, Law.pr_eq, ex_samples]
    exact Law.const_le_ex _ fun ξ => (ite_eq_left ⟨position ω, (solves_system ..).2 fun r => eq ..⟩).ge
  · -- Given positions fit one list of labels only.
    refine le_trans ?_ (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two examples))
    rw [Law.pr_eq, ex_samples, ex_unif_pairs]
    refine Law.ex_le_const _ fun ξ => ?_
    rw [← Law.pr_eq]
    refine (Law.pr_mono _ (E' := (· = fun r => P fun a => d.point ω (ξ r) (j a))) fun y fits =>
      funext ((solves_system ..).1 fits)).trans ?_
    simp [pr_unif_eq]
  · simpa [← pow_mul] using Nat.pow_le_pow_right two_pos (Nat.div_mul_le_self b K)
  · simpa using (mul_le_pow_add (larger.trans Nat.lt_two_pow_self.le) group_le).trans
      (Nat.pow_le_pow_right two_pos (show b + b ≤ L by omega))

end LearningDnf.SearchForJunta
