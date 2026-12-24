import RefutingSat.Dense.Tests.Expansion
import RefutingSat.Spectral.Feige

/-!
# Sorting the clauses into layers

Divide the clauses into blocks. From each block, keep for each variable the first clause that begins with it, and read
that clause as an equation. Places that remain empty, which is unlikely to happen at all, keep a uniform filler. Then
the layers are exactly uniform.
-/

noncomputable section
namespace RefutingSat.Dense
open Complexity Cryptography Finset Classical

variable {n m B N : ℕ} {R P J : Type}

/-- The equation of a clause, as an equation of its first variable. -/
def equationOf (C : Clause 3 n) : Fin n × Fin n × F2 := ((C 1).1, (C 2).1, ∑ l, (C l).2 + 1)

/-- Clause `i` competes for the place `place i a`, where `a` is its first variable. The first one in `l` gets it. -/
def select (place : Fin m → Fin n → R) (filler : R → Fin n × Fin n × F2) (Φ : Formula 3 n m) (l : List (Fin m))
    (r : R) : Fin n × Fin n × F2 :=
  l.foldr (fun i e => if r = place i (Φ i 0).1 then equationOf (Φ i) else e) (filler r)

variable {place : Fin m → Fin n → R} {filler : R → Fin n × Fin n × F2} {Φ : Formula 3 n m} {l : List (Fin m)}

theorem select_cons (i : Fin m) :
    select place filler Φ (i :: l) = Function.update (select place filler Φ l) (place i (Φ i 0).1) (equationOf (Φ i)) :=
  funext fun _ => (Function.update_apply (select place filler Φ l) ..).symm

theorem select_update {i : Fin m} (new : i ∉ l) (C : Clause 3 n) :
    select place filler (Function.update Φ i C) l = select place filler Φ l :=
  funext fun _ => List.foldr_ext _ _ _ fun j mem _ => by rw [Function.update_of_ne (ne_of_mem_of_not_mem mem new)]

theorem exists_select_eq {r : R} {i : Fin m} (mem : i ∈ l) (competes : r = place i (Φ i 0).1) :
    ∃ j, r = place j (Φ j 0).1 ∧ select place filler Φ l r = equationOf (Φ j) := by
  induction l with
  | nil => simp at mem
  | cons j l ih =>
    by_cases wins : r = place j (Φ j 0).1
    · exact ⟨j, wins, ite_eq_left wins⟩
    · rw [select_cons, Function.update_of_ne wins]
      exact ih ((List.mem_cons.1 mem).resolve_left fun e => wins (e ▸ competes))

variable [NeZero n]

theorem law_equationOf : (law fun C : Clause 3 n => ((C 0).1, equationOf C)) = unif _ := by
  refine law_fst_of_bijective (e := fun C : Clause 3 n => (((C 0).1, equationOf C), (C 1).2, (C 2).2))
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun C C' e => ?_, by simp; ring⟩)
  simp only [equationOf, Fin.sum_univ_three, Prod.mk.injEq] at e
  obtain ⟨⟨first, second, third, parity⟩, sign₁, sign₂⟩ := e
  simp only [sign₁, sign₂, add_left_inj] at parity
  funext l
  fin_cases l
  exacts [Prod.ext first parity, Prod.ext second sign₁, Prod.ext third sign₂]

/-- Each clause overwrites one uniform entry with another. -/
theorem ex_select [Finite R] (nodup : l.Nodup) (φ : (R → Fin n × Fin n × F2) → ℝ) :
    ((unif _).ex fun filler => (unif _).ex fun Φ => φ (select place filler Φ l)) = (unif _).ex φ := by
  induction l generalizing φ with
  | nil => exact Law.ex_congr _ fun filler => Law.ex_const _ (φ filler)
  | cons i l ih =>
    rw [List.nodup_cons] at nodup
    let overwritten (G : R → Fin n × Fin n × F2) : ℝ :=
      (unif (Fin n)).ex fun a => (unif _).ex fun e => φ (Function.update G (place i a) e)
    refine Eq.trans (Law.ex_congr _ fun filler => ?_) ((ih nodup.2 overwritten).trans ?_)
    · rw [ex_unif_update i]
      simp only [select_cons, select_update nodup.1, Function.update_self]
      exact Law.ex_congr _ fun Φ => (ex_unif_comp law_equationOf fun c =>
        φ (Function.update (select place filler Φ l) (place i c.1) c.2)).trans (ex_unif_pair _)
    · rw [Law.ex_comm]
      exact (Law.ex_congr _ fun a => (ex_unif_update _ φ).symm).trans (Law.ex_const _ _)

variable [Fintype P] [Fintype J]

/-- The number of equations in all layers that `x` violates. -/
def violated (G : P → Layer (Fin n) J) (x : Fin n → F2) : ℕ :=
  #{r : P × Fin n × J | x r.2.1 + x (G r.1 r.2).1 + x (G r.1 r.2).2.1 ≠ (G r.1 r.2).2.2}

/-- With the best filler, an event `Bad` is no more likely than for uniform layers. -/
theorem exists_selection [Nonempty P] [Nonempty J] (enough : Fintype.card P * Fintype.card J * B ≤ m) (pos : 0 < B)
    (few : m ≤ N) (room : 8 * n ^ 3 ≤ N) (sparse : Fintype.card J ≤ n) (Bad : (P → Layer (Fin n) J) → Prop) :
    ∃ (layers : Formula 3 n m → P → Layer (Fin n) J) (Filled : Formula 3 n m → Prop),
      Cheap N 6 layers ∧ Easy N 9 Filled ∧
      (unif _).pr (¬Filled ·) ≤ Fintype.card (P × Fin n × J) * (1 - 1 / n) ^ B ∧
      ((unif _).pr fun Φ => Bad (layers Φ)) ≤ (unif _).pr Bad ∧
      ∀ Φ x, Filled Φ → violated (layers Φ) x ≤ #{i | Violates x (Φ i)} := by
  have : NeZero B := ⟨pos.ne'⟩
  obtain ⟨member⟩ : Nonempty ((P × J) × Fin B ↪ Fin m) := Function.Embedding.nonempty_of_card_le (by simpa using enough)
  obtain ⟨block, inverse⟩ := member.injective.hasLeftInverse
  let place (i : Fin m) (a : Fin n) : P × Fin n × J := ((block i).1.1, a, (block i).1.2)
  let order := List.finRange m
  obtain ⟨filler, best⟩ := (unif _).exists_le_ex fun filler =>
    (unif _).ex fun Φ => indicator (Bad (Function.curry (select place filler Φ order)))
  have clause := Spectral.easy_clause (m := m) room
  have few_nodes : Fintype.card P ≤ N :=
    (((Nat.le_mul_of_pos_right _ Fintype.card_pos).trans (Nat.le_mul_of_pos_right _ pos)).trans enough).trans few
  have few_places : Fintype.card (Fin n × J) ≤ N := by
    rw [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.mul_le_mul_left n sparse, Nat.mul_le_mul_left (n * n) (NeZero.pos n), Nat.zero_le (n ^ 3)]
  refine ⟨fun Φ => Function.curry (select place filler Φ order), fun Φ => ∀ p r, ∃ i, (p, r) = place i (Φ i 0).1,
    .pi few_nodes fun p => .pi few_places fun r => Easy.cheap ?_ (len_equation_le.trans (by omega)),
    .forall few_nodes fun p => .forall few_places fun r => .exists (by simpa using few) fun i =>
      (clause i).map fun C => (p, r) = place i (C 0).1, ?_, ?_, fun Φ x filled => ?_⟩
  · refine (Easy.foldr order (fun i e (Φ : Formula 3 n m) => if (p, r) = place i (Φ i 0).1 then equationOf (Φ i) else e)
      (filler (p, r)) univ (le_budget (card_equation_le.trans (by omega))) (by simpa [order] using few)
      (fun _ _ _ => mem_univ _) fun i _ e =>
        (clause i).map fun C => if (p, r) = place i (C 0).1 then equationOf C else e).congr fun Φ => ?_
    simp only [Function.curry, select]
    congr!
  · refine (Law.pr_mono _ fun Φ empty => ?_).trans (Law.pr_exists_le_card_mul_const _
      (E := fun (r : P × Fin n × J) (Φ : Formula 3 n m) => ∀ b, ¬(Φ (member ((r.1, r.2.2), b)) 0).1 = r.2.1)
      fun r => ?_)
    · simp only [not_forall, not_exists] at empty
      obtain ⟨p, r, none⟩ := empty
      exact ⟨(p, r), fun b e => none (member ((p, r.2), b)) (by simp only [place, inverse _]; rw [e])⟩
    · rw [pr_unif_comp (law_restrict (e := fun b => member ((r.1, r.2.2), b))
          (member.injective.comp (Prod.mk_right_injective _))) fun Φ : Formula 3 n B => ∀ b, ¬(Φ b 0).1 = r.2.1,
        pr_unif_forall fun C : Clause 3 n => ¬(C 0).1 = r.2.1, Law.pr_not, Spectral.pr_variable_eq, Fintype.card_fin]
  · rw [ex_select (List.nodup_finRange m) fun G => indicator (Bad (Function.curry G))] at best
    exact best.trans_eq (pr_unif_equiv (Equiv.curry _ _ _) Bad)
  · refine le_trans (card_le_card fun r wrong => ?_) (card_image_le (f := fun i => place i (Φ i 0).1))
    obtain ⟨i, competes⟩ := filled r.1 r.2
    obtain ⟨j, wins, eq⟩ := exists_select_eq (filler := filler) (List.mem_finRange i) competes
    refine mem_image.2 ⟨j, mem_filter.2 ⟨mem_univ _, ?_⟩, wins.symm⟩
    have first : r.2.1 = (Φ j 0).1 := congrArg (·.2.1) wins
    simpa only [Violates, Function.curry, order, eq, first, equationOf, Fin.sum_univ_three] using (mem_filter.1 wrong).2

end RefutingSat.Dense
