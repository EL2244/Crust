import FeistelBeyondBirthday.Contracting.Forest
import FeistelBeyondBirthday.Contracting.States

/-! # What a family of collisions costs (Section 9.1)

We name the plaintexts by their states before round `i`, and reveal the tables outwards from there. A collision in a later round is a
system of `n` equations, one on each of the `n` tables before it. A collision in an earlier round is such a system on the `n` tables
after it. By the forest bound, each independent equation costs a factor `q`. -/

noncomputable section
namespace FeistelBeyondBirthday.Contracting
open Equiv Finset Function

/-- A prescribed collision of the plaintext `x` with its partner. -/
structure Collision (V : Type) where
  x : V
  partner : V
  round : ℕ
deriving DecidableEq

section
variable {V U : Type}

/-- The collision occurs between two members of `T`, if `u h x` is the entry that `x` reads in round `h`. -/
structure Collision.Occurs (u : ℕ → V → U) (T : Finset V) (c : Collision V) : Prop where
  x_mem : c.x ∈ T
  partner_mem : c.partner ∈ T
  ne : c.partner ≠ c.x
  collide : u c.round c.partner = u c.round c.x

/-- The conceivable collisions between members of `T`, in which `x` collides in one of the rounds `R x`. -/
def candidates [DecidableEq V] (T : Finset V) (R : V → Finset ℕ) : Finset (Collision V) :=
  (T ×ˢ T).biUnion fun p => (R p.1).image (Collision.mk p.1 p.2)

theorem mem_candidates [DecidableEq V] {T : Finset V} {R : V → Finset ℕ} {c : Collision V} :
    c ∈ candidates T R ↔ c.x ∈ T ∧ c.partner ∈ T ∧ c.round ∈ R c.x := by
  simp only [candidates, mem_biUnion, mem_image, mem_product]
  exact ⟨by rintro ⟨p, hp, h, hh, rfl⟩; exact ⟨hp.1, hp.2, hh⟩, fun h => ⟨(c.x, c.partner), ⟨h.1, h.2.1⟩, c.round, h.2.2, rfl⟩⟩

theorem card_candidates_le [DecidableEq V] (T : Finset V) {R : V → Finset ℕ} {m : ℕ} (h : ∀ x, #(R x) ≤ m) :
    #(candidates T R) ≤ #T * #T * m :=
  card_product T T ▸ card_biUnion_le_card_mul _ _ _ fun _ _ => card_image_le.trans (h _)

end

/-- The rounds on whose tables a collision in round `h` imposes equations. -/
def tablesUsed (n i h : ℕ) : Finset ℕ := if i ≤ h then Ico (h - n) h else Ico (h + 1) (h + 1 + n)

/-- These rounds exist, and lie outside `[i, i')`. -/
def Outside (n r i i' h : ℕ) : Prop := i ≤ i' ∧ i' ≤ r ∧ h < r ∧ (i' + n ≤ h ∨ h + n < i)

variable {G : Type} [AddCommGroup G] {n r i i' h j D ρ : ℕ}

theorem mem_tablesUsed : j ∈ tablesUsed n i h ↔ (i ≤ h ∧ j < h ∧ h ≤ j + n) ∨ (h < i ∧ h < j ∧ j ≤ h + n) := by
  unfold tablesUsed
  split_ifs <;> simp only [mem_Ico] <;> omega

/-- The equation of the collision `c` on the table `j`. -/
def equations (G : Type) [AddCommGroup G] (n r i : ℕ) : Equations (Collision (Block G n) × Fin r) (Fin r) (Fin n → G) G where
  round e := e.2
  src key e := inputFrom key i e.2 e.1.x
  tgt key e := inputFrom key i e.2 e.1.partner
  rhs key e :=
    let z h := state key h * (state key i)⁻¹
    if i ≤ e.1.round then z e.2 e.1.partner 0 - z e.2 e.1.x 0
    else z (e.2 + 1) e.1.x (Fin.last n) - z (e.2 + 1) e.1.partner (Fin.last n)

/-- All the equations of the collisions in `C`. -/
def system (r i : ℕ) (C : Finset (Collision (Block G n))) : Finset (Collision (Block G n) × Fin r) :=
  {e ∈ C ×ˢ univ | e.2.val ∈ tablesUsed n i e.1.round}

/-- The collisions in `C` occur among at most `D` plaintexts, and their equations have rank at least `ρ`. -/
def Costs (key : Fin r → Table G n) (i D : ℕ) (C : Finset (Collision (Block G n))) (ρ : ℕ) : Prop :=
  (∃ T, #T ≤ D ∧ ∀ c ∈ C, c.Occurs (inputFrom key i) T) ∧ (equations G n r i).HasRank key (system r i C) ρ

variable {key : Fin r → Table G n} {T : Finset (Block G n)} {c : Collision (Block G n)} {C : Finset (Collision (Block G n))}

omit [AddCommGroup G] in
theorem mem_system {e : Collision (Block G n) × Fin r} : e ∈ system r i C ↔ e.1 ∈ C ∧ e.2.val ∈ tablesUsed n i e.1.round := by
  simp [system]

omit [AddCommGroup G] in
theorem card_system (outside : ∀ c ∈ C, Outside n r i i' c.round) : #(system r i C) = n * #C := by
  rw [system, card_filter, sum_product, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun c hc => ?_
  have := outside c hc
  unfold Outside at this
  rw [← card_filter, card_bij (t := tablesUsed n i c.round) (fun j _ => j.val) (by simp) (fun _ _ _ _ => Fin.ext)
    fun j hj => ⟨⟨j, by rw [mem_tablesUsed] at hj; omega⟩, by simpa using hj, rfl⟩]
  unfold tablesUsed
  split_ifs <;> rw [Nat.card_Ico] <;> omega

/-- No edge is a loop. -/
theorem Collision.Occurs.no_loop (occurs : c.Occurs (inputFrom key i) T) (outside : Outside n r i i' c.round)
    (hj : j ∈ tablesUsed n i c.round) : inputFrom key i j c.partner ≠ inputFrom key i j c.x := fun again => by
  unfold Outside at outside
  refine occurs.ne ((state key i)⁻¹.injective ?_)
  rcases mem_tablesUsed.1 hj with h | h
  · exact eq_of_collide_twice again occurs.collide (by omega) (by omega) (by omega)
  · exact eq_of_collide_twice occurs.collide again (by omega) (by omega) (by omega)

theorem Collision.Occurs.holds (occurs : c.Occurs (inputFrom key i) T) (hr : c.round < r) {j : Fin r}
    (hj : j.val ∈ tablesUsed n i c.round) : (equations G n r i).Holds key (c, j) := by
  simp only [Equations.Holds, equations, inputFrom, Perm.mul_apply]
  rcases mem_tablesUsed.1 hj with h | h
  · have := state_eq_of_collide occurs.collide hr.le (h' := j + 1) j.2 (Fin.last n) (by simp; omega) (by simp; omega)
    rw [state_succ_last j.2, state_succ_last j.2] at this
    rw [ite_eq_left h.1, sub_eq_sub_iff_add_eq_add, add_comm]
    exact this.symm
  · have := state_eq_of_collide occurs.collide hr.le j.2.le 0 (by simp; omega) (by simp; omega)
    rw [ite_eq_right (by omega), state_succ_last j.2, state_succ_last j.2, this, add_sub_add_left_eq_sub]

/-- The tables in `[i, i')` are known from the start, and the others are revealed outwards. -/
def outwards (i i' : ℕ) (j : Fin r) : ℕ := (i - j) + (j + 1 - i')

theorem adapted_outwards (outside : Outside n r i i' c.round) {j : Fin r} (hj : j.val ∈ tablesUsed n i c.round) :
    (equations G n r i).Adapted (outwards i i') (c, j) := by
  rw [mem_tablesUsed] at hj
  unfold Outside at outside
  simp only [Equations.Adapted, equations, outwards]
  refine ⟨by omega, fun key key' same => ?_⟩
  simp only [Set.mem_ofPred_eq] at same
  split_ifs with forward
  · simp only [inputFrom, input, ← Perm.mul_apply,
      state_mul_inv_congr (i := i) (h := j) (key := key) (key' := key') fun m _ _ => same m (by omega)]
  · simp only [inputFrom, ← init_state_succ j.2, ← Perm.mul_apply,
      state_mul_inv_congr (i := i) (h := j + 1) (key := key) (key' := key') fun m _ _ => same m (by omega)]

/-- **Separate coincidences have full rank.** List the collisions so that each `x` arrives by entries that no plaintext of an earlier
collision has read. Then all their equations are independent. -/
theorem costs_of_separate (hT : #T ≤ D) (occurs : ∀ c ∈ C, c.Occurs (inputFrom key i) T)
    (outside : ∀ c ∈ C, Outside n r i i' c.round) (order : Collision (Block G n) → ℕ)
    (separate : ∀ c ∈ C, ∀ c' ∈ C, c' ≠ c → order c' ≤ order c → ∀ j ∈ tablesUsed n i c.round, j ∈ tablesUsed n i c'.round →
      inputFrom key i j c'.x ≠ inputFrom key i j c.x ∧ inputFrom key i j c'.partner ≠ inputFrom key i j c.x) :
    Costs key i D C (n * #C) := by
  refine ⟨⟨T, hT, occurs⟩, _, subset_rfl, ⟨fun e => order e.1, ?_⟩, (card_system outside).ge⟩
  rintro ⟨c, j⟩ he ⟨c', j'⟩ he' (rfl : j' = j) le
  rw [mem_system] at he he'
  by_cases eq : c' = c
  · subst eq
    exact ⟨(occurs _ he.1).no_loop (outside _ he.1) he.2, fun _ => rfl⟩
  · have := separate c he.1 c' he'.1 eq le j' he.2 he'.2
    exact ⟨this.2, fun h => (this.1 h).elim⟩

/-- The forest bound (Lemma 9.3), with a union bound over `M` families of collisions that the tables in `[i, i')` determine. -/
theorem pr_costs_le [Fintype G] {tables : Fin r → Law (Table G n)} (indep : ∀ j, (tables j).KWiseUniform D)
    (families : (Fin r → Table G n) → Finset (Finset (Collision (Block G n)))) {M : ℝ}
    (known : DependsOn families {j | i ≤ j.val ∧ j.val < i'})
    (outside : ∀ key, ∀ C ∈ families key, ∀ c ∈ C, Outside n r i i' c.round) (few : ∀ key, #(families key) ≤ M) :
    ((Law.pi tables).pr fun key => ∃ C ∈ families key, Costs key i D C ρ) ≤ M / (Fintype.card G : ℝ) ^ ρ := by
  classical
  refine le_trans (Law.pr_mono _ ?_) ((equations G n r i).forest_bound (outwards i i')
    (fun key => {C ∈ families key | ∃ T, #T ≤ D ∧ ∀ c ∈ C, c.x ∈ T ∧ c.partner ∈ T}.image (system r i)) indep ?_ ?_ ?_ ?_)
  · rintro key ⟨C, hC, ⟨T, hT, occurs⟩, rank⟩
    refine ⟨_, mem_image_of_mem _ (mem_filter.2 ⟨hC, T, hT, fun c hc => ⟨(occurs c hc).1, (occurs c hc).2⟩⟩), fun e he => ?_, rank⟩
    rw [mem_system] at he
    exact (occurs _ he.1).holds (outside key C hC _ he.1).2.2.1 he.2
  · exact fun key key' same => by simp only [known fun j ⟨_, _⟩ => same j (show _ + _ = 0 by omega)]
  · refine fun key => forall_mem_image.2 fun C hC e he => ?_
    exact adapted_outwards (outside key C (mem_filter.1 hC).1 _ (mem_system.1 he).1) (mem_system.1 he).2
  · refine fun _ => forall_mem_image.2 fun C hC key j => ?_
    obtain ⟨T, hT, mem⟩ := (mem_filter.1 hC).2
    refine ⟨T.image (inputFrom key i j), card_image_le.trans hT, ?_⟩
    rintro e he rfl
    exact (mem _ (mem_system.1 he).1).imp (mem_image_of_mem _) (mem_image_of_mem _)
  · exact fun key => (Nat.cast_le.2 (card_image_le.trans (card_filter_le _ _))).trans (few key)

end FeistelBeyondBirthday.Contracting
