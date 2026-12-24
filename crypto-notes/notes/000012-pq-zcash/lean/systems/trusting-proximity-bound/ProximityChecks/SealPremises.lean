import NonVacuity
/-! Check: the premises on a false table and on a vanishing fold hold for sum rounds with eq weights; the seal's premises are met. -/
open Polynomial Finset Module PolyMultLevels
open scoped Classical NNReal
namespace TowerLevels
variable {F : Type} [Field F] [Fintype F] [CharP F 2]
/-- A nonzero vector folds to nonzero off one coin a round: the vanishing-fold premise for sum rounds. -/
theorem fold_ne {n : ℕ} : ∀ (c : F) {l : (Fin n → Bool) → F}, l ≠ 0 →
    (twoWords n c).RBR fun o => mle l o.1 ≠ 0 := by
  induction n with
  | zero => exact fun c l h e => h (funext fun b => by
      have : l default = 0 := by rw [← e]; simp only [mle, univ_unique, sum_singleton, univ_eq_empty, prod_empty, mul_one]; exact congrArg l (Subsingleton.elim _ _)
      rwa [Subsingleton.elim b default])
  | succ n ih =>
    intro c l h m
    obtain ⟨b, hb⟩ := Function.ne_iff.1 h
    obtain ⟨bad, b1, b2⟩ := roots_bad (p := C (l (Fin.cons false (Fin.tail b))) * (1 + X) + C (l (Fin.cons true (Fin.tail b))) * X)
      (n := 2) (fun e => hb (by
        have e0 := congrArg (eval 0) e
        have e1 := congrArg (eval 1) e
        simp [CharTwo.add_self_eq_zero] at e0 e1
        rw [← Fin.cons_self_tail b]
        cases b 0 <;> simp [e0, e1])) (by compute_degree!)
    refine ⟨(· ∈ bad), by exact_mod_cast Pr_le_of_card (by simpa using b1), fun y hy => (Proto.rbr_bind _ _).2
      ((ih _ (l := fun d => l (Fin.cons false d) * (1 + y) + l (Fin.cons true d) * y) fun e => hy (b2 y (by
        simpa using congrFun e (Fin.tail b)))).mono fun o ho e => ho ?_)⟩
    rw [← e]
    simp only [mle]
    rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    simp [Fin.prod_univ_succ, Fin.consEquiv]
    ring

/-- The premises on a false table and on a vanishing fold together, for R sum rounds with eq weights: the statement is a table, the check is its fold. -/
theorem seal_premises {R k : ℕ} (e : Fin (2 ^ R) × Unit ≃ (Fin R → Bool)) (f₀ : Table F (Fin (2 ^ R) × Unit) k) :
    let y := fun (o : (Fin R → F) × F) i => ∏ j, bif e i j then o.1 j else 1 + o.1 j
    S1 (· = f₀) (twoWords R 0) y (fun o => {fold (y o) fun j => (f₀ j : F[X])}) ∧ S2 F (twoWords R (0 : F)) y := by
  intro y
  have s2 : S2 F (twoWords R (0 : F)) y := fun l hl =>
    (fold_ne 0 (l := fun b => l (e.symm b)) fun q => hl (funext fun i => by simpa using congrFun q (e i))).mono fun o ho q => ho (by
      rw [← q, mle, ← e.sum_comp]; simp [y, mul_comm])
  refine ⟨fun f hf => ?_, s2⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hf
  obtain ⟨n, hn⟩ : ∃ n, (f i : F[X]).coeff n ≠ (f₀ i : F[X]).coeff n :=
    not_forall.1 fun q => hi (Subtype.ext (Polynomial.ext q))
  refine (s2 (fun j => (f j : F[X]).coeff n - (f₀ j : F[X]).coeff n) fun q => hn (sub_eq_zero.1 (congrFun q i))).mono fun o ho q => ho ?_
  have := congrArg (coeff · n) (Set.mem_singleton_iff.1 q)
  simp only [PolyMultLevels.fold, finsetSum_coeff, coeff_C_mul, coeff_map] at this
  simp only [map_sub, mul_sub, sum_sub_distrib, this, sub_self]

/-- If the inner rounds are complete with the honest fold in adm, the honest prover passes the seal's last level, for all coins. -/
theorem seal_complete {O : Type} {Dom : Finset F} {N M k r w t : ℕ} (hN : 0 < N) (ω : Fin N ≃ Dom) {π : Proto O}
    {y : O → Fin w × Unit → F} {adm : O → Set F[X]} (ε₁ εq : ℝ≥0) (A : Solver k r Dom (Fin w) Unit)
    (f : Table F (Fin w × Unit) k) (h : π.Complete fun o => fold (y o) (fun j => (f j : F[X])) ∈ adm o) :
    (sealLast hN ω M t (.done ()) (fun _ => π) y adm ε₁ εq A).Complete Outcome.accept := by
  have hz : ∀ χ i, (mul (F := F) (r := r) (w := w) χ i).natDegree ≤ r := fun χ i => natDegree_sum_le_of_forall_le _ _ fun j _ =>
    (natDegree_C_mul_le _ _).trans ((natDegree_eq_of_degree_eq_some (cantor_deg _)).trans_le j.is_le)
  refine ⟨fun i x => ev (f (i, ()) : F[X]) x, fun χ => ⟨⟨∑ i, mul χ i * (f (i, ()) : F[X]), mem_degreeLT.2 (deg_sum_lt _ fun i _ =>
    deg_mul_lt (hz χ i) (mem_degreeLT.1 (f _).2) le_rfl)⟩, (Proto.complete_bind _ _).2 (h.mono fun o ho =>
    ⟨⟨fold (y o) fun j => (f j : F[X]), mem_degreeLT.2 (deg_sum_lt _ fun j _ => deg_mul_lt (natDegree_C _).le
      (by rw [degree_map]; exact mem_degreeLT.1 (f _).2) le_rfl)⟩, fun c => ⟨ho, fun j => ⟨?_, ?_⟩⟩⟩)⟩⟩
  · simp [ev_sum]
  · simp [PolyMultLevels.fold, ev_sum, Fintype.sum_prod_type]

theorem twoWords_all {n : ℕ} {P : (Fin n → F) × F → Prop} (h : ∀ o, P o) (c : F) : (twoWords n c).Complete P := by
  induction n generalizing c with
  | zero => exact h _
  | succ n ih => exact ⟨0, fun y => (Proto.complete_bind _ _).2 (ih (fun o => h _) _)⟩

/-- Each of the 19 rows has an instance with no premise left. The verifier holds a table `f₀` and tests `h` against its
fold at the point of the sum rounds, which meet `S1` and `S2`. With any solver, the protocol extracts `f₀` and accepts its holder. -/
theorem seal_closed (hF : Fintype.card F = 2 ^ 128) {sl R n k t g As r : ℕ} (hx : (sl, R, n, k, t, g, As, r) ∈ sealRows) :
    ∃ (Dom : Finset F) (hN : 0 < n * 1024) (ω : Fin (n * 1024) ≃ Dom) (e : Fin (2 ^ R) × Unit ≃ (Fin R → Bool)),
    Nonempty (Solver k r Dom (Fin (2 ^ R)) Unit) ∧
    ∀ (A : Solver k r Dom (Fin (2 ^ R)) Unit) (f₀ : Table F (Fin (2 ^ R) × Unit) k),
    let y := fun (o : (Fin R → F) × F) i => ∏ j, bif e i j then o.1 j else 1 + o.1 j
    let P := sealLast hN ω (2 ^ 64) t (.done ()) (fun _ => twoWords R (0 : F)) y
      (fun o => {PolyMultLevels.fold (y o) fun j => (f₀ j : F[X])}) (1 / 2 ^ 129) (1 / 2 ^ (132 - g)) A
    S1 (· = f₀) (twoWords R 0) y (fun o => {PolyMultLevels.fold (y o) fun j => (f₀ j : F[X])}) ∧ S2 F (twoWords R (0 : F)) y ∧
    P.Knowledge (fun _ f => f = f₀) ∧ P.Complete Outcome.accept := by
  have n0 : ∀ x ∈ sealRows, 0 < x.2.2.1 * 1024 ∧ x.2.2.1 * 1024 ≤ 2 ^ 128 := by decide
  obtain ⟨a, b⟩ := n0 _ hx
  obtain ⟨Dom, -, hD⟩ := exists_subset_card_eq (s := (univ : Finset F)) (b.trans hF.ge)
  have ω : Fin (n * 1024) ≃ Dom := Fintype.equivOfCardEq (by simp [hD])
  have e : Fin (2 ^ R) × Unit ≃ (Fin R → Bool) := Fintype.equivOfCardEq (by simp)
  refine ⟨Dom, a, ω, e, solver_exists (B := F) (Dom := Dom) (W := Fin (2 ^ R)) (M := Unit) k r, fun A f₀ => ?_⟩
  intro y P
  exact ⟨(seal_premises e f₀).1, (seal_premises e f₀).2, seal_rows hF rfl hx a ω (past := .done ())
    (π := fun _ => twoWords R 0) (y := y) (adm := fun o => {PolyMultLevels.fold (y o) fun j => (f₀ j : F[X])})
    (Rel := fun _ f => f = f₀) (seal_premises e f₀) A,
    seal_complete a ω _ _ A f₀ (twoWords_all (fun _ => rfl) _)⟩
end TowerLevels
#print axioms TowerLevels.seal_closed
#print axioms TowerLevels.seal_premises
#print axioms TowerLevels.seal_complete
