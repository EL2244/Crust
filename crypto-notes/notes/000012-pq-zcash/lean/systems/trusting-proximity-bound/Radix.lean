import LeafRows
/-! The five last rounds of the leaf, written out; with them only `S1` is left as a premise. -/
open Polynomial Finset Module PolyMultLevels
open scoped Classical NNReal
namespace TowerLevels
section
variable {F : Type} [Field F] [Fintype F] (node a : Fin 4 → F)

/-- Radix rounds `(4, 2)`: six words, one coin; the output holds the coins and the last `v`. -/
noncomputable def radix : (n : ℕ) → F → Proto ((Fin n → F) × F)
  | 0, v => .done (![], v)
  | n + 1, v => .send (Fin 6 → F) fun m => .coin (6 / Fintype.card F) F fun y =>
      (radix n (v + ∑ i, m i * (y ^ ((i : ℕ) + 1) - ∑ j, a j * node j ^ ((i : ℕ) + 1)))).bind fun o =>
        .done (Fin.cons y o.1, o.2)

/-- A table on `n` digits, folded by Lagrange polynomials. -/
noncomputable def foldL {n : ℕ} (f : (Fin n → Fin 4) → F) (y : Fin n → F) : F :=
  ∑ d, f d * ∏ i, (Lagrange.basis univ node (d i)).eval (y i)

variable {node a}
theorem radix_rbr (ha : ∑ j, a j = 1) {n : ℕ} : ∀ {P : (Fin n → F) → F} {v : F},
    (∀ i x, ∃ q : F[X], q.natDegree ≤ 6 ∧ ∀ y, P (Function.update x i y) = q.eval y) →
    ∑ d : Fin n → Fin 4, (∏ i, a (d i)) * P (fun i => node (d i)) ≠ v →
    (radix node a n v).RBR fun o => o.2 ≠ P o.1 := by
  induction n with
  | zero => exact fun _ h e => h (by simpa [Subsingleton.elim _ ![]] using e.symm)
  | succ n ih =>
    intro P v hP h m
    choose q hq hq' using fun d : Fin n → Fin 4 => hP 0 (Fin.cons 0 fun i => node (d i))
    simp only [Fin.update_cons_zero] at hq'
    let s : F[X] := ∑ d, C (∏ i, a (d i)) * q d -
      (C v + ∑ i : Fin 6, C (m i) * (X ^ ((i : ℕ) + 1) - C (∑ j, a j * node j ^ ((i : ℕ) + 1))))
    have hs : ∀ y, s.eval y = ∑ d : Fin n → Fin 4, (∏ i, a (d i)) * P (Fin.cons y fun i => node (d i)) -
        (v + ∑ i, m i * (y ^ ((i : ℕ) + 1) - ∑ j, a j * node j ^ ((i : ℕ) + 1))) := fun y => by
      simp only [s, hq', eval_sub, eval_add, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    obtain ⟨bad, b1, b2⟩ := roots_bad (p := s) (n := 6) (fun e => h (by
      have z : ∑ j, a j * s.eval (node j) = 0 := by simp [e]
      have u : ∑ j, a j * ∑ i : Fin 6, m i * (node j ^ ((i : ℕ) + 1) - ∑ j, a j * node j ^ ((i : ℕ) + 1)) = 0 := by
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_eq_zero fun i _ => ?_
        simp only [mul_left_comm (a _), ← mul_sum, mul_sub, sum_sub_distrib, ← sum_mul, ha, one_mul, sub_self]
      simp only [hs, mul_sub, mul_add (a _), sum_sub_distrib, sum_add_distrib, ← sum_mul, ha, one_mul] at z u
      rw [← (Fin.consEquiv fun _ => Fin 4).sum_comp, Fintype.sum_prod_type]
      rw [u, add_zero, sub_eq_zero] at z
      rw [← z]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun d _ => ?_
      rw [Fin.prod_univ_succ, mul_assoc]
      congr 3
      exact funext (Fin.cases rfl fun _ => rfl))) ((natDegree_sub_le_of_le
        (natDegree_sum_le_of_forall_le _ _ fun d _ => (natDegree_C_mul_le _ _).trans (hq d))
        (natDegree_add_le_of_degree_le ((natDegree_C _).trans_le (Nat.zero_le 6))
          (natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans (by
            rw [natDegree_X_pow_sub_C]; omega)))).trans_eq (max_self _))
    refine ⟨(· ∈ bad), by exact_mod_cast Pr_le_of_card (by simpa using b1), fun y hy =>
      (Proto.rbr_bind _ _).2 ((ih (P := fun x => P (Fin.cons y x)) (fun i x => ?_) fun e =>
        hy (b2 y (by rw [hs, e, sub_self]))).mono fun o ho => ho)⟩
    simpa only [Fin.cons_update] using hP i.succ (Fin.cons y x)

theorem radix_complete (ha : ∑ j, a j = 1) {n : ℕ} : ∀ {P : (Fin n → F) → F} {v : F},
    (∀ i x, ∃ q : F[X], q.natDegree ≤ 6 ∧ ∀ y, P (Function.update x i y) = q.eval y) →
    ∑ d : Fin n → Fin 4, (∏ i, a (d i)) * P (fun i => node (d i)) = v →
    (radix node a n v).Complete fun o => o.2 = P o.1 := by
  induction n with
  | zero => exact fun _ h => by simpa [radix, Proto.Complete, Subsingleton.elim _ ![]] using h.symm
  | succ n ih =>
    intro P v hP h
    choose q hq hq' using fun d : Fin n → Fin 4 => hP 0 (Fin.cons 0 fun i => node (d i))
    simp only [Fin.update_cons_zero] at hq'
    let s : F[X] := ∑ d, C (∏ i, a (d i)) * q d
    have hs : ∀ y, s.eval y = ∑ d : Fin n → Fin 4, (∏ i, a (d i)) * P (Fin.cons y fun i => node (d i)) :=
      fun y => by simp only [s, hq', eval_finsetSum, eval_mul, eval_C]
    have ex : ∀ y, s.eval y = s.coeff 0 + ∑ i : Fin 6, s.coeff (i + 1) * y ^ ((i : ℕ) + 1) := fun y => by
      have sd : s.natDegree < 6 + 1 := Nat.lt_succ_of_le (natDegree_sum_le_of_forall_le _ _ fun d _ =>
        (natDegree_C_mul_le _ _).trans (hq d))
      rw [eval_eq_sum_range' sd, sum_range_succ', add_comm, ← Fin.sum_univ_eq_sum_range
        fun i => s.coeff (i + 1) * y ^ (i + 1), pow_zero, mul_one]
    have hv : v = ∑ j, a j * s.eval (node j) := by
      rw [← h, ← (Fin.consEquiv fun _ => Fin 4).sum_comp, Fintype.sum_prod_type]
      refine sum_congr rfl fun j _ => ?_
      rw [hs, mul_sum]
      refine sum_congr rfl fun d _ => ?_
      rw [Fin.prod_univ_succ, mul_assoc]
      congr 3
      exact funext (Fin.cases rfl fun _ => rfl)
    refine ⟨fun i => s.coeff (i + 1), fun y => (Proto.complete_bind _ _).2
      ((ih (P := fun x => P (Fin.cons y x)) (fun i x => ?_) ?_).mono fun o ho => ho)⟩
    · simpa only [Fin.cons_update] using hP i.succ (Fin.cons y x)
    · rw [← hs, hv]
      simp only [ex, mul_add, sum_add_distrib, ← sum_mul, ha, one_mul, mul_sub, sum_sub_distrib, mul_sum]
      rw [sum_comm (s := univ) (t := univ)
        (f := fun j (i : Fin 6) => a j * (s.coeff (i + 1) * node j ^ ((i : ℕ) + 1)))]
      simp only [mul_left_comm (a _)]
      ring

theorem foldL_node (hn : node.Injective) {n : ℕ} (f : (Fin n → Fin 4) → F) (e : Fin n → Fin 4) :
    foldL node f (fun i => node (e i)) = f e := by
  rw [foldL, sum_eq_single e]
  · rw [prod_eq_one fun i _ => Lagrange.eval_basis_self hn.injOn (mem_univ _), mul_one]
  · intro d _ h
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    rw [prod_eq_zero (mem_univ i) (Lagrange.eval_basis_of_ne hi (mem_univ _)), mul_zero]
  · simp

theorem foldL_deg (hn : node.Injective) {n : ℕ} (f : (Fin n → Fin 4) → F) (i : Fin n) (x : Fin n → F) :
    ∃ q : F[X], q.natDegree ≤ 3 ∧ ∀ y, foldL node f (Function.update x i y) = q.eval y := by
  refine ⟨∑ d, C (f d * ∏ j ∈ univ.erase i, (Lagrange.basis univ node (d j)).eval (x j)) *
    Lagrange.basis univ node (d i), natDegree_sum_le_of_forall_le _ _ fun d _ =>
      (natDegree_C_mul_le _ _).trans (by rw [Lagrange.natDegree_basis hn.injOn (mem_univ _)]; simp), fun y => ?_⟩
  rw [foldL, eval_finsetSum]
  refine sum_congr rfl fun d _ => ?_
  rw [← prod_erase_mul _ _ (mem_univ i), Function.update_self, eval_mul, eval_C, mul_assoc]
  congr 2
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]

/-- A constant plus inner products of tables: one table folds by `L_j`, the other by `L_j / a_j`. -/
theorem radix_products (hn : node.Injective) (ha : ∑ j, a j = 1) (h0 : ∀ j, a j ≠ 0) {n : ℕ} {J : Type}
    [Fintype J] (κ : F) (f g : J → (Fin n → Fin 4) → F) {v : F} :
    let P := fun y => κ + ∑ c, foldL node (f c) y * foldL node (fun d => g c d / ∏ i, a (d i)) y
    (κ + ∑ c, ∑ d, f c d * g c d ≠ v → (radix node a n v).RBR fun o => o.2 ≠ P o.1) ∧
    (κ + ∑ c, ∑ d, f c d * g c d = v → (radix node a n v).Complete fun o => o.2 = P o.1) := by
  intro P
  suffices h : (∀ i x, ∃ q : F[X], q.natDegree ≤ 6 ∧ ∀ y, P (Function.update x i y) = q.eval y) ∧
      κ + ∑ c, ∑ d, f c d * g c d = ∑ d : Fin n → Fin 4, (∏ i, a (d i)) * P (fun i => node (d i)) from
    ⟨fun e => radix_rbr ha h.1 (h.2 ▸ e), fun e => radix_complete ha h.1 (h.2 ▸ e)⟩
  refine ⟨fun i x => ?_, ?_⟩
  · choose q hq hq' using fun f => foldL_deg hn f i x
    exact ⟨C κ + ∑ c, q (f c) * q (fun d => g c d / ∏ i, a (d i)), natDegree_add_le_of_degree_le
      ((natDegree_C _).trans_le (Nat.zero_le 6)) (natDegree_sum_le_of_forall_le _ _ fun c _ =>
        natDegree_mul_le.trans (add_le_add (hq _) (hq _))), fun y => by
      simp only [P, hq', eval_add, eval_C, eval_finsetSum, eval_mul]⟩
  · have one : ∑ d : Fin n → Fin 4, ∏ i, a (d i) = 1 := by
      rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun _ j => a j]
      simp [ha]
    simp only [P, foldL_node hn, mul_add, sum_add_distrib, ← sum_mul, one, one_mul, mul_sum]
    rw [sum_comm]
    congr 1
    refine sum_congr rfl fun d _ => sum_congr rfl fun c _ => ?_
    have := prod_ne_zero_iff.2 fun i (_ : i ∈ univ) => h0 (d i)
    field_simp
end

variable {B K F Pos Col O St : Type} [Field B] [Field K] [Field F] [Algebra B K] [Algebra K F]
  [Algebra B F] [IsScalarTower B K F] [Algebra (ZMod 2) K] [Fintype B] [Fintype F] [CharP F 2]
  [Fintype Pos] {Dom : Finset B} {w H r t : ℕ} {Λ : Leaf B K F Pos Dom w H r t}

/-- The coefficients of a polynomial of degree below 2,048 in the basis `X_n`. -/
noncomputable def co (G : F[X]) : Fin (2 * 1024) → F :=
  Classical.epsilon fun c => G = ∑ n, C (c n) * cantor F n

/-- Five rounds from `v = 0`, then the check. `num` numbers the digit strings; `z_i` is cut at `i = 768`. -/
noncomputable def Leaf.View.last (node a : Fin 4 → F) (num : (Fin 5 → Fin 4) ≃ Fin 1024) (p : Λ.View O)
    (c : End F w) : Proto Prop :=
  let word := fun j e => algebraMap K F (∑ b, p.ans (Λ.pos (j, e, b)) • Λ.bit b)
  let G := p.g.map (algebraMap K F) + C Λ.v * p.g₂.map (algebraMap B F)
  (radix node a 5 0).bind fun o =>
    let L := fun f : Fin 1024 → F => foldL node (fun d => f (num d)) o.1
    let L' := fun f : Fin 1024 → F => foldL node (fun d => f (num d) / ∏ i, a (d i)) o.1
    .done (o.2 = ∑ q : Fin t, p.γ ^ ((q : ℕ) + 1) *
      (algebraMap K F (p.U₀ (p.x q)) + Λ.v * algebraMap B F (p.target c (p.x q)) +
        ∑ u : Fin 2, L (fun n => co G (finProdFinEquiv (u, n))) *
          L' (fun n => ev (cantor F (finProdFinEquiv (u, n))) (p.x q).1) +
        (∑ j : Fin (r + 1), word j false * ev (cantor F j) (p.x q).1 *
          L' fun i => if (i : ℕ) < 768 then word j true ^ (i : ℕ) else 0) *
        L fun i => if h : (i : ℕ) < w then algebraMap B F (p.U ⟨i, h⟩ (p.x q)) else 0))

omit [CharP F 2] in
theorem co_spec {G : F[X]} (h : G.degree < (2 * 1024 : ℕ)) : G = ∑ n, C (co G n) * cantor F n := by
  refine Classical.epsilon_spec (p := fun c : Fin (2 * 1024) → F => G = ∑ n, C (c n) * cantor F n) ?_
  generalize 2 * 1024 = e at h ⊢
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
    (basis_span (isBasis_graded (Xb := cantor F) cantor_deg e) h)
  refine ⟨fun n => c ⟨n, mem_univ _⟩, ?_⟩
  rw [← hc, ← sum_coe_sort (univ : Finset (Fin e))]
  simp [smul_eq_C_mul]

theorem sum_cut {R : Type} [CommRing R] {N : ℕ} (hw : w ≤ 768) (hN : w ≤ N) (u : Fin w → R) (α : R) :
    ∑ i : Fin N, (if h : (i : ℕ) < w then u ⟨i, h⟩ else 0) * (if (i : ℕ) < 768 then α ^ (i : ℕ) else 0) =
      ∑ i, u i * α ^ (i : ℕ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [Fin.sum_univ_add]
  simp [show ∀ i : Fin w, (i : ℕ) < 768 from fun i => i.2.trans_le hw]

theorem Leaf.View.last_sound {node a : Fin 4 → F} (hn : node.Injective) (ha : ∑ j, a j = 1)
    (h0 : ∀ j, a j ≠ 0) (num : (Fin 5 → Fin 4) ≃ Fin 1024) (p : Λ.View O) (c : End F w) (hw : w ≤ 768)
    (h1 : p.g.degree < (2 * 1024 : ℕ)) (h2 : p.g₂.degree < (2 * 1024 : ℕ)) :
    (¬ p.merged c → (p.last node a num c).RBR Not) ∧ (p.merged c → (p.last node a num c).Complete id) := by
  set word := fun j e => algebraMap K F (∑ b, p.ans (Λ.pos (j, e, b)) • Λ.bit b) with hword
  set G := p.g.map (algebraMap K F) + C Λ.v * p.g₂.map (algebraMap B F) with hG
  have sm : ∀ (x : F) (f : (Fin 5 → Fin 4) → F) y, foldL node (fun d => x * f d) y = x * foldL node f y :=
    fun x f y => by simp only [foldL, mul_sum, mul_assoc]
  have key := radix_products hn ha h0 (J := Fin t × (Fin 2 ⊕ Fin (r + 1))) (v := 0)
    (∑ q : Fin t, p.γ ^ ((q : ℕ) + 1) *
      (algebraMap K F (p.U₀ (p.x q)) + Λ.v * algebraMap B F (p.target c (p.x q))))
    (fun j d => p.γ ^ ((j.1 : ℕ) + 1) * j.2.elim (fun u => co G (finProdFinEquiv (u, num d))) fun i =>
      word i false * ev (cantor F i) (p.x j.1).1 *
        if h : (num d : ℕ) < w then algebraMap B F (p.U ⟨num d, h⟩ (p.x j.1)) else 0)
    (fun j d => j.2.elim (fun u => ev (cantor F (finProdFinEquiv (u, num d))) (p.x j.1).1) fun i =>
      if (num d : ℕ) < 768 then word i true ^ (num d : ℕ) else 0)
  refine (fun e₁ (e₂ : ∀ o : (Fin 5 → F) × F, _ = _) => ⟨fun h => (Proto.rbr_bind _ _).2
    ((key.1 fun e => h (Eq.trans e₁ e)).mono fun o ho e => ho (Eq.trans e (e₂ o))), fun h =>
      (Proto.complete_bind _ _).2 ((key.2 (e₁.symm.trans h)).mono fun o ho => Eq.trans ho (e₂ o).symm)⟩) ?_ ?_
  · rw [Fintype.sum_prod_type, ← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    have e1 : ∑ u : Fin 2, ∑ d, co G (finProdFinEquiv (u, num d)) *
        ev (cantor F (finProdFinEquiv (u, num d))) (p.x q).1 = ev G (p.x q).1 := by
      conv_rhs => rw [co_spec (G := G) (deg_add_lt (by rwa [degree_map])
        (deg_mul_lt (natDegree_C _).le (by rwa [degree_map]) le_rfl)), ev_sum,
        ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      refine sum_congr rfl fun u _ => ?_
      rw [← num.sum_comp]
      simp only [ev_mul, ev_C]
    have e2 : ∀ j, ∑ d, (if h : (num d : ℕ) < w then algebraMap B F (p.U ⟨num d, h⟩ (p.x q)) else 0) *
        (if (num d : ℕ) < 768 then word j true ^ (num d : ℕ) else 0) =
        ∑ i, algebraMap B F (p.U i (p.x q)) * word j true ^ (i : ℕ) := fun j => by
      rw [← sum_cut hw (show w ≤ 1024 by omega), ← num.sum_comp]
    have e3 : ∀ j : ℕ, algebraMap K F (ev ((cantor B j).map (algebraMap B K)) (p.x q).1) =
        ev (cantor F j) (p.x q).1 := fun j => by
      simp only [← ev_map, cantor, Polynomial.map_prod, tower_map]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_assoc, ← mul_sum, e1, e2, ← mul_add]
    congr 1
    have e4 : algebraMap K F (∑ i, ev (Λ.z p.ans i) (p.x q).1 * algebraMap B K (p.U i (p.x q))) =
        ∑ j : Fin (r + 1), word j false * (ev (cantor F j) (p.x q).1 *
          ∑ i, algebraMap B F (p.U i (p.x q)) * word j true ^ (i : ℕ)) := by
      rw [map_sum]
      simp only [Leaf.z, ev_sum, ev_mul, ev_C, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [map_mul, map_sum, sum_mul, ← IsScalarTower.algebraMap_apply]
      refine sum_congr rfl fun j _ => ?_
      rw [map_mul, map_mul, map_pow, e3]
      ring
    rw [map_add, map_add, map_add, e4, hG, ev_add, ev_mul, ev_C, ev_map, ev_map]
    ring
  · intro o
    beta_reduce
    rw [Fintype.sum_prod_type, ← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sm, mul_assoc, ← mul_sum, ← mul_add, sum_mul,
      add_assoc]
    congr 4
    exact sum_congr rfl fun j _ => by ring

/-- **The four leaves, last rounds included: only the premise on a false table is assumed.** -/
theorem leaf_built (hB : Fintype.card B = 2 ^ 16) (h8 : finrank B F = 8) {As a b c : ℕ}
    (hx : (w, H, r, t, As, a, b, c) ∈ leafRows) (Λ : Leaf B K F Pos Dom w H r t) (hn : #Dom = t * 2048)
    (hm : ∀ q, #(Λ.str q) = 2048) (off : St → Col → K) (row : St → Col → Fin w → B)
    {node wt : Fin 4 → F} (hi : node.Injective) (h1 : ∑ j, wt j = 1) (h0 : ∀ j, wt j ≠ 0)
    (num : (Fin 5 → Fin 4) ≃ Fin 1024)
    {π : St → Proto O} {cl : O → End F w} {Rel : St → Table B ((Fin w × Unit) × (Fin 4 → Bool)) H → Prop}
    (s1 : ∀ st, S1 (Rel st) (π st) (fun o j => (cl o).y j.1.1 * (cl o).y' j.2) fun o => (cl o).adm)
    (A : Solver (2 ^ 4 * H) r Dom (Fin w) Unit) (pr : Projection B H) :
    (Λ.proto off row π cl (1 / 2 ^ a) (1 / 2 ^ b) (1 / 2 ^ c)
      (fun _ p => p.last node wt num (cl p.o)) A pr).Knowledge Rel := by
  have n : ∀ x ∈ leafRows, x.1 ≤ 768 ∧ 2 ^ 4 * x.2.1 + x.2.2.1 ≤ 2 * 1024 ∧ 2 ^ 4 * x.2.1 + 127 ≤ 2 * 1024 := by
    decide
  obtain ⟨n1, n2, n3⟩ := n _ hx
  exact leaf_rows hB h8 hx Λ hn hm off row s1 (fun _ p g1 g2 =>
    (p.last_sound hi h1 h0 num _ n1 (deg_lt_mono g1 n2) (deg_lt_mono g2 n3)).1) A pr

omit [CharP F 2] in
theorem small_radix (h : 6 < Fintype.card F) (node a : Fin 4 → F) : ∀ n v, Small (radix node a n v)
  | 0, _ => trivial
  | n + 1, _ => fun _ => ⟨(div_lt_one (by exact_mod_cast Fintype.card_pos)).2 (by exact_mod_cast h), ⟨0⟩,
      fun _ => by apply Small.bind; exacts [fun _ => trivial, small_radix h node a n _]⟩

/-- **`leaf_built` is not free**: for the empty relation its conclusion is false, so the premise on a false
table cannot be dropped, and accepted runs off the bad sets exist, for every table and mask. -/
theorem leaf_not_free (hB : Fintype.card B = 2 ^ 16) (h8 : finrank B F = 8) (hs : ∀ q, (Λ.str q).Nonempty)
    (hw : w ≤ 768) (n2 : 2 ^ 4 * H + r ≤ 2 * 1024) (n3 : 2 ^ 4 * H + 127 ≤ 2 * 1024) {ε₁ εζ εq : ℝ≥0}
    (h : ε₁ < 1 ∧ εζ < 1 / 2 ∧ εq < 1) {node wt : Fin 4 → F} (hi : node.Injective) (h1 : ∑ j, wt j = 1)
    (h0 : ∀ j, wt j ≠ 0) (num : (Fin 5 → Fin 4) ≃ Fin 1024) (y : Fin w → F) (y' : (Fin 4 → Bool) → F)
    (A : Solver (2 ^ 4 * H) r Dom (Fin w) Unit) (pr : Projection B H)
    (f : Fin w → B[X]) (hf : ∀ i, (f i).degree < (2 ^ 4 * H : ℕ)) (f₀ : K[X])
    (h₀ : f₀.degree < (2 ^ 4 * H + r : ℕ)) :
    let c : End F w := ⟨y, y', {fold (fun j : (Fin w × Unit) × _ => y j.1.1 * y' j.2) fun j => Λ.σ.cmp (f j.1.1) j.2}⟩
    ¬ (Λ.proto (Col := K × (Fin w → B)) (fun _ : Unit => Prod.fst) (fun _ => Prod.snd) .done (fun _ => c) ε₁ εζ εq
      (fun _ p => p.last node wt num c) A pr).Knowledge fun _ _ => False := by
  intro c hk
  have off : ∀ {Ch : Type} [Fintype Ch] [Nonempty Ch] {bad : Ch → Prop}, Pr bad < 1 → ∃ x, ¬ bad x :=
    fun b => not_forall.1 fun q => by
      rw [Pr, filter_true_of_mem fun c _ => q c, card_univ,
        div_self (Nat.cast_pos.2 Fintype.card_pos).ne'] at b
      exact lt_irrefl _ b
  have hF : Fintype.card F = 2 ^ 128 := by rw [card_eq_pow_finrank (K := B), hB, h8, ← pow_mul]
  obtain ⟨b1, p1, k1⟩ := hk () fun x => (ev f₀ x, fun i => ev (f i) x)
  obtain ⟨ans, a1⟩ := off (p1.trans_lt (by exact_mod_cast h.1))
  obtain ⟨g, hg, q⟩ := Λ.honest (O := Unit) h8 f hf f₀ h₀ ans
  obtain ⟨hh, q⟩ := q () c
  obtain ⟨b2, p2, k2⟩ := k1 ans a1 ⟨g, mem_degreeLT.2 hg⟩ ⟨_, mem_degreeLT.2 hh⟩
  have e : 1 < Fintype.card B ^ 4 := by rw [hB]; norm_num
  obtain ⟨rt, r1, r2⟩ := roots_bad (FiniteField.X_pow_card_sub_X_ne_zero F e)
    (FiniteField.X_pow_card_sub_X_natDegree_eq F e).le
  have p3 : Pr (fun ζ : F => ζ ∈ rt) ≤ 1 / 2 := (Pr_le_of_card (by simpa using r1)).trans (by
    rw [hF, hB]; norm_num)
  have p4 : (εζ : ℝ) < 1 / 2 := by exact_mod_cast h.2.1
  obtain ⟨ζ, a2⟩ := off ((Pr_or_le b2 (· ∈ rt)).trans_lt (by linarith))
  obtain ⟨g₂, hg₂, q⟩ := q ζ fun z => a2 (.inr (r2 ζ (by rw [eval_sub, eval_pow, eval_X, z, sub_self])))
  obtain ⟨b3, p5, k3⟩ := k2 ζ (fun z => a2 (.inl z)) ⟨g₂, mem_degreeLT.2 hg₂⟩
  have : Nonempty ((∀ q, Λ.str q) × F) := ⟨fun q => ⟨_, (hs q).choose_spec⟩, 0⟩
  obtain ⟨x, a3⟩ := off (p5.trans_lt (by exact_mod_cast h.2.2))
  refine (Small.meet ?_ ((Leaf.View.last_sound hi h1 h0 num _ c hw (deg_lt_mono hg n2)
    (deg_lt_mono hg₂ n3)).2 (q x.1 x.2).2) ((Proto.rbr_bind _ _).1 (k3 x a3))).elim fun _ z =>
      (z.2 ⟨(q x.1 x.2).1 rfl, z.1⟩).elim fun _ e => e.2
  apply Small.bind
  exacts [fun _ => trivial, small_radix (by rw [hF]; norm_num) _ _ _ _]

/-- The hypotheses of `leaf_built` hold together at each of the four sizes: fields of `2^16, 2^64, 2^128` elements, `t` strata
of 2048 points, and `S1` for a bare linear claim as statement. Its conclusion holds for these objects. -/
theorem leaf_built_closed {w H r t As a b c : ℕ} (hx : (w, H, r, t, As, a, b, c) ∈ leafRows) :
    ∃ (B K F : Type) (_ : Field B) (_ : Field K) (_ : Field F) (_ : Algebra B K) (_ : Algebra K F)
      (_ : Algebra B F) (_ : IsScalarTower B K F) (_ : Algebra (ZMod 2) K) (_ : Fintype B) (_ : Fintype K)
      (_ : Fintype F) (_ : CharP F 2) (Dom : Finset B) (Λ : Leaf B K F (Fin (r + 1) × Bool × Fin 64) Dom w H r t)
      (node wt : Fin 4 → F) (num : (Fin 5 → Fin 4) ≃ Fin 1024) (A : Solver (2 ^ 4 * H) r Dom (Fin w) Unit)
      (pr : Projection B H),
      let Rel := fun (st : End F w) (f : Table B ((Fin w × Unit) × (Fin 4 → Bool)) H) =>
        fold (fun j => st.y j.1.1 * st.y' j.2) (fun j => (f j : B[X])) ∈ st.adm
      Fintype.card B = 2 ^ 16 ∧ Fintype.card K = 2 ^ 64 ∧ finrank B F = 8 ∧ #Dom = t * 2048 ∧
      (∀ q, #(Λ.str q) = 2048) ∧ node.Injective ∧ ∑ j, wt j = 1 ∧ (∀ j, wt j ≠ 0) ∧
      (∀ st, S1 (Rel st) (.done st) (fun o j => o.y j.1.1 * o.y' j.2) fun o => o.adm) ∧
      (Λ.proto (Col := K × (Fin w → B)) (fun _ => Prod.fst) (fun _ => Prod.snd) .done id
        (1 / 2 ^ a) (1 / 2 ^ b) (1 / 2 ^ c) (fun _ p => p.last node wt num p.o) A pr).Knowledge Rel := by
  obtain ⟨B, K, F, _, _, _, _, _, _, _, _, _, _, _, _, Dom, Λ, hB, hK, h8, hn, hm, -⟩ :=
    leaf_exists w H r t (leafRows_numbers _ hx).2.2.2.2.1
  have hF : Fintype.card F = 2 ^ 128 := by rw [card_eq_pow_finrank (K := B), hB, h8, ← pow_mul]
  obtain ⟨node⟩ : Nonempty (Fin 4 ↪ F) := Function.Embedding.nonempty_of_card_le (by rw [hF]; norm_num)
  obtain ⟨x, hx01⟩ : ∃ x : F, x ∉ ({0, 1} : Finset F) := exists_mem_notMem_of_card_lt_card (s := {0, 1}) (t := univ)
    (card_le_two.trans_lt (by rw [card_univ, hF]; norm_num)) |>.imp fun _ h => h.2
  simp only [mem_insert, mem_singleton, not_or] at hx01
  have num : (Fin 5 → Fin 4) ≃ Fin 1024 := Fintype.equivOfCardEq (by simp)
  obtain ⟨A⟩ := solver_exists (B := B) (Dom := Dom) (W := Fin w) (M := Unit) (2 ^ 4 * H) r
  obtain ⟨pr, -⟩ := polynomial_part B H
  have h1 : ∑ j, (![1, 1, x, x + 1] : Fin 4 → F) j = 1 := by
    simp only [Fin.sum_univ_four, Matrix.cons_val]
    linear_combination CharTwo.add_self_eq_zero (1 : F) + CharTwo.add_self_eq_zero x
  have h0 : ∀ j, (![1, 1, x, x + 1] : Fin 4 → F) j ≠ 0 := fun j => by
    fin_cases j
    exacts [one_ne_zero, one_ne_zero, hx01.1, fun e => hx01.2 (CharTwo.add_eq_zero.1 e)]
  exact ⟨B, K, F, _, _, _, _, _, _, ‹_›, _, _, _, _, ‹_›, Dom, Λ, node, _, num, A, pr, hB, hK, h8, hn, hm,
    node.injective, h1, h0, fun _ _ h q => h q,
    leaf_built hB h8 hx Λ hn hm _ _ node.injective h1 h0 num (π := .done) (cl := id)
      (fun _ _ h q => h (by simpa only [id] using q)) A pr⟩
end TowerLevels
