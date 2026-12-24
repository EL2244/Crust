import MaskingLemmaPolynomials

/-! Zero knowledge of the proof system: the masks of the table cancel any difference between two tables that pass the check on h.
b = mu, T = s_m, E = deg M = D J, κ + 1 = k = b E + ta.  All coins are fixed. -/
open Polynomial Finset Module
namespace SampledLists.FlatHiding
open PinProtocolCounts Fold
open UniformProbability (Pr)

/-- shape, coins and Good.  I = data and pad rows, A = rows of P, S = opened points, J = pins -/
structure HP (F K I A S J : Type) [Field F] [Field K] [Algebra F K] [Fintype A] [Fintype S] [Fintype J]
    [DecidableEq J] (b : ℕ) where
  T : F[X]
  hT : Blk T b
  Xc : Fin b → F[X]
  hX : ∀ c, (Xc c).degree = (c : ℕ)
  Xs : Fin b → F[X]
  hS : DualB hT Xc Xs
  (E ta κ : ℕ)
  hk : κ + 1 = b * E + ta
  ta_le : ta ≤ b
  q_le : Fintype.card S ≤ ta
  hE2 : 2 * finrank F K ≤ E
  hEq : Fintype.card S + finrank F K ≤ E
  hp : 2 * Fintype.card J + Fintype.card S ≤ κ + 2
  M : F[X]
  hM : M.natDegree ≤ E
  hM0 : ∀ u, M.eval u ≠ 0
  la0 : F[X] →+ K
  la0M : ∀ f, la0 (M * f) = 0
  (c0 c1 c2 c3 : Fin b)
  h0 : (c0 : ℕ) = 0
  h1 : (c1 : ℕ) = 1
  h2 : (c2 : ℕ) = 2
  h3 : (c3 : ℕ) = 3
  ta2 : 2 ≤ ta
  (be1 be3 : F[X])
  d1 : be1.natDegree + 1 = E
  d3 : be3.natDegree = finrank F K
  D2 : 2 ≤ finrank F K
  ka : Basis A F K
  ξ : J → K
  ξi : Function.Injective ξ
  ξg : ∀ j, Gen F (ξ j) 2
  φ : J → I ⊕ Unit ⊕ A → K
  φP : ∀ j a, φ j (.inr (.inr a)) = ka a
  ζ : K
  ζg : Gen F ζ (finrank F K)
  γ : J → K
  δ : Rt T ζ
  pr : K →ₗ[F] F
  x : S → F
  xi : Function.Injective fun s => T.eval (x s)
  unit : IsUnit (aeval ζ be1 • aeval (th T ζ) (Xs c1) + aeval (th T ζ) (Xs c2) +
    aeval ζ be3 • aeval (th T ζ) (Xs c3))
  a0 : A
  ga0 : (cmp (pr ∘ₗ LinearMap.mulLeft F (ka a0)) (P ξ univ γ)).degree + 1 = Fintype.card J
  gcd : ∃ u : A → F[X], ∑ a, cmp (pr ∘ₗ LinearMap.mulLeft F (ka a)) (P ξ univ γ) * u a = 1

variable {F K I A S J : Type} [Field F] [Fintype F] [Field K] [Algebra F K] [Fintype K] [Fintype I]
  [Fintype A] [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J] {b : ℕ} (H : HP F K I A S J b)
/-- components of the data rows and of R; rows of P -/
abbrev Tb (F I A : Type) [Field F] (b : ℕ) := (I → Fin b → F[X]) × (Fin b → F[X]) × (A → F[X])

lemma asmX_add (T : F[X]) (Xc G G' : Fin b → F[X]) : asmX T Xc (G + G') = asmX T Xc G + asmX T Xc G' := by
  simp [asmX, mul_add, sum_add_distrib]
lemma asmX_zero (T : F[X]) (Xc : Fin b → F[X]) : asmX T Xc 0 = 0 := by simp [asmX]

namespace HP
noncomputable def row (g : Tb F I A b) : I ⊕ Unit ⊕ A → F[X]
  | .inl i => asmX H.T H.Xc (g.1 i)
  | .inr (.inl _) => asmX H.T H.Xc g.2.1
  | .inr (.inr a) => g.2.2 a
noncomputable def hR (G : Fin b → F[X]) : F[X] := H.be1 * G H.c1 + G H.c2 + H.be3 * G H.c3
noncomputable def ψ (B : I → Fin b → F[X]) : I ⊕ Unit ⊕ A → Rt H.T H.ζ
  | .inl i => ∑ c, aeval H.ζ (B i c) • aeval (th H.T H.ζ) (H.Xs c)
  | .inr (.inl _) => aeval H.ζ H.be1 • aeval (th H.T H.ζ) (H.Xs H.c1) + aeval (th H.T H.ζ) (H.Xs H.c2) +
      aeval H.ζ H.be3 • aeval (th H.T H.ζ) (H.Xs H.c3)
  | .inr (.inr _) => 0
variable (B : I → Fin b → F[X]) (g g' : Tb F I A b)
noncomputable def h : F[X] := ∑ i, ∑ c, B i c * g.1 i c + H.hR g.2.1
noncomputable def y' : Rt H.T H.ζ := ∑ r, H.ψ B r * aeval (th H.T H.ζ) (H.row g r)
noncomputable def col (s : S) (r : I ⊕ Unit ⊕ A) : F := (H.row g r).eval (H.x s)
noncomputable def y (j : J) : K := ∑ r, H.φ j r * aeval (H.ξ j) (H.row g r)
/-- z as the function u ↦ pr T(u, f(u)) on F (res_quo gives the residue form) -/
noncomputable def z (u : F) : F :=
  H.pr (∑ j, H.γ j * quo (H.ξ j) (H.φ j) (H.y g j) u (fun r => (H.row g r).eval u) +
    Fold.co H.hT H.ζ (b - 1) (H.δ * quo (th H.T H.ζ) (H.ψ B) (H.y' B g) u fun r => (H.row g r).eval u))
noncomputable def view := (H.h B g, H.y' B g, H.col g, H.y g, H.z B g)

lemma row_add (r) : H.row (g + g') r = H.row g r + H.row g' r := by
  rcases r with i | _ | a
  exacts [asmX_add _ _ _ _, asmX_add _ _ _ _, rfl]
lemma hR_add (G G') : H.hR (G + G') = H.hR G + H.hR G' := by simp [hR]; ring
lemma h_add : H.h B (g + g') = H.h B g + H.h B g' := by
  simp [h, hR_add, mul_add, sum_add_distrib]; ring
lemma y'_add : H.y' B (g + g') = H.y' B g + H.y' B g' := by
  simp only [y', row_add, map_add, mul_add, sum_add_distrib]
lemma y_add (j) : H.y (g + g') j = H.y g j + H.y g' j := by
  simp only [y, row_add, map_add, mul_add, sum_add_distrib]
lemma col_add (s r) : H.col (g + g') s r = H.col g s r + H.col g' s r := by simp only [col, row_add, eval_add]
lemma z_add (u) : H.z B (g + g') u = H.z B g u + H.z B g' u := by
  simp only [z, quo, row_add, y_add, y'_add, eval_add, add_smul, sum_add_distrib, add_sub_add_comm, add_mul,
    mul_add, map_add]
  ring
lemma view_add : H.view B (g + g') = H.view B g + H.view B g' := by
  simp only [view, Prod.mk_add_mk, h_add, y'_add, Prod.mk.injEq, true_and]
  exact ⟨funext₂ (H.col_add g g'), funext (H.y_add g g'), funext (H.z_add B g g')⟩

/-- components of a row of degree < k (ok_deg, ok_of) -/
noncomputable def Ok : Submodule F (Fin b → F[X]) :=
  Submodule.pi Set.univ fun c => degreeLT F (if (c : ℕ) < H.ta then H.E + 1 else H.E)
lemma ok_of {G : Fin b → F[X]} (e : ∀ c, G c ∈ degreeLT F H.E) : G ∈ H.Ok := fun c _ =>
  lt_mono (e c) (by split_ifs <;> omega)
theorem ok_deg {G} (e : G ∈ H.Ok) : asmX H.T H.Xc G ∈ degreeLT F (H.κ + 1) :=
  Submodule.sum_mem _ fun c _ => lt_nat (natDegree_mul_le.trans_lt (by
    rw [natDegree_eq_of_degree_eq_some (H.hX c), natDegree_comp, H.hT.deg, H.hk, ← H.d1]
    have := Nat.mul_le_mul_right b (nat_le (e c trivial))
    rw [← H.d1] at this
    have := c.2
    split_ifs at * <;> simp only [Nat.add_sub_cancel] at * <;> nlinarith))
lemma span_ta {p : F[X]} (e : p ∈ degreeLT F H.ta) :
    ∃ t : Fin b → F, (∀ c : Fin b, H.ta ≤ c → t c = 0) ∧ p = ∑ c, t c • H.Xc c := by
  obtain ⟨a, rfl⟩ := span_X (Xc := fun d : Fin H.ta => H.Xc (d.castLE H.ta_le)) (fun d => H.hX _) p
    (mem_degreeLT.1 e)
  refine ⟨∑ d, Pi.single (d.castLE H.ta_le) (a d), fun c k => ?_, ?_⟩
  · rw [Finset.sum_apply]
    exact sum_eq_zero fun d _ => Pi.single_eq_of_ne (by rintro rfl; exact absurd d.2 (not_lt.2 k)) _
  · simp only [Finset.sum_apply, sum_smul]
    rw [sum_comm]
    simp [Pi.single_apply]
lemma ok_top {m : F[X]} (hm : m.natDegree ≤ H.E) {t : Fin b → F} (e : ∀ c : Fin b, H.ta ≤ c → t c = 0) :
    (fun c => m * C (t c)) ∈ H.Ok := fun c _ => by
  show _ ∈ degreeLT F (ite _ _ _)
  split_ifs with k
  · exact lt_nat ((natDegree_mul_C_le _ _).trans_lt (by omega))
  · simp [e c (not_lt.1 k)]
lemma asm_top (m : F[X]) (t : Fin b → F) :
    asmX H.T H.Xc (fun c => m * C (t c)) = m.comp H.T * ∑ c, t c • H.Xc c := by
  simp only [asmX, mul_sum, mul_comp, C_comp, smul_eq_C_mul]
  exact sum_congr rfl fun c _ => by ring

/-- for any set of at most ta points -/
theorem tails_onto_points {S' : Type} [Fintype S'] (hc : Fintype.card S' ≤ H.ta) {x : S' → F} (hx : Function.Injective x)
    (c : S' → F) : ∃ t : Fin b → F, (∀ c : Fin b, H.ta ≤ c → t c = 0) ∧
      ∀ s, (asmX H.T H.Xc fun c => H.M * C (t c)).eval (x s) = c s := by
  obtain ⟨p, p1, p2⟩ := lagr hx fun s => c s / H.M.eval (H.T.eval (x s))
  obtain ⟨t, t1, t2⟩ := H.span_ta (lt_mono p1 hc)
  exact ⟨t, t1, fun s => by rw [asm_top, ← t2, eval_mul, eval_comp, p2, mul_div_cancel₀ _ (H.hM0 _)]⟩

lemma cne : H.c1 ≠ H.c0 ∧ H.c2 ≠ H.c0 ∧ H.c3 ≠ H.c0 ∧ H.c1 ≠ H.c2 ∧ H.c1 ≠ H.c3 ∧ H.c2 ≠ H.c3 := by
  simp [Fin.ext_iff, H.h0, H.h1, H.h2, H.h3]
/-- every f of degree < 2E is hR G for some G in Ok -/
theorem mask_onto {f} (e : f ∈ degreeLT F (2 * H.E)) : ∃ G ∈ H.Ok, H.hR G = f := by
  obtain ⟨-, -, -, n1, n2, n3⟩ := H.cne
  have := H.d1; have := H.hE2; have := H.D2
  have m : H.be1 ≠ 0 := fun z => by simp [z] at *; omega
  obtain ⟨u, r, e1, e2⟩ := divmod f m
  refine ⟨Pi.single H.c1 u + Pi.single H.c2 r, add_mem (fun c _ => ?_) (H.ok_of fun c => ?_),
    by simp [hR, n1, n1.symm, n2.symm, n3.symm, ← e1]⟩ <;> rw [Pi.single_apply]
  · show _ ∈ degreeLT F (ite _ _ _)
    by_cases k : c = H.c1
    · rw [ite_eq_left k, ite_eq_left (by rw [k, H.h1]; exact H.ta2)]
      exact lt_div m (eq_sub_of_add_eq e1.symm ▸ sub_mem e (lt_mono e2 (by omega))) (by omega)
    · rw [ite_eq_right k]; exact zero_mem _
  · split_ifs; exacts [lt_mono e2 (by omega), zero_mem _]
lemma top_R (β : Fin b → K) : Fold.co H.hT H.ζ (b - 1) (H.ψ B (.inr (.inl ())) *
    ∑ c, β c • aeval (th H.T H.ζ) (H.Xc c)) = aeval H.ζ H.be1 * β H.c1 + β H.c2 + aeval H.ζ H.be3 * β H.c3 := by
  simp only [ψ, add_mul, mul_sum, smul_mul_assoc, mul_smul_comm, map_add, map_sum, map_smul, H.hS K H.ζ]
  simp [mul_add, sum_add_distrib, mul_comm]
lemma top_y' : Fold.co H.hT H.ζ (b - 1) (H.y' B g) = aeval H.ζ (H.h B g) := by
  simp only [y', Fintype.sum_sum_type, Fintype.sum_unique, row, aeval_asmX, map_add]
  rw [top_R]
  simp [ψ, h, hR, mul_sum, H.hS.psi H.ζ, mul_comm (aeval H.ζ (B _ _))]
theorem mask_top_zero {r} (e : Fold.co H.hT H.ζ (b - 1) r = 0) : ∃ G ∈ H.Ok, H.hR G = 0 ∧
    H.ψ B (.inr (.inl ())) * aeval (th H.T H.ζ) (asmX H.T H.Xc G) = r := by
  have : Module.Finite F K := Module.Finite.of_finite
  obtain ⟨-, -, -, n1, n2, n3⟩ := H.cne
  have := H.d1; have := H.hE2; have := H.D2; have := H.d3
  obtain ⟨s, rfl⟩ : H.ψ B (.inr (.inl ())) ∣ r := H.unit.dvd
  obtain ⟨β, hβ⟩ := span_X (Xc := fun c => (H.Xc c).map (algebraMap F K)) (fun c => by
    rw [degree_map, H.hX]) (rep H.hT H.ζ s) (degree_le_natDegree.trans_lt (by exact_mod_cast rep_deg ..))
  obtain rfl : s = ∑ c, β c • aeval (th H.T H.ζ) (H.Xc c) := by
    rw [← mk_rep H.hT H.ζ s, hβ, map_sum]
    exact sum_congr rfl fun c _ => by rw [aeval_th, AdjoinRoot.smul_mk]
  rw [top_R] at e
  choose L L1 L2 using lift H.ζg
  have m : H.be3 ≠ 0 := fun z => by simp [z] at *; omega
  obtain ⟨u, u', e1, e2⟩ := divmod H.be1 m
  have du := nat_le (lt_div (g := u) (n := H.E - finrank F K) m (eq_sub_of_add_eq e1.symm ▸ sub_mem
    (lt_nat (n := H.E) (by omega)) (lt_mono e2 (by omega))) (by omega))
  have du' := nat_le e2
  set a := L (β H.c1)
  set d := L (β H.c3 + aeval H.ζ u * β H.c1)
  refine ⟨fun c => if c = H.c2 then -(H.be3 * d + u' * a) else if c = H.c3 then d - u * a else L (β c),
    H.ok_of fun c => ?_, ?_, ?_⟩
  · split_ifs
    · exact neg_mem (add_mem (lt_mul le_rfl (L1 _) (by omega)) (lt_mul du' (L1 _) (by omega)))
    · exact sub_mem (lt_mono (L1 _) (by omega)) (lt_mul du (L1 _) (by omega))
    · exact lt_mono (L1 _) (by omega)
  · simp only [hR, n1, n2, n3.symm, ite_true, ite_false]
    linear_combination a * e1
  · rw [aeval_asmX]
    congr 1
    refine sum_congr rfl fun c _ => ?_
    congr 1
    split_ifs with k k'
    · rw [e1] at e
      simp only [map_neg, map_add, map_mul, a, d, L2, k] at e ⊢
      linear_combination -e
    · simp [a, d, L2, k']
    · exact L2 _
theorem mask_points (c : S → F) : ∃ G ∈ H.Ok, H.hR G = 0 ∧ aeval (th H.T H.ζ) (asmX H.T H.Xc G) = 0 ∧
    ∀ s, (asmX H.T H.Xc G).eval (H.x s) = c s := by
  have : Module.Finite F K := Module.Finite.of_finite
  obtain ⟨n1, n2, n3, -⟩ := H.cne
  have x0 : ∀ u, (H.Xc H.c0).eval u ≠ 0 := fun u =>
    ((isUnit_iff_degree_eq_zero.2 (by rw [H.hX, H.h0]; rfl)).map (evalRingHom u)).ne_zero
  have irr := minpoly.irreducible (A := F) (x := H.ζ) (.of_finite F _)
  have m0 : ∀ u, (minpoly F H.ζ).eval u ≠ 0 := fun u z => by
    have : (minpoly F H.ζ).natDegree = 1 :=
      natDegree_eq_of_degree_eq_some (degree_eq_one_of_irreducible_of_root irr z)
    exact (H.ζg _ irr.ne_zero (this ▸ H.D2)).ne_zero (minpoly.aeval _ _)
  obtain ⟨p, p1, p2⟩ := lagr H.xi fun s =>
    c s / ((H.Xc H.c0).eval (H.x s) * (minpoly F H.ζ).eval (H.T.eval (H.x s)))
  have k : asmX H.T H.Xc (Pi.single H.c0 (minpoly F H.ζ * p)) = H.Xc H.c0 * (minpoly F H.ζ * p).comp H.T := by
    rw [asmX, sum_eq_single H.c0 (fun c _ n => by simp [n]) (by simp), Pi.single_eq_same]
  refine ⟨Pi.single H.c0 (minpoly F H.ζ * p), H.ok_of fun c => ?_, by simp [hR, n1, n2, n3], ?_, fun s => ?_⟩
  · rw [Pi.single_apply]; split_ifs
    exacts [lt_mul (minpoly.natDegree_le _) p1 ((add_comm _ _).trans_le H.hEq), zero_mem _]
  · rw [k, map_mul, aeval_cmp]; simp
  · rw [k, eval_mul, eval_comp, eval_mul, p2, ← mul_assoc, mul_div_cancel₀ _ (mul_ne_zero (x0 _) (m0 _))]

lemma xinj : Function.Injective H.x := fun _ _ e => H.xi (by simp only [e])
lemma ξne (u j) : algebraMap F K u - H.ξ j ≠ 0 := ((H.ξg j).unit le_rfl u).ne_zero
lemma pin_poly_top : 1 ≤ Fintype.card J ∧ cmp (H.pr ∘ₗ LinearMap.mulLeft F (H.ka H.a0)) (P H.ξ univ H.γ) ≠ 0 ∧
    (cmp (H.pr ∘ₗ LinearMap.mulLeft F (H.ka H.a0)) (P H.ξ univ H.γ)).natDegree + 1 = Fintype.card J := by
  have e := H.ga0
  have n : cmp (H.pr ∘ₗ LinearMap.mulLeft F (H.ka H.a0)) (P H.ξ univ H.γ) ≠ 0 := fun z => by simp [z] at e
  rw [degree_eq_natDegree n] at e
  norm_cast at e
  exact ⟨by omega, n, e⟩
/-- the table of a K-row P -/
noncomputable def tP (p : K[X]) : Tb F I A b := (0, 0, fun a => cmp (H.ka.coord a) p)
lemma tP_h (p) : H.h B (H.tP p) = 0 := by simp [h, hR, tP]
lemma tP_y' (p) : H.y' B (H.tP p) = 0 := by simp [y', row, tP, ψ, asmX_zero]
lemma tP_y (p j) : H.y (H.tP p) j = p.eval (H.ξ j) := by simp [y, row, tP, asmX_zero, H.φP, cmp_sum]
theorem col_onto (c : S → A → F) (v : J → K) : ∃ p ∈ degreeLT K (H.κ + 1),
    (∀ s a, H.col (H.tP p) s (.inr (.inr a)) = c s a) ∧ ∀ j, H.y (H.tP p) j = v j := by
  obtain ⟨p, p1, p2⟩ := lagr (x := Sum.elim (fun s => algebraMap F K (H.x s)) H.ξ)
    (((algebraMap F K).injective.comp H.xinj).sumElim H.ξi fun s j => sub_ne_zero.1 (H.ξne _ j))
    (Sum.elim (fun s => H.ka.equivFun.symm (c s)) v)
  refine ⟨p, lt_mono p1 (by have := H.hp; have := H.pin_poly_top.1; simp; omega), fun s a => ?_,
    fun j => (H.tP_y p j).trans (p2 (.inr j))⟩
  exact (cmp_eval _ _ _).trans ((congrArg _ (p2 (.inl s))).trans (H.ka.coord_equivFun_symm a (c s)))
theorem col_kernel {w} (e : w ∈ degreeLT F H.κ) (e0 : ∀ s, w.eval (H.x s) = 0) : ∃ p ∈ degreeLT K (H.κ + 1),
    (∀ s, p.eval (algebraMap F K (H.x s)) = 0) ∧ (∀ j, p.eval (H.ξ j) = 0) ∧
    ∀ u, H.z B (H.tP p) u = w.eval u := by
  obtain ⟨w', rfl⟩ := Z_dvd (S := univ) H.xinj.injOn fun s _ => e0 s
  obtain ⟨a1, a2, a3⟩ := H.pin_poly_top
  obtain ⟨u, hu⟩ := H.gcd
  have := H.hp
  have zd : (Z H.x univ).natDegree = Fintype.card S := Z_deg
  have nd : (Z H.ξ univ).natDegree = Fintype.card J := Z_deg
  obtain ⟨G, g1, g2⟩ := bez (G := fun a => cmp (H.pr ∘ₗ LinearMap.mulLeft F (H.ka a)) (P H.ξ univ H.γ))
    (kp := H.κ + 1 - Fintype.card S - Fintype.card J) a2 (fun a => (nat_le (cmp_lt _
    (n := Fintype.card J) (lt_iff.2 fun i k => P_coeff (κ := 0) ⟨by simp, by simp⟩ k))).trans (by omega))
    hu (by omega) (lt_div (g := w') Z_monic.ne_zero e (by omega))
  have k : ∀ j, ((Z H.x univ).map (algebraMap F K) * (Z H.ξ univ *
      ∑ a, C (H.ka a) * (G a).map (algebraMap F K))).eval (H.ξ j) = 0 := fun j => by
    simp [Z_root (mem_univ j)]
  refine ⟨_, lt_mul (natDegree_map_le.trans zd.le) (lt_mul (n := H.κ + 1 - Fintype.card S - Fintype.card J) nd.le (Submodule.sum_mem _ fun a _ =>
    lt_iff.2 fun i c => by simp [lt_iff.1 (g1 a) i c]) le_rfl) (by omega), fun s => ?_, k, fun t => ?_⟩
  · simp [Z_root (mem_univ s)]
  rw [z, tP_y']
  simp only [tP_y, k]
  generalize hp : (Z H.x univ).map (algebraMap F K) * _ = p
  have a : ∀ j, ∑ r, (H.row (H.tP p) r).eval t • H.φ j r = p.eval (algebraMap F K t) := fun j => by
    rw [← cmp_sum H.ka]
    simp [row, tP, asmX_zero, H.φP, Algebra.smul_def, mul_comm,
      aeval_algebraMap_apply_eq_algebraMap_eval]
  have c : ∑ r, (H.row (H.tP p) r).eval t • H.ψ B r = 0 := by simp [row, tP, asmX_zero, ψ]
  simp only [quo, a, c, sub_zero, zero_mul, mul_zero, map_zero, add_zero, Ring.inverse_eq_inv]
  have d : ∑ j, H.γ j * (p.eval (algebraMap F K t) * (algebraMap F K t - H.ξ j)⁻¹) =
      (Z H.x univ).eval t • ∑ a, (G a).eval t • (H.ka a * (P H.ξ univ H.γ).eval (algebraMap F K t)) := by
    simp only [← smul_mul_assoc, ← sum_mul]
    show _ = _ * eval _ (∑ j, C (H.γ j) * Z H.ξ (univ.erase j))
    rw [eval_finsetSum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have := H.ξne t j
    rw [← hp, Z_erase (x := H.ξ) (mem_univ j)]
    simp only [eval_mul, eval_sub, eval_X, eval_C, eval_finsetSum, eval_map_algebraMap,
      aeval_algebraMap_apply_eq_algebraMap_eval, Algebra.smul_def, mul_comm (H.ka _)]
    field_simp
  rw [d, ← g2]
  simp [eval_finsetSum, cmp_eval, mul_comm]

/-- tables with all rows of degree < k -/
noncomputable def TOk : Submodule F (Tb F I A b) := (Submodule.pi Set.univ fun _ => H.Ok).prod
  (H.Ok.prod (Submodule.pi Set.univ fun _ => degreeLT F (H.κ + 1)))
theorem z_poly (e : g ∈ H.TOk) : ∃ w ∈ degreeLT F H.κ, ∀ u, H.z B g u = w.eval u := by
  have d : ∀ r, (H.row g r).natDegree ≤ H.κ := by
    rintro (i | _ | a)
    exacts [nat_le (H.ok_deg (e.1 i trivial)), nat_le (H.ok_deg e.2.1), nat_le (e.2.2 a trivial)]
  have k : 1 ≤ H.κ := by have := H.hk; have := H.ta2; omega
  choose c1 h1 using fun j => PinRoundKnowledge.quo_poly k (H.ξ j) (H.ξg j) (H.φ j) _ d
  obtain ⟨c2, h2⟩ := PinRoundKnowledge.quo_poly k (th H.T H.ζ) (gen_th H.T fun p a c => H.ζg p a (c.trans_le H.D2))
    (H.ψ B) _ d
  refine ⟨∑ t : Fin H.κ, monomial t (H.pr (∑ j, H.γ j * c1 j t + Fold.co H.hT H.ζ (b - 1) (H.δ * c2 t))),
    Submodule.sum_mem _ fun t _ => lt_nat ((natDegree_monomial_le _).trans_lt t.2), fun u => ?_⟩
  simp only [z, y, y', h1, h2, mul_sum, mul_smul_comm, map_sum, map_add, map_smul, eval_finsetSum,
    eval_monomial, eval_add, LinearMap.map_smul_of_tower, smul_eq_mul, sum_add_distrib, mul_comm (u ^ _)]
  rw [sum_comm]

variable {B} (hB : ∀ i c, (B i c).natDegree < H.E)
include hB
/-- R and P cancel any table whose data columns vanish -/
theorem cancelData (e : g ∈ H.TOk) (e1 : ∀ s i, H.col g s (.inl i) = 0) :
    ∃ G p, (0, G, p) ∈ H.TOk ∧ H.hR G = - H.h B g ∧ H.view B (g + (0, G, p)) = 0 := by
  have := H.d1; have := H.d3; have := H.hE2; have := H.D2
  have ok : ∀ G ∈ H.Ok, ∀ c, G c ∈ degreeLT F (H.E + 1) := fun G a c =>
    lt_mono (a c trivial) (by split_ifs <;> omega)
  have rh : ∀ G, H.h B (0, G, 0) = H.hR G := fun G => by simp [h]
  have ry : ∀ G, H.y' B (0, G, 0) = H.ψ B (.inr (.inl ())) * aeval (th H.T H.ζ) (asmX H.T H.Xc G) :=
    fun G => by simp [y', row, asmX_zero]
  obtain ⟨G1, a1, a2⟩ := H.mask_onto (f := - H.h B g) (neg_mem (add_mem (Submodule.sum_mem _ fun i _ =>
    Submodule.sum_mem _ fun c _ => lt_mul le_rfl (ok _ (e.1 i trivial) c) (by have := hB i c; omega))
    (add_mem (add_mem (lt_mul le_rfl (ok _ e.2.1 _) (by omega)) (lt_mono (ok _ e.2.1 _) (by omega)))
      (lt_mul le_rfl (ok _ e.2.1 _) (by omega)))))
  obtain ⟨G2, b1, b2, b3⟩ := H.mask_top_zero B (r := - H.y' B (g + (0, G1, 0))) (by
    rw [map_neg, top_y', h_add, rh, a2]; simp)
  obtain ⟨G3, c1, c2, c3, c4⟩ := H.mask_points fun s => - H.col (g + (0, G1, 0) + (0, G2, 0)) s (.inr (.inl ()))
  set g3 := g + (0, G1, 0) + (0, G2, 0) + (0, G3, 0) with h3
  obtain ⟨p1, d1, d2, d3⟩ := H.col_onto (fun s a => - H.col g3 s (.inr (.inr a))) fun j => - H.y g3 j
  have mR : ∀ G ∈ H.Ok, (0, G, 0) ∈ H.TOk := fun G a => ⟨zero_mem _, a, zero_mem _⟩
  have mP : ∀ p ∈ degreeLT K (H.κ + 1), H.tP p ∈ H.TOk := fun p a =>
    ⟨zero_mem _, zero_mem _, fun _ _ => cmp_lt _ a⟩
  have k1 : H.h B (g3 + H.tP p1) = 0 := by simp only [h3, h_add, rh, a2, b2, c2, tP_h]; simp
  have k2 : H.y' B (g3 + H.tP p1) = 0 := by
    rw [h3, y'_add, y'_add, y'_add, ry, ry, b3, c3, tP_y']; simp
  have k3 : ∀ s r, H.col (g3 + H.tP p1) s r = 0 := by
    rintro s (i | _ | a)
    · simp only [h3, col_add, e1]; simp [col, row, tP, asmX_zero]
    · rw [h3, col_add, col_add, show H.col (0, G3, 0) s (.inr (.inl ())) = _ from c4 s]; simp [col, row, tP, asmX_zero]
    · rw [col_add, d2]; simp
  have k4 : ∀ j, H.y (g3 + H.tP p1) j = 0 := fun j => by rw [y_add, d3]; simp
  obtain ⟨w, w1, w2⟩ := H.z_poly B (g3 + H.tP p1) (add_mem (add_mem (add_mem (add_mem e (mR _ a1)) (mR _ b1)) (mR _ c1))
    (mP _ d1))
  obtain ⟨p2, f1, f2, f3, f4⟩ := H.col_kernel B (neg_mem w1) fun s => by
    have : ∀ r, (H.row (g3 + H.tP p1) r).eval (H.x s) = 0 := k3 s
    rw [eval_neg, ← w2, z]; simp only [quo, this, k2, k4]; simp
  refine ⟨G1 + G2 + G3, (H.tP p1 + H.tP p2).2.2, ⟨zero_mem _, add_mem (add_mem a1 b1) c1,
    (add_mem (mP _ d1) (mP _ f1)).2.2⟩, by simp [hR_add, a2, b2, c2], ?_⟩
  rw [show g + (0, G1 + G2 + G3, (H.tP p1 + H.tP p2).2.2) = g3 + H.tP p1 + H.tP p2 by
    simp [h3, tP, add_assoc]]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext (funext₂ fun s r => ?_) (Prod.ext (funext fun j => ?_)
    (funext fun u => ?_))))
  · exact (H.h_add ..).trans (by simp [k1, tP_h])
  · exact (H.y'_add ..).trans (by simp [k2, tP_y'])
  · refine (H.col_add ..).trans ?_
    rw [k3]; rcases r with i | _ | a <;> simp [col, row, tP, asmX_zero, cmp_eval, f2]
  · exact (H.y_add ..).trans (by simp [k4, tP_y, f3])
  · exact (H.z_add ..).trans (by rw [f4, w2]; simp)

omit hB in
/-- the back masks: tails M t_ic (c < ta), R with la0(be R) = 0, P -/
noncomputable def Mask : AddSubgroup (Tb F I A b) where
  carrier := {n | n ∈ H.TOk ∧ (∀ i c, ∃ t, n.1 i c = H.M * C t ∧ (H.ta ≤ c → t = 0)) ∧ H.la0 (H.hR n.2.1) = 0}
  zero_mem' := ⟨zero_mem _, fun _ _ => ⟨0, by simp⟩, by simp [hR]⟩
  add_mem' := fun a c => ⟨add_mem a.1 c.1, fun i d =>
    let ⟨t, e, k⟩ := a.2.1 i d; let ⟨t', e', k'⟩ := c.2.1 i d
    ⟨t + t', by simp [e, e', mul_add], fun z => by simp [k z, k' z]⟩, by simp [hR_add, a.2.2, c.2.2]⟩
  neg_mem' := fun {n} a => ⟨neg_mem a.1, fun i d => let ⟨t, e, k⟩ := a.2.1 i d
    ⟨-t, by simp [e], fun z => by simp [k z]⟩, by
      rw [show H.hR (-n).2.1 = - H.hR n.2.1 by simp [hR]; ring, map_neg, a.2.2, neg_zero]⟩
omit hB in
noncomputable instance : Fintype H.Mask := by
  have d : ∀ G ∈ H.Ok, ∀ c, (G c).natDegree ≤ H.E := fun G a c =>
    (nat_le (a c trivial)).trans (by split_ifs <;> omega)
  exact (((Set.Finite.pi' fun _ : I => Set.Finite.pi' fun _ : Fin b => fin_deg (F := F) H.E).prod
    ((Set.Finite.pi' fun _ : Fin b => fin_deg (F := F) H.E).prod
    (Set.Finite.pi' fun _ : A => fin_deg (F := F) H.κ))).subset (t := (H.Mask : Set _)) fun n a =>
      ⟨fun i => d _ (a.1.1 i trivial), d _ a.1.2.1, fun i => nat_le (a.1.2.2 i trivial)⟩).fintype

lemma tails (t : I → Fin b → F) (ht : ∀ i (c : Fin b), H.ta ≤ c → t i c = 0) (e : g ∈ H.TOk)
    (e0 : H.la0 (H.h B g) = 0)
    (e1 : ∀ s i, H.col g s (.inl i) + (asmX H.T H.Xc fun c => H.M * C (t i c)).eval (H.x s) = 0) :
    ∃ n ∈ H.Mask, (n.1 = fun i c => H.M * C (t i c)) ∧ H.view B (g + n) = 0 := by
  have m : ((fun i c => H.M * C (t i c), 0, 0) : Tb F I A b) ∈ H.TOk :=
    ⟨fun i _ => H.ok_top H.hM (ht i), zero_mem _, zero_mem _⟩
  obtain ⟨G, p, a1, a2, a3⟩ := H.cancelData _ hB (add_mem e m) fun s i => (H.col_add ..).trans (e1 s i)
  refine ⟨(fun i c => H.M * C (t i c), G, p), ⟨⟨m.1, a1.2⟩, fun i c => ⟨_, rfl, ht i c⟩, ?_⟩, rfl,
    by simpa [add_assoc] using a3⟩
  show H.la0 (H.hR G) = 0
  rw [a2, h_add, map_neg, map_add, e0]
  simp [h, hR, mul_left_comm _ H.M, H.la0M]

/-- every table with la0(h) = 0 has the view of a mask -/
theorem cancel (e : g ∈ H.TOk) (e0 : H.la0 (H.h B g) = 0) : ∃ n ∈ H.Mask, H.view B (g + n) = 0 := by
  choose t t1 t2 using fun i => H.tails_onto_points H.q_le H.xinj fun s => - H.col g s (.inl i)
  obtain ⟨n, a, -, c⟩ := H.tails g hB t t1 e e0 fun s i => by simp [t2]
  exact ⟨n, a, c⟩

omit hB

variable {G M M' : Type} [Fintype M] [Fintype M'] (B : G → I → Fin b → F[X]) (v : G → K)
/-- a prover at fixed coins: front masks m give messages and a table (data, pads, some R with del = 0)
that passes la0(h) = v; B and v are V's functions of the messages -/
structure Pv (M : Type) where
  msg : M → G
  base : M → Tb F I A b
  ok : ∀ m, base m ∈ H.TOk
  chk : ∀ m, H.la0 (H.h (B (msg m)) (base m)) = v (msg m)
variable {H B v}
noncomputable def Pv.view (w : H.Pv B v M) (o : M × H.Mask) := (w.msg o.1, H.view (B (w.msg o.1)) (w.base o.1 + o.2))

theorem law (hB : ∀ g i c, (B g i c).natDegree < H.E) (w : H.Pv B v M) (w' : H.Pv B v M') (e : M ≃ M')
    (he : ∀ m, w'.msg (e m) = w.msg m) (p : _ → Prop) : Pr (fun o => p (w.view o)) = Pr fun o => p (w'.view o) := by
  refine mask_law e (fun m n => w.view (m, n)) (fun m n => w'.view (m, n)) (fun m => ?_) p
  obtain ⟨d, a, c⟩ := H.cancel (w'.base (e m) - w.base m) (hB (w.msg m)) (sub_mem (w'.ok _) (w.ok _)) (by
    have := w'.chk (e m)
    rw [he, ← sub_add_cancel (w'.base (e m)) (w.base m), h_add, map_add, w.chk] at this
    simpa using this)
  refine ⟨⟨d, a⟩, fun n => ?_⟩
  simp only [Pv.view, he, AddSubgroup.coe_add]
  rw [show w'.base (e m) + (d + n) = w'.base (e m) - w.base m + d + (w.base m + n) by abel, H.view_add _ (_ + d),
    c, zero_add]
end HP
end SampledLists.FlatHiding
