import GeneralJoin
/-! The simulator of the second form, masks one degree lower, and a verifier without the check on W. -/
open Finset Polynomial
namespace AesProofSig
variable {S L P ι X Y Rw Ks α G Λ Q : Type} [Field S] [Fintype S] [Field L] [Fintype L] [Algebra S L] [Fintype P] [DecidableEq P]
  [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Rw] [DecidableEq Rw] [Fintype Ks] [DecidableEq Ks]
  [Fintype α] [Fintype Λ] [AddCommGroup Λ] [Fintype Q] [AddCommGroup Q] {a m q l : ℕ} (pb : PubR S L P ι X Y Rw Ks α a m q)
namespace PubR
variable (k : CoinsR L P X G a m pb.n1 pb.n2 l)
/-- The multipliers of the tail, from the coins and the sent values. -/
noncomputable def mult (v : pb.SentR l Q Λ) : Ks → Rw → S[X] := pb.cut fun r => pb.wt k v.1.1.2 (.inl r)
/-- W from the sent values, by inverting a map that depends on the points, the basis mk and the projection pj only. -/
noncomputable def simW (mk : (Fin (pb.d + 1) → S) →ₗ[S] S[X]) (pj : (Ks → Fin (pb.d + 1) → S) →+ Q) (v : pb.SentR l Q Λ) (i : Ks) : S[X] :=
  mk (Function.invFun (fun W => (TailVanishing.ev pb.z pb.ka (∑ i, pb.xs i * mk (W i)), pj W))
    (pb.Yv k v.1 v.2.2.1.1 - ∑ r, pb.wt k v.1.1.2 (.inr r) * pb.pubv r, v.2.2.1.2) i)
/-- The opened columns from the sent values and W. -/
noncomputable def simCol (W : Ks → S[X]) (v : pb.SentR l Q Λ) (i : Fin l) : Rw ⊕ Ks → S :=
  Sum.elim (fun s => v.2.1 s i) fun j => (W j).eval (pb.x (k.J i)) - ∑ s, (pb.mult k v j s).eval (pb.x (k.J i)) * v.2.1 s i
variable {pb} (z : pb.LayR l Q) (hR : G → (Rw ⊕ Ks → S[X]) → Λ)
namespace LayR
/-- With a true witness, W and the opened columns are simW and simCol of what is sent. -/
theorem view (inj : Function.Injective pb.hp) (hq : Fintype.card ι = q + 1) (T : pb.TapeR l Λ) (rel : pb.Rel (z.tbl T.1.1.1.2)) :
    z.W k T = pb.simW k z.mk' z.pj (z.sent k hR T) ∧
    ∀ i w, (z.rows T w).eval (pb.x (k.J i)) = pb.simCol k (z.W k T) (z.sent k hR T) i w := by
  constructor
  · refine ((z.joinAny k hR inj hq T rel).1 _ (fun i => z.mk_deg _) ?_ ?_).symm
    · simp only [simW, z.co_mk]; exact congrArg Prod.snd (Function.invFun_eq (z.star.2 _))
    · exact congrArg Prod.fst (Function.invFun_eq (z.star.2 _))
  · rintro i (s | j)
    · rfl
    · simp only [simCol, mult, sent, msgs, W, rows, eval_add, eval_finsetSum, eval_mul, Sum.elim_inr, add_sub_cancel_right]
/-- The opened values of the mask of test M, from the sent values. No witness is needed. -/
theorem view_mask (r : ℕ) (Bm : Fin (r + 1) → S[X]) (ex) (mkL : Λ →+ L[X]) (coL : L[X] → Λ)
    (k : CoinsR L P X (Fin (r + 1) → L × L) a m pb.n1 pb.n2 l) (T : pb.TapeR l Λ)
    (h : mkL (coL (hM r Bm ex k.g (z.rows T))) = hM r Bm ex k.g (z.rows T)) (p : P) :
    (mkL T.2).eval (algebraMap S L (pb.x p)) =
      (mkL (z.sent k (fun f F => coL (hM r Bm ex f F)) T).2.2.2).eval (algebraMap S L (pb.x p)) -
      ∑ u : (Rw ⊕ Ks) × Fin (r + 1), (∑ t, (k.g t).1 * (k.g t).2 ^ ex u) *
        algebraMap S L ((Bm u.2).eval (pb.x p) * (z.rows T u.1).eval (pb.x p)) := by
  simp only [sent, map_add]
  rw [h, eval_add, hM, eval_finsetSum, eq_sub_iff_add_eq, add_comm]
  congr 1
  exact sum_congr rfl fun u _ => by rw [eval_mul, eval_C, eval_map_apply, eval_mul]

/-- The tail without the check on the sum. -/
def tail0 {Cj : Type} [Fintype Cj] (J : Cj → Finset P) (col : P → Rw ⊕ Ks → S) (c : Rw × α ⊕ Y → L) (_ : L) : Proto :=
  .round (Ks → S[X]) Cj fun W j => .done ((∀ i, (W i).natDegree ≤ pb.d + pb.e) ∧ ∀ p ∈ J j, pb.chk id col c W p)
lemma row_deg (T : pb.TapeR l Λ) (s) : (z.row T.1.1 s).natDegree + pb.e ≤ pb.d := by
  have a := z.Dt_deg (z.tbl T.1.1.1.2) s
  have b := z.fp_deg
  have : (z.row T.1.1 s).natDegree ≤ pb.d - pb.e := (natDegree_add_le _ _).trans (max_le (by omega)
    (natDegree_mul_le.trans ((add_le_add le_rfl ((natDegree_add_le _ _).trans (max_le (natDegree_monomial_le _)
      (natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_smul_le _ _).trans (pow_basis.2 i).le)))).trans (by omega))))
  omega
lemma W_deg (T : pb.TapeR l Λ) (i) : (z.W k T i).natDegree ≤ pb.d := (natDegree_add_le _ _).trans (max_le (z.mk_deg _)
  (natDegree_sum_le_of_forall_le _ _ fun s _ => natDegree_mul_le.trans
    ((add_le_add (pb.cut_deg _ _ _) le_rfl).trans (by have := z.row_deg T s; omega))))
/-- Without that check, the same prover is accepted on all coins whatever its wires are. -/
theorem check_needed (T : pb.TapeR l Λ) {Cj : Type} [Fintype Cj] (J : Cj → Finset P) (c : Cj) :
    Acc (pb.mid (tail0 (pb := pb) J fun p w => (z.rows T w).eval (pb.x p)) k.τ)
      (pb.trans k (z.sent k hR T).1 (z.sent k hR T).2.2.1.1 [mc (z.W k T) c]) :=
  pb.mid_acc k _ _ _ _ (.round (.done ⟨fun i => (z.W_deg k T i).trans (by omega), fun p _ i => by
    simp only [W, rows, eval_add, eval_finsetSum, eval_mul, Sum.elim_inl, Sum.elim_inr, id]; rfl⟩))

/-! Masks one degree lower. The layout z has degree d, and a tape is low if its masks S_i have degree below d. -/
def Low (T : pb.TapeR l Λ) : Prop := ∀ i, T.1.2 i (Fin.last _) = 0
/-- The condition that ties the top coefficients of W to the top coefficients tau of the data rows. -/
def Tops (top : Q → Ks → S) (v : pb.SentR l Q Λ) (τ : Rw → S) : Prop :=
  ∀ i, top v.2.2.1.2 i = ∑ s, (pb.mult k v i s).coeff pb.e * τ s
variable (top : Q → Ks → S) (ht : ∀ W i, top (z.pj W) i = W i (Fin.last _)) (hm : ∀ c, (z.mk' c).coeff pb.d = c (Fin.last _))
  (hf : z.fp.Monic) (hd : z.fp.natDegree + l + pb.e = pb.d) (hD : ∀ t s, (z.Dt t s).natDegree < z.fp.natDegree + l)
include ht hm hf hd hD
lemma low_iff (T : pb.TapeR l Λ) : Low T ↔ Tops k top (z.sent k hR T) T.1.1.1.1 := by
  refine forall_congr' fun i => ?_
  have e : top (z.sent k hR T).2.2.1.2 i = (z.W k T i).coeff pb.d := by
    simp only [sent, ht]; rw [← hm (z.co _), z.mk_co _ (z.W_deg k T i)]
  have r : ∀ s, (z.row T.1.1 s).coeff (z.fp.natDegree + l) = T.1.1.1.1 s := fun s => by
    rw [row, coeff_add, coeff_eq_zero_of_natDegree_lt (hD _ _), zero_add, TailVanishing.lead_mul _ _ _ hf
      ((natDegree_add_le _ _).trans (max_le (natDegree_monomial_le _)
        (natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_smul_le _ _).trans (pow_basis.2 i).le)))]
    simp only [coeff_add, coeff_monomial, if_true, finsetSum_coeff, coeff_smul, coeff_eq_zero_of_natDegree_lt (pow_basis.2 _),
      smul_zero, sum_const_zero, add_zero]
  rw [e, W, coeff_add, hm, finsetSum_coeff, sum_congr rfl fun s _ => (congrArg _ (show pb.d = pb.e + (z.fp.natDegree + l) by omega)).trans
    (coeff_mul_add_eq_of_natDegree_le (pb.cut_deg _ _ _) (by have := z.row_deg T s; omega))]
  simp only [r]
  exact add_eq_right.symm
/-- Lemma 9' (b) and (c). For coins that are any functions of what is sent, the pair (sent values, tau) of a low tape is uniform on the pairs that meet Tops. Given the sent values, the data rows at a place outside J take any one value with probability at most |S|^(masks - rows). -/
theorem sim_low (hx : Function.Injective pb.x) (coins : pb.SentR l Q Λ → CoinsR L P X G a m pb.n1 pb.n2 l)
    (run : pb.TapeR l Λ → pb.SentR l Q Λ)    (fx : ∀ T, z.sent (coins (run T)) hR T = run T) (v) :
    (∀ τ, (Tops (coins v) top v τ → pr (fun T => Low T ∧ run T = v ∧ T.1.1.1.1 = τ) =
        1 / Fintype.card (pb.SentR l Q Λ × (Rw → S))) ∧
      (¬ Tops (coins v) top v τ → pr (fun T => Low T ∧ run T = v ∧ T.1.1.1.1 = τ) = 0)) ∧
    ∀ p, (∀ i, (coins v).J i ≠ p) → ∀ c : Rw → S,
      pr (fun T => Low T ∧ run T = v ∧ (fun s => (z.row T.1.1 s).eval (pb.x p)) = c) * (Fintype.card S : ℚ) ^ Fintype.card Rw ≤
        pr (fun T => Low T ∧ run T = v) * (Fintype.card S : ℚ) ^ Fintype.card Ks := by
  classical
  have : Nonempty (pb.TapeR l Λ) := ⟨((((0, (((0, 0), 0), (0, 0))), 0), 0), 0)⟩
  have lo : ∀ T, run T = v → (Low T ↔ Tops (coins v) top v T.1.1.1.1) := fun T e => by
    rw [← e, z.low_iff (coins (run T)) hR top ht hm hf hd hD, fx]
  have U : Unif fun T => (run T, T.1.1.1.1) := by
    have le : ∀ y ∈ univ, pr (fun T => (run T, T.1.1.1.1) = y) ≤ 1 / Fintype.card (pb.SentR l Q Λ × (Rw → S)) := fun y _ =>
      (pr_mono fun T e => by subst e; exact Prod.ext (fx T) rfl).trans (z.fixed (coins y.1) hR hx y).le
    have : Nonempty (pb.SentR l Q Λ) := ⟨v⟩
    have hc : (Fintype.card (pb.SentR l Q Λ × (Rw → S)) : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    exact fun y => (sum_eq_sum_iff_of_le le).1 (by rw [pr_total, sum_const, card_univ, nsmul_eq_mul, mul_one_div_cancel hc]) y (mem_univ y)
  have one : ∀ τ, Tops (coins v) top v τ → pr (fun T => Low T ∧ run T = v ∧ T.1.1.1.1 = τ) =
      1 / Fintype.card (pb.SentR l Q Λ × (Rw → S)) := fun τ h => by
    rw [← U (v, τ)]; congr 1; funext T
    exact propext ⟨fun e => Prod.ext e.2.1 e.2.2, fun e => by
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      exact ⟨(lo T e1).2 ((show T.1.1.1.1 = τ from e2) ▸ h), e1, e2⟩⟩
  refine ⟨fun τ => ⟨one τ, fun h => pr_false fun T e => h (e.2.2 ▸ (lo T e.2.1).1 e.1)⟩, fun p hp c => ?_⟩
  by_cases ex : ∃ T, Low T ∧ run T = v
  swap
  · rw [pr_false fun T e => ex ⟨T, e.1, e.2.1⟩, pr_false fun T e => ex ⟨T, e⟩]; simp
  obtain ⟨T0, l0, e0⟩ := ex
  let φ : (Rw → S) →ₗ[S] (Ks → S) := (Matrix.of fun i s => (pb.mult (coins v) v i s).coeff pb.e).mulVecLin
  have tp : ∀ τ, Tops (coins v) top v τ ↔ φ τ = top v.2.2.1.2 := fun τ => ⟨fun h => funext fun i => (h i).symm, fun h i => (congrFun h i).symm⟩
  have t0 := (tp _).1 ((lo T0 e0).1 l0)
  have cnt : Fintype.card (Rw → S) ≤ (univ.filter fun τ => φ τ = top v.2.2.1.2).card * Fintype.card (Ks → S) := by
    refine (card_le_mul_card_image (f := φ) univ _ fun y hy => ?_).trans (Nat.mul_le_mul_left _ (card_le_univ _))
    obtain ⟨u, -, rfl⟩ := mem_image.1 hy
    refine card_le_card_of_injOn (fun τ => τ - u + T0.1.1.1.1) (fun τ h => ?_) fun _ _ _ _ h => by simpa using h
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at h ⊢
    rw [map_add, map_sub, h, sub_self, zero_add, t0]
  have sm : pr (fun T => Low T ∧ run T = v) =
      (univ.filter fun τ => φ τ = top v.2.2.1.2).card * (1 / Fintype.card (pb.SentR l Q Λ × (Rw → S))) := by
    rw [← nsmul_eq_mul, ← sum_const, ← sum_congr rfl fun τ h => one τ ((tp τ).2 (mem_filter.1 h).2)]
    simp only [pr_eq_sum, ← sum_div]
    rw [sum_comm]; congr 1
    refine sum_congr rfl fun T _ => ?_
    by_cases h : Low T ∧ run T = v
    · simp [h, (tp _).1 ((lo T h.2).1 h.1)]
    · rw [if_neg h]; exact (sum_eq_zero fun τ _ => if_neg fun e => h ⟨e.1, e.2.1⟩).symm
  have b := (pr_mono (P := fun T => Low T ∧ run T = v ∧ (fun s => (z.row T.1.1 s).eval (pb.x p)) = c) fun T e => e.2).trans
    ((z.sim hR hx coins run fx).2 v p hp c)
  have cq : (Fintype.card S : ℚ) ^ Fintype.card Rw ≤
      (univ.filter fun τ => φ τ = top v.2.2.1.2).card * (Fintype.card S : ℚ) ^ Fintype.card Ks := by
    rw [Fintype.card_fun, Fintype.card_fun] at cnt; exact_mod_cast cnt
  rw [sm, Fintype.card_prod (pb.SentR l Q Λ), Fintype.card_fun (α := Rw), Nat.cast_mul, Nat.cast_pow, ← div_div]
  calc _ ≤ _ := mul_le_mul b cq (by positivity) (by positivity)
    _ = _ := by ring
omit ht hf hd hD in
/-- Lemma 9' (a), completeness. On a low tape with a true witness, all rows have degree below d, and the later steps of the verifier
for degree d - 1 accept. -/
theorem join_low (he : 1 ≤ pb.e) (inj : Function.Injective pb.hp) (hq : Fintype.card ι = q + 1) (T : pb.TapeR l Λ) (lo : Low T)
    (rel : pb.Rel (z.tbl T.1.1.1.2)) {Cj : Type} [Fintype Cj] (J : Cj → Finset P) (good : Cj → Prop) (c : Cj) (Us : Finset P)
    (g : good c) (hU : J c ⊆ Us) : (∀ w, (z.rows T w).natDegree ≤ pb.d - 1) ∧
    Acc (pb.mid (PubR.tail { pb with d := pb.d - 1 } J good id (fun p w => (z.rows T w).eval (pb.x p)) Us True) k.τ)
      (pb.trans k (z.sent k hR T).1 (z.sent k hR T).2.2.1.1 [mc (z.W k T) c]) := by
  refine ⟨?_, pb.mid_acc k _ _ _ _ (.round (.done ⟨⟨fun i => (z.W_deg k T i).trans (show _ ≤ pb.d - 1 + pb.e by omega), ?_⟩, g,
    fun p hp => ⟨p, hU hp, rfl, fun i => ?_⟩, trivial⟩))⟩
  · rintro (s | i)
    · have := z.row_deg T s
      show (z.row T.1.1 s).natDegree ≤ _; omega
    · refine natDegree_le_iff_coeff_eq_zero.2 fun n hn => ?_
      rcases (show pb.d ≤ n by omega).eq_or_lt with rfl | h
      exacts [(hm _).trans (lo i), coeff_eq_zero_of_natDegree_lt ((z.mk_deg _).trans_lt h)]
  · rw [(z.view k hR inj hq T rel).1]; exact congrArg Prod.fst (Function.invFun_eq (z.star.2 _))
  · simp only [W, rows, eval_add, eval_finsetSum, eval_mul, Sum.elim_inl, Sum.elim_inr, id]; rfl
end LayR
end PubR
end AesProofSig
#print axioms AesProofSig.PubR.LayR.view
#print axioms AesProofSig.PubR.LayR.view_mask
#print axioms AesProofSig.PubR.LayR.check_needed
#print axioms AesProofSig.PubR.LayR.sim_low
#print axioms AesProofSig.PubR.LayR.join_low
