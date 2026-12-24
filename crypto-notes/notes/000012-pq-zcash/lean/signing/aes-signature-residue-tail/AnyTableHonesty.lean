import TypedPointsForm
open Finset Polynomial
namespace AesProofSig
open AesBytes
variable {Y : Type} [Fintype Y] {N l : ℕ} (long : ℕ → Bool)
lemma Pub.Yv_add (pb : Pub K LL (Fin N) (Fin 4) Unit Y 18 3 2 5 3) (k : CoinsR LL (Fin N) Unit Unit 2 5 pb.n1 pb.n2 0) (s c T) :
    pb.Yv k s (c + T) = pb.Yv k s c + T := by
  unfold Pub.Yv
  rw [← Pub.dY_add T, add_right_comm _ _ T, ← Pub.dY_add T]
  refine congrArg (fun y : LL => dY _ _ _ _ (dY _ _ _ _ y + _)) ?_; ring
attribute [local irreducible] two' tb rJ rτ rθ cw in
/-- For every table of degree at most d and good outputs o, some oracle H with those outputs has a logged record that Ver accepts; the relation is not assumed. -/
theorem any_table_P (ht hb g1 g : ℕ) (Nb : ℕ → K[X]) (hN : ∀ i, (Nb i).degree = i) (pb : Pub K LL (Fin N) (Fin 4) Unit Y 18 3 2 5 3)
    (hrd : ∀ j, pb.rd ((Nb (8 + l - 1)).map (algebraMap K LL)) j = if j = fun _ => true then 1 else 0)
    (F : Fin 18 → K[X]) (M : Fin 5 → K[X]) (hF : ∀ r, (F r).natDegree ≤ 8 + l - 1) (hM : ∀ r, (M r).natDegree ≤ 8 + l - 1)
    (w0 : List K) (o : ℕ → OUT) (t : ∀ e < 19, tb (gb g1 g e) (o e) = 0)
    (hρ : ∀ i, vρ (fun e => cw (o e)) i ≠ 0) (J : Fin l ↪ Fin N) (hJ : ∀ i, (J i).1 = rJ l hb (cw (o 18)) i) :
    ∃ (H : PP → OUT) (σ : Rec l) (lg : List (PP × OUT)), σ.ws 0 = w0 ∧ (∀ e, (σ.ws (e + 1)).length = lenP (8 + l - 1) (e + 1)) ∧
      (∀ i, σ.col i = (fun r => (F r).eval (pb.x (J i)), fun r => (M r).eval (pb.x (J i)))) ∧
      (∀ e, H (pt long H σ e) = o e) ∧ Logged long H σ ht hb lg ∧ Ver long H σ ht hb g1 g Nb pb := by
  set d := 8 + l - 1
  let k := fun e => cw (o e)
  let s : FrontR LL 2 5 3 2 3 := (fx23 pb).msgs (vk k) F
  let a : Fin 18 ⊕ Y → Cube 3 → LL := fun r j => (fx23 pb).wt (vk k) s.1.2 (r, j)
  let gm := tr 3 (vρ k) a fun r j => pb.sym F (r, j)
  have dV : (Pub.trueV F fun r => mle (vρ k) (a (.inl r))).natDegree ≤ d := natDegree_sum_le_of_forall_le _ _ fun w _ =>
    (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (hF w))
  obtain ⟨cV, hV⟩ := basis_ex (fun i => (Nb i).map (algebraMap K LL)) (fun i => by rw [degree_map, hN]) d _ dV
  choose cR hR using fun e : Fin 5 => basis_ex Nb hN d (M e + ∑ j : Fin 18, C (k 0 (e + j)) * F j)
    ((natDegree_add_le _ _).trans (max_le (hM e) (natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_le _ _).trans (hF j))))
  obtain ⟨cc, hcc⟩ : ∃ cc, ∑ u, (fx23 pb).wt (vk k) s.1.2 u * pb.sym F u = (fx23 pb).Yv (vk k) s cc := by
    have : ∀ c T, (fx23 pb).Yv (vk k) s (c + T) = (fx23 pb).Yv (vk k) s c + T := (fx23 pb).Yv_add _ _
    exact ⟨0 + _, ((this 0 _).trans (add_sub_cancel _ _)).symm⟩
  let pr2 : LL × LL → ℕ → LL := fun x i => if i = 0 then x.1 else x.2
  let gL : ℕ → ℕ → LL := fun e => [0, 0, fun i => s.1.1.1 ⟨i % 3, by omega⟩, pr2 (s.1.1.2 0), pr2 (s.1.1.2 1), pr2 (s.1.1.2 2),
    pr2 (s.1.1.2 3), pr2 (s.1.1.2 4), fun _ => cc,
    fun i => [s.1.2 ![false, false], s.1.2 ![true, false], s.1.2 ![false, true], s.1.2 ![true, true]].getD i (s.2.1 0),
    fun _ => s.2.1 1, fun _ => s.2.1 2, fun _ => s.2.2 0, fun _ => s.2.2 1, fun _ => s.2.2 2, pr2 (gm 0), pr2 (gm 1), pr2 (gm 2), cV].getD e 0
  choose f hf using fun e => two_ex (gL e)
  choose W hl hW using fun e => list_ex (lenP d e) (if e = 1 then fun i => cR ⟨i / (d + 1) % 5, by omega⟩ (i % (d + 1)) else f e)
  let σ : Rec l := ⟨0, List.replicate N 0, fun e => if e = 0 then w0 else W e, 0,
    fun i => (fun r => (F r).eval (pb.x (J i)), fun r => (M r).eval (pb.x (J i))), 0⟩
  let H : PP → OUT := fun x => match x with | .round e _ _ _ => o e | _ => 0
  have Hp : ∀ e, H (pt long H σ e) = o e := fun e => by unfold pt ptOf; split_ifs <;> rfl
  have tw : ∀ e i, 2 ≤ e → 2 * i + 1 < lenP d e → two' (fun j => (σ.ws e).getD j 0) i = gL e i := fun e i h1 h2 => by
    rw [← hf]; unfold two'
    simp only [σ, if_neg (show e ≠ 0 by omega), hW e _ h2, hW e (2 * i) (by omega), if_neg (show e ≠ 1 by omega)]
  set w := fun e j => (σ.ws e).getD j 0 with hw
  have m1 : vm w = s := by
    refine Prod.ext (Prod.ext (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) (funext fun i => ?_))
      (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · fin_cases i <;> exact tw 2 _ le_rfl (by simp [lenP])
    · fin_cases i <;> exact Prod.ext (tw _ 0 (by simp) (by simp [lenP])) (tw _ 1 (by simp) (by simp [lenP]))
    · refine (tw 9 (ia i) (by omega) (by have : (ia i).1 < 4 := (by decide +kernel : ∀ t, (ia t).1 < 4) i; simp only [lenP, List.getD_cons_succ, List.getD_cons_zero]; omega)).trans ?_
      rw [show i = ![i 0, i 1] by funext j; fin_cases j <;> rfl]; cases i 0 <;> cases i 1 <;> rfl
    · fin_cases i
      exacts [tw 9 4 (by omega) (by simp [lenP]), tw 10 0 (by omega) (by simp [lenP]), tw 11 0 (by omega) (by simp [lenP])]
    · fin_cases i <;> exact tw _ 0 (by simp) (by simp [lenP])
  have m2 : (fun i : Fin 3 => (two' (w (15 + i)) 0, two' (w (15 + i)) 1)) = gm := funext fun i => by
    fin_cases i <;> exact Prod.ext (tw _ 0 (by simp) (by simp [lenP])) (tw _ 1 (by simp) (by simp [lenP]))
  have ea : va pb k w = fun r => mle (vρ k) (a r) := by unfold va; rw [m1]
  have ey : vy pb k w = ∑ r, mle (vρ k) (a r) * ∑ j, eqv (vρ k) j * pb.sym F (r, j) := by
    have := hcc
    rw [Fintype.sum_prod_type] at this
    rw [vy, m1, m2, show two' (w 8) 0 = cc from tw 8 0 (by omega) (by simp [lenP])]
    exact (congrArg (last 3 (vρ k) · gm) this.symm).trans (last_tr 3 (vρ k) a _)
  have eV : vV pb d Nb (va pb k w) (vρ k) (vy pb k w) (fun j => two' (w 18) j) = Pub.trueV F fun r => mle (vρ k) (a (.inl r)) := by
    have c := pb.trueV_claim F (fun r => mle (vρ k) (a r)) (vρ k)
    rw [hV, sum_range_succ, Finset.sum_range] at c ⊢
    have e : ∀ j : Fin d, two' (w 18) j = cV j := fun j =>
      tw 18 j (by omega) (by simp only [lenP, List.getD_cons_succ, List.getD_cons_zero]; omega)
    simp only [rd_lin, hrd, mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true] at c
    simp only [vV, e, ea, ey, ← c, add_sub_cancel_left]
    rw [mul_div_cancel_left₀ _ (eqv_top _ hρ)]
  let X := .root σ.sid σ.tops :: ((List.range 19).flatMap fun e => [pt long H σ e, .abs e (stP long H σ e) ((σ.ws e).take 116)]) ++
    (List.finRange l).flatMap fun i => (List.range (ht + 1)).map (upP H σ i (rJ l hb (cw (H (pt long H σ 18))) i))
  have mem : ∀ x ∈ X, (x, H x) ∈ X.map fun x => (x, H x) := fun x h => List.mem_map_of_mem h
  refine ⟨H, σ, X.map fun x => (x, H x), rfl, fun e => hl _, fun _ => rfl, Hp, ⟨mem _ (List.mem_append_left _ List.mem_cons_self), fun e he => ⟨mem _ ?_, fun _ => mem _ ?_⟩,
    fun i s hs => mem _ ?_⟩, ?_⟩
  · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨e, List.mem_range.2 he, by simp⟩))
  · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨e, List.mem_range.2 he, by simp⟩))
  · exact List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i, List.mem_map_of_mem (List.mem_range.2 (by omega))⟩)
  unfold Ver
  simp only [Hp]
  refine ⟨rfl, t, hρ, fun i j h => J.injective (Fin.ext (by rw [hJ, hJ, h])), fun i => ⟨J i, hJ i, ?_, fun e => ?_, ?_⟩⟩
  · have : (J i).1 / 2 ^ ht < N := (Nat.div_le_self _ _).trans_lt (J i).2
    rw [show dgP (H (upP H σ i (J i) ht)) = 0 by cases ht <;> rfl]; simp [σ, this]
  · have : prs d Nb 1 (w 1) e = M e + ∑ j : Fin 18, C (k 0 (e + j)) * F j := by
      rw [hR e]
      refine sum_congr rfl fun c hc => congrArg (· • Nb c) ?_
      have hc := mem_range.1 hc
      refine (hW 1 _ (by have := e.2; show _ < 5 * (d + 1); nlinarith)).trans ?_
      simp only [if_true, mul_comm e.1, Nat.mul_add_div (Nat.succ_pos d), Nat.div_eq_of_lt hc, add_zero, Nat.mod_eq_of_lt e.2,
        Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
    exact (congrArg (eval _) this).trans (by simp [hank, eval_finsetSum, σ, k])
  · exact (congrArg (eval _) eV).trans ((Pub.trueV_eval _ _ _).trans (sum_congr rfl fun r _ => congrArg (· * _) (congrFun ea _).symm))
end AesProofSig
#print axioms AesProofSig.any_table_P
