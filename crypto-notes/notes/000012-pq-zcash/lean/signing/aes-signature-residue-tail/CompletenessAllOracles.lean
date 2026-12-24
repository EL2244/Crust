import TypedPointsForm
open Finset Polynomial
namespace AesProofSig
open AesBytes
open Pub in
lemma Pub.causal {S L P ι X Y G : Type} [Field S] [Fintype S] [Field L] [Fintype L] [Algebra S L] [Fintype P] [DecidableEq P]
    [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X] [Fintype Y] {n κ a m q l : ℕ} (pb : Pub S L P ι X Y n κ a m q) (F) (t)
    (k k' : CoinsR L P X G a m pb.n1 pb.n2 l) : CgR t k k' →
    (1 ≤ t → (pb.msgs k F).1.1.1 = (pb.msgs k' F).1.1.1) ∧ (∀ i : Fin m, 2 + i ≤ t → (pb.msgs k F).1.1.2 i = (pb.msgs k' F).1.1.2 i) ∧
    (2 + m ≤ t → pb.c0 k F = pb.c0 k' F) ∧ (3 + m ≤ t → (pb.msgs k F).1.2 = (pb.msgs k' F).1.2) ∧
    (∀ i : Fin (pb.n1 + 1), 3 + m + i ≤ t → (pb.msgs k F).2.1 i = (pb.msgs k' F).2.1 i) ∧
    (∀ i : Fin pb.n2, 4 + m + pb.n1 + i ≤ t → (pb.msgs k F).2.2 i = (pb.msgs k' F).2.2 i) ∧
    (4 + m + pb.n1 + pb.n2 ≤ t → pb.wt k (pb.msgs k F).1.2 = pb.wt k' (pb.msgs k' F).1.2) := by
    rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h9⟩
    have hc : 2 + m ≤ t → k.c = k'.c := fun _ => funext fun j => h3 j (by omega)
    have hfd : 2 + m ≤ t → pb.fd k = pb.fd k' := fun a => by funext A; rw [fd, fd, hc a, h2 (by omega)]
    have hG : 3 + m ≤ t → pb.Gf k = pb.Gf k' := fun a => by funext A; rw [Gf, Gf, hfd (by omega), h4 a, h1 (by omega)]
    have hε : 3 + m ≤ t → pb.eps k = pb.eps k' := fun a => by funext v A; rw [eps, eps, hG a]
    have hf0 : 3 + m ≤ t → pb.f0 k = pb.f0 k' := fun a => by
      funext ε; rw [f0, f0, pw, pw, hfd (by omega), h4 a, h1 (by omega), hc (by omega), h2 (by omega)]
    have hf1 : 4 + m + pb.n1 ≤ t → pb.f1 k = pb.f1 k' := fun a => by
      funext ε; rw [f1, f1, hf0 (by omega), hG (by omega), h6 a, show k.δ1 = k'.δ1 from funext fun j => h5 j (by omega)]
    refine ⟨fun _ => ?_, fun i _ => ?_, fun _ => ?_, fun _ => ?_, fun i _ => ?_, fun i _ => ?_, fun _ => ?_⟩ <;> try simp only [msgs]
    · simp only [q0, h1 (by omega)]
    · rw [z0, z0, h1 (by omega), h2 (by omega),
        zcM_pre _ _ _ k.c k'.c _ _ _ i fun j hj => h3 j (by have := Fin.lt_def.1 hj; omega)]
    · rw [c0, c0, hfd (by omega)]
    · rw [hε (by omega)]
    · rw [hε (by omega), hf0 (by omega)]
      exact dM_pre _ _ _ _ _ _ _ i fun j hj => h5 j (by have := Fin.lt_def.1 hj; omega)
    · rw [hε (by omega), hf1 (by omega)]
      exact dM_pre _ _ _ _ _ _ _ i fun j hj => h7 j (by have := Fin.lt_def.1 hj; omega)
    · funext u; simp only [wt, hε (by omega), hf1 (by omega), show k.δ2 = k'.δ2 from funext fun j => h7 j (by omega)]
lemma fix_ex {α : Type} [Inhabited α] (G : (ℕ → α) → ℕ → α) (h : ∀ o o' e, (∀ e' < e, o e' = o' e') → G o e = G o' e) : ∃ o, ∀ e, G o e = o e := by
  have A : ∀ t o o', ∀ e < t, G^[t] o e = G^[t] o' e := fun t => by
    induction t with
    | zero => intros; omega
    | succ t ih => intro o o' e he; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact h _ _ _ fun e' _ => ih _ _ _ (by omega)
  refine ⟨fun e => G^[e + 1] default e, fun e => ?_⟩
  simp only []
  rw [Function.iterate_succ_apply' G e]
  refine h _ _ _ fun e' he => ?_
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt he)
  rw [Function.iterate_add_apply G e'.succ n]; exact A _ _ _ _ (by omega)
def ndP (H : PP → OUT) (sid : DG) (c : ℕ → COL) : ℕ → ℕ → DG
  | 0, p => dgP (H (.leaf p sid (c p)))
  | s + 1, p => dgP (H (.node s p sid (ndP H sid c s (2 * p)) (ndP H sid c s (2 * p + 1))))
variable {Y : Type} [Fintype Y] {N l : ℕ} (long : ℕ → Bool)
noncomputable instance : Inhabited K := ⟨0⟩
lemma pt_pre (H) (σ σ' : Rec l) (a : σ.sid = σ'.sid) (b : σ.tops = σ'.tops) (c : σ.x = σ'.x) : ∀ e, (∀ e' ≤ e, σ.ws e' = σ'.ws e') → pt long H σ e = pt long H σ' e
  | 0, h => by simp only [pt, ptOf, stP, a, b, c, h 0 le_rfl]
  | e + 1, h => by
    have := pt_pre H σ σ' a b c e fun _ _ => h _ (by omega)
    rw [pt, pt] at this
    rw [pt, pt, stP, stP, this]; simp only [ptOf, c, h _ le_rfl]
attribute [local irreducible] two' tb rJ rτ rθ cw in
/-- COMPLETENESS for EVERY oracle H and nonces x: the record with the true tree and the honest messages for its own coins exists,
and passes whenever its outputs are good. -/
theorem honest_all (ht hb g1 g : ℕ) (Nb : ℕ → K[X]) (hN : ∀ i, (Nb i).degree = i) (pb : Pub K LL (Fin N) (Fin 4) Unit Y 18 3 2 5 3)
    (hh : Function.Injective pb.hp) (hrd : ∀ j, pb.rd ((Nb (8 + l - 1)).map (algebraMap K LL)) j = if j = fun _ => true then 1 else 0)
    (F : Fin 18 → K[X]) (M : Fin 5 → K[X]) (hF : ∀ r, (F r).natDegree ≤ 8 + l - 1) (hM : ∀ r, (M r).natDegree ≤ 8 + l - 1)
    (rel : (fx23 pb).Rel F) (w0 : List K) (hh2 : 2 ^ ht ∣ N) (H : PP → OUT) (x : ℕ → ℕ) :
    ∃ σ : Rec l, let k := fun e => cw (H (pt long H σ e)); let w := fun e j => (σ.ws e).getD j 0
      let cN : ℕ → COL := fun p => if h : p < N then (fun r => (F r).eval (pb.x ⟨p, h⟩), fun r => (M r).eval (pb.x ⟨p, h⟩)) else 0
      σ.x = x ∧ σ.ws 0 = w0 ∧ (∀ e, (σ.ws (e + 1)).length = lenP (8 + l - 1) (e + 1)) ∧ σ.sid = dgP (H (.sid w0)) ∧
      σ.tops = (List.range (N / 2 ^ ht)).map (ndP H σ.sid cN ht) ∧ (∀ i, σ.col i = cN (rJ l hb (k 18) i)) ∧
      (∀ e, prs (8 + l - 1) Nb 1 (w 1) e = M e + ∑ j : Fin 18, C (k 0 (e + j)) * F j) ∧ vm w = (fx23 pb).msgs (vk k) F ∧
      two' (w 8) 0 = (fx23 pb).c0 (vk k) F ∧ ((fun i : Fin 3 => (two' (w (15 + i)) 0, two' (w (15 + i)) 1)) =
        tr 3 (vρ k) (fun r j => (fx23 pb).wt (vk k) (vm w).1.2 (r, j)) fun r j => pb.sym F (r, j)) ∧
      (∃ c : LL, ∑ j : Fin (8 + l - 1), two' (w 18) j • (Nb j).map (algebraMap K LL) + c • (Nb (8 + l - 1)).map (algebraMap K LL) =
        Pub.trueV F fun r => va pb k w (.inl r)) ∧
      ((∀ e < 19, tb (gb g1 g e) (H (pt long H σ e)) = 0) → (∀ i, vρ k i ≠ 0) → Function.Injective (rJ l hb (k 18)) →
        (∀ i, (rJ l hb (k 18) i).1 < N) → Ver long H σ ht hb g1 g Nb pb) := by
  set d := 8 + l - 1
  choose! bV hbV using basis_ex (fun i => (Nb i).map (algebraMap K LL)) (fun i => by rw [degree_map, hN]) d
  choose! bR hbR using basis_ex Nb hN d
  choose enc henc using two_ex
  choose lst hl0 hW0 using list_ex
  let cN : ℕ → COL := fun p => if h : p < N then (fun r => (F r).eval (pb.x ⟨p, h⟩), fun r => (M r).eval (pb.x ⟨p, h⟩)) else 0
  let sF : (ℕ → ℕ → K) → FrontR LL 2 5 3 2 3 := fun k => (fx23 pb).msgs (vk k) F
  let aF : (ℕ → ℕ → K) → Fin 18 ⊕ Y → Cube 3 → LL := fun k r j => (fx23 pb).wt (vk k) (sF k).1.2 (r, j)
  let gF := fun k => tr 3 (vρ k) (aF k) fun r j => pb.sym F (r, j)
  let pr2 : LL × LL → ℕ → LL := fun x i => if i = 0 then x.1 else x.2
  let gK : (ℕ → ℕ → K) → ℕ → ℕ → LL := fun k e => [0, 0, fun i => (sF k).1.1.1 ⟨i % 3, by omega⟩, pr2 ((sF k).1.1.2 0), pr2 ((sF k).1.1.2 1), pr2 ((sF k).1.1.2 2),
    pr2 ((sF k).1.1.2 3), pr2 ((sF k).1.1.2 4), fun _ => (fx23 pb).c0 (vk k) F,
    fun i => [(sF k).1.2 ![false, false], (sF k).1.2 ![true, false], (sF k).1.2 ![false, true], (sF k).1.2 ![true, true]].getD i ((sF k).2.1 0),
    fun _ => (sF k).2.1 1, fun _ => (sF k).2.1 2, fun _ => (sF k).2.2 0, fun _ => (sF k).2.2 1, fun _ => (sF k).2.2 2, pr2 (gF k 0), pr2 (gF k 1), pr2 (gF k 2), bV (Pub.trueV F fun r => mle (vρ k) (aF k (.inl r)))].getD e 0
  let WK := fun (k : ℕ → ℕ → K) e => lst (lenP d e) (if e = 1 then fun i => bR (M ⟨i / (d + 1) % 5, by omega⟩ +
    ∑ j : Fin 18, C (k 0 (i / (d + 1) % 5 + j)) * F j) (i % (d + 1)) else enc (gK k e))
  let sid := dgP (H (.sid w0))
  let σK : (ℕ → ℕ → K) → Rec l := fun k => ⟨sid, (List.range (N / 2 ^ ht)).map (ndP H sid cN ht), fun e => if e = 0 then w0 else WK k e, x,
    fun i => cN (rJ l hb (k 18) i), fun i s => ndP H sid cN s
      (if (rJ l hb (k 18) i).1 / 2 ^ s % 2 = 0 then (rJ l hb (k 18) i).1 / 2 ^ s + 1 else (rJ l hb (k 18) i).1 / 2 ^ s - 1)⟩
  have cau : ∀ k k' t, (∀ e ≤ t, k e = k' e) → gK k (t + 1) = gK k' (t + 1) := fun k k' t h => by
    obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := (fx23 pb).causal F t (vk k) (vk k') ⟨rfl, fun a => congrArg rτ (h 1 a), fun a => congrArg (two' · 0) (h 2 a),
      fun i a => congrArg (two' · 0) (h _ a), fun a => congrArg (two' · 0) (h 8 a), fun i a => congrArg (two' · 0) (h _ a),
      fun a => congrArg rθ (h 11 a), fun i a => congrArg (two' · 0) (h _ a), fun _ => rfl⟩
    have ca : 14 ≤ t → aF k = aF k' := fun a => funext fun r => funext fun j => congrFun (c7 a) _
    have cg : ∀ i : Fin 3, 14 + i ≤ t → gF k i = gF k' i := fun i a => by
      simp only [gF, ca (by omega)]
      exact tr_pre _ _ _ _ _ i fun j hj => congrArg (two' · 0) (h _ (by have := Fin.lt_def.1 hj; omega))
    by_cases b : 18 ≤ t
    · simp only [gK]; rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    have b' : t < 18 := by omega
    interval_cases t <;> simp only [gK, List.getD_cons_succ, List.getD_cons_zero]
    · simp only [sF, c1 le_rfl]
    iterate 5 exact congrArg pr2 (c2 _ le_rfl)
    · rw [c3 le_rfl]
    · simp only [sF, c4 le_rfl]; exact funext fun i => congrArg _ (c5 (0 : Fin 3) le_rfl)
    iterate 2 exact funext fun _ => c5 _ le_rfl
    iterate 3 exact funext fun _ => c6 _ le_rfl
    iterate 3 exact congrArg pr2 (cg _ le_rfl)
    · rw [ca (by omega), show vρ k = vρ k' from funext fun i => congrArg (two' · 0) (h _ (by omega))]
  obtain ⟨k, hk⟩ := fix_ex (fun k e => cw (H (pt long H (σK k) e))) fun k k' e h =>
    congrArg (fun y => cw (H y)) (pt_pre long H (σK k) (σK k') rfl rfl rfl e fun e' he => by
      rcases e' with _ | e'
      · simp only [σK, if_true]
      · show WK k (e' + 1) = WK k' (e' + 1)
        unfold WK
        rw [cau k k' e' fun _ _ => h _ (by omega), h 0 (by omega)])
  let s := sF k
  let a := aF k
  let gm := gF k
  let gL := gK k
  let σ := σK k
  let cV := bV (Pub.trueV F fun r => mle (vρ k) (a (.inl r)))
  have hV : _ = ∑ i ∈ range (d + 1), cV i • _ := hbV (Pub.trueV F fun r => mle (vρ k) (a (.inl r))) (natDegree_sum_le_of_forall_le _ _ fun w _ =>
    (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (hF w)))
  have hR := fun e : Fin 5 => hbR (M e + ∑ j : Fin 18, C (k 0 (e + j)) * F j)
    ((natDegree_add_le _ _).trans (max_le (hM e) (natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_le _ _).trans (hF j))))
  have tw : ∀ e i, 2 ≤ e → 2 * i + 1 < lenP d e → two' (fun j => (σ.ws e).getD j 0) i = gL e i := fun e i h1 h2 => by
    rw [← henc (gL e)]; unfold two'
    simp only [σ, σK, WK, gL, if_neg (show e ≠ 0 by omega), hW0 _ _ _ h2, hW0 (lenP d e) _ (2 * i) (by omega), if_neg (show e ≠ 1 by omega)]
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
    have := (fx23 pb).star (vk k) F hh (by simp) rel 0
    rw [add_zero, add_zero, Fintype.sum_prod_type] at this
    rw [vy, m1, m2, show two' (w 8) 0 = (fx23 pb).c0 (vk k) F from tw 8 0 (by omega) (by simp [lenP])]
    exact (congrArg (last 3 (vρ k) · gm) this.symm).trans (last_tr 3 (vρ k) a _)
  have e18 : ∀ j : Fin d, two' (w 18) j = cV j := fun j =>
    tw 18 j (by omega) (by simp only [lenP, List.getD_cons_succ, List.getD_cons_zero]; omega)
  have eV : (∀ i, vρ k i ≠ 0) → vV pb d Nb (va pb k w) (vρ k) (vy pb k w) (fun j => two' (w 18) j) = Pub.trueV F fun r => mle (vρ k) (a (.inl r)) := fun hρ => by
    have c := pb.trueV_claim F (fun r => mle (vρ k) (a r)) (vρ k)
    rw [hV, sum_range_succ, Finset.sum_range] at c ⊢
    have e : ∀ j : Fin d, two' (w 18) j = cV j := fun j =>
      tw 18 j (by omega) (by simp only [lenP, List.getD_cons_succ, List.getD_cons_zero]; omega)
    simp only [rd_lin, hrd, mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true] at c
    simp only [vV, e, ea, ey, ← c, add_sub_cancel_left]
    rw [mul_div_cancel_left₀ _ (eqv_top _ hρ)]
  have eR : ∀ e, prs d Nb 1 (w 1) e = M e + ∑ j : Fin 18, C (k 0 (e + j)) * F j := fun e => by
      rw [hR e]
      refine sum_congr rfl fun c hc => congrArg (· • Nb c) ?_
      have hc := mem_range.1 hc
      refine (hW0 _ _ _ (by have := e.2; show _ < 5 * (d + 1); nlinarith)).trans ?_
      simp only [if_true, mul_comm e.1, Nat.mul_add_div (Nat.succ_pos d), Nat.div_eq_of_lt hc, add_zero, Nat.mod_eq_of_lt e.2,
        Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  have fin : ∑ j : Fin d, two' (w 18) j • (Nb j).map (algebraMap K LL) + cV d • (Nb d).map (algebraMap K LL) =
      Pub.trueV F fun r => va pb k w (.inl r) := by
    simp only [ea, e18]; rw [hV, sum_range_succ, Finset.sum_range]
  have hk' : (fun e => cw (H (pt long H σ e))) = k := funext hk
  refine ⟨σ, ?_⟩
  unfold Ver
  rw [hk']
  refine ⟨rfl, rfl, fun e => hl0 _ _, rfl, rfl, fun _ => rfl, eR, m1, tw 8 0 (by omega) (by simp [lenP]), ?_, ⟨cV d, fin⟩,
    fun t hρ hi hJ => ⟨rfl, t, hρ, hi, fun i => ⟨⟨_, hJ i⟩, rfl, ?_, fun e => ?_, ?_⟩⟩⟩
  · exact m2.trans (by rw [show vm _ = s from m1])
  · have up : ∀ s, dgP (H (upP H σ i (rJ l hb (k 18) i) s)) = ndP H sid cN s ((rJ l hb (k 18) i).1 / 2 ^ s) := fun s => by
      induction s with
      | zero => simp only [pow_zero, Nat.div_one, upP, ndP, σ, σK]
      | succ s ih =>
        rw [upP, ih, ndP, pow_succ, ← Nat.div_div_eq_div_mul]
        simp only [σ, σK]
        generalize (rJ l hb (k 18) i).1 / 2 ^ s = y
        split_ifs with c
        · rw [show 2 * (y / 2) = y by omega]
        · rw [show 2 * (y / 2) + 1 = y by omega, show 2 * (y / 2) = y - 1 by omega]
    have : (rJ l hb (k 18) i).1 / 2 ^ ht < N / 2 ^ ht := Nat.div_lt_div_of_lt_of_dvd hh2 (hJ i)
    rw [up]; simp only [σ, σK, List.getElem?_map, List.getElem?_range this, Option.map_some]
  · exact (congrArg (eval _) (eR e)).trans (by simp [hank, eval_finsetSum, σ, σK, cN, hJ i])
  · refine (congrArg (eval _) (eV hρ)).trans ((Pub.trueV_eval _ _ _).trans (sum_congr rfl fun r _ => ?_))
    simp only [σ, σK, cN, dif_pos (hJ i)]; exact congrArg (· * _) (congrFun ea (.inl r)).symm
end AesProofSig
#print axioms AesProofSig.honest_all
