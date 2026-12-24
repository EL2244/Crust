import NextBlock.Proofs.EncoderFolds
/-! The last level fits. -/
open Finset Module Polynomial BlockRowFolds
open scoped Classical NNReal
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace ByteValidator.SealLevels
open XP PP _root_.Seal
attribute [local irreducible] trB binv dotAt Xt horner in
theorem lhs_eq {w lm H np} {p g g' : V} (s : p.size = 4 * np + 2 * 2 ^ lm + w + 1) (a : g.size + 1 = 2 ^ lm * H) (b : g'.size = g.size) {q u} (x : passA w lm H (p ++ g) q u) :
    lhsA w lm H (p ++ g') q (tab w (word w u)) = (nv (2 ^ lm * H - 1) fun i => (p ++ g)[4 * np + 2 * 2 ^ lm + w + 1 + i]!).eval (om q) := by
  have e : ∀ i < p.size, (p ++ g')[i]! = (p ++ g)[i]! := fun i l => by rw [app_l _ l, app_l _ l]
  have n : ∀ g : V, g.size + 1 = 2 ^ lm * H → ((p ++ g).size - (2 * 2 ^ lm + w + 2 ^ lm * H)) / 4 = np := fun g l => by rw [Array.size_append]; omega
  have d : ∀ o n (X : V), o + n ≤ p.size → dotAt (p ++ g') o X 0 n = dotAt (p ++ g) o X 0 n := fun o n X l => by
    rw [dotAt_eq, dotAt_eq]; exact sum_congr rfl fun i m => by rw [e _ (by have := mem_range.1 m; omega)]
  have y := beq_iff_eq.1 (Bool.and_eq_true_iff.1 x).2
  simp only [n g a] at y
  rw [← dot_Xt _ _ _ _ _ ((Nat.sub_le _ _).trans (le_lg _)), ← y]
  simp only [lhsA, n g' (by omega), binvBatch_eq, sum_eq]
  rw [d (4 * np) _ _ (by omega), d (4 * np + 2 * 2 ^ lm) _ _ (by omega), d (4 * np + 2 ^ lm) _ _ (by omega), e (4 * np + 2 * 2 ^ lm + w) (by omega),
    show ∀ y, tab (np + 1) (fun i => if i < np then om q + (p ++ g')[i]! else y) = tab (np + 1) fun i => if i < np then om q + (p ++ g)[i]! else y from
    fun y => tab_congr fun i l => by rw [e i (by omega)]]
  exact congrArg (fun z => trB (z + _)) (sum_congr rfl fun i m => by have := mem_range.1 m; rw [e (3 * np + i) (by omega), e (np + i) (by omega), e (2 * np + i) (by omega)])
attribute [local irreducible] passA Tr.at lhsA ifft fft treeP colW in
theorem last_fits {v : Lv} (h : Fine v) (s : Small v) (s' : v.gg ≤ 24 ∧ v.np + 2 ^ v.lm < 1022 ∧ v.k ≤ 8192 ∧ v.t ≤ 20) :
    RunsF v (lg v.w) (fun j cl => ((toX v).last j cl).bind fun a => .pure [(toX v).tree 0 a]) (lastP (toX v)) 7000 := by
  intro Us cl cp T m σ Z hZ ⟨sT, zT⟩ hcl hσ
  refine Fz.fin _ ?_
  have n0 : 0 < v.n := Nat.zero_lt_of_lt h.n.1
  have k2 := h.k
  have mu := Nat.two_pow_pos v.lm
  have w6 : lg v.w ≤ 6 := lg_le' h.w.2
  obtain ⟨kn, k4⟩ : ∃ n, v.k = 4 * (n + 1) := by
    obtain ⟨n, e⟩ : 2 ^ 2 ∣ v.k := (pow_dvd_pow 2 h.lm).mul_right _
    exact ⟨n - 1, by omega⟩
  obtain ⟨g1, g2'⟩ := s
  obtain ⟨t4, ht⟩ : Tb.Ok _ ∧ HonT v (2 ^ lg v.w) T _ := treeP_ok h (B := 2 ^ lg (toX v).w) (le_lg _) (Us.length + 1) sT
  have t1 : (treeP (toX v) (2 ^ lg (toX v).w) (Us.length + 1) T).l = Us.length + 1 := by unfold treeP; rfl
  refine Fz.le (n := 32 + (16 + (v.np + (m + (18 * lg v.w + (18 * v.lm + (v.H + (16 + (2 ^ v.lm + (16 + (v.k / 4 + (16 + (116 * v.t + 0))))))))))))) ?_ (by omega)
  refine .root t1 hσ t4 (.round ⟨g1.1, g2'.1, (by omega : v.np ≤ 2 * v.np)⟩ fun co (s1 : _ = 2 * v.np) off => .send (tab_size _ _) (.bind (hcl _) le_rfl ?_))
  generalize treeP _ _ _ _ = t at *
  rintro a W σ ⟨c1, c2, c3⟩ hσ
  refine .bind (ft_sums v.k _ c1 sT c2).fa hσ ?_
  rintro ⟨_, _⟩ ⟨ys, W1, T1⟩ σ ⟨⟨rfl, -⟩, ⟨a1, a2⟩, rfl, a3⟩ hσ
  refine .bind (ft_sums v.H v.lm a1 a2 rfl).fa hσ ?_
  rintro ⟨y, _⟩ ⟨_, W2, g⟩ σ ⟨-, ⟨-, b2⟩, rfl, b3⟩ -
  refine .send b2 (.test (beq_iff_eq.2 ((c3 ..).trans ((ev_fold ..).trans (sum_congr rfl fun j l => congrArg (· * _)
    ((fo_congr (mem_range.1 l) fun i u => (a3 i u).1.symm).trans (b3 j (mem_range.1 l)).1.symm))))) (.round ⟨g1.2.1, by decide⟩ fun z s3 oz => ?_))
  have zz := toZ_off oz le_rfl one_pos
  refine .send (by unfold colW; exact tab_size _ _) (.test (beq_iff_eq.2 ?_) (.round ⟨s'.1, s'.2.1, Nat.zero_le _⟩ fun ga (s4 : _ = v.np + 2 ^ v.lm) _ => ?_))
  · refine (dot_eq ..).trans (Eq.trans ?_ ((dot_Xt' ..).trans ((congrArg _ (nv_congr fun j l => (b3 j l).2)).trans (fo_eval ..))).symm)
    exact sum_congr rfl fun u l => congrArg₂ _ (eqt_N _ (mem_range.1 l)) (colW_get _ _ _ _ (mem_range.1 l))
  dsimp only [toX, XL.N, XL.k]
  generalize evl : tab v.np _ = vl
  generalize evp : colW _ _ _ T1 _ = vp
  have s2 : vl.size = v.np := evl ▸ tab_size _ _
  obtain ⟨G, dG, k⟩ := BlockRowProofs.last_complete (lastL v h) (by decide : 2 ≤ 4) (fun i => ∑ j ∈ range v.H, C (x4.repr T[2 ^ lg v.w * (2 ^ v.lm * j + Nat.ofBits i.2) + i.1.1]! i.1.2) * XB j)
    (fun _ => nov_deg _ _) (fun i => (toZ co[i.1]!, co[v.np + i]!)) (fun r => eqN (ys.toArray[·]!) (lg v.w) r) (toZ z[0]!) (fun i => ga[i.1]!, novE _ fun i => ga[v.np + i]!)
  obtain ⟨U, tw, k⟩ : ∃ U : B32 → Fin v.w → F, (∀ q (r : Fin v.w), word v.w (t.tr.at q) r = U (omB q) r) ∧ ∀ x, (lastL v h).Pass U (fun i => (toZ co[i.1]!, co[v.np + i]!))
      (fun p => vl[p.1]!) (fun r => eqN (ys.toArray[·]!) (lg v.w) r) (toZ z[0]!) (fun u => vp[Nat.ofBits u]!) (fun i => ga[i.1]!, novE _ fun i => ga[v.np + i]!) G x := by
    refine ⟨_, fun q r => ?_, fun x => (congrArg₂ (fun a b => Last.Pass _ _ _ a _ _ b _ G x) (funext fun p : Fin v.np => ?_) (funext fun u : Cube v.lm => ?_)).mp (k x)⟩
    · exact (ht.2 q r r.2).trans (row_eq v.lm v.H (fun I => T[2 ^ lg v.w * I + r]!) _).symm
    · rw [← evl, tab_get _ p.2, horner_eq, sum_range]
      exact sum_congr rfl fun r _ => congrArg _ ((row_eq v.lm v.H (fun I => T[2 ^ lg v.w * I + r]!) _).trans ((congrArg (eval · _) (toZ_off off p.1.zero_le p.2)).trans (colW_get _ _ _ _ r.2).symm))
    · have l := Nat.ofBits_lt_two_pow u
      rw [← evp]
      refine Eq.trans ?_ (colW_get _ _ _ _ l).symm
      rw [rowE, nv_congr fun j m => (a3 _ (lt_mul m l)).2.trans (fo_rows (le_lg _) zT _ _), zz]
      refine (sum_congr rfl fun (r : Fin v.w) _ => congrArg (eqN (ys.toArray[·]!) (lg v.w) r * ·) (part_ev v.H (fun j => T[2 ^ lg v.w * (2 ^ v.lm * j + Nat.ofBits u) + r]!) z[0]!)).trans ?_
      simp only [eval_nv, sum_mul, mul_sum, mul_assoc, sum_range (n := v.w)]; exact sum_comm
  have dG : G.degree < (4 * kn + 3 : ℕ) := dG.trans_eq (congrArg Nat.cast (by omega : v.k - 1 = _))
  obtain ⟨⟨s, l2⟩, l3⟩ := pack_g G dG
  rw [show 4 * kn + 3 = v.k - 1 by omega] at l3
  generalize egl : List.map _ (List.range (kn + 1)) = gl at l2 l3
  generalize egw : gl.toArray = gw at l3
  have g2 : ∀ x : Fin (2 ^ v.lm) → F, (∀ i, x i = ga[v.np + i]!) → PolyMultLevels.poly (novE _ x) = nv (2 ^ v.lm) fun i => ga[v.np + i]! := fun x e =>
    (poly_novE _).trans (nv_congr fun i l => (ofFn_get _ l).trans (e _))
  generalize ep : co ++ vl ++ ga ++ _ ++ _ ++ z = p
  obtain ⟨A, ea⟩ : ∃ A, p ++ tab (2 ^ v.lm * v.H - 1) (fun i => span TF 32 (gw[i / 4]!.toNat >>> (32 * (i % 4)))) = A := ⟨_, rfl⟩
  have ea' := ea
  rw [← ep] at ea
  have h9 : nv (v.k - 1) (fun i => A[4 * v.np + 2 * 2 ^ v.lm + v.w + 1 + i]!) = (∑ i ∈ range (v.k - 1), C (s32 (gw[i / 4]!.toNat >>> (32 * (i % 4)))) * XB i).map (algebraMap B32 F) :=
    (by
      rw [Polynomial.map_sum]
      refine sum_congr rfl fun i l => ?_
      beta_reduce
      rw [← ea, app_r _ i (by simp only [Array.size_append, tab_size]; omega), tab_get (n := 2 ^ v.lm * v.H - 1) _ (mem_range.1 l), Polynomial.map_mul, map_C, map_B]; rfl)
  have P : ∀ q, passA v.w v.lm v.H A q (t.tr.at q) ↔ _ := fun q => pass_iff (h := h) (a := A) (q := q) (vl := fun p => vl[p.1]!)
    (s := fun i => (toZ co[i.1]!, co[v.np + i]!)) (ρ := fun r => eqN (ys.toArray[·]!) (lg v.w) r) (ζ := toZ z[0]!) (v' := fun u => vp[Nat.ofBits u]!)
    (γ := (fun i => ga[i.1]!, novE _ fun i => ga[v.np + i]!)) (U := U)
    (g := ∑ i ∈ range (v.k - 1), C (s32 (gw[i / 4]!.toNat >>> (32 * (i % 4)))) * XB i) (by rw [← ea]; simp [Lv.k] at k2 ⊢; omega)
    (fun i => by
      rw [← ea, toZ_off off i.1.zero_le i.2]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> iterate 4 rw [app_l _ (by simp only [Array.size_append, tab_size]; omega)]
      exacts [by rw [app_l _ (by simp only [Array.size_append, tab_size]; omega), app_l _ (by omega)], by rw [app_l _ (by simp only [Array.size_append, tab_size]; omega), app_l _ (by omega)],
        by rw [app_l _ (by simp only [Array.size_append, tab_size]; omega), app_r _ i (by omega)], app_r _ i (by simp only [Array.size_append, tab_size]; omega)])
    ((nv_congr fun i l => by
      rw [← ea]; iterate 4 rw [app_l _ (by simp only [Array.size_append, tab_size]; omega)]
      exact app_r _ _ (by simp only [Array.size_append, tab_size]; omega)).trans (g2 _ fun _ => rfl).symm)
    (by
      rw [g2 _ fun _ => rfl, zz, ← rem_eq]
      refine nv_congr fun i l => ?_
      rw [← ea]; iterate 3 rw [app_l _ (by simp only [Array.size_append, tab_size]; omega)]
      rw [app_r _ i (by simp only [Array.size_append, tab_size]; omega), tab_get _ l])
    (fun r => by
      rw [← ea, app_l _ (by simp only [Array.size_append, tab_size]; omega), app_l _ (by simp only [Array.size_append, tab_size]; omega), app_r _ r (by simp only [Array.size_append, tab_size]; omega), tab_get _ r.2, eqt_N _ (lt_lg r.2)])
    (by rw [← ea, zz, app_l _ (by simp only [Array.size_append, tab_size]; omega), app_r _ 0 (by simp only [Array.size_append, tab_size]; omega)])
    h9     fun r => (tw q r).symm
  have ps := fun q => (P q).2 (l3 ▸ k (omB q))
  have m13 : lg v.k ≤ 13 := lg_le' s'.2.2.1
  have km := le_lg v.k
  have l1 : gl.length = v.k / 4 := by rw [← egl]; simp; omega
  refine .sendS gl l1 (Eq.trans (congrArg (· ++ _) ?_) l2) (.round ⟨g1.2.2, (by omega : (v.t + 1) / 2 < 1022), Nat.zero_le _⟩ fun qw _ _ => ?_)
  · have ls := congrArg List.length l2
    rw [show 2 ^ v.lm * v.H = v.k from rfl, show v.k / 4 = kn + 1 by omega, List.map_congr_left (l := .range (kn + 1)) fun j l => congrArg PP.tfi (ifft_G (j := j) (G := G) (m13.trans (by decide))
      (dG.trans_le (Nat.cast_le.2 (by omega : _ ≤ 2 ^ lg v.k))) (fun q u => ?_) (by have := List.mem_range.1 l; omega : _ ≤ 2 ^ lg v.k)), egl, ← l2, List.take_left' (by
        simp [List.length_flatMap, l1] at ls; omega)]
    rw [cut, tab_congr (g := word v.w (t.tr.at q)) fun r l => (fft_pad sT km ((Nat.mul_one _).trans_le (Nat.pow_le_pow_right two_pos (by omega))) u (lt_lg l)).trans (by
      rw [Nat.mul_zero, Nat.zero_add]; exact (ht.2 q r l).symm), lhs_eq (np := v.np) (g' := tab (v.k - 1) fun _ => 0) (by rw [← ep]; simp; omega) (by simp [Lv.k] at k2 ⊢; omega) (by simp [Lv.k]) (ea' ▸ ps q), ea']
    exact (congrArg _ (h9.trans (congrArg _ l3.symm))).trans (eval_map_apply (p := G) (algebraMap B32 F) (omB q))
  have lt : ∀ q ∈ pts qw 0 v.t v.n, q < v.n := List.forall_mem_map.2 fun _ _ => Nat.mod_lt _ n0
  rw [show 116 * v.t = 116 * (pts qw 0 v.t v.n).length by rw [pts_len]]
  refine Fz.cols (t := t) (by simp) ⟨t1, ht.1.2, ht.1.1, lt⟩ (.test ?_ (.pure (hZ t [] _ [] ht rfl)))
  refine List.all_eq_true.2 fun u m' => ?_
  obtain ⟨q, m, rfl⟩ := List.mem_map.1 (List.map_prod_left_eq_zip ▸ m' : u ∈ (pts qw 0 v.t v.n).map fun q => (q, t.tr.at q))
  rw [egw, ea']; exact ps q
end ByteValidator.SealLevels
