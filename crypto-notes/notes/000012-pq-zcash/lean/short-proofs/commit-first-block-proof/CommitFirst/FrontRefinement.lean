import CommitFirst.FrontRefinementLemmas
/-! The executable front follows the tree of the soundness proof. -/
set_option autoImplicit false
set_option linter.deprecated false
namespace CommitFirst.ByteVerifier
open TerminalVerifier (F)
open SampledLists SampledLists.Pt SampledLists.MaskedFront SampledLists.FlatSoundness Finset CompiledCircuits LayoutChecks
/-- **the front, on bytes.** -/
theorem front_fol (s : Sh) (b : ByteArray) (B : DB) (lk) (hN : s.NI = B.d.NI) (hg : 3 ≤ s.gg) (x : ℕ → TowerField.K) :
    Fol (1 / 2 ^ (125 + s.gg)) s.fr 2 ((ax B.d.NI s.CBn).fr b s.Cn lk x).run fun τ o => (∀ i < 4, x i = (τ.1.M[0]!)[i]!.toBitVec) →
      let y := front2 s b B τ.1 lk
      o.v = y.v ∧ (∀ i, o.Ap i = y.Ap[i.1]!) ∧ (∀ z, o.ee z = y.ee[z.1]!) ∧ (∀ i, o.xc i = τ.1.c (s.iC + i) 0) ∧
        (frontOk s τ.1 = true → o.ok) := by
  have g2 := gb_ok s hg 2; have g4 := gb_ok s hg 4; have g10 := gb_ok s hg 10
  rw [Nat.cast_ofNat] at g2 g4 g10
  let r2 : Rs := { w := 4, g := s.gb 2 }
  rw [show s.fr = ([{ w := 2 * s.pE, g := s.gb 10, lag := 4 }] ++ .replicate ((B.d.NI + 9) / 8) { w := 0, g := s.gb 10 }) ++ ({ w := 4, g := s.gb 4 } ::
    (.replicate B.d.NI r2 ++ (.replicate 12 r2 ++ ({ w := 6, g := s.gb 4 } :: (.replicate 8 r2 ++ (.replicate s.CBn r2 ++ [])))))) by
    simp only [Sh.fr, List.replicate_add, List.append_assoc, List.append_nil, hN, r2, List.cons_append, List.nil_append]]
  refine .bind (Fol.draws _ (_ ++ _) 2 ?_ ?_) fun c => ?_
  · simp; rfl
  · simp only [List.mem_append, List.mem_singleton, List.mem_replicate]
    rintro r (rfl | ⟨-, rfl⟩) <;> exact g10
  rw [show 2 + List.length _ = s.iN by simp [Sh.iN, hN]; omega]
  refine Fol.round (M := Fin 2 → F) (fun m _ j => el m j.1) (· ⟨0, Nat.succ_pos _⟩) (.one _) g4 fun m1 _ η => ?_
  rw [Fr.lay]
  refine .bind (Fol.er (r := r2) g2 _ _ _) fun o1 => .bind (Fol.hr (r := r2) g2 _ _ _) fun o2 => ?_
  refine Fol.round (M := Fin 3 → F) (fun m _ j => el m j.1) (fun x => ((fun j => x ⟨j, by omega⟩, x ⟨3, by omega⟩), fun j => x ⟨5 + j, by omega⟩, x ⟨4, by omega⟩))
    ((Bal.res (Fin.castLE_injective (show 7 ≤ 8 + 0 by omega))).comp (g := fun y : Fin 7 → F => (((fun j => y ⟨j, by omega⟩, y 3),
      fun j => y ⟨5 + j, by omega⟩, y 4) : Co F 3 2)) (.bij ((Fintype.bijective_iff_surjective_and_card _).2 ⟨fun c =>
        ⟨![c.1.1 0, c.1.1 1, c.1.1 2, c.1.2, c.2.2, c.2.1 0, c.2.1 1], Prod.ext (Prod.ext (funext fun j => by fin_cases j <;> rfl) rfl)
          (Prod.ext (funext fun j => by fin_cases j <;> rfl) rfl)⟩, by simp; ring⟩))) g4 fun m2 _ y => ?_
  rw [Fr.step3]
  refine .bind (Fol.hr (r := r2) g2 _ _ _) fun o3 => .bind (Fol.hr (r := r2) g2 _ _ _) fun o4 => .ret ?_
  simp only [List.length_replicate]
  rw [show s.iN + 1 + B.d.NI + 12 + 1 + 8 = s.iC by rw [← hN]; rfl, show s.iN + 1 + B.d.NI + 12 + 1 = s.iU by rw [← hN]; rfl,
    show s.iN + 1 + B.d.NI + 12 = s.iT by rw [← hN]; rfl, show s.iN + 1 + B.d.NI = s.iH by rw [← hN]; rfl, show s.iN + 1 = s.iE from rfl]
  rintro ⟨t, nm⟩ h4 h3 hT h2 h1 hη hc hx
  dsimp only at h1 h2 h3 h4 hc hx
  have cc : ∀ i, c (((ax B.d.NI s.CBn).fr b s.Cn lk x).nm i).1 (((ax B.d.NI s.CBn).fr b s.Cn lk x).nm i).2 = c0 t (nmN i) := fun i => hc _ _
  have eη : η ⟨0, by omega⟩ = t.c s.iN 0 := (hη.c 0 _).symm
  have ey : ∀ j h, y ⟨j, h⟩ = t.c s.iT j := fun j h => (hT.c j h).symm
  obtain rfl : t.M[s.iN]! = m1 := hη.1
  obtain rfl : t.M[s.iT]! = m2 := hT.1
  simp only [cc, eη, ey] at h1 h3 h4 ⊢
  generalize hw : Fr.wg ((ax B.d.NI s.CBn).fr b s.Cn lk x) _ _ o1.1 o2.1 _ _ = w at h3 h4 ⊢
  let a := ax B.d.NI s.CBn
  have p1 : ∀ u i, a.pos u i < 12288 ∧ a.pos u i / 4096 = i ∧ a.pos u i % 4096 = a.nH u := fun u i => by
    have : (a.nH u : ℕ) < 4096 := (a.nH u).2
    unfold Ax.pos; omega
  have thm : mem THa (pw th) = (th ^ ·) := (mem_tab _ _).trans (pw_eq _)
  have e0 : atN a.nI (MaskedFront.ten eqw o1.1) = gt (eqA s t) := by
    rw [eqA, hN]; exact lo_ten eqw o1.1 _ _ fun i => ⟨(CharTwo.sub_eq_add _ _).trans (by rw [h1.1]), h1.1 i⟩
  have eU : ∀ u i, (a.fr b s.Cn lk x).U (fun i => c0 t (nmN i)) (t.c s.iN 0) u i = (UA2 s t)[a.pos u i]! := fun u i => by
    have := lo_ten tw (fun j : Fin 8 => c0 t (B.d.NI + j.1)) (fun _ => 1) (fun j => c0 t (B.d.NI + j)) fun _ => ⟨rfl, rfl⟩
    refine Eq.trans ?_ (tab_get _ (p1 u i).1).symm
    rw [thm, pw_eq, hN, ← this]; rfl
  have e1 : a.atP w.wa = gt (waA s t) := by
    rw [← hw, waA]; refine atP_tab a fun u i => ?_
    rw [(p1 u i).2.1, (p1 u i).2.2, ← gt_N a.nH (hx_eq h2.1) u]; rfl
  have e2 : a.atP w.wb = gt (wbA s t (UA2 s t)) := by
    rw [← hw, wbA]; refine atP_tab a fun u i => ?_
    rw [(p1 u i).2.1, (p1 u i).2.2, ← eU, ← gt_N a.nH (hy_eq h2.1) u]; rfl
  have e3 : a.atP w.wc = gt (wcA s b B (UA2 s t) (eqA s t)) := by
    rw [← hw, wcA]; refine atP_tab a fun u i => ?_
    rw [← eU, tab_get _ (by have := (p1 u i).1; omega), sum_eq, hN, ← sumN a.nI]
    refine congrArg₂ (· * ·) rfl (sum_congr rfl fun I _ => ?_)
    rw [gt_N _ e0 I]
    show _ * mu b B _ _ = _
    unfold mu; split <;> simp [*]
  have f0 := lo_ten tw (fun j : Fin 2 => t.c s.iT (5 + j)) (fun _ => 1) (fun i => t.c s.iT (5 + i)) fun _ => ⟨rfl, rfl⟩
  have e4 : atN a.nF w.wf = gt (fmA s t) := funext fun i => by
    rw [gt_eq, fmA, tab_size, atN]
    split_ifs with c d d
    · rw [tab_get _ d, ← hw]; exact congrArg₂ (· * ·) rfl ((gt_N a.nF f0 _).trans (by rw [Equiv.apply_symm_apply]))
    all_goals first | omega | rfl
  have e5 : a.eq w = gt (eqA s t) := by rw [← hw]; exact e0
  have eW : a.W b w = wN b B (pullA b B (gt (waA s t)) (gt (wbA s t (UA2 s t))) (gt (wcA s b B (UA2 s t) (eqA s t)))) (mem THa (pw th)) := by
    rw [Ax.W, e1, e2, e3, thm]; rfl
  have e6 : w.η = t.c s.iN 0 := by rw [← hw]; rfl
  have x3 : atN a.nU _ = _ := hx_eq h3.1
  have y3 : atN a.nU _ = _ := hy_eq h3.1
  have y4 : atN a.nC _ = _ := hy_eq h4.1
  refine ⟨?_, fun i => ?_, fun z => ?_, h4.1, fun k => ?_⟩
  · show o4.2 = _
    rw [h4.2, h3.2, h2.2, h1.2, a.kc_exe, CharTwo.sub_eq_add, CharTwo.sub_eq_add]
    simp only [front2, mem_tab]
    rw [x3, y3, e5, eW, ioF_eq]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) rfl) rfl) rfl
    · simp only [v0, sum_eq, Finset.sum_range (n := 3), hN, Finset.sum_range (n := B.d.NI)]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ rfl) rfl) rfl) ?_
      · show (Polynomial.X ^ 3 + Polynomial.X + 1 : Polynomial F).eval _ * ∑ j : Fin 2, _ = _
        rw [Fin.sum_univ_two]
        exact congrArg₂ (· * ·) (by simp [pow_succ]) (congrArg₂ (· + ·) (one_mul _) (congrArg₂ (· * ·) (pow_one _) rfl))
      · refine Eq.trans (sum_congr rfl fun i _ => ?_) (sumN a.nF _)
        rw [← gt_N _ e4, ← hw, ioF_eq, ← hx _ (a.nF i).2]; rfl
    · show gOne _ (a.Gs b w) = _
      rw [Ax.Gs, e1, e2, e3, e4, e5, e6, eW]; rfl
  · show (a.fr b s.Cn lk x).Ap _ _ _ i = _
    rw [a.Ap_exe, x3, y4, Ax.Ts, Ax.Gs, e1, e2, e3, e4, e5, e6, eW]
    simp only [front2, ioF_eq]
    exact Array.getElem!_eq_getD.symm
  · show (a.fr b s.Cn lk x).ee _ _ z = _
    rw [a.ee_exe, y3, eW]
    exact (tab_get _ z.2).symm
  · simp only [frontOk, Bool.and_eq_true] at k
    exact ⟨nz_ok h2.1 k.1.1, nz_ok h3.1 k.1.2, nz_ok h4.1 k.2⟩
theorem fr_rounds (s : Sh) : (s.rounds.drop 2).take (s.iF - 2) = s.fr := by
  have : s.iF - 2 = s.fr.length := by simp [Sh.fr, Sh.iF, Sh.iC, Sh.iU, Sh.iT, Sh.iH, Sh.iE, Sh.iN]; omega
  rw [this]
  refine Eq.trans (congrArg _ ?_) (List.take_left (l₂ := (s.rounds.drop 2).drop s.fr.length))
  refine (List.prefix_iff_eq_append.1 ?_).symm
  simp only [Sh.rounds, Sh.fr, List.append_assoc, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero, List.prefix_cons_inj,
    List.prefix_append_right_inj, List.prefix_append]
end CommitFirst.ByteVerifier
#print axioms CommitFirst.ByteVerifier.front_fol
