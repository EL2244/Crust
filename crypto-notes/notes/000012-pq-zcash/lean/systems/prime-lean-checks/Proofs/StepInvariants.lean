import Proofs.ObjectInvariants
/-! Every row keeps the invariants. -/
namespace PrimeDesign
variable {c : Cfg} {Hi : Hist} {E : Env} {C : Ev → Prop} {B : List Blk} {At : W → Nat → Nat → Prop} {Inv : Hi.Ob → Prop}
theorem step_inv (G : Good E C) (hc : c.Ok) (Lw : Laws c Hi E C B At Inv) {w : Wit Hi} {l r : Option (Obj Hi)} {o : Obj Hi}
    (hl : ∀ x ∈ l, OInv c E C B At Inv x) (hr : ∀ x ∈ r, OInv c E C B At Inv x) (h1 : Ok E C (step c w l r) o) : OInv c E C B At Inv o := by
  have em := emax_lt' c
  unfold step at h1; split at h1
  all_goals try simp only [ok_bind, ok_need, ok_pure, ok_h, ok_fail] at h1
  · obtain ⟨a, ha, b, hb, o, ho, rfl⟩ := h1
    exact Lw.step _ _ _ _ (kid_inv hl ha) (kid_inv hr hb) ho
  · obtain ⟨k, hk, b, hb, _, _, s, hs, rfl⟩ := h1
    refine ⟨_, hs, rfl, fun l e' h2 => ?_⟩
    obtain ⟨h3, h4, h5⟩ := Lw.absent _ _ _ _ _ _ (kid_inv hl hk) hb h2
    refine ⟨h3, h4, fun i x hx => ?_⟩
    cases i with
    | zero => cases hx; exact h5
    | succ i => simp at hx
  · obtain ⟨k, hk, b, hb, _, ⟨_, _, rfl, rfl⟩, s, hs, rfl⟩ := h1
    obtain ⟨xs, h2, h3, h4⟩ := hl _ rfl
    refine ⟨_, seq_append.mpr ⟨_, h2, hs⟩, by simp; omega, fun l e' h5 => ?_⟩
    obtain ⟨h6, h7, h8⟩ := Lw.absent _ _ _ _ _ _ (kid_inv hr hk) hb h5
    obtain ⟨_, h9, h10⟩ := h4 _ _ h7
    refine ⟨h6, h9, fun i x hx => ?_⟩
    rcases get_append hx with hy | ⟨j, rfl, hy⟩
    · exact h10 i x hy
    · cases j with
      | zero => cases hy; exact fun t ht => h8 t (by omega)
      | succ j => simp at hy
  · obtain ⟨_, hq, _, ⟨rfl, rfl, h2, rfl⟩, s, hs, rfl⟩ := h1
    obtain ⟨xs, h3, h4, h5⟩ := hl _ rfl
    obtain ⟨ys, h6, h7, h8⟩ := hr _ rfl
    cases seq_inj G hq h6
    refine ⟨_, seq_append.mpr ⟨_, h3, hs⟩, by simp; omega, fun l e' h9 => ?_⟩
    obtain ⟨h10, h11, h12⟩ := h8 _ _ h9
    obtain ⟨_, h13, h14⟩ := h5 _ _ h11
    refine ⟨h10, h13, fun i x hx => ?_⟩
    rcases get_append hx with hy | ⟨j, rfl, hy⟩
    · exact h14 i x hy
    · exact fun t ht => h12 j x hy t (by omega)
  · obtain ⟨_, h2, pk, h4, cm, h5, mk, h7, rfl⟩ := h1
    exact ⟨_, _, _, _, h2, h4, h5, h7⟩
  · obtain ⟨ns, hn, _, hq, _, rfl, rfl⟩ := h1
    obtain ⟨xs, h3, h4, h5⟩ := hl _ rfl
    obtain ⟨psi, rcm, ak, nk, h6⟩ := hr _ rfl
    cases seq_inj G hq h3
    refine ⟨_, _, _, _, h6, fun l e' h7 => ?_⟩
    obtain ⟨h8, h9, h10⟩ := h5 _ _ h7
    refine ⟨h8, h9, fun f h11 h12 => ?_⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h11
    obtain ⟨x, hx, h13⟩ := all2_get (ok_mapM.mp hn) i _ (List.getElem?_range' (by omega))
    exact ⟨x, by simpa using h13, h10 i x hx⟩
  · rename_i e0 _ _ _ _
    obtain ⟨⟨e, a⟩, hx, rfl⟩ := h1
    obtain ⟨psi, rcm, ak, nk, h2⟩ := hl _ rfl
    exact ⟨_, _, _, e0, _, h2, fun l e' h3 => have k := Lw.born _ _ _ _ _ _ _ hx h3
      ⟨k.1, k.2.2, fun f h7 h8 => absurd (Nat.lt_of_lt_of_le h8 k.2.1) (Nat.not_lt.mpr h7)⟩⟩
  · rename_i es _ _
    obtain ⟨k, hk, b, hb, _, ⟨rfl, rfl, _⟩, rfl⟩ := h1
    obtain ⟨o, ak, nk, mk, h2, h3⟩ := hl _ rfl
    exact ⟨_, _, _, es, _, h2, fun l e' h4 => have k := Lw.member _ _ _ _ _ _ (kid_inv hr hk) hb h4; ⟨k.1.symm, k.2.2, (h3 _ _ h4).2.2⟩⟩
  · obtain ⟨_, ⟨rfl, rfl, rfl⟩, rfl⟩ := h1
    obtain ⟨o, ak, nk, e0, mk, h2, h3⟩ := hl _ rfl
    obtain ⟨o', ak', nk', mk', h4, h5⟩ := hr _ rfl
    obtain ⟨_, _, _, rfl⟩ := h2.inj G h4
    refine ⟨_, _, _, e0, _, h2, fun l e' h6 => ?_⟩
    obtain ⟨h7, h8, h9⟩ := h5 _ _ h6
    obtain ⟨_, h10, h11⟩ := h3 _ _ h8
    exact ⟨h7.symm, h10, fun f h12 h13 => (Nat.lt_or_ge f _).elim (h11 f h12) fun h14 => h9 f h14 h13⟩
  · obtain ⟨_, hx, _, ⟨rfl, rfl, rfl, he, rfl⟩, rfl⟩ := h1
    obtain ⟨o, ak, nk, e0, mk, h2, h3⟩ := hl _ rfl
    obtain ⟨o', ak', nk', mk', h4, h5⟩ := hr _ rfl
    obtain ⟨_, _, _, rfl⟩ := h2.inj G h4
    refine ⟨_, _, _, e0, _, h2, fun l e' h6 => ?_⟩
    obtain ⟨h7, _, h9⟩ := h5 _ _ h6
    obtain ⟨_, h10, h11⟩ := h3 _ _ (Lw.cross _ _ _ _ _ hx (by omega) h6)
    exact ⟨h7.symm, h10, fun f h12 h13 => (Nat.lt_or_ge f _).elim (h11 f h12) fun h14 => h9 f h14 h13⟩
  · obtain ⟨k, hk, a', ha, rfl⟩ := h1
    obtain ⟨o, ak, nk, e0, mk, h2, h3⟩ := hl _ rfl
    exact ⟨_, _, _, e0, _, h2, fun l e' h4 => h3 _ _ (Lw.lift _ _ _ _ l e' (kid_inv hr hk) ha h4)⟩
  · obtain ⟨_, ⟨rfl, _, h4⟩, n0, h2, n1, h3, rfl⟩ := h1
    obtain ⟨o, ak, nk, e0, mk, h5, h6⟩ := hl _ rfl
    obtain ⟨psi, rcm, ak', nk', h7⟩ := hr _ rfl
    obtain ⟨rfl, _, _, rfl⟩ := h5.inj G h7
    exact ⟨_, _, _, _, _, _, _, h5, h6, h4, h2, h3⟩
  · obtain ⟨d, h3, A, h4, rfl⟩ := h1; exact in_act (Inv := Inv) (A := A) G (hl _ rfl) h3 fun _ => opens_name h4
  · obtain ⟨_, h4, rfl⟩ := h1; exact h4
  · obtain ⟨d, h3, A, h4, rfl⟩ := h1; exact out_act (Hi := Hi) (A := A) G (hl _ rfl) h3 fun _ => opens_name h4
  · obtain ⟨_, rfl, _, h2, rfl⟩ := h1
    exact act_act (Hi := Hi) (A := 0) (A' := 0) (A'' := 0) (hl _ rfl) (hr _ rfl) fun _ _ => sum_opens G hc h2
  · obtain ⟨_, ⟨rfl, hlt⟩, _, h2, rfl⟩ := h1
    exact bun_auths G (hl _ rfl) (hr _ rfl) hlt fun _ _ => sum_opens G hc h2
  · obtain ⟨w, hw, Y, hY, rfl⟩ := h1
    exact ⟨_, opens_name hY, fun x hx => by cases List.mem_singleton.mp hx; exact ⟨_, _, hw, hl _ rfl⟩⟩
  · obtain ⟨_, h2, rfl⟩ := h1
    obtain ⟨ws, h3, h4⟩ := hl _ rfl
    obtain ⟨p, q⟩ := same_ok G h2
    simp only [lst, List.flatMap_cons, List.flatMap_nil, Part.mem, List.append_nil] at p q
    exact ⟨_, ⟨_, q _ _ (by simp), .refl _⟩, fun w hw => h4 w ((h3.mem G hc (q _ _ (by simp))).subset (p.symm.subset (List.mem_append_left _ hw)))⟩
  · obtain ⟨_, rfl, _, h2, rfl⟩ := h1
    obtain ⟨ws, h3, h4⟩ := hl _ rfl
    obtain ⟨ws', h5, h6⟩ := hr _ rfl
    obtain ⟨p, q⟩ := same_ok G h2
    simp only [lst, List.flatMap_cons, List.flatMap_nil, Part.mem, List.append_nil] at p q
    exact ⟨_, ⟨_, q _ _ (by simp), .refl _⟩, fun w hw => (List.mem_append.mp (p.symm.subset (List.mem_append_left _ hw))).elim
      (fun h7 => h4 w ((h3.mem G hc (q _ _ (by simp))).subset h7)) fun h7 => h6 w ((h5.mem G hc (q _ _ (by simp))).subset h7)⟩
  · obtain ⟨k, hk, a', ha, rfl⟩ := h1
    obtain ⟨zs, h2, h3⟩ := hl _ rfl
    exact ⟨zs, fun z hz => (h2 z hz).move fun l e => Lw.lift _ _ _ _ l e (kid_inv hr hk) ha, h3⟩
  · obtain ⟨k, hk, a', ha, rfl⟩ := h1
    exact Bun.move (fun l e => Lw.lift _ _ _ _ l e (kid_inv hr hk) ha) (hl _ rfl)
  · obtain ⟨k, hk, a', ha, rfl⟩ := h1
    obtain ⟨ws, h2, h3⟩ := hl _ rfl
    exact ⟨ws, h2, fun w hw => (h3 w hw).imp fun A h4 => h4.imp fun _ h4 => ⟨h4.1, h4.2.move fun l e => Lw.lift _ _ _ _ l e (kid_inv hr hk) ha⟩⟩
  · obtain ⟨f, h2, _, h3, rfl⟩ := h1; exact fee_bun (Hi := Hi) (A := 0) G (hl _ rfl) h2 fun z _ => add_opens G hc h3 z
  · obtain ⟨f, h2, A, h3, rfl⟩ := h1
    exact fee_bun (Hi := Hi) (A := 0) (O := (· = [])) G ⟨[], nofun, rfl, rfl⟩ h2 fun _ _ e => e ▸ opens_name h3
  · obtain ⟨y, h2, _, h3, A, h4, rfl⟩ := h1; exact sign_new G h2 h3.2 (opens_name h4)
  · obtain ⟨y, h2, _, rfl, rfl⟩ := h1; exact sign_inv G (hl _ rfl) h2
  · obtain ⟨y, h2, _, h3, rfl⟩ := h1; exact walk_inv G (hl _ rfl) h2 fun z _ => add_opens G hc h3 z
  · obtain ⟨w, hw, rfl⟩ := h1; exact .leaf ((mark_base hw).mp (hl _ rfl)) hw
  · obtain ⟨w, hw, rfl⟩ := h1; exact .node (hl _ rfl) (hr _ rfl) hw
  · subst h1; exact .zero
  · obtain ⟨_, hw, _, rfl, rfl⟩ := h1
    have := RI.sub G Lw (hl _ rfl) hw
    show RI c E C B At Inv _; split; exact this.2; exact this.1
  · obtain ⟨w, hw, _, hp, _, ⟨_, rfl⟩, rfl⟩ := h1
    exact (RI.path G Lw (hl _ rfl) hp).opn G Lw hw
  · split at h1 <;> first | exact ok_pure.mp h1 ▸ hl _ rfl | exact (ok_fail.mp h1).elim
  · obtain ⟨d, h3, rfl⟩ := h1; exact in_act (Inv := Inv) (A := 0) G (hl _ rfl) h3 Sums.word
  · obtain ⟨d, h3, rfl⟩ := h1; exact out_act (Hi := Hi) (A := 0) G (hl _ rfl) h3 Sums.word
  · obtain ⟨w, hw, rfl⟩ := h1
    exact ⟨_, .word (G.ne0 hw), fun x hx => by cases List.mem_singleton.mp hx; exact ⟨_, _, hw, hl _ rfl⟩⟩
  · obtain ⟨f, h2, rfl⟩ := h1
    exact fee_bun (Hi := Hi) (A := 0) (O := (· = [])) G ⟨[], nofun, rfl, rfl⟩ h2 fun z _ e => e ▸ .words z
  · obtain ⟨_, rfl, _, k, rfl⟩ := h1; cases cat_ok k; exact act_act (Hi := Hi) (A := 0) (A' := 0) (A'' := 0) (hl _ rfl) (hr _ rfl) fun _ _ => Sums.append
  · obtain ⟨_, ⟨rfl, hlt⟩, _, k, rfl⟩ := h1; cases cat_ok k; exact bun_auths G (hl _ rfl) (hr _ rfl) hlt fun _ _ => Sums.append
  · obtain ⟨_, rfl, _, k, rfl⟩ := h1
    cases cat_ok k
    obtain ⟨ws, h3, h4⟩ := hl _ rfl
    obtain ⟨ws', h5, h6⟩ := hr _ rfl
    exact ⟨_, h3.append h5, fun w hw => (List.mem_append.mp hw).elim (h4 w) (h6 w)⟩
  · obtain ⟨k, hk, a', ha, rfl⟩ := h1
    obtain ⟨ws, h2, h3⟩ := hl _ rfl
    exact ⟨ws, h2, fun w hw => (h3 w hw).imp fun A h4 => h4.imp fun _ h4 => ⟨h4.1, Bun.move (fun l e => Lw.lift _ _ _ _ l e (kid_inv hr hk) ha) h4.2⟩⟩
  · obtain ⟨f, h2, rfl⟩ := h1; exact fee_bun (Hi := Hi) (A := 0) G (hl _ rfl) h2 fun z _ k => (k.append (.words z)).perm List.perm_append_comm
  · obtain ⟨y, h2, _, k, rfl⟩ := h1; cases cat_ok k
    exact walk_inv G (hl _ rfl) h2 fun z _ k => (k.append (.words z)).perm List.perm_append_comm
  · obtain ⟨y, h2, rfl⟩ := h1; exact ((named_ok h2).1 (hl _ rfl)).mono fun _ => .set
  · obtain ⟨y, h2, _, h3, _, e, rfl⟩ := h1
    exact ((named_ok h2).1 (hl _ rfl)).mono fun _ k => (Sums.words (nz_nz _)).perm (k.mem (o := .list _ _) G hc (e ▸ h3))
  · obtain ⟨y, h2, _, h4, _, ⟨h3, h7⟩, rfl⟩ := h1
    refine (named_ok h2).2.1 _ ?_
    rcases h3 with h3 | h3
    · obtain ⟨a, Y, rfl⟩ := (named_ok (c := c) (B := B) (At := At) (Inv := Inv) h2).2.2 h3
      obtain ⟨ws, h5, h6⟩ := hl _ rfl
      obtain ⟨p, q⟩ := h5.exact G hc h4 h7
      exact ⟨_, ⟨_, q _ _ List.mem_cons_self, .refl _⟩, fun w hw => h6 w (p.symm.subset (List.mem_append_left _ hw))⟩
    · refine Con.mono (hl _ rfl) fun l k => ?_
      obtain ⟨p, q⟩ := k.exact G hc h4 h7
      rw [List.flatMap_cons, List.flatMap_eq_nil_iff.mpr fun u hu => by obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hu; exact h3 d hd, List.append_nil] at p
      exact ⟨_, q _ _ List.mem_cons_self, p.symm⟩
  · obtain ⟨_, h2, _, ⟨_, rfl⟩, rfl⟩ := h1
    obtain ⟨ws, ⟨u, h3, h4⟩, h5⟩ := hl _ rfl
    exact ⟨_, .word (pth_nz h2), fun w hw => List.mem_singleton.mp hw ▸ h5 _ (h4.subset (pth_mem G hc h3 h2))⟩
  · obtain ⟨y, h2, r, h3, A, h4, rfl⟩ := h1
    exact (named_ok h2).2.1 _ (Con.mono (hl _ rfl) fun l k => top_opens hc (root_tre G hc k h3) h4)
  · obtain ⟨y, h2, _, h3, v, h4, _, h5, _, ⟨e, rfl⟩, s, h6, r, h7, A, h8, rfl⟩ := h1
    refine (named_ok h2).2.1 _ (Con.mono (hl _ rfl) fun l k => ?_)
    obtain ⟨u, v, k1, k2, k3⟩ := Sums.cut (p := [_]) k
    exact top_opens hc ((graft_tre G (void_tre h4) (root_tre G hc k2 h6) (e ▸ root_tre G hc k1 h3) h5 h7).perm k3) (e ▸ h8)
  · obtain ⟨k, hk, x, hx, b, hb, _, ⟨rfl, _⟩, rfl⟩ := h1
    obtain ⟨psi, rcm, ak, nk, h6⟩ := hl _ rfl
    refine ⟨_, _, _, _, h6, fun l e' h2 => ?_⟩
    obtain ⟨h3, h4, h5⟩ := Lw.absent _ _ _ _ _ _ (kid_inv hr hk) hb h2
    exact ⟨h3, h4, fun f h7 h8 => (by omega : b.e = f) ▸ ⟨x, hx, h5⟩⟩
  · obtain ⟨v, h2, _, h3, h4⟩ := h1
    obtain ⟨_, _, rfl, h5⟩ := finish_inv (c := c) G h2 (.inl h3) h4; exact h5
  · obtain ⟨v, h2, _, h3, _, rfl, h4⟩ := h1
    obtain ⟨_, _, rfl, h5⟩ := finish_inv (c := c) G h2 (.inr (AuthsO.counted G (hl _ rfl) (sign_test G h2).1 h3)) h4; exact h5
theorem eval_inv (G : Good E C) (hc : c.Ok) (Lw : Laws c Hi E C B At Inv) {D : Dag Hi} {obs : List (Obj Hi)} (h1 : Ok E C (eval c D) obs) :
    ∀ o ∈ obs, OInv c E C B At Inv o := by
  have kidl : ∀ {s : List (Obj Hi)} {i k}, (∀ o ∈ s, OInv c E C B At Inv o) → Ok E C (child s i) k → ∀ x ∈ k, OInv c E C B At Inv x := by
    intro s i k hs hk x hx
    cases i <;> simp only [child, ok_bind, ok_get, ok_pure] at hk
    · cases hk; cases hx
    · obtain ⟨y, hy, rfl⟩ := hk; cases hx; exact hs _ (List.mem_of_getElem? hy)
  have h0 : ∀ o ∈ ([] : List (Obj Hi)), OInv c E C B At Inv o := nofun
  suffices ∀ (D : Dag Hi) s, (∀ o ∈ s, OInv c E C B At Inv o) → Ok E C (D.foldlM (fun obs n => do
      pure (obs ++ [← step c n.1 (← child obs n.2.1) (← child obs n.2.2)])) s) obs → ∀ o ∈ obs, OInv c E C B At Inv o from this D [] h0 h1
  clear h0 h1
  intro D s h0 h1
  induction D generalizing s with
  | nil => exact ok_foldlM_nil.mp h1 ▸ h0
  | cons n D ih =>
    simp only [ok_foldlM_cons, ok_bind, ok_pure] at h1
    obtain ⟨_, ⟨l, h2, r, h3, o, h4, rfl⟩, h1⟩ := h1
    refine ih _ (fun x hx => (List.mem_append.mp hx).elim (h0 x) fun hx => ?_) h1
    cases List.mem_singleton.mp hx
    exact step_inv G hc Lw (kidl h0 h2) (kidl h0 h3) h4
end PrimeDesign
