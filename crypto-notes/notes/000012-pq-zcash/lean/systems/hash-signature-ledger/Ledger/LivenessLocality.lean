import Ledger.ClaimLocality
/-! Locality of the liveness statements -/
namespace PrunedLedger
variable {P : Params} {H H' : Hash Nat} {S : Scheme Nat} {K : Keys Nat} {r : Nat} {q : Req Nat} {z : Nat}
  {memo : List Nat} {ch : WChain} {ℓ fee : Nat}

structure PlanL (P : Params) (H H' : Hash Nat) (S : Scheme Nat) (K : Keys Nat) (r : Nat) (q : Req Nat) (z : Nat)
    (memo : List Nat) (ch : WChain) (ℓ fee : Nat) : Prop where
  c : ChL P H H' ch
  ok : q.Ok P H' K ↔ q.Ok P H K
  due : Due P H K q (plan P H K q z id memo) ch.pub ℓ fee → Due P H' K q (plan P H' K q z id memo) ch.pub ℓ fee
  form : pform P H' S K r q z memo ch.pub ℓ fee = pform P H S K r q z memo ch.pub ℓ fee
  pass : ∀ ch' : WChain, ChL P H H' ch' → ∀ b, Passes P H' S ch'.pub b (pform P H S K r q z memo ch.pub ℓ fee) →
    Passes P H S ch'.pub b (pform P H S K r q z memo ch.pub ℓ fee)
  alone : Alone P H' S K r q z memo ch ℓ fee → Alone P H S K r q z memo ch ℓ fee
theorem planL (hP : P.Ok) (hn : 1 ≤ q.n) (w : WitV P H ch)
    (h : Agree H H' (callsV P H ch ++ planCalls P H K q z memo (psig P H S K r q z memo) ch.pub ℓ fee)) :
    PlanL P H H' S K r q z memo ch ℓ fee := by
  have c := chain_loc (ag_append.1 h).1
  have h := (ag_append.1 h).2
  have p := plan_loc h
  have b := build_loc h (c.an ℓ) (Nat.div_pos (by omega) hP.C)
  simp only [planCalls, WForm.calls, ag_append, ag_flat] at h
  obtain ⟨⟨⟨-, hi⟩, ru⟩, hv, hs⟩ := h
  have k := fun x hx => Keys.loc (hi x hx)
  have sg : psig P H' S K r q z memo = psig P H S K r q z memo := by rw [psig, p, (Run.loc ru).msg, psig]
  have fm : pform P H' S K r q z memo ch.pub ℓ fee = pform P H S K r q z memo ch.pub ℓ fee := by
    rw [pform, p, sg, b, pform]
  have f : FormL P H H' (pform P H S K r q z memo ch.pub ℓ fee) := WForm.locV hv
  have s := (WForm.locS (P := P) (S := S) f.tx hs).1
  have ps : ∀ ch' : WChain, ChL P H H' ch' → ∀ b, Passes P H' S ch'.pub b (pform P H S K r q z memo ch.pub ℓ fee) →
      Passes P H S ch'.pub b (pform P H S K r q z memo ch.pub ℓ fee) := fun ch' c' b ⟨a1, a2, a3, a4, a5, a6⟩ =>
    ⟨a1, a2, a3, a4, (f.witV _).1 ((c'.an _).an ▸ a5), s.1 a6⟩
  refine ⟨c, ?_, ?_, fm, ps, ?_⟩
  · rw [Req.Ok, List.map_congr_left fun x hx => (k x hx).2.1,
      show (∀ x ∈ q.ins, x.2.pk = (K.full H' x.1 x.2).pk H') ↔ ∀ x ∈ q.ins, x.2.pk = (K.full H x.1 x.2).pk H from
        forall₂_congr fun x hx => by rw [(k x hx).1, (k x hx).2.2.pk]]
  · rintro ⟨a1, a2, a3, a4, a5, a6, a7⟩
    refine ⟨a1, a2, a3, a4, fun x hx => ?_, a6, fun y hy => ?_⟩
    · rw [(k x hx).1, (k x hx).2.2.cm, cred_loc w.1 (k x hx).2.2 (List.Subset.refl _)]; exact a5 x hx
    · rw [p] at hy
      rw [List.map_congr_left (g := fun N => ep P ℓ - born ch.pub (N.cm H) / P.E) fun N hN => ?_]
      · exact a7 y hy
      · obtain ⟨x, hx, rfl⟩ := plan_ins hy hN; rw [(k x hx).2.2.cm]
  · rintro ⟨a, b', ⟨d, -⟩, e⟩
    rw [fm] at a b' d e
    have b' := ps ch c _ b'
    refine ⟨?_, b', ⟨d, fun x hx => ?_⟩, e⟩
    · rw [p, sg, prove] at a; simp only [b] at a
      have a := (Option.ite_none_right_eq_some.1 a).1
      exact if_pos ⟨a.1, fun x hx => (accept_loc w.1 (hi x hx) (List.Subset.refl _)).1 (a.2.1 x hx),
        (f.witV _).1 ((c.an _).an ▸ a.2.2)⟩
    · have l : x.2.ℓ ≤ x.1 := (d.2.2.1 _ (pub_mem hx)).2.1.1
      have l2 := forms_lt' hx
      have : (ch ++ [[pform P H S K r q z memo ch.pub ℓ fee]] : WChain).pub.take x.2.ℓ = ch.pub.take x.2.ℓ := by
        simp only [WChain.pub, List.map_append]
        exact List.take_append_of_le_length (by simp at l2 ⊢; omega)
      rw [this]; rw [forms_snoc'] at hx
      rcases List.mem_append.1 hx with hx | hx
      · exact w.2 x hx
      · rw [List.map_singleton, List.mem_singleton] at hx; subst hx; exact b'.2.2.2.2.1
theorem loc_spend_alone (hP : P.Ok)
    (h : Agree H H' (callsV P H ch ++ planCalls P H K q z memo (psig P H S K r q z memo) ch.pub ℓ fee))
    (c : SpendAlone P H' S K r q z memo ch ℓ fee) : SpendAlone P H S K r q z memo ch ℓ fee := fun w l o d =>
  have p := planL hP o.1 w.1 h
  p.alone (c (p.c.wd.2 w) l (p.ok.2 o) (p.due d))
theorem ChL.init {ch' : WChain} {b} (h : Agree H H' (callsV P H (ch' ++ [b]))) : ChL P H H' ch' := by
  refine chain_loc ?_
  simp only [callsV, ag_append, ag_flat, List.mem_range, forms_snoc', List.length_append, List.mem_append] at h ⊢
  refine ⟨fun l hl => ?_, fun x hx => h.2 x (.inl hx)⟩
  have := h.1 l (by omega)
  simp only [WChain.pub, List.map_append] at this
  rwa [List.take_append_of_le_length (by simp; omega)] at this
theorem loc_spend_lands (hP : P.Ok) {ch' : WChain} {b}
    (h : Agree H H' (callsV P H ch ++ planCalls P H K q z memo (psig P H S K r q z memo) ch.pub ℓ fee ++
      callsV P H (ch' ++ [b]) ++ q.ins.flatMap fun x => K.calls H x.1 x.2 (epochs P (ch' ++ [b]))))
    (c : SpendLands P H' S K r q z memo ch ℓ fee ch' b) : SpendLands P H S K r q z memo ch ℓ fee ch' b := by
  intro w l o d w' t l' cr u
  rw [ag_append, ag_append, ag_flat] at h
  have p := planL hP o.1 w.1 h.1.1
  have := c (p.c.wd.2 w) l (p.ok.2 o) (p.due d) ((chain_loc h.1.2).wd.2 w') t l' (fun x hx => by
    have k := Keys.loc (h.2 x hx)
    rw [k.1, cred_loc w'.1.1 k.2.2 (by rw [epochs_pub])]; exact cr x hx) u
  rw [p.form] at this
  exact p.pass ch' (ChL.init h.1.2) _ this
theorem loc_sweep_accepted (hP : P.Ok) {k N pk} (h : Agree H H' (callsV P H ch ++ planCalls P H K (sweep P k N pk ch.length) z []
      (psig P H S K r (sweep P k N pk ch.length) z []) ch.pub ch.length 0))
    (c : SweepAccepted P H' S K r k N pk z ch) : SweepAccepted P H S K r k N pk z ch := by
  intro w l a e
  have p := planL hP (by exact Nat.le_refl 1) w.1 h
  simp only [planCalls, ag_append, ag_flat] at h
  have hi := h.2.1.1.2 (k, N) (List.mem_singleton.2 rfl)
  have g := Keys.loc hi
  obtain ⟨c1, c2, c3⟩ := c (p.c.wd.2 w) l ((accept_loc w.1.1 hi (List.Subset.refl _)).2 a) (by rw [g.2.1]; exact e)
  exact ⟨p.ok.1 c1, p.alone c2, by rw [p.form, g.1] at c3; exact c3⟩
end PrunedLedger
