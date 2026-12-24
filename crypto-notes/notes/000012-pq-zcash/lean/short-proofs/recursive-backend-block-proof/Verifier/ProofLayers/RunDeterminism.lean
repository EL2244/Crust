import Verifier.ProofLayers.LastLayerStep
/-! What the extractor reads of a run is fixed by its events. -/
namespace TerminalVerifier
open SampledLists SampledLists.TerminalLayers KeccakLayerWeights
variable {B : Lg'} {C : Circ} {E : Ext} {fs : GF} {fo : Forest} {p : LP} {r : ℕ} {c c' : Ch} {l : List Ev}
theorem tail_shape {n pos col Q0 o x} (h : Run B (finTail C E fs fo p r n pos col Q0 o) c l x c') : ∃ lm u c1 m y b y' z y'' ze,
    l = lm ++ [.abs m, .draw y, .abs b, .draw y', .abs z, .draw y''] ∧ Run B (middle C fs E.K (p.v "ra")) c lm u c1 ∧ (zeta E 64 y.co.xof).1 = some ze ∧
    x = o u.2.1 (unpS m (2 * E.k - 1) E.f.L) ze (unpS b (p.i "k2" * E.D - E.D) E.f.L ++ E.coords (E.evK (unpS m (2 * E.k - 1) E.f.L) ze))
      (E.f.tab n (p.i "t" + p.i "k2" * E.D) y'.co.xof) z := by
  obtain ⟨lm, _, u, c1, rfl, a, h1⟩ := Run.bind h
  obtain ⟨_, _, _, rfl, ⟨m, rfl, -, rfl⟩, h2⟩ := (hrow_d _ _).step h1
  obtain ⟨_, _, _, _, rfl, d, h3⟩ := h2.bind
  obtain ⟨rfl, -, y, rfl, -, rfl⟩ := chalF_r d
  rcases e : (zeta E 64 y.co.xof).1 with _ | ze <;> simp only [e] at h3
  · exact h3.throw.elim
  obtain ⟨_, _, b, rfl, ⟨rfl, -⟩, h4⟩ := (send_d _).step h3
  obtain ⟨_, _, _, rfl, ⟨y', rfl, -, rfl⟩, h5⟩ := (chal_d _ _ _).step h4
  obtain ⟨_, _, z, rfl, ⟨rfl, -⟩, h6⟩ := (zrows_d _ _ _ _ _).step h5.need.2
  obtain ⟨_, _, _, rfl, ⟨y'', rfl, -⟩, h7⟩ := (query_d _ _ _ _ _ _).step h6
  obtain ⟨rfl, -, rfl⟩ := h7.need.2.pure
  exact ⟨lm, u, _, m, y, b, y', z, y'', ze, rfl, a, e, rfl⟩
theorem body_shape {pos col x} (h : Run B (finBody C E fs fo p r pos col) c l x c') : ∃ y b y1 l' Q, l = .draw y :: .abs b :: .draw y1 :: l' ∧
    let o := FO.mk (E.f.tab (r + 1) (p.i "t") y.co.xof) b; if p.i "sp" = 1 then ∃ z y2 l2, l' = .abs z :: .draw y2 :: l2 ∧
      Run B (finTail C E fs fo p r 1 pos col Q (o (E.f.tab 1 (p.i "t") y1.co.xof) z)) c l2 x c' else Run B (finTail C E fs fo p r 2 pos col Q (o #[] .empty)) c l' x c' := by
  obtain ⟨_, _, _, rfl, ⟨y, rfl, -, rfl⟩, h1⟩ := (chal_d _ _ _).step h
  obtain ⟨_, _, b, rfl, ⟨rfl, -⟩, h2⟩ := (send_d _).step h1
  obtain ⟨_, l', _, rfl, ⟨y1, rfl, -, rfl⟩, h3⟩ := (chal_d _ _ _).step h2
  have h4 := h3.need.2
  by_cases s : p.i "sp" = 1 <;> simp only [s, ite_true, ite_false] at h4 ⊢
  · obtain ⟨_, _, z, rfl, ⟨rfl, -⟩, h5⟩ := (zrows_d _ _ _ _ _).step h4
    obtain ⟨_, _, _, rfl, ⟨y2, rfl, -⟩, h6⟩ := (chal_d _ _ _).step h5
    exact ⟨y, b, y1, _, _, rfl, z, y2, _, rfl, h6⟩
  · exact ⟨y, b, y1, _, _, rfl, h4⟩
/-- hm: fin_safe's hypothesis on the layer's own rounds (mid_ref) -/
theorem body_det {e0 mid} (hm : Ref e0 c (fun _ : Unit => True) (fun _ => middle C fs E.K (p.v "ra")) mid fun _ u (s : Out _ E.K.K) => s.1 ∧ E.K.i u.2.2.c = s.2.2 ∧
      ∀ x, wt' (p := p) r u.2.1 x = s.2.1 x) {D D' : Lg' × D4} {pos col pos' col' o o' c''} (h : Run D.1 (finBody C E fs fo p r pos col) (c.at D) l o c')
    (h' : Run D'.1 (finBody C E fs fo p r pos' col') (c.at D') l o' c'') : { o with us := o'.us } = o' ∧ wt' (E := E) (p := p) r o.us = wt' r o'.us := by
  obtain ⟨ct, -, hm⟩ := hm
  have k : ∀ {n l Q Q' w b g z}, Run D.1 (finTail C E fs fo p r n pos col Q (.mk w b g z)) (c.at D) l o c' → Run D'.1 (finTail C E fs fo p r n pos' col' Q' (.mk w b g z)) (c.at D') l o' c'' →
      { o with us := o'.us } = o' ∧ wt' (E := E) (p := p) r o.us = wt' r o'.us := fun h h' => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, e, a, z, rfl⟩ := tail_shape h; obtain ⟨_, _, _, _, _, _, _, _, _, _, e', a', z', rfl⟩ := tail_shape h'
    obtain ⟨rfl, t⟩ := List.append_inj' (e.symm.trans e') rfl; cases t; cases z.symm.trans z'
    obtain ⟨-, s, u, v⟩ := hm _ () _ _ _ trivial a; obtain ⟨-, s', u', v'⟩ := hm _ () _ _ _ trivial a'
    cases u.walk.symm.trans u'.walk; exact ⟨rfl, funext fun x => (v.2.2 x).trans (v'.2.2 x).symm⟩
  obtain ⟨_, _, _, _, _, e, a⟩ := body_shape h; obtain ⟨_, _, _, _, _, e', a'⟩ := body_shape h'; cases e.symm.trans e'
  dsimp only at a a'; split_ifs at a a'
  · obtain ⟨_, _, _, e, a⟩ := a; obtain ⟨_, _, _, e', a'⟩ := a'; cases e.symm.trans e'; exact k a a'
  · exact k a a'
end TerminalVerifier
#print axioms TerminalVerifier.body_det
