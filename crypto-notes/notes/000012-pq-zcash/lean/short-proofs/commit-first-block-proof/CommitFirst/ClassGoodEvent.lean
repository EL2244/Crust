import CommitFirst.ClassHashLayer
import CommitFirst.ShapeNamedFirst
/-! The good event on the asked pairs, tables read by classes: Q 2^-lam + (Q² + 5Q) 2^-257. -/
set_option autoImplicit false
set_option linter.deprecated false
namespace CommitFirst.ByteVerifier.TagClasses
open TerminalVerifier (F D4)
open UniformProbability LayoutChecks
variable {α : Type} {G : ByteVerifier.In → Out} {h : Hs}
theorem lg_trace : ∀ (p : OP α) L, lgOf (p.trace G) (strip L) = strip (log p G L)
  | .ret _, _ => rfl
  | .ask z k, L => by
    rw [log, ← lg_trace (k (G z)), OP.trace, lgOf, List.foldl_cons, show (strip L).map (·.1) = L.map (·.1) by simp [strip]]
    split; · rfl
    rw [← cel_1 (G := G) z]; rfl
theorem unf_strip : ∀ L κ f d, unf (strip L) κ f d = (unf L κ f d).strip
  | [], _, _, _ => rfl
  | e :: L, κ, f, d => by
    rw [show strip (e :: L) = _ :: strip L from rfl, unf, unf]; split; swap; · exact unf_strip L ..
    simp only [mk, par, kid, tops, unf_strip L, Tm.strip, apply_ite Tm.strip]; rfl
theorem good_strip : ∀ {L}, Good (fun _ => True) L → Good (fun _ => True) (strip L)
  | [], _ => trivial
  | _ :: _, g => ⟨good_strip g.1, g.2.1, by rw [List.map_map]; exact g.2.2.1, fun _ => trivial⟩
theorem sel_strip (t : Tm) (b) : sel t.strip b = (sel t b).strip := by cases t <;> cases b <;> rfl
theorem trace_in {L} : ∀ (p : OP α), In G L p → ∀ e ∈ p.trace G, e.1.sq ∨ (e.1, cel G e.1) ∈ L
  | .ret _, _ => nofun
  | .ask _ k, i => List.forall_mem_cons.2 ⟨i.1, trace_in (k _) i.2⟩
theorem on_run {L} (c : ∀ e ∈ h, e.2 = G e.1) (l : ∀ e ∈ h, e.1.sq ∨ (e.1, cel G e.1) ∈ L) : ∀ p : OP α, p.On h → p.run (Gh h) = p.run G ∧ In G L p
  | .ret _, _ => ⟨rfl, trivial⟩
  | .ask z k, o => by
    have := on_run c l _ o.2
    rw [OP.run, OP.run, In, ← Gh_eq c o.1]
    obtain ⟨e, x, rfl⟩ := List.mem_map.1 o.1
    exact ⟨this.1, l e x, this.2⟩
theorem dTb_strip (s : Sh) (L R a o d r n i) : dTb toE o d r n ((trOf s (strip L) R a).2 i) = dTb toE o d r n ((trOf s L R a).2 i) := by
  have : ∀ j, (trOf s (strip L) R a).2 i j = ((trOf s L R a).2 i j).strip := fun j => by
    simp only [trOf, raw, pk, ← sel_strip]; cases (msgs s R)[i]?; · rfl
    simp only [Option.elim, nmOf, tops, unf_strip]; split <;> rfl
  simp only [dTb, this, tb, down_strip, rdc_strip]
variable [Fact (cOk = true)]
attribute [local irreducible] Pr decW check chP parseF
theorem got_strip {m : Img} {Wit L R a} (g : m.Got Wit (trOf m.s L R a)) : m.Got Wit (trOf m.s (strip L) R a) :=
  g.imp fun f g => by rw [leafT, t1, dTb_strip, dTb_strip, dTb_strip]; exact g
theorem small_of {m : Img} (k : m.Ok) (d : 0 < m.s.d ∧ 0 < m.s.d2) : small m.s := by
  obtain ⟨⟨f, -⟩, a, -, -, r⟩ := Img.adm k
  have f := fits f; have p := (r _ (.head _)).2.1; have g : 0 < m.s.G2 := Nat.mul_pos (Nat.two_pow_pos _) f.2.2.2.1
  have := Nat.div_le_self (m.s.p + m.s.G2 - 1) m.s.G2; have := Nat.div_le_self (m.s.Kmid / 4 + m.s.G2 - 1) m.s.G2
  unfold small Sh.rE Sh.rL; generalize m.s = s at *; dsimp only at p; omega
variable (lane : ℕ) (Adm : D4 → Prop) (img : D4 → Img) (Wit : D4 → (ℕ → TowerField.K) → (ℕ → TowerField.K) → Prop) (N : ∀ s, Early E s → Arr s)
/-- every record accepted inside h has its witness at h's tables, and the cells are those of N at the early data -/
def GoodC (h : Hs) : Prop := ∀ c R, Adm c → let V := chkR (img c).s c (img c).b (some R); V.On h → V.run (Gh h) = 0 →
  ∃ a ∈ chP (Gh h) lane (msgs (img c).s R) 0 c, let τ := trOf (img c).s (lgOf h []) R a; (img c).Got (fun x v => v = (img c).read (N _ (early toE _ τ)) ∧ Wit c x v) τ
omit lane Adm img Wit N
theorem goodD_rom : ∃ N, ∀ lane lam (Adm : D4 → Prop) (img : D4 → Img) (Wit : D4 → (ℕ → TowerField.K) → (ℕ → TowerField.K) → Prop),
    (∀ c, Adm c → (img c).Ok ∧ (img c).s.lane = lane ∧ lam ≤ (img c).s.lam ∧ ∀ x v, RelF (img c).b (parseF (img c).b) (cnOf (img c).l) v x → Wit c x v) →
    (∀ c, Adm c → 0 < (img c).s.d ∧ 0 < (img c).s.d2) → ∀ (α Q) (B : OP α), B.Dep Q →
    Pr (fun G => ¬ (GoodC lane Adm img Wit N (B.trace G) ∧ Good (fun _ => True) (lgOf (B.trace G) []))) ≤ Q * (1 / 2 ^ lam + (Q + 5) / 2 / 2 ^ 256) := by
  choose N hN using safeA
  refine ⟨N, fun lane lam Adm img Wit H D α Q B d => (Pr_mono fun G n k => n ⟨fun c R ad o r => ?_, (lg_trace B []).symm ▸ good_strip k.1⟩).trans
    (log_rom (by positivity) Adm (fun c => (img c).s) (fun c t col => verdict (alg (img c).s (img c).b t col)) _ (fun c h => have k := H c h; have a := Img.adm k.1
      ⟨⟨k.2.1, small_of k.1 (D c h)⟩, a.2.2.2.2, a.2.2.2.1, (hN _ _ rfl _ k.1 k.2.2.2).le (by gcongr; exacts [one_le_two, k.2.2.1])⟩) B d)⟩
  have t := fun β => on_run (α := β) (trace_ok B) (trace_in B (log_in (G := G) B [] nofun).2)
  obtain ⟨a, x, y⟩ := k.2 c R ad (t _ _ o).2 ((t _ _ o).1.symm.trans r)
  have := (t _ (chain _ .ret (msgs (img c).s R) 0 c []) (on_bind _ (by rw [chain_bind]; rw [chkR, Option.elim, check] at o; exact o))).1
  rw [chain_run, chain_run, (H c ad).2.1] at this
  refine ⟨a, by simpa [OP.run, Option.mem_def.1 x] using this, ?_⟩
  rw [show lgOf _ [] = _ from lg_trace B []]; dsimp only; rw [early, dTb_strip, dTb_strip]
  exact got_strip (y.1 _ y.2.1 y.2.2.1 y.2.2.2)
theorem goodC_rom : ∃ N, ∀ lane lam (Adm : D4 → Prop) (img : D4 → Img) (Wit : D4 → (ℕ → TowerField.K) → (ℕ → TowerField.K) → Prop),
    (∀ c, Adm c → (img c).Ok ∧ (img c).s.lane = lane ∧ lam ≤ (img c).s.lam ∧ ∀ x v, RelF (img c).b (parseF (img c).b) (cnOf (img c).l) v x → Wit c x v) →
    (∀ c, Adm c → 0 < (img c).s.d ∧ 0 < (img c).s.d2) → ∀ (α Q) (B : OP α), B.Dep Q →
    Pr (fun G => ¬ GoodC lane Adm img Wit N (B.trace G)) ≤ Q * (1 / 2 ^ lam + (Q + 5) / 2 / 2 ^ 256) :=
  goodD_rom.imp fun _ k a b c d e H D α Q B p => by refine le_trans (Pr_mono ?_) (k a b c d e H D α Q B p); exact fun _ n g => n g.1
/-- the cells named by h, cid and the wire -/
noncomputable def cellsOf (m : Img) (h : Hs) (c : D4) (w : ByteArray) : ℕ → TowerField.K := (((decW m.s c m.b w).run (Gh h)).bind fun R =>
  (chP (Gh h) m.s.lane (msgs m.s R) 0 c).map fun a => m.ext (trOf m.s (lgOf h []) R a)).getD 0
theorem GoodC.wire {Adm img Wit N c w} (g : GoodC (img c).s.lane Adm img Wit N h) (a : Adm c) (o : (chkW (img c).s c (img c).b w).On h) (r : (chkW (img c).s c (img c).b w).run (Gh h) = 0) :
    ∃ x, (∀ j < 4, x j = (TerminalVerifier.u64 w (8 * j)).toBitVec) ∧ Wit c x (cellsOf (img c) h c w) := by
  replace o := on_bind2 _ o
  rw [chkW, run_bind] at r
  rcases e : Option.filter _ _ with _ | R <;> rw [e] at o r; · cases r
  obtain ⟨p, q⟩ := Option.mem_filter_iff.1 e
  obtain ⟨b, x, y⟩ := g c R a o r
  refine ⟨_, fun j l => ?_, by rw [cellsOf, p, Option.bind_some, x]; exact y.ext.2⟩
  have q := of_decide_eq_true q
  rw [Img.stm, show (trOf _ _ R b).1.M[0]! = pad R.M[0]! (4 + 4 * (img c).s.mt) by simp [trOf, ByteVerifier.trOf, msgs, Sh.rounds]]
  simp only [d4, TerminalVerifier.D4.rd, TerminalVerifier.D4.mk.injEq] at q
  rw [show (pad R.M[0]! _)[j]! = (pad R.M[0]! 4)[j]! by simp (disch := omega) [pad]]
  interval_cases j; exacts [congrArg _ q.1, congrArg _ q.2.1, congrArg _ q.2.2.1, congrArg _ q.2.2.2]
end CommitFirst.ByteVerifier.TagClasses
#print axioms CommitFirst.ByteVerifier.TagClasses.goodD_rom
#print axioms CommitFirst.ByteVerifier.TagClasses.goodC_rom
#print axioms CommitFirst.ByteVerifier.TagClasses.GoodC.wire
