import CommitFirst.ExtractedCellsNaming
/-! Named first, on bytes: the cells of an accepted record are a function of tree 1, its pins, tree E, its pins and y^E. -/
set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
open Polynomial Finset
namespace CommitFirst.ByteVerifier
open TerminalVerifier (F D4)
open SampledLists SampledLists.Pt SampledLists.BuiltInstances UniformProbability LayoutChecks
attribute [local irreducible] Pr
section
variable {Fs U X S0 : Type} [Field Fs] [Fintype Fs] [Algebra (ZMod 2) Fs] [Algebra Fs F] [IsScalarTower (ZMod 2) Fs F] [Fintype U] [DecidableEq U]
  {s : Sh} (E : Env Fs F U s) (pj : F → Fs) (front : X → Pt S0) (ck : S0 → Prop) (val : S0 → F) (W : S0 → Pl (Fin s.RD) s.mu s.J → U → F) (dX : Ln → X)
local notation "P" => E.t3 front ck val W
abbrev Early (Fs : Type) (s : Sh) := Tb Fs (Fin s.n1) (Fin s.RD) × (Fin s.p → F × F) × Tb Fs (Fin s.n2) (Fin s.rE) × (Fin s.pE → F × F) × (Fin s.pE → F)
/-- what precedes the first row coin, less the statement -/
noncomputable def early (s : Sh) (τ : Tr) : Early Fs s := (dTb pj 1 s.d _ _ (τ.2 0), dPin _ τ.1.C[0]!, dTb pj 0 s.d2 _ _ (τ.2 1), dPin _ τ.1.C[1]!, fun j => mL τ.1.M[2]! j)
open Classical in
/-- the tree with a leaf that reads the early data -/
noncomputable def treeN (cl : Early Fs s → X → Prop → Prop → (((Pl (Fin s.RD) s.mu s.J → F) → Prop) → Prop) → Prop) : Pt Prop :=
  .round s.eps.e0 (X × _) _ inferInstance fun m ω => if (P).P1.ok ω then .round s.eps.eE _ _ inferInstance fun mE ωE => if (P).PE.ok ωE then
  .round 0 _ Unit inferInstance fun yE _ => (P).mid s.eps (cl (m.2, ω, mE, ωE, yE) m.1) m.1 m.2 ω mE ωE yE else .ret True else .ret True
theorem walk_N (h : s.q ≤ 28 ∧ s.q2 ≤ 28 ∧ s.d + clog s.mt ≤ 32 ∧ s.d2 + clog s.mt2 ≤ 32) {Φ : X → Tr → S0 → Prop} (hf : ∀ x, Fol (1 / 2 ^ s.lam) s.fr 2 (front x) (Φ x)) (cl) :
    Fol (1 / 2 ^ s.lam) s.rounds 0 (treeN E front ck val W cl) fun τ a => Ref s τ → ∃ o, Φ (dX τ.1.M[0]!) τ o ∧ a = leafT E pj front ck val W dX τ o (cl (early pj s τ)) := by
  have e0 : (0 : ℚ) ≤ 1 / 2 ^ s.lam := by positivity
  have lb : ∀ g, s.lab g ≤ 1 / 2 ^ s.lam * 2 ^ g := fun g => by rw [Sh.lab]; exact le_of_eq (by ring)
  rw [show s.rounds = _ :: _ :: (s.fr ++ (.replicate 7 _ ++ _ :: _ :: _ :: _ :: (.replicate s.nh _ ++ ([_, _] ++ [_, _, _])))) by
    simp only [Sh.rounds, Sh.fr, List.append_assoc, List.cons_append, List.nil_append]; rfl]
  refine .round (fun m nm => (dX m, dTb pj 1 s.d _ _ nm)) _ (bal_pin _) (lb _) fun m0 n0 x0 => .at (j := 1) rfl ?_
  split; swap; · rename_i n; exact .dead e0 fun τ a r => (n (a.2.2 ▸ r.1)).elim
  refine .round (fun m nm => dTb pj 0 s.d2 _ _ nm) _ (bal_pin _) (lb _) fun m1 n1 x1 => .at (j := 2) rfl ?_
  split; swap; · rename_i n; exact .dead e0 fun τ a _ r => (n (a.2.2 ▸ r.2.1)).elim
  refine .free (fun m j => mL m j) fun yE => (hf _).bind fun o => .at (j := s.iF) (by simp [Sh.fr, Sh.iF, Sh.iC, Sh.iU, Sh.iT, Sh.iH, Sh.iE, Sh.iN]; omega) ?_
  refine (Fol.iter (lb _) (mL · 0) 7 _ _ (fun b x m => - (E.L1.B.fr ^ 2 ^ (b.rev : ℕ)) m + x * m) _ fun _ _ _ _ => by rw [sub_eq_add_neg, add_assoc]; rfl).bind fun f => ?_
  refine .at (j := s.iZ) rfl (.round (fun m _ => dPol pj (syL m (8 * s.J)) 0 (8 * s.J)) _ (bal_z _ _) (lb _) fun m2 n2 x2 => ?_)
  split; swap; · rename_i n; exact .dead e0 fun τ a _ _ _ _ _ r => (n (a.2.2 ▸ r.2.2.1)).elim
  refine .round (fun m nm => dTb pj 0 s.d2 _ _ nm) _ (bal_pin _) (lb _) fun m3 n3 x3 => .at (j := s.iZ + 2) rfl ?_
  split; swap; · rename_i n; exact .dead e0 fun τ a _ _ _ _ _ _ r => (n (a.2.2 ▸ r.2.2.2.1)).elim
  refine .round (fun m _ j => mL m j) _ (bal_pos h.1 h.2.2.1) (lb _) fun m4 n4 x4 => .at (j := s.iS) rfl <| .round (fun m _ j => mL m j) _ (bal_0 _) (lb _) fun m5 n5 x5 => ?_
  refine (Fol.iter (lb _) (fun m (j : Fin 6) => mL m j) _ _ _ (fun _ x m => w6 x m) _ fun _ _ _ _ => rfl).bind fun e => .at (j := s.iP) (by simp [Sh.iP]) ?_
  refine .round (fun m _ => mL m s.mu) _ (bal_0 _) (lb _) fun m6 n6 x6 => .round (fun m _ => mL m 0) _ (bal_0 _) (lb _) fun m7 n7 x7 => .at (j := s.iP + 2) rfl ?_
  refine .round (fun m _ => dPol pj (syL m (8 * s.J2 - 1)) 0 (8 * s.J2 - 1)) _ (bal_0 _) (lb _) fun m8 n8 x8 => .at (j := s.iP + 3) rfl ?_
  split; swap; · rename_i n; exact .dead e0 fun τ a _ _ _ _ _ _ _ _ _ _ _ _ r => (n (a.2.2 ▸ r.2.2.2.2)).elim
  refine .round (fun m _ => dY E _ (dPol pj (syL m8 (8 * s.J2 - 1)) 0 (8 * s.J2 - 1)) m) _ (bal_g _ _ _) (lb _) fun m9 n9 x9 => .at (j := s.iP + 4) rfl <|
    .round (fun m _ (l : Fin 2) => dPol pj (syL m (2 * (4 * s.G2 - 1))) (l * (4 * s.G2 - 1)) (4 * s.G2 - 1)) _ (bal_pos h.2.1 h.2.2.2) (lb _) fun m n x => .ret ?_
  obtain ⟨e1, e2⟩ := e; obtain ⟨f1, f2⟩ := f
  generalize Array.ofFn x0 = c0, Array.ofFn x1 = c1, Array.ofFn x2 = c2, Array.ofFn x3 = c3, Array.ofFn x4 = c4, Array.ofFn x5 = c5, Array.ofFn x6 = c6, Array.ofFn x7 = c7,
    Array.ofFn x8 = c8, Array.ofFn x = c
  rintro τ ⟨rfl, -, rfl⟩ ⟨rfl, -, h9⟩ ⟨rfl, -, rfl⟩ ⟨rfl, -, rfl⟩ ⟨rfl, -, rfl⟩ ⟨a, b⟩ ⟨rfl, -, rfl⟩ ⟨rfl, -, rfl⟩ ⟨-, rfl, rfl⟩ ⟨rfl, -, rfl⟩ ⟨c, d⟩ u rfl ⟨-, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ -
  obtain rfl := funext a; obtain rfl := funext c; dsimp only at b d; subst b d
  refine ⟨o, u, ?_⟩
  rw [leafT, h9]; rfl
end
attribute [local irreducible] front2 decW check chP B1 B2 Cs T2 parseF lkM final last Lv.init envV w2 back
variable [Fact (cOk = true)]
theorem Img.safeN {m : Img} (h : m.Ok) {Wit : (ℕ → TowerField.K) → (ℕ → TowerField.K) → Prop} (hW : ∀ x v, RelF m.b (parseF m.b) (cnOf m.l) v x → Wit x v) : ∃ Nm : Early E m.s → ℕ → TowerField.K,
    HB (1 / 2 ^ m.s.lam) m.s.rounds 0 fun τ => ∀ col, verdict (alg m.s m.b τ.1 col) = 0 → range m.s τ.1 = true → Opd m.s τ col →
      m.Got (fun x v => v = Nm (early toE m.s τ) ∧ Wit x v) τ := by
  obtain ⟨⟨f, l⟩, a, g, -⟩ := adm h
  obtain ⟨bad, badE, b1, b2, k⟩ := fc_named (envV f) (ax _ _) h.2.2.2 h.2.1 h.2.2.1 l hW
  choose! N k using k
  refine ⟨fun e => cells (envV f) m.lk (N e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2), ((walk_N (envV f) toE _ (·.ok) (·.v) (Ws (ax (parseF m.b).d.NI _).nC) stm a (front_fol m.s m.b _ m.lk rfl g)
    fun e x g a got => g → a → got fun u => cells (envV f) m.lk u = cells (envV f) m.lk (N e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2) ∧ Wit x (cells (envV f) m.lk u)).close (Q := id) ?_).mono ?_⟩
  · refine .round (fun y => bad y.2) (fun y => b1 y.2) fun y ω n => ?_
    split; swap; · exact .ret trivial
    refine .round badE b2 fun mE ωE nE => ?_
    split; swap; · exact .ret trivial
    exact .round (fun _ _ => False) (fun _ => (Pr_false fun _ => id).le) fun yE _ _ =>
      (T3.mid_mono (fun _ _ _ mo z u v => mo _ _ (fun _ w => ⟨congrArg _ w.1, w.2⟩) (z u v)) ..).holds (k _ _ _ _ yE ‹_› ‹_› n nE y.1)
  rintro τ ⟨_, p, q⟩ col v r O
  have v : ∀ x ∈ alg m.s m.b τ.1 col, x = true := by
    rw [verdict] at v; split at v; exacts [List.all_eq_true.1 ‹_›, by omega]
  obtain ⟨v0, v⟩ := List.forall_mem_cons.1 v
  obtain ⟨⟨o1, o2, o3, o4, o5⟩, u, rfl⟩ := q (ref_ok v).1
  obtain ⟨u1, u2, u3, u4, u5⟩ := u fun _ _ => rfl
  obtain rfl := eq_true (u5 v0); obtain rfl := funext u2; obtain rfl := funext u3; obtain rfl := funext u4; cases u1
  have := back_leaf (front := fun x => ((ax _ _).fr m.b (cnOf m.l) m.lk x).run) (ck := (·.ok)) (val := (·.v)) (W := Ws (ax (parseF m.b).d.NI _).nC) (dX := stm) v f (isV f) r O
    (o := m.out τ.1) trivial rfl fun p u => congrArg (_ * · * _) ((congrFun (hx_eq fun _ => rfl) _).trans (by simp [gt, getElem!_def]; split <;> simp [*]; rfl))
  exact ⟨f, p this.1 this.2⟩
theorem dTb_strip (s : Sh) (L R a o d r n i) : dTb toE o d r n ((trOf s (strip L) R a).2 i) = dTb toE o d r n ((trOf s L R a).2 i) := by
  have : ∀ j, (trOf s (strip L) R a).2 i j = ((trOf s L R a).2 i j).strip := fun j => by
    simp only [trOf]; cases (msgs s R)[i]?; · rfl
    simp only [Option.elim, nmOf, unf_strip]; split <;> rfl
  simp only [dTb, this, tb, down_strip, rdc_strip]
theorem early_strip (s : Sh) (L R a) : early toE s (trOf s (strip L) R a) = early toE s (trOf s L R a) := by rw [early, dTb_strip, dTb_strip]; rfl
variable {lane : ℕ} {Adm : D4 → Prop} {img : D4 → Img} {Wit : D4 → (ℕ → TowerField.K) → (ℕ → TowerField.K) → Prop}
variable (lane Adm img Wit) in
/-- GoodF, and the cells are Nm of the early data -/
def GoodN (Nm : ∀ c, Early E (img c).s → ℕ → TowerField.K) (h : Hs) : Prop := ∀ c R, Adm c → let V := chkR (img c).s c (img c).b (some R); V.On h → V.run (Gh h) = 0 →
  ∃ a ∈ chP (Gh h) lane (msgs (img c).s R) 0 c, let τ := trOf (img c).s (lgOf h []) R a; (img c).Got (fun x v => v = Nm c (early toE _ τ) ∧ Wit c x v) τ
variable (lane Adm img Wit) in
/-- and no answer's digest is a name or a digest of an earlier call, or a name of its own call -/
def GoodT (Nm : ∀ c, Early E (img c).s → ℕ → TowerField.K) (h : Hs) : Prop := GoodN lane Adm img Wit Nm h ∧ Good (fun _ => True) (lgOf h [])
theorem good_strip : ∀ {L}, Good (fun _ => True) L → Good (fun _ => True) (strip L)
  | [], _ => trivial
  | _ :: _, g => ⟨good_strip g.1, by simpa [names, strip, List.flatMap_map] using g.2.1, by simpa using g.2.2.1, trivial⟩
/-- **Named first, on bytes.**  Nm is fixed before G and the program. -/
theorem goodT_rom {lam : ℕ} (H : ∀ c, Adm c → (img c).Ok ∧ (img c).s.lane = lane ∧ lam ≤ (img c).s.lam ∧ ∀ x v, RelF (img c).b (parseF (img c).b) (cnOf (img c).l) v x → Wit c x v) :
    ∃ Nm, ∀ (α Q) (B : OP α), B.Dep Q → Pr (fun G => ¬ GoodT lane Adm img Wit Nm (B.trace G)) ≤ Q * (1 / 2 ^ lam + 4 * Q / 2 ^ 256) := by
  choose! Nm N using fun c h => Img.safeN (H c h).1 (H c h).2.2.2
  refine ⟨Nm, fun α Q B d => (Pr_mono fun G n k => n ⟨fun c R ad o r => ?_, (lg_trace B []).symm ▸ good_strip k.1⟩).trans
    (log_romG (by positivity) Adm (fun c => (img c).s) (fun c t col => verdict (alg (img c).s (img c).b t col)) _ (fun c h => have k := H c h; have a := Img.adm k.1
      ⟨k.2.1, a.2.2.2.2, a.2.2.2.1, (N c h).le (by gcongr; exacts [one_le_two, k.2.2.1])⟩) B d)⟩
  have t := fun β => on_run (α := β) (trace_ok B) (trace_in B (log_in (G := G) B [] nofun).2)
  obtain ⟨a, x, y⟩ := k.2 c R ad (t _ _ o).2 ((t _ _ o).1.symm.trans r)
  have := (t _ (chain _ .ret (msgs (img c).s R) 0 c []) (on_bind _ (by rw [chain_bind]; rw [chkR, Option.elim, check] at o; exact o))).1
  rw [chain_run, chain_run, (H c ad).2.1] at this
  refine ⟨a, by simpa [OP.run, Option.mem_def.1 x] using this, ?_⟩
  rw [show lgOf _ [] = _ from lg_trace B []]; dsimp only; rw [early_strip]
  exact got_strip (y.1 _ y.2.1 y.2.2.1 (opd y.2.2.1 y.2.2.2))
theorem goodN_rom {lam : ℕ} (H : ∀ c, Adm c → (img c).Ok ∧ (img c).s.lane = lane ∧ lam ≤ (img c).s.lam ∧ ∀ x v, RelF (img c).b (parseF (img c).b) (cnOf (img c).l) v x → Wit c x v) :
    ∃ Nm, ∀ (α Q) (B : OP α), B.Dep Q → Pr (fun G => ¬ GoodN lane Adm img Wit Nm (B.trace G)) ≤ Q * (1 / 2 ^ lam + 4 * Q / 2 ^ 256) :=
  (goodT_rom H).imp fun _ k α Q B d => by refine le_trans (Pr_mono ?_) (k α Q B d); exact fun _ n g => n g.1
theorem Img.Got.mono {m : Img} {W W' τ} (k : ∀ x v, W x v → W' x v) (g : m.Got W τ) : m.Got W' τ := g.imp fun _ g => ⟨g.1, fun E a b c =>
  (g.2 E a b c).imp fun _ g => ⟨g.1, g.2.1, g.2.2.1, fun E a b c => (g.2.2.2 E a b c).imp fun _ g => ⟨g.1, g.2.1, g.2.2.imp fun _ g => ⟨g.1, k _ _ g.2⟩⟩⟩⟩
variable {Nm h} (g : GoodN lane Adm img Wit Nm h)
include g
theorem GoodN.F : GoodF lane Adm img Wit h := fun c R a o r => (g c R a o r).imp fun _ y => ⟨y.1, y.2.mono fun _ _ => And.right⟩
/-- two records accepted in h with equal early data have the same cells, whatever their statements -/
theorem GoodN.same {c R R' a a'} (ad : Adm c) : let s := (img c).s; let V := fun R => chkR s c (img c).b (some R); let τ := trOf s (lgOf h []) R a; let τ' := trOf s (lgOf h []) R' a'
    (V R).On h → (V R).run (Gh h) = 0 → (V R').On h → (V R').run (Gh h) = 0 → a ∈ chP (Gh h) lane (msgs s R) 0 c → a' ∈ chP (Gh h) lane (msgs s R') 0 c →
    (img c).ext τ = Nm c (early toE s τ) ∧ (early toE s τ = early toE s τ' → (img c).ext τ = (img c).ext τ') := by
  intro s V τ τ' o r o' r' m m'
  obtain ⟨_, x, y⟩ := g c R ad o r; obtain ⟨_, x', y'⟩ := g c R' ad o' r'
  cases Option.mem_unique m x; cases Option.mem_unique m' x'
  exact ⟨y.ext.1, fun e => y.ext.1.trans ((congrArg _ e).trans y'.ext.1.symm)⟩
end CommitFirst.ByteVerifier
#print axioms CommitFirst.ByteVerifier.goodN_rom
#print axioms CommitFirst.ByteVerifier.GoodN.same
