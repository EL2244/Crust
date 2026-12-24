import CommitFirst.WireTreeCompleteness
import CommitFirst.ProverFollowing
import CommitFirst.LeafConverse
import CommitFirst.HonestEncoders
import CommitFirst.ClosedTreeCompleteness
/-! Completeness of the checker's tests, with no oracle: the honest prover has a message for every coin. -/
set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
open Polynomial Finset Module
namespace CommitFirst.ByteVerifier
open TerminalVerifier (F D4)
open SampledLists SampledLists.Pt SampledLists.BuiltInstances Fold LayoutChecks
open TerminalVerifier.FieldLiftQuotients (nall)
variable [Fact (cOk = true)]
lemma xs_onto {F0 U : Type} [Field F0] [Algebra F0 F] [Fintype U] [DecidableEq U] {b n l : ℕ} (L : CommitFirst.Lv F0 E F U b n l) (ζ : F) (r) :
    ∃ d : Fin b → F, ∑ c, d c • aeval (Fold.th L.T ζ) (L.Xs c) = r := by
  have := (L.hT.mon' ζ).finite_adjoinRoot
  let f := Fintype.linearCombination F fun c => aeval (Fold.th L.T ζ) (L.Xs c)
  have inj : Function.Injective f := (injective_iff_map_eq_zero f).2 fun d h => funext fun c => by
    have := congrArg (fun r => Fold.co L.hT ζ (b - 1) (r * aeval (Fold.th L.T ζ) (L.Xc c))) h
    simpa [f, Fintype.linearCombination_apply, sum_mul, L.hS F ζ] using this
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [(AdjoinRoot.powerBasis' (L.hT.mon' ζ)).finrank]; simp [L.hT.deg])).1 inj r
lemma enc_pol {p : E[X]} {n w k} (h : p.natDegree ≤ k) (l : k < n ∧ n ≤ 2 * w) : ∃ m : Ln, m.size = w ∧ dPol toE (syL m n) 0 n = p := by
  obtain ⟨f, rfl⟩ := pol_onto (n := n) (degree_le_natDegree.trans_lt (by exact_mod_cast h.trans_lt l.1))
  exact (enc_sy f w).imp fun m a => ⟨a.1, sum_congr rfl fun e j => by
    have := mem_range.1 j; rw [zero_add, a.2 _ _ this (by omega)]⟩
/-- every column of the table can be opened -/
def Lt (nm : ℕ → Tm) (o d r n : ℕ) : Prop := ∀ x < n, ∃ c, tb (nm (o + x >>> d)) d (lanes r) x = some (pad c (lanes r))
lemma enc_tb (o d mt r) (v : Fin (mt * 2 ^ d) → Fin r → E) : ∃ nm, dTb toE o d r _ nm = (v, fun _ => True) ∧ Lt nm o d r (mt * 2 ^ d) :=
  have ⟨_, nm, c, _, a, b⟩ := commit (fun _ => default) 0 0 o d mt r v; ⟨nm, a, fun x l => ⟨c x, (b x l).1⟩⟩
variable {X S0 : Type} {s : Sh} {N : Env E F (Fin 128) s} {front : X → Pt S0} {ck val W}
set_option maxHeartbeats 400000 in
theorem walk_w (f : s.fit = true) (I : IsV s N) {st} {Φ : Tr → S0 → Prop} (hf : ∀ m : Ln, m.size = 2 * s.pE → FW s.fr 2 (front st) fun τ o => τ.1.M[2]! = m ∧ Φ τ o)
    (cl n0 c0) : FW s.rounds.tail 1 ((N.t3 front ck val W).treeW s.eps cl st (dTb toE 1 s.d _ _ n0) (dPin _ c0)) fun τ a => τ.2 0 = n0 ∧ τ.1.C[0]! = c0 → Ref s τ →
      (Lt (τ.2 1) 0 s.d2 s.rE s.n2 ∧ Lt (τ.2 (s.iZ + 1)) 0 s.d2 s.rL s.n2) ∧ (∑ e : Fin s.mu, τ.1.m s.iP e • aeval (Fold.th N.L1.T (ze s τ.1)) (N.L1.Xs e)) =
        Ring.inverse (N.L1.el (ze s τ.1) fun c => τ.1.c s.iZ (8 + s.p + c)) ∧ ∃ o, Φ τ o ∧ a = leafT N toE front ck val W (fun _ => st) τ o fun _ => cl := by
  have ft := fits f
  have m2 : 0 < s.M2 := Nat.two_pow_pos _
  rw [show s.rounds.tail = _ :: (s.fr ++ (.replicate 7 _ ++ _ :: _ :: _ :: _ :: (.replicate s.nh _ ++ ([_, _] ++ [_, _, _])))) by
    simp only [Sh.rounds, Sh.fr, List.append_assoc, List.cons_append, List.nil_append]; rfl, T3.treeW]
  split; swap; · rename_i n; exact .dead fun τ a r => (n (a.2 ▸ r.1)).elim
  refine .roundC (fun x => dPin _ (.ofFn x)) fun vE => ?_
  obtain ⟨n1, e1, l1⟩ := enc_tb 0 s.d2 s.mt2 _ vE
  refine ⟨_, n1, Array.size_replicate (v := 0), fun x1 => ?_⟩
  split; swap; · rename_i n; exact .dead fun τ a _ r => (n (a.2.2 ▸ r.2.1)).elim
  refine .free fun yE => ?_
  obtain ⟨mE, sE, rfl⟩ := enc_fin yE
  refine (hf _ sE).bind fun o => .at' (j := s.iF) (by simp [Sh.fr, Sh.iF, Sh.iC, Sh.iU, Sh.iT, Sh.iH, Sh.iE, Sh.iN]; omega) ?_
  have one : ∀ y, ∃ m : Ln, m.size = 2 ∧ mL m 0 = y := fun y => (enc_el (fun _ => y) 1).imp fun _ a => ⟨a.1, a.2 0 one_pos⟩
  refine (FW.iter rfl (mL · 0) one 7 _ _ (fun b x m => - (N.L1.B.fr ^ 2 ^ (b.rev : ℕ)) m + x * m) _ fun _ _ _ _ => by rw [sub_eq_add_neg, add_assoc]; rfl).bind fun f => ?_
  refine .at' (j := s.iZ) rfl (.round rfl (fun x => ((Array.ofFn x)[0]!, dGam (Fin s.p) (·.1) s.p _ 8 (.ofFn x))) fun ⟨h, hh⟩ => ?_)
  obtain ⟨m2, s2, rfl⟩ := enc_pol (n := 8 * s.J) (w := 4 * s.J) (hh.trans_eq N.h1.2.2) (by omega)
  refine ⟨m2, fun _ => .leaf, s2, fun x2 => ?_⟩
  split; swap; · rename_i n; exact .dead fun τ a _ _ _ _ r => (n (a.2.2 ▸ r.2.2.1)).elim
  refine .roundC (fun x => dPin _ (.ofFn x)) fun vL => ?_
  obtain ⟨n3, e3, l3⟩ := enc_tb 0 s.d2 s.mt2 _ vL
  refine ⟨_, n3, Array.size_replicate (v := 0), fun x3 => ?_⟩
  dsimp only
  split; swap; · rename_i n; exact .dead fun τ a _ _ _ _ _ r => (n (a.2.2 ▸ r.2.2.2.1)).elim
  refine .round1 rfl (fun m j => mL m j) (fun x => dPos _ _ (.ofFn x)) enc_fin fun m4 n4 x4 => .round1 rfl (fun m j => mL m j) (fun x => (Array.ofFn x)[0]!) enc_fin fun m5 n5 x5 => ?_
  refine (FW.iter rfl (fun m (j : Fin 6) => mL m j) enc_fin _ _ _ (fun _ x m => w6 x m) _ fun _ _ _ _ => rfl).bind fun e => .at' (j := s.iP) (by simp [Sh.iP, Sh.iS]) ?_
  refine .round rfl (fun x => (Array.ofFn x)[0]!) fun y6 => ?_
  obtain ⟨eh, e6⟩ := xs_onto N.L1 (Array.ofFn x2)[0]! (Ring.inverse (N.L1.el _ fun c => (Array.ofFn x2)[8 + s.p + c]!))
  obtain ⟨m6, s6, k6⟩ := enc_el (fun i => if h : i < s.mu then eh ⟨i, h⟩ else y6) (s.mu + 1)
  obtain rfl : (fun e : Fin s.mu => mL m6 e) = eh := funext fun e => (k6 e (by omega)).trans (dif_pos e.2)
  obtain rfl : mL m6 s.mu = y6 := (k6 _ (by omega)).trans (dif_neg (by omega))
  refine ⟨m6, fun _ => .leaf, s6, fun x6 => .round1 rfl (fun m => mL m 0) (fun x => (Array.ofFn x)[0]!) one fun m7 n7 x7 => ?_⟩
  refine .round rfl (fun x => (Array.ofFn x)[0]!) fun ⟨h, hh⟩ => ?_
  obtain ⟨m8, s8, rfl⟩ := enc_pol (n := 8 * s.J2 - 1) (w := 4 * s.J2) (hh.trans_eq N.h2.2.2) (by omega)
  refine ⟨m8, fun _ => .leaf, s8, fun x8 => ?_⟩
  dsimp only
  split; swap; · rename_i n; exact .dead fun τ a _ _ _ _ _ _ _ _ _ _ _ r => (n (a.2.2 ▸ r.2.2.2.2)).elim
  refine .round rfl (fun x (l : Fin 2) => dGam _ (ix2 s.pE s.pL) s.np s.M2 (8 + l * (s.np + s.M2)) (.ofFn x)) fun ⟨y', hy⟩ => ?_
  obtain ⟨m9, s9, rfl⟩ : ∃ m : Ln, m.size = 2 * s.M2 - 2 ∧ dY N _ (dPol toE (syL m8 (8 * s.J2 - 1)) 0 (8 * s.J2 - 1)) m = y' := by
    obtain ⟨d, rfl⟩ := (N.L2.el_bij _).2 y'
    obtain ⟨m, a, b⟩ := enc_el (fun i => if h : i < s.M2 then d ⟨i, h⟩ else 0) (s.M2 - 1)
    have k : d = fun c : Fin s.M2 => if c + 1 < s.M2 then mL m c else d ⟨s.M2 - 1, by omega⟩ := funext fun c => by
      split
      · exact ((b c (by omega)).trans (dif_pos c.2)).symm
      · exact congrArg d (Fin.ext (by have := c.2; dsimp only; omega))
    refine ⟨m, by omega, ?_⟩
    rw [dY, ← show _ = aeval _ _ from hy, show (N.t3 front ck val W).L2.top _ (N.L2.el _ d) = _ from (congrArg _ (congrArg _ k)).trans (top_el I.s2 _ _ _), ← k]
  refine ⟨m9, fun _ => .leaf, s9, fun x9 => .round rfl (fun x => dPos _ _ (.ofFn x)) fun ⟨z, hz⟩ => ?_⟩
  obtain ⟨m, sm, rfl⟩ : ∃ m : Ln, m.size = 4 * s.G2 - 1 ∧ (fun l : Fin 2 => dPol toE (syL m (2 * (4 * s.G2 - 1))) (l * (4 * s.G2 - 1)) (4 * s.G2 - 1)) = z := by
    choose g hg using fun l : Fin 2 => pol_onto (n := 4 * s.G2 - 1) (hz l)
    generalize 4 * s.G2 - 1 = k at hg ⊢
    refine (enc_sy (fun i => if i < k then g 0 i else g 1 (i - k)) k).imp fun m a => ⟨a.1, funext fun l => Eq.trans (sum_congr rfl fun e j => ?_) (hg l)⟩
    have := mem_range.1 j
    fin_cases l <;> simp (disch := omega) [a.2, this]
  refine ⟨m, fun _ => .leaf, sm, fun x => .ret ?_⟩
  obtain ⟨e1', e2⟩ := e; obtain ⟨f1, f2⟩ := f
  dsimp only
  clear hy hz k6
  generalize Array.ofFn x1 = c1, Array.ofFn x2 = c2, Array.ofFn x3 = c3, Array.ofFn x4 = c4, Array.ofFn x5 = c5, Array.ofFn x6 = c6, Array.ofFn x7 = c7,
    Array.ofFn x8 = c8, Array.ofFn x9 = c9, Array.ofFn x = c at e6 ⊢
  rintro τ ⟨rfl, -, rfl⟩ ⟨rfl, -, rfl⟩ ⟨rfl, -, rfl⟩ ⟨rfl, -, rfl⟩ ⟨rfl, -, rfl⟩ ⟨a, b⟩ ⟨rfl, -, rfl⟩ ⟨rfl, -, rfl⟩ ⟨-, rfl, rfl⟩ ⟨rfl, -, rfl⟩ ⟨c, d⟩ ⟨rfl, u⟩ ⟨-, rfl, rfl⟩ ⟨rfl, rfl⟩ -
  obtain rfl := funext a; obtain rfl := funext c; subst b d
  refine ⟨⟨l1, l3⟩, e6, o, u, ?_⟩
  rw [leafT, show dTb toE 0 s.d2 s.rE s.n2 _ = _ from e1, show dTb toE 0 s.d2 s.rL s.n2 _ = _ from e3]
  rfl
variable (s) in
/-- V refuses no coin -/
def Free (t : Tx) : Prop := frontOk s t = true ∧ refuse s t = true ∧ range s t = true ∧
  ∀ f : s.fit = true, IsUnit ((envV f).L1.el (ze s t) fun c => t.c s.iZ (8 + s.p + c))
variable (s) in
def Live (τ : Tr) : Prop := Lt (τ.2 0) 1 s.d s.RD s.n1 ∧ Lt (τ.2 1) 0 s.d2 s.rE s.n2 ∧ Lt (τ.2 (s.iZ + 1)) 0 s.d2 s.rL s.n2
lemma ref_of {τ : Tr} (v : refuse s τ.1 = true) : Ref s τ := by
  simp only [refuse, Bool.and_eq_true, nall, deg4_iff] at v
  obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := v
  exact ⟨fun j => a j j.2, fun j => by simpa [pin2, dPin, Tx.c] using b j (by unfold Sh.np; omega), c,
    fun j => by simpa [pin2, dPin, Tx.c] using b (s.pE + j) (by unfold Sh.np; omega), d⟩
lemma verd {l : List Bool} (h : ∀ v ∈ l, v = true) : verdict l = 0 := if_pos (List.all_eq_true.2 h)
attribute [local irreducible] front2 parseF lkM envV back Lv.init T3.treeW refuse range verdict Lt frontOk leafT in
/-- **Completeness of the tests.**  Cells that meet the rows; messages and tables round by round, for all coins and tops -/
theorem alg_complete {m : Img} (h : m.Ok) (x cel : ℕ → TowerField.K) (hs : ∀ j, cnOf m.l ≤ j / 1024 ∨ m.s.RD ≤ j % 1024 → cel j = 0#64)
    (R : RelF m.b (parseF m.b) (cnOf m.l) (vOf (cnOf m.l) m.lk cel) x) : HW m.s.rounds 0 fun τ => Free m.s τ.1 → Live m.s τ ∧
      ((∀ i < 4, x i = (τ.1.M[0]!)[i]!.toBitVec) → ∀ col, Opd m.s τ col → verdict (alg m.s m.b τ.1 col) = 0) := by
  obtain ⟨⟨f, l⟩, -⟩ := Img.adm h
  have e : cnOf m.l = 2 * (2 ^ m.l[8]! * m.l[0]!) := Nat.mul_assoc ..
  obtain ⟨β, rfl⟩ := celOf_onto (RD := m.s.RD) cel (e ▸ hs)
  have w := (envV f).completeW (front := fun x => ((ax _ _).fr m.b (cnOf m.l) m.lk x).run) (ck := (·.ok)) (val := (·.v)) (W := Ws (ax (parseF m.b).d.NI m.s.CBn).nC)
    h.2.2.2 (by have := fits f; omega) x (fun p => (envV f).L1.B.e.equivFun.symm (β p)) (by
      simp only [CommitFirst.Lv.tv, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
      have w := h.2.1
      rw [e] at w R ⊢
      exact (front_sym _ (e ▸ le_clog _) w h.2.2.1 l x β).2 R)
  obtain ⟨n0, e0, l0⟩ := enc_tb 1 m.s.d m.s.mt m.s.RD fun i r => ((envV f).L1.row (fun p => (envV f).L1.B.e.equivFun.symm (β p)) r).eval ((envV f).om i)
  replace e0 : dTb toE 1 m.s.d m.s.RD m.s.n1 n0 = (fun (i : Fin m.s.n1) r => ((envV f).L1.row (fun p => (envV f).L1.B.e.equivFun.symm (β p)) r).eval ((envV f).om i), fun _ => True) := e0
  rw [← e0] at w
  rw [show m.s.rounds = { w := 4 + 4 * m.s.mt, n := 2 * m.s.p } :: m.s.rounds.tail by simp [Sh.rounds], HW]
  refine ⟨_, n0, Array.size_replicate (v := 0), fun c => ((walk_w (front := fun x => ((ax _ _).fr m.b (cnOf m.l) m.lk x).run) (st := x) f (isV f) (front_fw m.s m.b _ m.lk rfl x) _ n0 (.ofFn c)).close
    (w _)).mono ?_⟩
  rintro τ ⟨_, p, q⟩ a ⟨v0, v1, r, un⟩
  have rf := ref_of v1
  obtain ⟨l1, iv, ⟨o1, o2, o3, o4, o5⟩, u, rfl⟩ := q a.2 rf
  refine ⟨⟨by rw [a.2.1]; exact l0, l1⟩, fun hx col O => verd (List.forall_mem_cons.2 ⟨v0, ?_⟩)⟩
  obtain ⟨u1, u2, u3, u4, u5⟩ := u hx
  obtain rfl := eq_true (u5 v0); obtain rfl := funext u2; obtain rfl := funext u3; obtain rfl := funext u4; cases u1
  exact leaf_back (front := fun x => ((ax _ _).fr m.b (cnOf m.l) m.lk x).run) (ck := (·.ok)) (val := (·.v)) (W := Ws (ax (parseF m.b).d.NI _).nC) (dX := fun _ => x) f (isV f) r O (o := m.out τ.1) trivial rfl (fun p u => congrArg (_ * · * _) ((congrFun (hx_eq fun _ => rfl) _).trans
    (by simp [gt, getElem!_def]; split <;> simp [*]; rfl))) v1 rf (by rw [iv]; exact Ring.inverse_mul_cancel _ (un f)) p
end CommitFirst.ByteVerifier
#print axioms CommitFirst.ByteVerifier.alg_complete
