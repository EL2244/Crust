import TowerZeroKnowledge.MaskedTopFoldProver
import TowerZeroKnowledge.LeafHiding
/-! The whole prover of the masked top (D'' and the opened columns in clear) and its runs on fixed coins. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open PT AV
variable {K Msg Cell S : Type} [Field K] [Fintype K] [CharP K 2] [Fintype Cell]
namespace MkT
variable {P : Slot K} (Z : MkT K Cell P) (N : Core K Msg Cell S) (dX : S → T3 K) (dL : S → ℕ → K × K) (x : S) (enc : List K → Msg) (Fq : Subfield K) (Mc Ac Rc : ℕ → Prop) (JR : Finset ℕ) (p0 : ℕ)
  (η : N.L0.H) (f p : ℕ → K)
def prw (q : ℕ) (g : ℕ → K) : K := mle ((N.L0.eta η q).drop 8) g
/-- the 256 rows at pin q -/
def PR (q ρ : ℕ) : K := if ρ < 128 then prw N η q fun c => f (ρ + 128 * c) else prw N η q p
def slp (R : ℕ → ℕ → K) (rs : List K) (q : ℕ) : K := mle (((N.L0.eta η q).take 8).drop (rs.length + 1)) fun i => folds rs (R q) (2 * i + 1) - folds rs (R q) (2 * i)
def pinm (R : ℕ → ℕ → K) : List K := vec N.L0.np (fun q => mle ((N.L0.eta η q).take 8) (R q)) ++ vec N.L0.np (slp N η R [])
def D2 (z : List K) (y : K) (c : ℕ) : K := folds z f c + y * (p c - folds z f c)
def colT (a : ℕ) : List K := vec 128 (fun ρ => N.L0.c.enc a fun I => f (ρ + 128 * I)) ++ [N.L0.c.enc a p]
/-- two of the prover's three rank tests (the other is T4') -/
def TTests (o : O2 K) : Prop := (∀ a b, ∃ T ⊆ JR, ∑ i ∈ T, o.2.1.2 i = a ∧ ∑ i ∈ T, folds o.2.2 o.2.1.1 (i / 128) * eqT o.2.2 (i % 128) = b) ∧ ∀ a, ∃ e : ℕ → Fq, ∑ ρ ∈ range 128, eqT o.2.2 ρ * e ρ = a
def T4' (w : N.L0.Q) : Prop := ∀ (a : ℕ → Fq) (b : ℕ → K), ∃ g : ℕ → Fq, (∀ c, g c ≠ 0 → Mc c) ∧ (∀ y ∈ N.L0.ps w, N.L0.c.enc y (g ·) = a y) ∧ ∀ q < N.L0.np, prw N η q (g ·) = b q
noncomputable def JJoin := join enc (Z.P0 N dX dL x (eqT · p0 ≠ 0) enc f p (slp N η (PR N η f p)))
  (Z.V7 N dX dL x ⟨N.L0.eta η, N.dK (enc (pinm N η (PR N η f p))), sh N.L0.np (N.dK (enc (pinm N η (PR N η f p))))⟩)
noncomputable def m8 (o : O2 K) (F : Val K) : List K := [ip N.L0.nv (folds o.2.2 o.2.1.1) (folds o.2.2 f), ip N.L0.nv (fun i => cf F i - folds o.2.2 o.2.1.1 i) fun i => p i - folds o.2.2 f i] ++
  vec N.L0.np (slp N η (PR N η f p) o.2.2)
/-- All later words, trees and coins are functions of D'', the columns and the public state. -/
noncomputable def prover : PT K Cell Unit := chal N.L0.pin fun η => .send (pinm N η (PR N η f p)) <| (Z.JJoin N dX dL x enc p0 η f p).bind fun o => check (TTests Fq JR o.1) <|
  .send (m8 N η f p o.1 o.2.2.2.1) <| chal N.L0.fch fun z => check (z ≠ 0 ∧ z ≠ 1) <| .send (vec N.L0.c.k (D2 f p o.1.2.2 z)) <| chal N.L0.qch fun w => check (T4' N Fq Mc η w.1) <|
  .send ((N.L0.ps w.1).map fun a => colT N f p a.1).flatten (.ret ())
def I1 : List ℕ := N.Y.tL Z.ni Z.kl 3 ++ (tT Z.kt Z.kp (P.ln + Z.lb) 0 ++ [])
/-- side conditions: M low, A pad, R ring columns -/
structure TZ : Prop where
  pl : ∀ J, Mc (J / 2) ∨ Ac (J / 2) ∨ Rc (J / 2) → (∀ j c, P.pl j c ≠ some J) ∧ ∀ l I n, N.Y.pl l (Z.fi I).1 (Z.fi I).2.1 (Z.fi I).2.2 n ≠ some J
  w1 : ∀ r J, Mc (J / 2) ∨ Ac (J / 2) → Z.w1 r J = 0
  ug : ∀ u, N.sp.ug u < 64
  sq : ∀ i < Z.k4 + 14, Ac (Z.sq i) ∧ ∀ j < Z.k4 + 14, Z.sq j = Z.sq i → j = i
  k : Z.k3 = 4 + (3 * P.ln + (3 * P.n + (2 + 2 * P.no))) ∧ Z.k4 = Z.k3 + 28 ∧ N.L0.c.k ≤ 2 ^ N.L0.nv ∧ 7 + N.L0.nv = 6 + N.nJ ∧ 7 + (P.ln + Z.lb) + 5 ≤ Z.nr ∧ p0 < 2 ^ P.n
  cols : ∀ c, (Mc c ∨ Ac c ∨ Rc c → c < N.L0.c.k) ∧ ¬ (Mc c ∧ Ac c)
  jr : ∀ i ∈ JR, Rc (i / 128)
  len : ∀ η, ∀ q < N.L0.np, (N.L0.eta η q).length = 8 + N.L0.nv
  tf : Indep N.TF ∧ (∀ a c, Bit (N.cd a c)) ∧ (∀ a ∈ Fq, a = ∑ c ∈ range 32, N.TF c * N.cd a c) ∧ (∀ c < 32, N.TF c ∈ Fq) ∧ ∀ a I, N.L0.c.gen a I ∈ Fq
structure Run (cs : ℕ → Cell) (X1 X2 : List (List (Tg K))) (o1 : O1 K) (b1 : B1 K P.n) (o2 : O2 K) (F : Val K) : Prop where
  a : play (fx cs) (Z.q1 N dX x (N.bits f)) [[], []] = some ([[], []] ++ X1, o1)
  b : play (fx cs) (join enc ((Z.q1 N dX x (N.bits f)).map (ap (pa P.n Z.sw (d1 (P := P) N dX x f)))) (Z.V1 N dL x)) [[], []] = some ([[], []] ++ X1.map (·.map (ap (pa P.n Z.sw (d1 (P := P) N dX x f)))), o1, b1)
  c : play (fx cs) (Z.q2 N dX x (eqT · p0 ≠ 0) f (slp N η (PR N η f p)) o1 fun be => cf (FF b1 be).1) ([[], []] ++ X1) = some ([[], []] ++ X1 ++ X2, o2)
  d : ∃ st, st.2.2.1 = F ∧ play (fx cs) (Z.JJoin N dX dL x enc p0 η f p) [[], []] = some ([[], []] ++ (X1.map (·.map (ap (pa P.n Z.sw (d1 (P := P) N dX x f)))) ++ X2.map (·.map (ap (pa N.L0.nv Z.sq p)))), o2, st)
  e : F 0 = ip N.L0.nv (folds o2.2.2 o2.2.1.1) (folds o2.2.2 f) + ip N.L0.nv (cf F) p
variable {Z N dX dL x enc Fq Mc Ac Rc JR p0 η f p} {f' p' : ℕ → K}
theorem q1_sy {W W'} : Sy (Z.q1 N dX x W) (Z.q1 N dX x W') fun u v a b => (a = b ∧ ∀ j J, (∀ l I n, N.Y.pl l (Z.fi I).1 (Z.fi I).2.1 (Z.fi I).2.2 n ≠ some J) → (a.1 j).w J = 0) ∧
    TS (Z.I1 N) (N.Y.WE Z.fi N.nJ W W' ∧ ∀ J < 2 ^ (P.ln + Z.lb), P.pair (dX x) N.nJ W Z.a Z.lb J = P.pair (dX x) N.nJ W' Z.a Z.lb J) True u v :=
  Sy.bind (.chal fun _ => Sys.qlayers_sy 3 _) fun _ _ _ _ _ y => .chal fun _ => (qtree_sy _ _).bind fun _ _ _ _ _ z =>
    .ret ⟨⟨by rw [y.1.1, z.1], y.1.2⟩, (y.2.mono And.left).app ((z.2.mono fun e => funext fun J => by unfold trunc; split_ifs with a; exacts [by beta_reduce; rw [e.2 J a], rfl]).app .nil)⟩
theorem fold_col {A : ℕ → K} {C : ℕ → Prop} (a : ∀ i, C (i / 128) → A i = 0) (e : ∀ i, ¬ C (i / 128) → f i = f' i) (m) {rs : List K} (l : rs.length ≤ 7) : ip m (folds rs A) (folds rs f) = ip m (folds rs A) (folds rs f') :=
  sum_congr rfl fun j _ => by
    have k : ∀ i ∈ range (2 ^ rs.length), (i + 2 ^ rs.length * j) / 128 = j / 2 ^ (7 - rs.length) := fun i m => by
      rw [show 128 = 2 ^ rs.length * 2 ^ (7 - rs.length) by rw [← pow_add, Nat.add_sub_cancel' l]; rfl, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (mem_range.mp m), zero_add]
    by_cases c : C (j / 2 ^ (7 - rs.length))
    · rw [folds_eq rs A, sum_eq_zero fun i m => by rw [a _ (k i m ▸ c), mul_zero], zero_mul, zero_mul]
    · rw [folds_eq rs f, folds_eq rs f', sum_congr rfl fun i m => by rw [e _ (k i m ▸ c)]]
variable (z : Z.TZ N Fq Mc Ac Rc JR p0)
include z
theorem bits_eq {C : ℕ → Prop} (e : ∀ i, ¬ C (i / 128) → f i = f' i) {J} (n : ¬ C (J / 2)) (u) : f (N.sp.ug u + 64 * J) = f' (N.sp.ug u + 64 * J) := e _ (by have := z.ug u; rwa [show (N.sp.ug u + 64 * J) / 128 = J / 2 by omega])
theorem env_eq (e : ∀ i, ¬ (Mc (i / 128) ∨ Ac (i / 128) ∨ Rc (i / 128)) → f i = f' i) : P.env (dX x) N.nJ (N.bits f) = P.env (dX x) N.nJ (N.bits f') ∧ N.Y.WE Z.fi N.nJ (N.bits f) (N.bits f') := by
  have k : ∀ o, (∀ J, Mc (J / 2) ∨ Ac (J / 2) ∨ Rc (J / 2) → o ≠ some J) → rd N.nJ (N.bits f) o = rd N.nJ (N.bits f') o := fun o h => funext fun u => by
    cases o with | none => rfl | some J => simp only [rd, Core.bits, bits_eq z (C := fun c => Mc c ∨ Ac c ∨ Rc c) e fun y => h J y rfl]
  exact ⟨funext₃ fun j c u => by rw [Slot.env, Slot.env, k _ fun J y => (z.pl J y).1 _ _], fun l I => by funext n; rw [Sys.wv, Sys.wv, k _ fun J y => (z.pl J y).2 _ _ _]⟩
theorem q2_sy {T0 sl sl' o κ κ'} (so : ∀ j J, (∀ l I n, N.Y.pl l (Z.fi I).1 (Z.fi I).2.1 (Z.fi I).2.2 n ≠ some J) → ((o : O1 K).1 j).w J = 0) : Sy (Z.q2 N dX x T0 f sl o κ) (Z.q2 N dX x T0 f' sl' o κ') fun u v a b =>
    (a = b ∧ T0 a.1.1 ∧ a.1.1.length = P.n ∧ a.1.2.length = P.ln ∧ a.2.2.length = 7 ∧ ∀ i, Mc (i / 128) ∨ Ac (i / 128) → a.2.1.1 i = 0 ∧ a.2.1.2 i = 0) ∧
    TS (List.range' 0 (Z.k4 + 14)) (κ = κ' ∧ ∀ i, ¬ (Mc (i / 128) ∨ Ac (i / 128)) → f i = f' i) ((∀ i < 2, mle a.1.1 (P.val (P.fenv (dX x) N.nJ (N.bits f) a.1.2) i) = mle a.1.1 (P.val (P.fenv (dX x) N.nJ (N.bits f') a.1.2) i)) ∧
      (∀ c < 32, sW N.nJ a.2.1.2 (fun i => N.cd (f i)) c = sW N.nJ a.2.1.2 (fun i => N.cd (f' i)) c) ∧ ∀ rs, ∀ q < N.L0.np, sl rs q = sl' rs q) u v := by
  simp only [q2, PT.bind, chal_bind, PT.bind_assoc]
  refine .send (by simp [pdw]) (.chal fun b => Slot.qpost_sy.bind ?_)
  rintro _ _ g _ _ ⟨⟨rfl, t0, l1, l2, sg⟩, t1⟩
  have sp : ∀ J, Mc (J / 2) ∨ Ac (J / 2) → ∀ k, (if k = 0 then ⟨k, g.1.1.U, g.1.1.w, g.1.1.pb⟩ else if k = 1 then ⟨k, 0, Z.w1 g.1.2, 0⟩ else ⟨k, (o.1 (k - 2)).U, (o.1 (k - 2)).w, 0⟩ : Pair K).w J = 0 := fun J y k => by
    have := z.pl J (y.imp_right .inl); split_ifs; exacts [sg J this.1, z.w1 _ J y, so _ J this.2]
  refine qbatch_sy.bind ?_
  rintro _ _ e _ _ ⟨⟨rfl, se⟩, t2⟩
  replace se := fun i (y : Mc (i / 128) ∨ Ac (i / 128)) => se i (sp _ (by rwa [Nat.div_div_eq_div_mul]))
  refine (rT_sy (E2 := ∀ rs, ∀ q < N.L0.np, sl rs q = sl' rs q) fun rs => TS.clw fun y i l => y rs i (by split_ifs at l <;> omega)).bind ?_
  rintro _ _ c _ _ ⟨rfl, l3, t3⟩
  refine .chal fun _ => .ret ⟨⟨rfl, t0, l1, l2, l3, se⟩, ?_⟩
  rw [z.k.2.1] at t3 ⊢; rw [z.k.1] at t2 t3 ⊢
  generalize 3 * P.ln + (3 * P.n + (2 + 2 * P.no)) = A at *
  rw [show 4 + A + 28 + 14 = 4 + (A + (28 + 14)) by omega, ← List.range'_append_1, ← List.range'_append_1, ← List.range'_append_1]
  simp only [List.append_nil, zero_add]
  refine TS.app ?_ ((t1.mono (fun y => ⟨(env_eq z fun i n => y.2 i fun k => n (k.imp_right .inl)).1, by rw [y.1]⟩) And.left).app
    ((t2.mono (fun y k J u => (Classical.em _).imp (sp J · k) fun n => by rw [bits_eq z (C := fun c => Mc c ∨ Ac c) y.2 n]) (·.2.1)).app (t3.mono (fun y m rs l => fold_col (C := fun c => Mc c ∨ Ac c) (fun i k => (se i k).1) y.2 _ l) (·.2.2))))
  generalize 11 = n
  refine TS.pdw fun y => funext fun i => congrArg (ip n _) (funext fun u => ?_)
  unfold Sf; refine sum_congr rfl fun J _ => ?_
  by_cases n : Mc (J / 2) ∨ Ac (J / 2)
  · rw [so _ J (z.pl J (n.imp_right .inl)).2, zero_mul, zero_mul]
  · simp only [Core.bits, bits_eq z (C := fun c => Mc c ∨ Ac c) y.2 n]
variable {ε : ℝ} (h : Z.OK N ε) (hd : ∀ m, N.dK (enc m) = (m.getD · 0)) (H : Z.Hon N dX dL x f) {cs : ℕ → Cell}
include h hd H
theorem run_mk {X1 o1} (a : play (fx cs) (Z.q1 N dX x (N.bits f)) [[], []] = some ([[], []] ++ X1, o1)) : ∃ b1, ∀ η p,
    (play (fx cs) (Z.q2 N dX x (eqT · p0 ≠ 0) f (slp N η (PR N η f p)) o1 fun be => cf (FF b1 be).1) ([[], []] ++ X1) = none → play (fx cs) (Z.JJoin N dX dL x enc p0 η f p) [[], []] = none) ∧
    ∀ X2 o2, play (fx cs) (Z.q2 N dX x (eqT · p0 ≠ 0) f (slp N η (PR N η f p)) o1 fun be => cf (FF b1 be).1) ([[], []] ++ X1) = some ([[], []] ++ X1 ++ X2, o2) → ∃ F, Z.Run N dX dL x enc p0 η f p cs X1 X2 o1 b1 o2 F := by
  have j := ((q1_fq h hd H).map.join.2 (fx cs) [[], []]).1
  rw [play_map cs _ _ [[], []] _ (by rfl), a, Option.map_some, Option.map_eq_some_iff] at j
  obtain ⟨⟨_, _, b1⟩, j, e⟩ := j
  cases e
  refine ⟨b1, fun η p => ?_⟩
  have k := (P0_fq (T0 := (eqT · p0 ≠ 0)) (p := p) (sl := slp N η (PR N η f p)) h hd z.tf.2.1 H z.k.2.2.2.2.1 z.k.2.2.2.1
    ⟨N.L0.eta η, N.dK (enc (pinm N η (PR N η f p))), sh N.L0.np (N.dK (enc (pinm N η (PR N η f p))))⟩).join.2 (fx cs) [[], []]
  rw [← JJoin, P0, play_bind, j, Option.bind_some, play_map cs _ _ ([[], []] ++ X1) _ (by simp)] at k
  refine ⟨fun c => by rw [c] at k; simpa using k.1, fun X2 o2 c => ?_⟩
  rw [c, Option.map_some, Option.map_eq_some_iff] at k
  obtain ⟨⟨⟨_, _, st⟩, d, e⟩, k⟩ := k
  cases e
  exact ⟨_, a, j, c, ⟨st, rfl, by simpa using d⟩, (k _ d).2.2⟩
theorem run_ex (n : play (fx cs) (Z.JJoin N dX dL x enc p0 η f p) [[], []] ≠ none) : ∃ X1 X2 o1 b1 o2 F, Z.Run N dX dL x enc p0 η f p cs X1 X2 o1 b1 o2 F := by
  cases a : play (fx cs) (Z.q1 N dX x (N.bits f)) [[], []] with
  | none =>
    have j := ((q1_fq h hd H).map.join.2 (fx cs) [[], []]).1
    have k := ((P0_fq (T0 := (eqT · p0 ≠ 0)) (p := p) (sl := slp N η (PR N η f p)) h hd z.tf.2.1 H z.k.2.2.2.2.1 z.k.2.2.2.1
      ⟨N.L0.eta η, N.dK (enc (pinm N η (PR N η f p))), sh N.L0.np (N.dK (enc (pinm N η (PR N η f p))))⟩).join.2 (fx cs) [[], []]).1
    rw [play_map cs _ _ [[], []] _ (by rfl), a, Option.map_none, Option.map_eq_none_iff] at j
    rw [← JJoin, P0, play_bind, j, Option.bind_none, Option.map_eq_none_iff] at k; exact (n k).elim
  | some o =>
    obtain ⟨X1, e⟩ := play_pre _ _ _ _ a
    obtain ⟨b1, k⟩ := run_mk z h hd H (X1 := X1) (o1 := o.2) (by rw [a, e])
    obtain ⟨u, c⟩ := Option.ne_none_iff_exists'.mp (mt (k η p).1 n)
    obtain ⟨X2, e'⟩ := play_pre _ _ _ _ c
    obtain ⟨F, r⟩ := (k η p).2 X2 u.2 (by rw [c, e'])
    exact ⟨_, _, _, _, _, F, r⟩
theorem run_sync {X1 X2 o1 b1 o2 F} (r : Z.Run N dX dL x enc p0 η f' p' cs X1 X2 o1 b1 o2 F) (p) : ∃ Y1 Y2 b F', Z.Run N dX dL x enc p0 η f p cs Y1 Y2 o1 b o2 F' := by
  rcases q1_sy (W := N.bits f) cs [[], []] _ rfl with y | ⟨Y1, _, _, _, a, a', l, _, ⟨rfl, so⟩, -⟩
  · cases r.a.symm.trans y.2
  cases List.append_cancel_left (congrArg (·.1) (Option.some.inj (r.a.symm.trans a'))); cases r.a.symm.trans a'
  obtain ⟨b, k⟩ := run_mk z h hd H a
  rcases q2_sy z so cs ([[], []] ++ Y1) ([[], []] ++ X1) (by simp [l]) with y | ⟨Y2, _, _, _, c, c', _, _, ⟨rfl, -⟩, -⟩
  · cases r.c.symm.trans y.2
  cases congrArg (·.2) (Option.some.inj (r.c.symm.trans c'))
  obtain ⟨F', r'⟩ := (k η p).2 _ _ c
  exact ⟨_, _, _, _, r'⟩
end MkT
end TowerProofs
