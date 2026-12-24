import TowerZeroKnowledge.ListPhaseCompleteness
/-! THEOREM for the masked top with any list phase: perfect witness independence against every strategy. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open PT AV
open MkT (O2 d1 prw PR slp pinm D2 colT TTests T4' m8 fold_col)
variable {K Msg Cell S : Type} [Field K] [Fintype K] [CharP K 2] [Fintype Cell]
namespace MkG
section
variable {P : Slot K} (Z : MkG K Cell P) (N : Core K Msg Cell S) (dX : S → T3 K) (pre : S → IP Msg Cell ((ℕ → Cm K × AV K P.n) × List (AV K P.n))) (Rel : S → (ℕ → T2 K) → Prop) (Y : Pre K Cell) (x : S) (enc : List K → Msg) (Fq : Subfield K) (Mc Ac Rc : ℕ → Prop) (JR : Finset ℕ) (p0 : ℕ)
  (η : N.L0.H) (f p : ℕ → K)
noncomputable def JJoin := join enc (Z.P0 N dX pre Y x (eqT · p0 ≠ 0) enc f p (slp N η (PR N η f p)))
  (Z.V7 N dX pre x ⟨N.L0.eta η, N.dK (enc (pinm N η (PR N η f p))), sh N.L0.np (N.dK (enc (pinm N η (PR N η f p))))⟩)
/-- All later words, trees and coins are functions of D'', the columns and the public state. -/
noncomputable def prover : PT K Cell Unit := chal N.L0.pin fun η => .send (pinm N η (PR N η f p)) <| (Z.JJoin N dX pre Y x enc p0 η f p).bind fun o => check (TTests Fq JR o.1) <|
  .send (m8 N η f p o.1 o.2.2.2.1) <| chal N.L0.fch fun z => check (z ≠ 0 ∧ z ≠ 1) <| .send (vec N.L0.c.k (D2 f p o.1.2.2 z)) <| chal N.L0.qch fun w => check (T4' N Fq Mc η w.1) <|
  .send ((N.L0.ps w.1).map fun a => colT N f p a.1).flatten (.ret ())
/-- side conditions: M low, A pad, R ring columns -/
structure TZ : Prop where
  pl : ∀ J, Mc (J / 2) ∨ Ac (J / 2) ∨ Rc (J / 2) → (∀ j c, P.pl j c ≠ some J) ∧ ∀ l I n, N.Y.pl l (Z.fi I).1 (Z.fi I).2.1 (Z.fi I).2.2 n ≠ some J
  w1 : ∀ r J, Mc (J / 2) ∨ Ac (J / 2) → Z.w1 r J = 0
  ug : ∀ u, N.sp.ug u < 64
  sq : ∀ i < Z.k4 + 14, Ac (Z.sq i) ∧ ∀ j < Z.k4 + 14, Z.sq j = Z.sq i → j = i
  k : Z.k3 = 4 + (3 * P.ln + (3 * P.n + (2 + 2 * P.no))) ∧ Z.k4 = Z.k3 + 28 ∧ N.L0.c.k ≤ 2 ^ N.L0.nv ∧ 7 + N.L0.nv = 6 + N.nJ ∧ 7 + Y.r + 4 + Z.nc ≤ Z.nr ∧ p0 < 2 ^ P.n
  cols : ∀ c, (Mc c ∨ Ac c ∨ Rc c → c < N.L0.c.k) ∧ ¬ (Mc c ∧ Ac c)
  jr : ∀ i ∈ JR, Rc (i / 128)
  len : ∀ η, ∀ q < N.L0.np, (N.L0.eta η q).length = 8 + N.L0.nv
  tf : Indep N.TF ∧ (∀ a c, Bit (N.cd a c)) ∧ (∀ a ∈ Fq, a = ∑ c ∈ range 32, N.TF c * N.cd a c) ∧ (∀ c < 32, N.TF c ∈ Fq) ∧ ∀ a I, N.L0.c.gen a I ∈ Fq
structure Run (cs : ℕ → Cell) (X1 X2 : List (List (Tg K))) (o1 : O1 K) (b1 : B1 K P.n) (o2 : O2 K) (F : Val K) : Prop where
  a : play (fx cs) (Z.q1 N dX Y x (N.bits f)) [[], []] = some ([[], []] ++ X1, o1)
  b : play (fx cs) (join enc ((Z.q1 N dX Y x (N.bits f)).map (ap (pa P.n Z.sw (d1 (P := P) N dX x f)))) (Z.V1 N pre x)) [[], []] = some ([[], []] ++ X1.map (·.map (ap (pa P.n Z.sw (d1 (P := P) N dX x f)))), o1, b1)
  c : play (fx cs) (Z.q2 N dX Y x (eqT · p0 ≠ 0) f (slp N η (PR N η f p)) o1 fun be => cf (Z.FF b1 be).1) ([[], []] ++ X1) = some ([[], []] ++ X1 ++ X2, o2)
  d : ∃ st, st.2.2.1 = F ∧ play (fx cs) (Z.JJoin N dX pre Y x enc p0 η f p) [[], []] = some ([[], []] ++ (X1.map (·.map (ap (pa P.n Z.sw (d1 (P := P) N dX x f)))) ++ X2.map (·.map (ap (pa N.L0.nv Z.sq p)))), o2, st)
  e : F 0 = ip N.L0.nv (folds o2.2.2 o2.2.1.1) (folds o2.2.2 f) + ip N.L0.nv (cf F) p
variable {Z N dX pre Rel Y x enc Fq Mc Ac Rc JR p0 η f p} {f' p' : ℕ → K}
theorem q1_sy (hy : Z.PreOK pre Rel Y x enc) {W W'} : Sy (Z.q1 N dX Y x W) (Z.q1 N dX Y x W') fun u v a b => (a = b ∧ ∀ j J, (∀ l I n, N.Y.pl l (Z.fi I).1 (Z.fi I).2.1 (Z.fi I).2.2 n ≠ some J) → (a.1 j).w J = 0) ∧
    TS (Z.I1 N Y) (N.Y.WE Z.fi N.nJ W W' ∧ Y.E (fun j => P.val (P.env (dX x) N.nJ W j)) fun j => P.val (P.env (dX x) N.nJ W' j)) True u v :=
  Sy.bind (.chal fun _ => Sys.qlayers_sy 3 _) fun _ _ _ _ _ y => (hy.sy _ _).bind fun _ _ _ _ _ z =>
    .ret ⟨⟨by rw [y.1.1, z.1], y.1.2⟩, (y.2.mono And.left).app ((z.2.mono And.right).app .nil)⟩
variable (z : Z.TZ N Y Fq Mc Ac Rc JR p0)
include z
theorem bits_eq {C : ℕ → Prop} (e : ∀ i, ¬ C (i / 128) → f i = f' i) {J} (n : ¬ C (J / 2)) (u) : f (N.sp.ug u + 64 * J) = f' (N.sp.ug u + 64 * J) := e _ (by have := z.ug u; rwa [show (N.sp.ug u + 64 * J) / 128 = J / 2 by omega])
theorem env_eq (e : ∀ i, ¬ (Mc (i / 128) ∨ Ac (i / 128) ∨ Rc (i / 128)) → f i = f' i) : P.env (dX x) N.nJ (N.bits f) = P.env (dX x) N.nJ (N.bits f') ∧ N.Y.WE Z.fi N.nJ (N.bits f) (N.bits f') := by
  have k : ∀ o, (∀ J, Mc (J / 2) ∨ Ac (J / 2) ∨ Rc (J / 2) → o ≠ some J) → rd N.nJ (N.bits f) o = rd N.nJ (N.bits f') o := fun o h => funext fun u => by
    cases o with | none => rfl | some J => simp only [rd, Core.bits, bits_eq z (C := fun c => Mc c ∨ Ac c ∨ Rc c) e fun y => h J y rfl]
  exact ⟨funext₃ fun j c u => by rw [Slot.env, Slot.env, k _ fun J y => (z.pl J y).1 _ _], fun l I => by funext n; rw [Sys.wv, Sys.wv, k _ fun J y => (z.pl J y).2 _ _ _]⟩
theorem q2_sy {T0 sl sl' o κ κ'} (so : ∀ j J, (∀ l I n, N.Y.pl l (Z.fi I).1 (Z.fi I).2.1 (Z.fi I).2.2 n ≠ some J) → ((o : O1 K).1 j).w J = 0) : Sy (Z.q2 N dX Y x T0 f sl o κ) (Z.q2 N dX Y x T0 f' sl' o κ') fun u v a b =>
    (a = b ∧ T0 a.1.1 ∧ a.1.1.length = P.n ∧ a.1.2.length = P.ln ∧ a.2.2.length = 7 ∧ ∀ i, Mc (i / 128) ∨ Ac (i / 128) → a.2.1.1 i = 0 ∧ a.2.1.2 i = 0) ∧
    TS (List.range' 0 (Z.k4 + 14)) (κ = κ' ∧ ∀ i, ¬ (Mc (i / 128) ∨ Ac (i / 128)) → f i = f' i) ((∀ i < 2, mle a.1.1 (P.val (P.fenv (dX x) N.nJ (N.bits f) a.1.2) i) = mle a.1.1 (P.val (P.fenv (dX x) N.nJ (N.bits f') a.1.2) i)) ∧
      (∀ c < 32, sW N.nJ a.2.1.2 (fun i => N.cd (f i)) c = sW N.nJ a.2.1.2 (fun i => N.cd (f' i)) c) ∧ ∀ rs, ∀ q < N.L0.np, sl rs q = sl' rs q) u v := by
  simp only [q2, PT.bind, chal_bind, PT.bind_assoc]
  refine .send (by simp [pdw]) (.chal fun b => Slot.qpostG_sy.bind ?_)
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
variable {ε : ℝ} (h : Z.OK N pre Rel ε ∧ Z.PreOK pre Rel Y x enc) (hd : ∀ m, N.dK (enc m) = (m.getD · 0)) (H : Z.Hon N dX Rel Y x f) {cs : ℕ → Cell}
include h hd H
theorem run_mk {X1 o1} (a : play (fx cs) (Z.q1 N dX Y x (N.bits f)) [[], []] = some ([[], []] ++ X1, o1)) : ∃ b1, ∀ η p,
    (play (fx cs) (Z.q2 N dX Y x (eqT · p0 ≠ 0) f (slp N η (PR N η f p)) o1 fun be => cf (Z.FF b1 be).1) ([[], []] ++ X1) = none → play (fx cs) (Z.JJoin N dX pre Y x enc p0 η f p) [[], []] = none) ∧
    ∀ X2 o2, play (fx cs) (Z.q2 N dX Y x (eqT · p0 ≠ 0) f (slp N η (PR N η f p)) o1 fun be => cf (Z.FF b1 be).1) ([[], []] ++ X1) = some ([[], []] ++ X1 ++ X2, o2) → ∃ F, Z.Run N dX pre Y x enc p0 η f p cs X1 X2 o1 b1 o2 F := by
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
theorem run_ex (n : play (fx cs) (Z.JJoin N dX pre Y x enc p0 η f p) [[], []] ≠ none) : ∃ X1 X2 o1 b1 o2 F, Z.Run N dX pre Y x enc p0 η f p cs X1 X2 o1 b1 o2 F := by
  cases a : play (fx cs) (Z.q1 N dX Y x (N.bits f)) [[], []] with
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
theorem run_sync {X1 X2 o1 b1 o2 F} (r : Z.Run N dX pre Y x enc p0 η f' p' cs X1 X2 o1 b1 o2 F) (p) : ∃ Y1 Y2 b F', Z.Run N dX pre Y x enc p0 η f p cs Y1 Y2 o1 b o2 F' := by
  rcases q1_sy h.2 (W := N.bits f) cs [[], []] _ rfl with y | ⟨Y1, _, _, _, a, a', l, _, ⟨rfl, so⟩, -⟩
  · cases r.a.symm.trans y.2
  cases List.append_cancel_left (congrArg (·.1) (Option.some.inj (r.a.symm.trans a'))); cases r.a.symm.trans a'
  obtain ⟨b, k⟩ := run_mk z h hd H a
  rcases q2_sy z so cs ([[], []] ++ Y1) ([[], []] ++ X1) (by simp [l]) with y | ⟨Y2, _, _, _, c, c', _, _, ⟨rfl, -⟩, -⟩
  · cases r.c.symm.trans y.2
  cases congrArg (·.2) (Option.some.inj (r.c.symm.trans c'))
  obtain ⟨F', r'⟩ := (k η p).2 _ _ c
  exact ⟨_, _, _, _, r'⟩
end
section
variable {P : Slot K} (Z : MkG K Cell P) (N : Core K Msg Cell S) (dX : S → T3 K) (Rel : S → (ℕ → T2 K) → Prop) (Y : Pre K Cell) (x : S) (Fq : Subfield K) (Mc Ac Rc : ℕ → Prop) (p0 : ℕ)
abbrev La := (Fin (Z.I1 N Y).length → K) × (Fin 2 → K)
abbrev Om := Z.La N Y × (Fin (128 * N.L0.c.k) → Fq) × (Fin N.L0.c.k → K)
variable (D : Z.La N Y → ℕ → K)
/-- the committed rows: the clients' table for the pads ω.1, plus uniform symbols on the mask columns -/
noncomputable def fO (ω : Z.Om N Y Fq) (i : ℕ) : K := D ω.1 i + if Mc (i / 128) ∨ Ac (i / 128) ∨ Rc (i / 128) then (ex0 ω.2.1 i : Fq) else 0
/-- what the load test of the program gives: calls and special slots read no pad; pads are free leaves; the row ra rb = rc at slot p0 -/
structure Bd : Prop where
  hon : ∀ α, Z.Hon N dX Rel Y x (D α)
  mem : ∀ α i, D α i ∈ Fq ∧ (128 * N.L0.c.k ≤ i → D α i = 0)
  fix : ∀ α β, N.Y.WE Z.fi N.nJ (N.bits (D α)) (N.bits (D β)) ∧ Y.E (fun j => P.val (P.env (dX x) N.nJ (N.bits (D α)) j)) fun j => P.val (P.env (dX x) N.nJ (N.bits (D β)) j)
  pad : ∀ α (j : Fin (Z.I1 N Y).length), pa P.n Z.sw (d1 (P := P) N dX x (D α)) (Z.I1 N Y)[j] = α.1 j
  rab : ∀ α δ, ∀ j < 2 ^ P.ln, ∀ i : Fin 2, ∀ q < 2 ^ P.n, P.val (P.env (dX x) N.nJ (N.bits (D (α + (0, δ)))) j) i q = P.val (P.env (dX x) N.nJ (N.bits (D α)) j) i q + if q = p0 then δ i else 0
abbrev Th (w : N.L0.Q) := ((((((Unit × (Fin (Z.I1 N Y).length → K)) × (Fin 2 → K)) × (Fin 32 → K) × K) × (Fin (Z.k4 + 14) → K)) × ({c : Fin N.L0.c.k // Ac c} → K)) ×
  (Fin 128 → ({a : Fin N.L0.c.n // a ∈ N.L0.ps w} → Fq) × (Fin N.L0.np → K))) × ({c : Fin N.L0.c.k // ¬ Ac c} → K)
variable {Z N dX Rel Y x Fq Mc Ac Rc p0 D} {JR} (z : Z.TZ N Y Fq Mc Ac Rc JR p0) (B : Z.Bd N dX Rel Y x Fq p0 D)
include B in
theorem fO_mem (ω i) : Z.fO N Y Fq Mc Ac Rc D ω i ∈ Fq := add_mem (B.mem _ _).1 (by split_ifs; exacts [Subtype.mem _, zero_mem _])
include z
theorem enc_mem {g : ℕ → K} (m : ∀ i, g i ∈ Fq) (a) : N.L0.c.enc a g ∈ Fq := sum_mem fun _ _ => mul_mem (m _) (z.tf.2.2.2.2 _ _)
theorem fO_env (ω) : P.env (dX x) N.nJ (N.bits (Z.fO N Y Fq Mc Ac Rc D ω)) = P.env (dX x) N.nJ (N.bits (D ω.1)) ∧ N.Y.WE Z.fi N.nJ (N.bits (Z.fO N Y Fq Mc Ac Rc D ω)) (N.bits (D ω.1)) :=
  env_eq z fun i n => by rw [fO, if_neg n]; simp
theorem fO_add (δ : ℕ → Fq) (s : ∀ i, δ i ≠ 0 → Mc (i / 128) ∨ Ac (i / 128) ∨ Rc (i / 128)) (ω) : Z.fO N Y Fq Mc Ac Rc D (ω + ((0, fun i => δ i, 0) : Z.Om N Y Fq)) = Z.fO N Y Fq Mc Ac Rc D ω + fun i => (δ i : K) := funext fun i => by
  simp only [fO, Pi.add_apply, Prod.fst_add, add_zero]; split_ifs with y
  · have := (z.cols _).1 y; simp [ex0, show i < 128 * N.L0.c.k by omega, add_assoc]
  · rw [show δ i = 0 by by_contra n; exact y (s i n)]; simp
theorem cd_eq {a : K} (m : a ∈ Fq) {β : ℕ → K} (b : ∀ c, Bit (β c)) (e : a = ∑ c ∈ range 32, N.TF c * β c) : ∀ c < 32, N.cd a c = β c := fun c l => by
  have k : ∀ β : ℕ → K, (∀ c, Bit (β c)) → ∑ i ∈ ({i | β i.1 = 1} : Finset (Fin 32)), N.TF i = ∑ c ∈ range 32, N.TF c * β c := fun β b => by
    rw [sum_filter, ← Fin.sum_univ_eq_sum_range fun c => N.TF c * β c]; exact sum_congr rfl fun i _ => by rcases b i with y | y <;> simp [y]
  have := Finset.ext_iff.mp (z.tf.1 ((k _ (z.tf.2.1 a)).trans (((z.tf.2.2.1 a m).symm.trans e).trans (k _ b).symm))) ⟨c, l⟩
  rcases z.tf.2.1 a c with x | x <;> rcases b c with y | y <;> simp_all
include B
theorem fO_hon (ω) : Z.Hon N dX Rel Y x (Z.fO N Y Fq Mc Ac Rc D ω) := by
  have e := fO_env (dX := dX) (x := x) (D := D) z ω; have H := B.hon ω.1
  refine ⟨by simp only [Sys.low_eq (ni := Z.ni) e.2]; exact H.lay, ?_, by unfold d1; rw [e.1]; exact H.eq, fun i => z.tf.2.2.1 _ (fO_mem B ω i)⟩
  have := H.top; unfold MkG.Top at this ⊢; rwa [e.1]
noncomputable def uT (η : N.L0.H) (o : O2 K) (y : K) (w : N.L0.Q) (t1 : ℕ → K) (t2 : Z.Om N Y Fq → ℕ → K) (ω : Z.Om N Y Fq) : Z.Th N Y Fq Ac w := let f := Z.fO N Y Fq Mc Ac Rc D ω
  ((((((((), fun j => t1 j + ω.1.1 j), fun i => mle o.1.1 (P.val (P.fenv (dX x) N.nJ (N.bits f) o.1.2) i)), fun c => sW N.nJ o.2.1.2 (fun i => N.cd (f i)) c, ip N.L0.nv (folds o.2.2 o.2.1.1) (folds o.2.2 f)),
    fun i => t2 ω i + pa N.L0.nv Z.sq (ex0 ω.2.2) i), fun c => D2 f (ex0 ω.2.2) o.2.2 y c.1),
    fun ρ => (fun a => ⟨N.L0.c.enc a.1 fun I => f (ρ + 128 * I), enc_mem z (fun _ => fO_mem B _ _) _⟩, fun q => prw N η q fun c => f (ρ + 128 * c))), fun c => D2 f (ex0 ω.2.2) o.2.2 y c.1)
theorem uni {η o y w t1 t2} (g0 : eqT (o : O2 K).1.1 p0 ≠ 0) (l : o.1.1.length = P.n ∧ o.1.2.length = P.ln ∧ o.2.2.length = 7) (so : ∀ i, Mc (i / 128) ∨ Ac (i / 128) → o.2.1.1 i = 0 ∧ o.2.1.2 i = 0)
    (g2 : TTests Fq JR o) (gy : y ≠ 0 ∧ y ≠ 1) (g4 : T4' N Fq Mc η w)
    (ht : ∀ ω ω', ω.1 = ω'.1 → (∀ i, ¬ (Mc (i / 128) ∨ Ac (i / 128)) → Z.fO N Y Fq Mc Ac Rc D ω i = Z.fO N Y Fq Mc Ac Rc D ω' i) → t2 ω = t2 ω') : Unif (uT z B η o y w t1 t2) := by
  have fe : ∀ ω, P.fenv (dX x) N.nJ (N.bits (Z.fO N Y Fq Mc Ac Rc D ω)) = P.fenv (dX x) N.nJ (N.bits (D ω.1)) := fun ω => by unfold Slot.fenv; rw [(fO_env z ω).1]
  have fp : ∀ (ω : Z.Om N Y Fq) e, Z.fO N Y Fq Mc Ac Rc D (ω + (0, 0, e)) = Z.fO N Y Fq Mc Ac Rc D ω ∧ t2 (ω + (0, 0, e)) = t2 ω ∧ ∀ c, ex0 (ω + (0, 0, e)).2.2 c = ex0 ω.2.2 c + ex0 e c := fun ω e => by
    have : Z.fO N Y Fq Mc Ac Rc D (ω + (0, 0, e)) = Z.fO N Y Fq Mc Ac Rc D ω := funext fun i => by simp [fO]
    exact ⟨this, ht _ _ (by simp) fun _ _ => by rw [this], fun c => by unfold ex0; split_ifs <;> simp⟩
  have sk : ∀ i : Fin (Z.k4 + 14), Z.sq i < N.L0.c.k ∧ Z.sq i < 2 ^ N.L0.nv := fun i => by have := (z.cols _).1 (.inr (.inl (z.sq i i.2).1)); have := z.k.2.2.1; omega
  have lo : ∀ (δ : ℕ → Fq) (s : ∀ i, δ i ≠ 0 → Mc (i / 128) ∨ Ac (i / 128)) ω, (uT z B η o y w t1 t2 (ω + ((0, fun i => δ i, 0) : Z.Om N Y Fq))).1.1.1 = (uT z B η o y w t1 t2 ω).1.1.1 := fun δ s ω => by
    have e : ∀ i, ¬ (Mc (i / 128) ∨ Ac (i / 128)) → Z.fO N Y Fq Mc Ac Rc D (ω + ((0, fun i => δ i, 0) : Z.Om N Y Fq)) i = Z.fO N Y Fq Mc Ac Rc D ω i := fun i n => by
      rw [fO_add z δ fun i k => (s i k).imp_right .inl, Pi.add_apply, show δ i = 0 by by_contra k; exact n (s i k)]; simp
    simp only [uT, fe, ht _ _ (by simp) e, fold_col (C := fun c => Mc c ∨ Ac c) (fun i k => (so i k).1) e _ l.2.2.le, Prod.fst_add, Prod.snd_add, add_zero, Prod.mk.injEq, true_and, and_true]
    funext c; unfold sW ip
    exact sum_congr rfl fun i _ => by by_cases k : Mc (i / 128) ∨ Ac (i / 128); exacts [by rw [(so i k).2, zero_mul, zero_mul], by beta_reduce; rw [e i k]]
  have d2 : ∀ (f δ p : ℕ → K) c, D2 (f + δ) p o.2.2 y c = D2 f p o.2.2 y c + (1 - y) * ∑ ρ ∈ range 128, eqT o.2.2 ρ * δ (ρ + 128 * c) := fun f δ p c => by simp only [D2, folds_add, folds7 l.2.2 δ]; ring
  refine Unif.add (ψ := fun ω => (uT z B η o y w t1 t2 ω).1) (Unif.add (ψ := fun ω => (uT z B η o y w t1 t2 ω).1.1) (Unif.add (ψ := fun ω => (uT z B η o y w t1 t2 ω).1.1.1)
    (Unif.add (ψ := fun ω => (uT z B η o y w t1 t2 ω).1.1.1.1) (Unif.add (ψ := fun ω => (uT z B η o y w t1 t2 ω).1.1.1.1.1) (Unif.add (ψ := fun ω => (uT z B η o y w t1 t2 ω).1.1.1.1.1.1)
    (Unif.add Unif.unit _ fun d => ⟨((d, 0), 0), fun ω => ⟨rfl, funext fun j => by simp [add_assoc]⟩⟩) _ fun d => ⟨((0, fun i => d i / eqT o.1.1 p0), 0), fun ω => ⟨by simp [uT], funext fun i => ?_⟩⟩) _ fun d => ?_) _ fun d =>
    ⟨(0, 0, fun c => ∑ i, pt1 (Z.sq i.1) (d i) c), fun ω => ⟨by simp [uT, fp], funext fun i => ?_⟩⟩) _ fun d => ?_) _ fun d => ?_) _ fun d =>
    ⟨(0, 0, fun c => if a : Ac c then 0 else d ⟨c, a⟩ / y), fun ω => ⟨?_, funext fun c => by simp only [fp, D2, Pi.add_apply]; simp only [ex0, dif_pos c.1.2, dif_neg c.2]; linear_combination mul_div_cancel₀ (d c) gy.1⟩⟩
  · have o1 := sum_eq1 o.1.2
    simp only [fe, Pi.add_apply, Prod.fst_add, mle_eq o.1.1, ip, l.1, ← Slot.val_mle, mle_eq o.1.2, l.2.1] at o1 ⊢
    rw [sum_congr rfl fun q m => by rw [sum_congr rfl fun j k => by rw [B.rab _ _ j (mem_range.mp k) i q (mem_range.mp m), mul_add], sum_add_distrib, ← sum_mul, o1, one_mul, mul_add], sum_add_distrib]
    simp [z.k.2.2.2.2.2, mul_div_cancel₀ _ g0]
  · have t0 : N.TF 0 ≠ 0 := fun e => by simpa using z.tf.1 (a₁ := {0}) (a₂ := ∅) (by simpa using e)
    choose T sT e1 e2 using fun c => g2.1 (ex0 d.1 c) (if c = 0 then d.2 / N.TF 0 else 0)
    have lt : ∀ c, ∀ i ∈ T c, i < 2 ^ (6 + N.nJ) := fun c i m => by have := (z.cols _).1 (.inr (.inr (z.jr i (sT c m)))); have := z.k.2.2.1; rw [← z.k.2.2.2.1, pow_add]; omega
    have sm : ∀ c (g : ℕ → K), ∑ i ∈ range (2 ^ (6 + N.nJ)), g i * (if i ∈ T c then 1 else 0) = ∑ i ∈ T c, g i := fun c g => by
      simp only [mul_ite, mul_one, mul_zero, ← sum_filter]; exact sum_congr (by ext i; simpa using lt c i) fun _ _ => rfl
    let δ : ℕ → Fq := fun i => ⟨∑ c ∈ range 32, N.TF c * if i ∈ T c then 1 else 0, sum_mem fun c m => mul_mem (z.tf.2.2.2.1 c (mem_range.mp m)) (by split_ifs; exacts [one_mem _, zero_mem _])⟩
    refine ⟨(0, fun i => δ i, 0), fun ω => ⟨by simp [uT, fe], ?_⟩⟩
    rw [fO_add z δ fun i n => by
      obtain ⟨c, -, y⟩ := exists_ne_zero_of_sum_ne_zero (s := range 32) (f := fun c => N.TF c * if i ∈ T c then 1 else 0) fun e => n (Subtype.ext e); exact .inr (.inr (z.jr i (sT c (by by_contra k; simp [k] at y))))]
    refine Prod.ext (funext fun c => ?_) ?_
    · have := fun i => cd_eq z (add_mem (fO_mem (Mc := Mc) (Ac := Ac) (Rc := Rc) B ω i) (δ i).2) (β := fun c => N.cd (Z.fO N Y Fq Mc Ac Rc D ω i) c + if i ∈ T c then 1 else 0)
        (fun c => by rcases z.tf.2.1 (Z.fO N Y Fq Mc Ac Rc D ω i) c with y | y <;> split_ifs <;> simp [y, Bit, CharTwo.add_self_eq_zero])
        (by simp only [mul_add, sum_add_distrib, ← z.tf.2.2.1 _ (fO_mem B ω i), δ]) c c.2
      simp only [sW, ip, Pi.add_apply, Prod.fst_add, this, mul_add, sum_add_distrib, sm, e1, ex0, dif_pos c.2]
    · simp only [ip, folds_add, mul_add, sum_add_distrib, Prod.snd_add, add_right_inj, folds7 l.2.2 fun i => (δ i : K), mul_sum]
      have := sum_split 128 (2 ^ N.L0.nv) fun i => folds o.2.2 o.2.1.1 (i / 128) * eqT o.2.2 (i % 128) * δ i
      rw [show 128 * 2 ^ N.L0.nv = 2 ^ (6 + N.nJ) by rw [← z.k.2.2.2.1, pow_add]; rfl] at this
      refine Eq.trans (sum_congr rfl fun c _ => sum_congr rfl fun ρ m => by
        have := mem_range.mp m; rw [show (ρ + 128 * c) / 128 = c by omega, show (ρ + 128 * c) % 128 = ρ by omega, mul_assoc]) (this.symm.trans ?_)
      simp only [δ, mul_sum, mul_left_comm _ (N.TF _)]; rw [sum_comm]
      simp only [← mul_sum, sm, e2]; simp [mul_div_cancel₀ _ t0]
  · simp only [fp, pa, trunc, if_pos (sk i).2, Pi.add_apply, add_assoc, add_right_inj]
    rw [ex0, dif_pos (sk i).1]
    exact (sum_eq_single i (fun j _ n => if_neg fun y => n (Fin.ext ((z.sq i i.2).2 j j.2 y.symm))) (by simp)).trans (if_pos rfl)
  · choose e he using fun c => g2.2 (d c / (1 - y))
    let δ : ℕ → Fq := fun i => if a : Ac (i / 128) then e ⟨⟨i / 128, (z.cols _).1 (.inr (.inl a))⟩, a⟩ (i % 128) else 0
    have s : ∀ i, δ i ≠ 0 → Ac (i / 128) := fun i n => by by_contra a; exact n (dif_neg a)
    refine ⟨(0, fun i => δ i, 0), fun ω => ⟨lo δ (fun i n => .inr (s i n)) ω, funext fun c => ?_⟩⟩
    simp only [fO_add z δ fun i n => .inr (.inl (s i n)), d2, Prod.snd_add, add_zero, Pi.add_apply, add_right_inj]
    rw [sum_congr rfl (g := fun ρ => eqT o.2.2 ρ * e c ρ) fun ρ m => ?_, he, mul_div_cancel₀ _ (sub_ne_zero.mpr gy.2.symm)]
    have := mem_range.mp m
    simp only [δ, show (ρ + 128 * c.1.1) / 128 = c.1.1 by omega, show (ρ + 128 * c.1.1) % 128 = ρ by omega, dif_pos c.2]
  · choose g sg e1 e2 using fun ρ => g4 (fun a => if k : ∃ b : {a : Fin N.L0.c.n // a ∈ N.L0.ps w}, b.1.1 = a then (d ρ).1 k.choose else 0) (ex0 (d ρ).2)
    let δ : ℕ → Fq := fun i => g ⟨i % 128, Nat.mod_lt _ (by omega)⟩ (i / 128)
    have dr : ∀ (ρ : Fin 128) I, δ (ρ + 128 * I) = g ρ I := fun ρ I => by simp only [δ, show (ρ.1 + 128 * I) / 128 = I by omega, show (ρ.1 + 128 * I) % 128 = ρ by omega]
    refine ⟨(0, fun i => δ i, 0), fun ω => ⟨Prod.ext (lo δ (fun i n => .inl (sg _ _ n)) ω) (funext fun c => ?_), funext fun ρ => Prod.ext (funext fun a => Subtype.ext ?_) (funext fun q => ?_)⟩⟩
    all_goals simp only [uT, fO_add z δ fun i n => .inl (sg _ _ n), d2, Prod.snd_add, Prod.fst_add, add_zero, Pi.add_apply, dr, Subfield.coe_add]
    · rw [sum_eq_zero fun ρ m => ?_, mul_zero, add_zero]
      rw [dr ⟨ρ, mem_range.mp m⟩, show g _ _ = 0 by by_contra n; exact (z.cols _).2 ⟨sg _ _ n, c.2⟩]; simp
    · have k : ∃ b : {a : Fin N.L0.c.n // a ∈ N.L0.ps w}, b.1.1 = a.1.1 := ⟨a, rfl⟩
      have := e1 ρ a.1 a.2; rw [dif_pos k, show k.choose = a from Subtype.ext (Fin.ext k.choose_spec)] at this
      simp only [← this, Code.enc, add_mul, sum_add_distrib]
    · have := e2 ρ q q.2; rw [ex0, dif_pos q.2] at this
      simp only [← this, prw, mle, mle_add]
  · simp only [uT, fp, Prod.fst_add, add_zero, Prod.mk.injEq, true_and, and_true, D2, pa, trunc]
    exact ⟨funext fun i => by simp [ex0, sk i, (z.sq i i.2).1], funext fun c => by simp [ex0, c.2]⟩
end
variable {P : Slot K} {Z : MkG K Cell P} {N : Core K Msg Cell S} {dX : S → T3 K} {pre : S → IP Msg Cell ((ℕ → Cm K × AV K P.n) × List (AV K P.n))} {Rel : S → (ℕ → T2 K) → Prop} {Y : Pre K Cell} {x : S} {enc : List K → Msg}
  {Fq : Subfield K} {Mc Ac Rc : ℕ → Prop} {JR : Finset ℕ} {p0 : ℕ} {η : N.L0.H} {f p f' p' : ℕ → K} (z : Z.TZ N Y Fq Mc Ac Rc JR p0) {cs : ℕ → Cell} {X1 X2 W1 W2 o1 b1 b1' o2 F F'}
theorem view_run (e : N.L0.pin (cs 1) = some η) (r : Z.Run N dX pre Y x enc p0 η f p cs X1 X2 o1 b1 o2 F) : view (fx cs) (Z.prover N dX pre Y x enc Fq Mc JR p0 f p) =
    if TTests Fq JR o2 then (N.L0.fch (cs (X1.length + X2.length + 4))).bind fun y => if y ≠ 0 ∧ y ≠ 1 then (N.L0.qch (cs (X1.length + X2.length + 6))).bind fun w => if T4' N Fq Mc η w.1 then
      some ([[], pinm N η (PR N η f p)] ++ (X1.map (·.map (ap (pa P.n Z.sw (d1 (P := P) N dX x f)))) ++ X2.map (·.map (ap (pa N.L0.nv Z.sq p)))) ++ [m8 N η f p o2 F] ++ [[]] ++
        [vec N.L0.c.k (D2 f p o2.2.2 y)] ++ [[]] ++ [((N.L0.ps w.1).map fun a => colT N f p a.1).flatten]) else none else none else none := by
  obtain ⟨st, rfl, d⟩ := r.d
  simp only [view, prover, play_chal, play, play_bind, show fx cs ([] ++ [[]]) = cs 1 from rfl, e, Option.bind_some]
  rw [fx_hist _ _ _ ([] ++ [[]] ++ [pinm N η (PR N η f p)]) _ _ (by rfl) d, Option.bind_some, check]
  split_ifs; swap; rfl
  rw [play, play_chal, show fx cs _ = cs (X1.length + X2.length + 4) from congrArg cs (by simp; omega)]
  cases N.L0.fch _ with | none => rfl | some y => ?_
  simp only [Option.bind_some, check]; split_ifs; swap; rfl
  rw [play, play_chal, show fx cs _ = cs (X1.length + X2.length + 6) from congrArg cs (by simp; omega)]
  cases N.L0.qch _ with | none => rfl | some w => ?_
  simp only [Option.bind_some]; split_ifs <;> rfl
include z
theorem pair (hy : Z.PreOK pre Rel Y x enc) (r : Z.Run N dX pre Y x enc p0 η f p cs X1 X2 o1 b1 o2 F) (r' : Z.Run N dX pre Y x enc p0 η f' p' cs W1 W2 o1 b1' o2 F') :
    (X1.map List.length = W1.map List.length ∧ TS (Z.I1 N Y) (N.Y.WE Z.fi N.nJ (N.bits f) (N.bits f') ∧ Y.E (fun j => P.val (P.env (dX x) N.nJ (N.bits f) j)) fun j => P.val (P.env (dX x) N.nJ (N.bits f') j)) True X1.flatten W1.flatten) ∧
    (eqT o2.1.1 p0 ≠ 0 ∧ o2.1.1.length = P.n ∧ o2.1.2.length = P.ln ∧ o2.2.2.length = 7 ∧ ∀ i, Mc (i / 128) ∨ Ac (i / 128) → o2.2.1.1 i = 0 ∧ o2.2.1.2 i = 0) ∧ X2.map List.length = W2.map List.length ∧
    TS (List.range' 0 (Z.k4 + 14)) (b1 = b1' ∧ ∀ i, ¬ (Mc (i / 128) ∨ Ac (i / 128)) → f i = f' i) ((∀ i < 2, mle o2.1.1 (P.val (P.fenv (dX x) N.nJ (N.bits f) o2.1.2) i) = mle o2.1.1 (P.val (P.fenv (dX x) N.nJ (N.bits f') o2.1.2) i)) ∧
      (∀ c < 32, sW N.nJ o2.2.1.2 (fun i => N.cd (f i)) c = sW N.nJ o2.2.1.2 (fun i => N.cd (f' i)) c) ∧ ∀ rs, ∀ q < N.L0.np, slp N η (PR N η f p) rs q = slp N η (PR N η f' p') rs q) X2.flatten W2.flatten := by
  rcases q1_sy (N := N) (dX := dX) hy (W := N.bits f) (W' := N.bits f') cs [[], []] [[], []] rfl with y | ⟨_, _, _, _, a, a', l, l', ⟨-, so⟩, t⟩
  · cases r.a.symm.trans y.1
  cases List.append_cancel_left (congrArg (·.1) (Option.some.inj (r.a.symm.trans a))); cases r.a.symm.trans a
  cases List.append_cancel_left (congrArg (·.1) (Option.some.inj (r'.a.symm.trans a')))
  rcases q2_sy z so cs ([[], []] ++ X1) ([[], []] ++ W1) (by simp [l]) with y | ⟨_, _, _, _, c, c', _, k, ⟨-, u⟩, t'⟩
  · cases r.c.symm.trans y.1
  cases List.append_cancel_left (congrArg (·.1) (Option.some.inj (r.c.symm.trans c))); cases r.c.symm.trans c
  cases List.append_cancel_left (congrArg (·.1) (Option.some.inj (r'.c.symm.trans c')))
  exact ⟨⟨l'.2, t⟩, u, k.2, t'.mono (fun e => ⟨by rw [e.1], e.2⟩) id⟩
variable {ε : ℝ} (h : Z.OK N pre Rel ε ∧ Z.PreOK pre Rel Y x enc) (hd : ∀ m, N.dK (enc m) = (m.getD · 0))
include h hd
theorem hide {D D'} (B : Z.Bd N dX Rel Y x Fq p0 D) (B' : Z.Bd N dX Rel Y x Fq p0 D') (St v) :
    (pr fun ω : Z.Om N Y Fq => view St (Z.prover N dX pre Y x enc Fq Mc JR p0 (Z.fO N Y Fq Mc Ac Rc D ω) (ex0 ω.2.2)) = some v) =
      pr fun ω : Z.Om N Y Fq => view St (Z.prover N dX pre Y x enc Fq Mc JR p0 (Z.fO N Y Fq Mc Ac Rc D' ω) (ex0 ω.2.2)) = some v := by
  simp only [view_fx St]
  generalize (fun n => St (v.take n)) = cs
  cases e : N.L0.pin (cs 1) with | none => simp [view, prover, play_chal, show fx cs [[]] = cs 1 from rfl, e] | some η => ?_
  by_cases n : ∃ f p X1 X2 o1 b1 o2 F, Z.Run N dX pre Y x enc p0 η f p cs X1 X2 o1 b1 o2 F
  swap
  · have : ∀ f p, Z.Hon N dX Rel Y x f → view (fx cs) (Z.prover N dX pre Y x enc Fq Mc JR p0 f p) ≠ some v := fun f p H y => n ⟨f, p, run_ex z h hd H fun k => by
      simp only [view, prover, play_chal, play, play_bind, show fx cs ([] ++ [[]]) = cs 1 from rfl, e, Option.bind_some, Option.map_eq_some_iff, Option.bind_eq_some_iff] at y
      obtain ⟨_, ⟨⟨_, _⟩, a, -⟩, -⟩ := y
      obtain ⟨_, rfl⟩ := play_pre _ _ _ _ a
      cases k.symm.trans (fx_hist _ _ _ [[], []] _ _ (by rfl) a)⟩
    rw [pr_false fun ω => this _ _ (fO_hon z B ω), pr_false fun ω => this _ _ (fO_hon z B' ω)]
  obtain ⟨f0, q0, U1, U2, o1, b0, o2, F0, r0⟩ := n
  choose X1 X2 b F r using fun D (B : Z.Bd N dX Rel Y x Fq p0 D) (ω : Z.Om N Y Fq) => run_sync z h hd (fO_hon z B ω) r0 (ex0 ω.2.2)
  have ln : ∀ D B ω, (X1 D B ω).length + (X2 D B ω).length = U1.length + U2.length := fun D B ω => by
    have := pair z h.2 (r D B ω) r0; have a := congrArg List.length this.1.1; have b := congrArg List.length this.2.2.1; simp at a b; omega
  simp only [view_run e (r _ B _), view_run e (r _ B' _), ln]
  split_ifs with g2; swap; rfl
  cases N.L0.fch _ with | none => rfl | some y => ?_
  simp only [Option.bind_some]; split_ifs with gy; swap; rfl
  cases N.L0.qch _ with | none => rfl | some w => ?_
  simp only [Option.bind_some]; split_ifs with g4; swap; rfl
  obtain ⟨-, ⟨g0, l1, l2, l3, so⟩, -⟩ := pair z h.2 r0 r0
  let tv := fun x : List (List (Tg K)) => (((x.flatten.filter (·.1.isSome)).map (·.2)).getD · 0)
  have d1e : ∀ D ω, d1 (P := P) N dX x (Z.fO N Y Fq Mc Ac Rc D ω) = d1 (P := P) N dX x (D ω.1) := fun D ω => by unfold d1; rw [(fO_env z ω).1]
  have x1 : ∀ D B ω, tv (X1 D B ω) = tv (X1 D B 0) := fun D B ω => by
    simp only [tv, (pair z h.2 (r D B ω) (r D B 0)).1.2.2.2.1 ⟨fun l I => by rw [(fO_env (dX := dX) (x := x) z _).2, (fO_env (dX := dX) (x := x) z _).2, (B.fix _ _).1], by
      have := (B.fix ω.1 (0 : Z.Om N Y Fq).1).2; rwa [(fO_env z _).1, (fO_env z _).1]⟩]
  have w1 : ∀ D B D' B' ω ω', (∀ j, tv (X1 D B 0) j.1 + ω.1.1 j = tv (X1 D' B' 0) j.1 + ω'.1.1 j) → (X1 D B ω).map (·.map (ap (pa P.n Z.sw (d1 (P := P) N dX x (Z.fO N Y Fq Mc Ac Rc D ω))))) =
      (X1 D' B' ω').map (·.map (ap (pa P.n Z.sw (d1 (P := P) N dX x (Z.fO N Y Fq Mc Ac Rc D' ω'))))) := fun D B D' B' ω ω' u => by
    have := (pair z h.2 (r D B ω) (r D' B' ω')).1
    exact map_eq this.1 (pads_eq this.2 (this.2.2.2.2 trivial) fun j => by rw [d1e, d1e, B.pad, B'.pad]; have := u j; rwa [← x1 D B ω, ← x1 D' B' ω'] at this)
  have U : ∀ D B, Unif (uT z B η o2 y w.1 (tv (X1 D B 0)) fun ω => tv (X2 D B ω)) := fun D B => uni z B g0 ⟨l1, l2, l3⟩ so g2 gy g4 fun ω ω' a c => by
    simp only [tv, (pair z h.2 (r D B ω) (r D B ω')).2.2.2.2.2.1 ⟨join_det _ _ _ _ _ _ _ (r D B ω).b (r D B ω').b (by rw [w1 D B D B ω ω' fun j => by rw [a]]), c⟩]
  refine (U D B).eq (U D' B') (fun ω ω' u => ?_) (· = some v)
  simp only [uT, Prod.mk.injEq, true_and, funext_iff, Subtype.mk.injEq] at u
  obtain ⟨⟨⟨⟨⟨⟨u1, u2⟩, u3, u0⟩, u4⟩, u5⟩, u6⟩, u7⟩ := u
  have k1 := w1 D B D' B' ω ω' u1
  have R := r D B ω; have R' := r D' B' ω'
  have sp : ∀ D (B : Z.Bd N dX Rel Y x Fq p0 D) ω c, ¬ c < N.L0.c.k → D2 (Z.fO N Y Fq Mc Ac Rc D ω) (ex0 ω.2.2) o2.2.2 y c = 0 := fun D B ω c n => by
    rw [D2, folds7 l3, sum_eq_zero fun ρ m => ?_, ex0, dif_neg n]; simp
    have := mem_range.mp m
    rw [fO, (B.mem _ _).2 (by omega), if_neg fun a => by have := (z.cols _).1 a; omega]; simp
  have dd : D2 (Z.fO N Y Fq Mc Ac Rc D ω) (ex0 ω.2.2) o2.2.2 y = D2 (Z.fO N Y Fq Mc Ac Rc D' ω') (ex0 ω'.2.2) o2.2.2 y := funext fun c => by
    by_cases a : c < N.L0.c.k; swap; rw [sp D B _ _ a, sp D' B' _ _ a]
    by_cases k : Ac c; exacts [u5 ⟨⟨c, a⟩, k⟩, u7 ⟨⟨c, a⟩, k⟩]
  generalize Z.fO N Y Fq Mc Ac Rc D ω = f, Z.fO N Y Fq Mc Ac Rc D' ω' = f', (ex0 ω.2.2 : ℕ → K) = p, (ex0 ω'.2.2 : ℕ → K) = p' at *
  have pp : ∀ n (g : ℕ → K), (∀ ρ < 128, ∑ c ∈ range n, g c * f (ρ + 128 * c) = ∑ c ∈ range n, g c * f' (ρ + 128 * c)) → ∑ c ∈ range n, g c * p c = ∑ c ∈ range n, g c * p' c := fun n g a => by
    have k : ∀ f p : ℕ → K, ∑ c ∈ range n, g c * D2 f p o2.2.2 y c = (1 - y) * ∑ ρ ∈ range 128, eqT o2.2.2 ρ * ∑ c ∈ range n, g c * f (ρ + 128 * c) + y * ∑ c ∈ range n, g c * p c := fun f p => by
      simp only [mul_sum (range n)]; rw [sum_comm, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun c _ => by simp only [D2, folds7 l3, mul_left_comm _ (g c), ← mul_sum]; ring
    have := k f p
    rw [dd, k, sum_congr rfl fun ρ m => by rw [← a ρ (mem_range.mp m)], add_right_inj] at this
    exact (mul_left_cancel₀ gy.1 this).symm
  have pr : ∀ q < N.L0.np, PR N η f p q = PR N η f' p' q := fun q l => funext fun ρ => by
    unfold PR; split_ifs with a; exact (u6 ⟨ρ, a⟩).2 ⟨q, l⟩
    simp only [prw, mle_eq, ip] at u6 ⊢; exact pp _ _ fun ρ a => (u6 ⟨ρ, a⟩).2 ⟨q, l⟩
  have sl : ∀ rs, ∀ q < N.L0.np, slp N η (PR N η f p) rs q = slp N η (PR N η f' p') rs q := fun rs q l => by unfold slp; rw [pr q l]
  have pm : pinm N η (PR N η f p) = pinm N η (PR N η f' p') := by unfold pinm; rw [vec_congr (sl []), vec_congr fun q l => by rw [pr q l]]
  have t := (pair z h.2 R R').2.2
  have k2 := map_eq t.1 (pads_eq (e := pa N.L0.nv Z.sq p) (e' := pa N.L0.nv Z.sq p') t.2 (t.2.2.2.2 ⟨fun i l => u2 ⟨i, l⟩, fun c l => u3 ⟨c, l⟩, sl⟩) fun j => by simpa [tv] using u4 ⟨j, by simpa using j.2⟩)
  have kF : F D B ω = F D' B' ω' := by
    obtain ⟨s, a, c⟩ := R.d; obtain ⟨s', a', c'⟩ := R'.d
    unfold JJoin at c c'; rw [pm] at c
    rw [← a, ← a', show s = s' from join_det _ _ _ _ _ _ _ c c' (by rw [k1, k2])]
  have e1 := R.e; have e2 := R'.e
  rw [k1, k2, pm, dd, m8, m8, u0, vec_congr (sl _), List.map_congr_left (g := fun a : Fin N.L0.c.n => colT N f' p' a.1) fun a m => ?_]
  · rw [← kF] at e2 ⊢; generalize cf (F D B ω) = lam at *
    have k : ∀ f p : ℕ → K, (y - y ^ 2) * (ip N.L0.nv (fun i => lam i - folds o2.2.2 o2.2.1.1 i) fun i => p i - folds o2.2.2 f i) = (1 - y) * ip N.L0.nv (folds o2.2.2 o2.2.1.1) (folds o2.2.2 f) + y * ip N.L0.nv lam p -
        ip N.L0.nv (fun i => folds o2.2.2 o2.2.1.1 i + y * (lam i - folds o2.2.2 o2.2.1.1 i)) (D2 f p o2.2.2 y) := fun f p => by
      simp only [ip, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, D2]; exact sum_congr rfl fun _ _ => by ring
    rw [mul_left_cancel₀ (a := y - y ^ 2) (by rw [pow_two, ← mul_one_sub]; exact mul_ne_zero gy.1 (sub_ne_zero.mpr gy.2.symm)) ((k f p).trans (Eq.trans (by rw [dd]; linear_combination (1 - 2 * y) * u0 + y * (e2 - e1)) (k f' p').symm))]
  · have : ∀ ρ < 128, (N.L0.c.enc a fun I => f (ρ + 128 * I)) = N.L0.c.enc a fun I => f' (ρ + 128 * I) := fun ρ l => (u6 ⟨ρ, l⟩).1 ⟨a, m⟩
    unfold colT; rw [vec_congr this]
    simp only [Code.enc, mul_comm _ (N.L0.c.gen _ _)] at this ⊢; rw [pp _ _ this]
end MkG
#print axioms MkG.hide
end TowerProofs
