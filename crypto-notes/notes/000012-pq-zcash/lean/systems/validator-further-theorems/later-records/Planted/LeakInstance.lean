import Planted.Leak
/-! A validator and blocks that meet the hypotheses of leak_fails on o. -/
open Finset Classical
set_option linter.deprecated false
set_option maxRecDepth 100000
namespace ByteValidator.PlantedCases
def rd (n : ℕ) (f : ℕ → Byte) : Str := (List.range n).map f
theorem rd_eq {s : Str} {n} (h : s.length = n) : ∃ f, s = rd n f :=
  ⟨fun i => s.getD i 0, List.ext_getElem (by simp [rd, h]) fun i a b => by simp [rd, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem a]⟩
/-- A mint on the word w, then a form with outputs c, d and names n, e, with z after its columns. -/
def pair (w c d n e z : Str) : List Str := [blkOf [[0, 1] ++ w ++ zero 12 ++ le 7 10], fb (fm 1 (le 32 1) [c, d] [n, e]) ++ z]
def sgn (d : Str) : Signed := ⟨2, 1, 0, 0, zero 31 ++ 0 :: zero 32, [], [le 32 1], [d], [[], []]⟩
theorem pair_rd (w c d n e z) : (parse c0 (pair (rd 64 w) (rd 62 c) (rd 62 d) (rd 32 n) (rd 32 e) (rd 32 z))).map
    (fun ch => ch.txs.map fun x => (x.1.n, x.1.nf[0]?, x.2)) = some [(2, some (rd 32 n), sgn (rd 62 d))] := by
  run_tac do  -- closed by Eq.refl, which the kernel checks
    let g ← Lean.Elab.Tactic.getMainGoal
    let some (_, l, _) := (← Lean.instantiateMVars (← g.getType)).eq? | failure
    g.assign (← Lean.Meta.mkEqRefl l)
theorem pair_parse {w c d n e z : Str} (hw : w.length = 64) (hc : c.length = 62) (hd : d.length = 62) (hn : n.length = 32) (he : e.length = 32)
    (hz : z.length = 32) : ∃ ch, parse c0 (pair w c d n e z) = some ch ∧ ∃ x ∈ ch.txs, 0 < x.1.n ∧ x.1.nf[0]? = some n ∧ x.2 = sgn d := by
  obtain ⟨w, rfl⟩ := rd_eq hw; obtain ⟨c, rfl⟩ := rd_eq hc; obtain ⟨d, rfl⟩ := rd_eq hd
  obtain ⟨n, rfl⟩ := rd_eq hn; obtain ⟨e, rfl⟩ := rd_eq he; obtain ⟨z, rfl⟩ := rd_eq hz
  obtain ⟨ch, p, q⟩ := Option.map_eq_some_iff.mp (pair_rd w c d n e z)
  obtain ⟨x, m, r⟩ := List.mem_map.mp (q ▸ List.mem_singleton_self _ : _ ∈ ch.txs.map fun x => (x.1.n, x.1.nf[0]?, x.2))
  simp only [Prod.mk.injEq] at r
  exact ⟨ch, p, x, m, by omega, r.2.1, r.2.2⟩
attribute [local irreducible] H vk parse pair
/-- For a key z: chain C on the account of vk z, with z written after its last column. For the empty string: nothing. -/
def oL (z : Str) : List Str × Claims := if z = [] then ([], ⟨[], [], [], [], []⟩) else ((oC (kp (vk z))).1.take 1 ++ ((oC (kp (vk z))).1.drop 1).map (· ++ z), (oC (kp (vk z))).2)
/-- The txid of the spend in oL z, the same for every z. -/
def mL : Str := (sgn ((out (le 32 1) 1 0).cm c0)).m
theorem vk_len (z) : (vk z).length = 48 := by
  have : ∀ z x, (aes z x).length = 16 := aes_len
  unfold vk; simp [this, List.range_succ]
theorem oL_thf (z : Wd 32) : ∃ ch, parse c0 (oL z).1 = some ch ∧ (oL z).2.Fits ∧ (oL z).2.Thf c0 ch fun Y m => Y = vk z ∧ m = mL := by
  have n : z.1 ≠ [] := fun e => by have := z.2; rw [e] at this; cases this
  have cl : ∀ o : Note, (o.cm c0).length = 62 := fun o => by simp [Note.cm]
  have nl : ∀ y, (name y).length = 32 := fun y => by simp [name, nmf]
  let ak := H (acct (kp (vk z))).akc
  have e : oL z = (pair (H ((nt ak [] 0 0).owc c0)) ((out (le 32 1) 0 9).cm c0) ((out (le 32 1) 1 0).cm c0) ((nt ak al0 0 10).nf c0 0) (dum 1) z,
      ⟨[nt ak al0 0 10], [], [], [acct (kp (vk z))], []⟩) := by
    rw [oL, if_neg n]; unfold pair; rfl
  obtain ⟨ch, p, x, m, l, v, s⟩ := pair_parse (H_len ((nt ak [] 0 0).owc c0)) (cl (out (le 32 1) 0 9)) (cl (out (le 32 1) 1 0))
    (show ((nt ak al0 0 10).nf c0 0).length = 32 from nl _) (show (dum 1).length = 32 from nl _) z.2
  rw [e]
  refine ⟨ch, p, ⟨List.forall_mem_singleton.mpr ?_, nofun, nofun, List.forall_mem_singleton.mpr ⟨show 1 ≤ 16 by decide, rfl, rfl, fun p _ => ?_⟩⟩,
    acct _, .head _, _, .head _, rfl, x, m, 0, ⟨l, 0, by decide, .inl v⟩, [], Nat.one_pos, fun p _ => .inr ?_⟩
  · simp [Note.Fits, nt, ak, al0, zero]
  · simp only [Acct.node, acct]
    split <;> simp [Place.leaf, kp]
    all_goals simp [vk_len, zero]
  · simp only [acct]
    split
    · exact .inr ⟨_, _, rfl, rfl, by rw [s, mL]⟩
    · exact .inl rfl
/-- The side condition of a validator that reports no proofs: the net is c0, and the blocks are oL z for a key z. -/
def keyed (c : Cfg) (bs : List Str) : Prop := c = c0 ∧ ∃ z : Wd 32, bs = (oL z).1
theorem keyed_nil {c} : ¬ keyed c (oL []).1 := fun ⟨_, z, e⟩ => by
  have n : z.1 ≠ [] := fun e => by have := z.2; rw [e] at this; cases this
  rw [oL, oL, if_pos rfl, if_neg n] at e; cases e
attribute [local irreducible] press p0 q0 lk
/-- In the last game the device is silent, the thief outputs no block and the validator refuses: no string is known. -/
theorem no_short (W : Warden) (d : W.dev = fun _ => leak) (q1 : Req 1) (r k σ) (ω : Tape 19) :
    ¬ (pl (thief (rig W keyed stored) q1 oL) 6 r k σ).Short ω := fun ⟨_, _, ⟨x, R, e, _⟩, _⟩ => by
  let S := rig W keyed stored
  have run := more (pl (thief S q1 oL) 6 r k σ) (M := fun m => m.m = q1.m)
    (E := fun a b x => x = ⟨c0, S.fl a b, (oL (if 6 < 5 then (k q1.u).1.1 else [])).1, (oL (if 6 < 5 then (k q1.u).1.1 else [])).2⟩)
    (f := fun a b => press (W.dev (S.h a)) 6 (S.h a) (k q1.u).1 (k q1.u).2.1 (wrd 6 k q1.u) (σ q1) q1 fun y => .done ⟨c0, S.fl a b, (oL y[1]!).1, (oL y[1]!).2⟩)
    rfl S.hp S.hq S.pq (fun a b => by rw [d]; exact Runs.press (j := 0) (fun _ => id) fun y h => .done (by rw [h])) ω
  obtain ⟨⟨_, _, _, rfl, g, -⟩, -⟩ := run
  rw [if_neg (by omega)] at g
  cases g.symm.trans e.1
  obtain ⟨-, _, -, _, -, -, -, -, a⟩ := gw_inv e.2
  exact keyed_nil a
/-- With a device that prints its key, that validator fails, for a press on any other txid. -/
theorem leak_loses (W : Warden) (d : W.dev = fun _ => leak) (q1 : Req 1) (m : q1.m.1 ≠ mL)
    (h : (thief (rig W keyed stored) q1 oL).pr 3 Play.Shade ≤ 1 / 4) : ¬ Bounds (gw W keyed stored) :=
  leak_fails (rig W keyed stored) q1 oL d (by simp [oL]) (by simp [oL, parse]) (fun z => ⟨rig_acc ⟨rfl, z, rfl⟩, fun ch c => by
    obtain ⟨ch', p, f, a, b, o, b1, v, x, x1, i, i1, dd, d1, d2⟩ := oL_thf z
    cases Option.mem_unique c p
    exact ⟨f, a, b, o, b1, v, x, x1, i, i1, dd, d1, fun p l => (d2 p l).imp_right (Or.imp_right fun ⟨Y, r, s, y, w⟩ =>
      ⟨Y, r, s, y, fun t => m (t.symm.trans w)⟩)⟩⟩) _ rfl (by
    have s1 : (thief (rig W keyed stored) q1 oL).short 6 = 0 := pr_zero _ 6 fun r k σ ω => no_short W d q1 r k σ ω
    have s2 : (thief (rig W keyed stored) q1 oL).wide 6 true = 0 :=
      avg_eq _ 6 fun r k σ ω τ => if_neg fun x => no_short W d q1 r k σ ω (wide_short gw_mute _ ω τ _ x)
    linarith)
/-- Some request has another txid. -/
theorem other_txid : ∃ q : Req 1, q.m.1 ≠ mL := by
  let z : Wd 32 := ⟨zero 32, rfl⟩
  by_cases e : mL = zero 32
  · exact ⟨⟨0, 0, z, z, ⟨le 32 1, rfl⟩, ⟨zero 96, rfl⟩⟩, e ▸ (by decide : le 32 1 ≠ zero 32)⟩
  · exact ⟨⟨0, 0, z, z, z, ⟨zero 96, rfl⟩⟩, Ne.symm e⟩
end ByteValidator.PlantedCases
#print axioms ByteValidator.PlantedCases.oL_thf
#print axioms ByteValidator.PlantedCases.leak_loses
#print axioms ByteValidator.PlantedCases.other_txid
