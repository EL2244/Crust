import ServiceChild.LowerStep
import LedgerRules.ChildLinearWires
import ServiceChild.PortStepsTest
/-! For the service child: port, mask and tree 0 precede every coin that is read; the wires of the row's BLAKE3 call are linear in committed bits; only p12 is uncommitted. -/
open Classical
namespace CompiledCircuits.IndexedVerifierText
open TowerField TowerProofs TowerProofs.CellExtract
open Rows (In Out)
open CompiledCircuits.HiddenVerifierText (On Bd)
variable {N : HF} {C : Log In Cell} {t : Text} {A : (ℕ → K) → Prop} {σ : ℕ → K}
namespace CoinOrder
theorem spl {M R O : Type} : ∀ (r r' : List R) {p p' : List (Itm M R O)} {z z' : M}, r.map .root ++ .msg z :: p = r'.map .root ++ .msg z' :: p' → r = r' ∧ z = z' ∧ p = p'
  | [], [], _, _, _, _, h => by simpa using h
  | [], _ :: _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, _, h => by simp at h
  | _ :: r, _ :: r', _, _, _, _, h => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq, Itm.root.injEq] at h; obtain ⟨a, b, c⟩ := spl r r' h.2; exact ⟨by rw [h.1, a], b, c⟩
theorem spl' {M R O : Type} {r r' : List R} {p p' : List (Itm M R O)} {z z' : M} (h : p ++ [.msg z] ++ r.map .root = p' ++ [.msg z'] ++ r'.map .root) : r = r' ∧ z = z' ∧ p = p' := by
  have := congrArg List.reverse h
  simp only [List.reverse_append, ← List.map_reverse, List.reverse_singleton, List.singleton_append] at this
  simpa using spl _ _ this
theorem past_inj : ∀ {L L'}, N.past L = N.past L' → L = L'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [HF.past] at h
  | _ :: _, [], h => by simp [HF.past] at h
  | e :: L, e' :: L', h => by
    simp only [HF.past] at h; have h := List.append_inj' h rfl; obtain ⟨-, b, c⟩ := spl' h.1
    rw [past_inj c, Prod.ext b (by simpa using h.2 : e.2 = e'.2)]
theorem reads_acc {l d n k v pre suf o} : ∀ {q a}, N.fmt.Acc C () (TowerProofs.CellExtract.norm (reads l d n q a k) v) pre suf o → ∃ a', a ⊆ a' ∧ N.fmt.Acc C () (TowerProofs.CellExtract.norm (k a') v) pre suf o
  | [], a, h => ⟨a, fun _ => id, h⟩
  | _ :: _, a, h => by
    rw [reads, TowerProofs.CellExtract.norm] at h; cases h with | read _ _ h => exact (reads_acc h).imp fun _ x => ⟨fun _ m => x.1 (by simp [m]), x.2⟩
theorem ite_acc {c : Prop} {_ : Decidable c} {p : Tree} {v pre suf o} (h : N.fmt.Acc C () (TowerProofs.CellExtract.norm (if c then p else .rej) v) pre suf o) : N.fmt.Acc C () (TowerProofs.CellExtract.norm p v) pre suf o := by
  split at h; exact h; cases h
theorem step_acc {s l μ a v pre suf o} (h : N.fmt.Acc C () (TowerProofs.CellExtract.norm (go t A (s :: l) μ a) v) pre suf o) : ∃ (z : In) (r : List (List In)) (z' : In) (c : Cell), ∃ suf' μ' a' v', suf = .msg z :: (r.map .root ++ .coin c :: suf') ∧
    N.fmt.Chain C () (pre ++ [.msg z] ++ r.map .root) z' ∧ C (z', c) ∧ a ++ (List.range' (256 * s.b + 168) 8).zip (pad 8 (w8 z)) ⊆ a' ∧ N.fmt.Acc C () (TowerProofs.CellExtract.norm (go t A l μ' a') v') (pre ++ [.msg z] ++ r.map .root ++ [.coin c]) suf' o := by
  rw [go, TowerProofs.CellExtract.norm] at h; cases h with | @send _ _ _ z _ _ h => ?_
  dsimp only at h; split at h
  · rw [TowerProofs.CellExtract.norm] at h; cases h with | coin x y h => ?_
    obtain ⟨a', u, h⟩ := reads_acc (ite_acc h)
    exact ⟨z, [], _, _, _, _, a', _, rfl, by simpa using x, y, fun _ m => u (List.mem_append_left _ (List.mem_append_left _ m)), by simpa using h⟩
  · rw [TowerProofs.CellExtract.norm] at h; cases h with | @commit _ _ _ r _ _ h => ?_
    rw [TowerProofs.CellExtract.norm] at h; cases h with | coin x y h => ?_
    obtain ⟨a', u, h⟩ := reads_acc (ite_acc h)
    exact ⟨z, [r], _, _, _, _, a', _, rfl, x, y, fun _ m => u (List.mem_append_left _ (List.mem_append_left _ m)), h⟩
theorem nil_acc {μ a v pre suf o} (h : N.fmt.Acc C () (TowerProofs.CellExtract.norm (go t A [] μ a) v) pre suf o) : suf = [] ∧ o = a := by
  rw [go] at h; split at h <;> cases h; exact ⟨rfl, rfl⟩
theorem go_sub : ∀ {l μ a v pre suf o}, N.fmt.Acc C () (TowerProofs.CellExtract.norm (go t A l μ a) v) pre suf o → a ⊆ o
  | [], _, _, _, _, _, _, h => (nil_acc h).2 ▸ fun _ => id
  | _ :: _, _, _, _, _, _, _, h => by obtain ⟨_, _, _, _, _, _, _, _, -, -, -, u, h⟩ := step_acc h; exact fun _ m => go_sub h (u (List.mem_append_left _ m))
theorem w8_on {b} {z : In} (h : ∀ e ∈ (List.range' b 8).zip (pad 8 (w8 z)), σ e.1 = e.2) : w8 z = (List.range' b 8).map σ := by
  simp [w8, Rows.D.l, pad, List.range'] at h ⊢; simp [h]
end CoinOrder
open CoinOrder
/-- L (newest first) is one hash chain of the log: each input holds the output of the step before -/
def Ch (N : HF) (C : Log In Cell) : List (In × Cell) → Prop | [] => True | e :: L => N.Tx C L e.1 ∧ C e
theorem go_chain : ∀ {l μ a v L suf o}, N.fmt.Acc C () (TowerProofs.CellExtract.norm (go t A l μ a) v) (N.past L) suf o → On σ o → Ch N C L → ∃ M, N.past L ++ suf = N.past (M ++ L) ∧ Ch N C (M ++ L) ∧ M.reverse.map (w8 ·.1) = l.map (mw σ)
  | [], _, _, _, _, _, _, h, _, c => ⟨[], by simp [(nil_acc h).1], c, rfl⟩
  | _ :: _, _, _, _, L, _, _, h, p, _ => by
    obtain ⟨z, r, y, c, _, _, _, _, rfl, ⟨L', x, e⟩, m, u, h⟩ := step_acc h
    obtain ⟨rfl, rfl, f⟩ := spl' e; cases past_inj f
    obtain ⟨M, a, b, d⟩ := go_chain (L := (z, c) :: L) h p ⟨x, m⟩
    exact ⟨M ++ [(z, c)], by simpa [HF.past] using a, by simpa using b, by simp [← d, mw, w8_on fun e n => p e (go_sub h (u (List.mem_append_right _ n)))]⟩
theorem rootNone {n} (h : ∀ i < n, N.cm i = 0) (k : N.cm n ≠ 0) : ∀ L : List (In × Cell), (L.length ≤ n → roots (N.past L) = []) ∧ (n < L.length → (roots (N.past L))[0]? = some (((L.reverse.map (·.1)).take (n + 1)).drop (n + 1 - N.cm n)))
  | [] => ⟨fun _ => rfl, nofun⟩
  | e :: L => by
    have i := rootNone h k L; simp only [HF.past, roots_append, roots, HF.rroot, List.append_nil, HF.rs, List.length_map, List.length_cons]
    refine ⟨fun l => by simp [i.1 (by omega), h L.length (by omega)], fun l => ?_⟩
    obtain rfl | l := Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l)
    · rw [i.1 le_rfl, if_neg k, List.take_of_length_le (l := List.map _ _) (by simp), List.reverse_take]; simp
    · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 (i.2 l)).1, i.2 l, List.reverse_cons, List.map_append, List.take_append_of_le_length (by simp; omega)]
/-- ORDER -/
theorem order {n tr a} (k : firstOk t n = true) (h : (hf t).fmt.Acc C () (TowerProofs.CellExtract.norm (go t A t.sp 0 []) default) [] tr a) (p : On σ a) : ∃ L, tr = (hf t).past L ∧ Ch (hf t) C L ∧ let z := L.reverse.map (·.1)
    n < z.length ∧ (z.take 7).flatMap w8 = (ServiceTables.pc t).map σ ∧ (roots tr)[0]? = some ((z.take (n + 1)).drop 7) := by
  obtain ⟨L, e, c, w⟩ := go_chain (L := []) h p trivial; simp only [firstOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at k
  have l : L.length = t.sp.length := by simpa using congrArg List.length w
  rw [List.append_nil] at e c; obtain rfl : tr = _ := e; have b : (hf t).cm n = n - 6 := k.1.2.2
  have := k.1.1; have := k.1.2.1
  refine ⟨L, rfl, c, by simp; omega, ?_, ((rootNone (n := n) (fun i j => ?_) (by omega) L).2 (by omega)).trans (by rw [b, show n + 1 - (n - 6) = 7 by omega])⟩
  · rw [ServiceTables.pc, List.map_flatMap, List.flatMap_def, List.flatMap_def, List.map_take, List.map_take, List.map_map]; exact congrArg (fun x => (List.take 7 x).flatten) w
  · have := k.2 (t.sp[i], i) (List.mem_zipIdx_iff_getElem?.2 (by simp [List.getElem?_take, j])); simpa [show i < t.sp.length by omega] using this.1
end CompiledCircuits.IndexedVerifierText
namespace LedgerRules.ChainCircuits.ChildRows
open First ByteBridge BlakeCompression
def s0 : List ℕ := [89, 90, 91, 92, 85, 86, 87, 88, 95, 96, 93, 94, 81, 82, 83, 84]
def m0 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 63] ++ .replicate 7 0
/-- the names of the 560 inner words and of the last state -/
def nmW := (First.run 0 (gN adds nodes 63) 7 m0 ([], s0)).getD default
theorem nm_ok : ok adds nodes 480 63 s0 m0 = true := by decide +kernel
/-- WIRES of the call dgB ka g j = cmp 0 (lf 40 27) ka g (j, 0, 0, 0) of a live row -/
theorem wires {L : Tab} (H : L.Holds) {i} (hi : i < L.R) (s : L.s2 i 24 = true) : let φ := lin nodes 480 (L.T i)
    First.run 0 gW 7 (toL (un (w4 (L.T i) 240) ⟨L.T i 270 &&& 0xffffff, 0, 0, 0⟩)) ([], toL (un (L.ka i) ⟨IV.a, IV.b, 0, lf 40 27⟩)) = some (nmW.1.map φ, nmW.2.map φ) := by
  obtain ⟨v, z, hv, N, B⟩ := H.add i hi
  obtain ⟨-, -, -, a4, a5, a6, a7, a8, -⟩ := q7; unfold Tab.s2 at s
  replace a4 := H.at hi a4; replace a5 := H.at hi a5; replace a6 := H.at hi a6; replace a7 := H.at hi a7; replace a8 := H.at hi a8
  eqn a4 [s]; eqn a5 [s]; eqn a6 [s]; eqn a7 [s]; eqn a8 [s]
  have w := hi_zero (Nat.lt_trans (low_lt (L.T i 270)) (by omega)); have u : v 63 = lo (L.T i 270 &&& 0xffffff) := (hv 62 (by omega)).trans (by rw [← lo_ww, ← a4]; rfl)
  dsimp only; rw [nmW, ← wires_lin nm_ok z hv N (fun e m => (B e m).eq) rfl]
  have e : ∀ h < 480, v (h + 1) = _ := hv
  simp only [s0, m0, List.map, List.replicate, List.cons_append, List.nil_append, z, u, e 0, e 1, e 2, e 3, e 4, e 5, e 6, e 7, e 80, e 81, e 82, e 83, e 84, e 85, e 86, e 87, e 88, e 89, e 90, e 91, e 92, e 93, e 94, e 95, Nat.reduceLT, half, Nat.reduceMod, Nat.reduceDiv, Nat.reduceAdd, if_true, Nat.reduceEqDiff, if_false, ← a5, ← a6, ← a7, ← a8, toL, un, w]; rfl
/-- UNCOMMITTED: the relation reads the permutation only at out i lam, on limbs of the row -/
theorem only_p12 {L : Tab} {Kq} (h : ∀ i lam, Kq ((List.range 21).map fun ln => match inSrc lam ln with | some w => L.T i w | none => 0) = L.out i lam) : Tab.Holds {L with Kp := Kq} ↔ L.Holds := by
  have e : ∀ i lam q ka a b c, Tab.Eqn {L with Kp := Kq} i lam q ka a b c ↔ L.Eqn i lam q ka a b c := fun i lam _ _ _ _ _ => by unfold Tab.Eqn; rw [← h i lam]; rfl
  have s : ∀ n, Tab.stSum {L with Kp := Kq} n = L.stSum n := fun n => by induction n <;> simp [Tab.stSum, *]
  exact ⟨fun x => ⟨fun _ a _ b _ c _ d => (e ..).1 (x.1 _ a _ b _ c _ d), s _ ▸ x.2, x.3, x.4⟩, fun x => ⟨fun _ a _ b _ c _ d => (e ..).2 (x.1 _ a _ b _ c _ d), (s _).trans x.2, x.3, x.4⟩⟩
end LedgerRules.ChainCircuits.ChildRows
namespace CompiledCircuits.ServiceTables
open TowerField TowerProofs LedgerRules.ChainCircuits LedgerRules.ChainCircuits.ChildRows LedgerRules.ChainCircuits.First BlakeCompression BlakeCipher ByteBridge
/-- the arithmetic of the text names no coin of round 0 (step 6) -/
theorem no_coin (S a s s' r) : inOf S ((a, s) :: r) = inOf S ((a, s') :: r) := by
  have d : ∀ x k, 0 < k → List.drop k (x :: r) = r.drop (k - 1) := fun _ k h => by cases k; omega; rfl
  simp (disch := omega) only [inOf, sl, d, List.take_succ_cons, List.take_zero, List.flatMap_cons]
attribute [local irreducible] text IndexedVerifierText.go IndexedVerifierText.L0 TowerProofs.AgreeCount.Lv.Cand nmW
/-- f lies near the first tree of tr, a run in the log on the words σ (list or unique decode) -/
def At (pk : W4) (D : Finset (Rows.In × TowerProofs.CellExtract.Cell)) (σ : ℕ → K) (tr : (IndexedVerifierText.hf (text (SP pk))).fmt.Tr) (f : ℕ → FF) : Prop := let t := text (SP pk); let l := IndexedVerifierText.L0 AgreeCount.u0 64 6 54 ((pc t).map σ)
  (∃ a, (IndexedVerifierText.hf t).fmt.Acc (· ∈ D) () (TowerProofs.CellExtract.norm (IndexedVerifierText.go t (Ar (SP pk)) t.sp 0 []) default) [] tr a ∧ HiddenVerifierText.On σ a) ∧ ∃ u ∈ ((IndexedVerifierText.hf t).fmt.tabs (· ∈ D) () tr)[0]?, l.Cand AgreeCount.ptE 7 (l.orc [u] 0) f
/-- FIRST -/
theorem first {pk n D σ tr f} (k : IndexedVerifierText.firstOk (text (SP pk)) n = true) (g : At pk D σ tr f) : let N := IndexedVerifierText.hf (text (SP pk)); let x := (pc (text (SP pk))).map σ; let T := tabOf 12 pk x ((RH pk).W f)
    (∃ L, tr = N.past L ∧ IndexedVerifierText.Ch N (· ∈ D) L ∧ let z := L.reverse.map (·.1); n < z.length ∧ (z.take 7).flatMap TowerProofs.CellExtract.w8 = x ∧
      let l := IndexedVerifierText.L0 AgreeCount.u0 64 6 54 x; l.Cand AgreeCount.ptE 7 (l.orc [N.fmt.tab (· ∈ D) () 0 ((z.take (n + 1)).drop 7)] 0) f) ∧
    (∀ a s s' r, inOf (SP pk) ((a, s) :: r) = inOf (SP pk) ((a, s') :: r)) ∧
    (∀ i a z, z < 64 → (ChildRows.tb (T.T i a) z ↔ AgreeCount.cd (f (OracleLayers.gath (kap 10 2) ((z + 64 * a) / 32 + 1024 * i))) ((z + 64 * a) % 32) = 1)) ∧
    (∀ U U' h, lin nodes 480 (fun i => U i ^^^ U' i) h = lin nodes 480 U h ^^^ lin nodes 480 U' h) ∧
    (T.Holds → ∀ i < T.R, T.s2 i 24 → let j := T.T i 270 &&& 0xffffff; let φ := lin nodes 480 (T.T i); w4 (T.T i) 404 = dgB (T.ka i) (w4 (T.T i) 240) j ∧
      First.run 0 gW 7 (First.toL (un (w4 (T.T i) 240) ⟨j, 0, 0, 0⟩)) ([], First.toL (un (T.ka i) ⟨IV.a, IV.b, 0, lf 40 27⟩)) = some (nmW.1.map φ, nmW.2.map φ)) ∧
    ∀ Kq, (∀ i lam, Kq ((List.range 21).map fun ln => match inSrc lam ln with | some w => T.T i w | none => 0) = T.out i lam) → (Tab.Holds {T with Kp := Kq} ↔ T.Holds) := by
  obtain ⟨⟨a, h, p⟩, u, m, d⟩ := g; obtain ⟨L, rfl, c, l, x, r⟩ := IndexedVerifierText.order k h p
  refine ⟨⟨L, rfl, c, l, x, ?_⟩, no_coin _, fun i a z l => ?_, lin_xor _ _, fun H i hi s => ⟨(f_live H hi s).2.2.2.2.1, wires H hi s⟩, fun _ => only_p12⟩
  · rw [Fmt.tabs, List.getElem?_mapIdx, r] at m; cases m; exact d
  · simp only [tabOf, tb_ofB _ _ _ le_rfl, l, decide_true, Bool.true_and, decide_eq_true_eq]; rfl
#print axioms first
#print axioms LedgerRules.ChainCircuits.First.run_rnds
end CompiledCircuits.ServiceTables
