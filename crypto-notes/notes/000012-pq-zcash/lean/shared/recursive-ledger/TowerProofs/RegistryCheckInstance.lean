import TowerProofs.ModelParameters
import TowerProofs.UniformCellCoins
/-! A toy registry of two programs that passes every check of Rgs.Chk, with a client that meets their rows: one runs a verifier over Keccak-f, the other runs the verifier of the first over BLAKE3. -/
set_option maxRecDepth 100000
namespace TowerProofs.SlotProgramsModel.CheckedPair
open BlakeCipher ModelParams
def tab {α : Type} (n : ℕ) (f : ℕ → α) : Array α := Array.ofFn (n := n) fun i => f i
theorem tab_getD {α : Type} {n : ℕ} (f : ℕ → α) {s} (d) (l : s < n) : (tab n f).getD s d = f s := by
  simp only [tab, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dif_pos l]; rfl
/-- view 0 is the identity, and view j + 1 reads bit j -/
def views : Array (Array Q) := tab 129 fun v => tab 128 fun i => if v = 0 then Q.of (2 ^ i) else if i + 1 = v then 1 else 0
theorem views_bit : bitOk views (· + 1) = true := by
  simp only [bitOk, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  exact fun j a => ⟨by omega, fun i b => by rw [views, tab_getD _ _ (by omega), tab_getD _ _ b]; simp⟩
/-- the powers of Frobenius, then the low half -/
def frobenius : Array (Array Q) := tab 129 fun v => tab 128 fun i => if v < 128 then Q.of (2 ^ i) ^ 2 ^ v else if i < 64 then Q.of (2 ^ i) else 0
theorem frobenius_ok : ReferenceVerifier.frOk frobenius = true ∧ (List.range 128).all (fun i => ReferenceVerifier.im frobenius 128 i = if i < 64 then Q.of (2 ^ i) else 0) = true := by
  have e : ∀ v < 128, ∀ i < 128, ReferenceVerifier.im frobenius v i = Q.of (2 ^ i) ^ 2 ^ v := fun v a i b => by
    rw [ReferenceVerifier.im, frobenius, tab_getD _ _ (by omega), tab_getD _ _ b, if_pos a]
  simp only [ReferenceVerifier.frOk, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  refine ⟨fun j a => ⟨by rw [e 0 (by omega) j a, pow_zero, pow_one], fun i b => ?_⟩, fun i b => by
    rw [ReferenceVerifier.im, frobenius, tab_getD _ _ (by omega), tab_getD _ _ b, if_neg (by omega)]⟩
  rw [e _ (Nat.mod_lt _ (by omega)) i b, e j a i b, ← pow_add, ← two_mul, ← pow_succ']
  by_cases c : j + 1 < 128; · rw [Nat.mod_eq_of_lt c]
  rw [show j + 1 = 128 by omega, Nat.mod_self, pow_zero, pow_one, ← card_Q, FiniteField.pow_card]
/-- merge sort by the atom is the stable insertion sort, which unfolds by structural recursion -/
theorem sort_eq : ∀ l : Fm, l.mergeSort (fun a b => a.1 ≤ b.1) = l.insertionSort fun a b => a.1 ≤ b.1
  | [] => by simp
  | a :: l => by
    have t : ∀ a b c : ℕ × Q, decide (a.1 ≤ b.1) = true → decide (b.1 ≤ c.1) = true → decide (a.1 ≤ c.1) = true := by simp; omega
    have o : ∀ a b : ℕ × Q, (decide (a.1 ≤ b.1) || decide (b.1 ≤ a.1)) = true := by simp; omega
    obtain ⟨u, v, e, e', h⟩ := List.mergeSort_cons t o a l
    have p := List.pairwise_mergeSort t o (a :: l)
    rw [List.insertionSort_cons, ← sort_eq l, e, e']
    rw [e] at p
    replace p := (List.pairwise_cons.1 (List.pairwise_append.1 p).2.1).1
    clear e e'
    induction u with
    | nil => cases v; rfl; exact (if_pos (of_decide_eq_true (p _ (.head _)))).symm
    | cons b u ih => rw [List.cons_append, List.cons_append, List.orderedInsert_cons, if_neg (by simpa using h b (.head _)), ih fun c m => h c (.tail _ m)]
theorem nf_eq : SlotProgramsModel.nf = fun l => match l.insertionSort fun a b => a.1 ≤ b.1 with | [] => [] | e :: l => merge e l :=
  funext fun l => by rw [SlotProgramsModel.nf, sort_eq]; rfl

def fd (i : Fin 2) : Q × Q := (Q.of (i + 1), 0)
theorem fd_inj : Function.Injective fun i => (fd i).1 := by decide
/-- a root, the statement (x, y), three words (u, v, w) and a challenge c; the checks are x u = y and v c = w -/
def body : List HI := [.com, .stm, .snd, .snd, .snd, .cns [0], .coin [], .ar (.enf [(0, 2)] 1), .ar (.enf [(3, 5)] 4), .fin]
def kid : Kid := ⟨1, 2, [fd 0], body⟩
/-- hints and calls are placed in the order of their use -/
def next : ℕ × ℕ → Ins Fm → (ℕ × ℕ) × List Fm × ℕ
  | (h, c), .inp => ((h + 1, c), [pl (20 + h)], 0)
  | (h, c), .call .. => ((h, c + 1), [], c)
  | s, _ => (s, [], 0)
/-- the rows and the counters of calls that a text needs -/
def need : PG Fm → ℕ × ℕ → List Row × List Rows.D
  | .ret _, _ => ([], [])
  | .op i k, s => let a := next s i; let r := symI ⟨0, #[], #[], #[], #[]⟩ (a.2.1.getD · []) a.2.2 i; let t := need (k r.1) a.1
    (r.2.1 ++ t.1, (match i with | .call t .. => [ctD t] | _ => []) ++ t.2)
def terms (f : Fm) : List (ℕ × ℕ × Q) := f.map fun e => if e.1 = 0 then (52, 0, e.2) else ((e.1 - 1) / 4096, (e.1 - 1) % 4096, e.2)
/-- one slot for each row -/
def prog : Prog := let x := need ((Top.m kid).pg (· + 1)) (0, 0); let n := x.1.length
  ⟨6, n, #[], views, (x.1.flatMap fun r => let p := r.ps.headD ([], []); [terms p.1, terms p.2, terms r.c]).toArray,
    tab n (3 * ·), tab n (3 * · + 1), tab n (3 * · + 2), #[], x.2.toArray, []⟩
theorem prog_ok : check prog ⟨next, prog.tb.R.toList.idxOf, fun s _ => s⟩ (0, 0) ((Top.m kid).pg (· + 1)) = true ∧ prog.ns = 23 ∧ prog.ct.size = 3 := by
  delta check sym sym._f stepS Prog.tb symI nrm nrm._f; rw [nf_eq]; decide +kernel

/-- the verifier over Keccak-f: one step that absorbs four lanes, which are the statement -/
def lanes : List (Option Q) := List.replicate 4 none ++ (List.replicate 12 0 ++ [Q.of (2 ^ 32), 0, 0, 0, 0]).map some
def leafBody : List KeccakPrograms.HI := [.cap lanes, .stm 4]
def leafProg : KeccakPrograms.Prog := ⟨1, #[tab 128 fun i => Q.of (2 ^ i)],
  tab 12 fun i => if i < 4 then .pub i else if i < 8 then .view 0 [2 * i] [] else .sum 0 [(1, i - 8), (1, i - 4)] [], [8, 9, 10, 11],
  (((ivD 0).l.map fun u => some (KeccakPrograms.e u)) ++ lanes).zipIdx.filterMap fun x => x.1.map fun c => ([2 * x.2], [], c)⟩
def leafNext : ℕ → Ins Fm → ℕ × List Fm × ℕ
  | h, .inp => (h + 1, [], 8 + 2 * h)
  | h, .dot _ k => (h, [k], 0)
  | h, _ => (h, [], 0)
theorem leaf_ok : KeccakPrograms.check leafProg ⟨leafNext, leafProg.tb.R.toList.idxOf, fun s _ => s⟩ 0 (KeccakPrograms.start false 20 ((ivD 0).l.map KeccakPrograms.e) leafBody) = true ∧
    KeccakPrograms.okK leafProg.VT false 20 1 0 1 63 0 leafBody 0 0 0 false = true := by
  delta KeccakPrograms.check KeccakPrograms.sym KeccakPrograms.sym._f KeccakPrograms.stepS KeccakPrograms.Prog.tb KeccakPrograms.Prog.lrow KeccakPrograms.split KeccakPrograms.symK symI nrm nrm._f
  rw [nf_eq]; decide +kernel

noncomputable abbrev π : BlakeCipher.Par := par fd fd_inj
noncomputable abbrev κ : FamilyFormats.Par := ⟨false, 63, {ivD 0}, 0⟩
def registry : Regy (Fin 2) := ⟨![.r1, .m 0], ![1, 2], fun _ => 1, fun _ => 1, ![.dig 0, .dig 1], ∅⟩
variable (P : SealedCell.Par)
@[reducible] noncomputable def build : Build π 1024 Unit where
  N := ModelParams.nf fd fd_inj id Function.injective_id (fun _ _ => [0, 1]) fun x l => if l = 1 then .inr (x + 1) else .inl 0
  H := hp fd fd_inj fun _ => ⟨0, 0, 0, 0⟩
  c := cfg [] 2
  R := registry
  α := List Q × List Q
  W := Unit
  p _ := iop views 0 2 body #[] 0 []
  st a := toD a.1
  E _ _ _ := ()
  Valid _ _ _ := True
  gates _ _ := []
  L := ⟨Empty, Unit, Unit, Unit, Unit, ⟨Unit, fun _ _ _ _ _ => False, fun _ _ _ _ => False, fun _ _ _ _ _ _ => False, fun _ => id, fun _ => id, id, nofun, nofun, id, nofun⟩,
    nofun, nofun, nofun, nofun, nofun⟩
  lst := nofun
  V _ := True
  nfm _ _ _ _ := .ret default
  T _ := ⟨0, 0, 0, 0⟩
  Vf _ _ _ _ := True
  alg := 1
  depth := 48
  par _ := P
  D0 := ∅
noncomputable def programs : Rgs (build P) κ where
  VT := views
  tv := 0
  bv := (· + 1)
  P _ := prog
  top _ := .m kid
  body _ := body
  par _ := []
  ns _ := 2
  E _ _ _ := []
  VK _ := True
  M := ⟨Unit, fun _ => ivD 0, fun _ _ _ => rfl, fun _ => Finset.mem_singleton_self _, fun _ => 1, fun _ i => i, fun _ _ => 1, fun _ _ => 1⟩
  lf _ := ()
  KP _ := leafProg
  kv _ := leafBody
  kr _ := (leafBody, 0, [])
  LW := Unit
  LE _ _ _ := ()
  LV _ _ _ := True
  Lg _ _ := []
  D0 := ∅
theorem checked : (programs P).Chk ∧ ∀ f, registry.WT f ∧ registry.WS f := by
  refine ⟨⟨fun (f : Fin 2) n => ?_, fun _ _ a _ h => ⟨a, h, rfl⟩, views_bit, fun _ => ⟨one_pos, 0, 1, fun _ => ⟨rfl, rfl, rfl⟩, leaf_ok.2, ⟨frobenius, fun _ => (0, 0), fun _ => 0, ?_⟩, _, _, _, leaf_ok.1⟩,
    ⟨RingHom.id _, φD_dg⟩, le_rfl, fun _ => dn_nm, fun _ => rfl⟩, fun f => by fin_cases f <;> simp [Regy.WT, Regy.WS, Regy.shape, registry]⟩
  · obtain rfl : f = 1 := by fin_cases f; exacts [(n rfl).elim, rfl]
    refine ⟨rfl, ⟨_, _, _, prog_ok.1⟩, regd fd fd_inj id Function.injective_id _ _ (l := [0]) (by decide) rfl (List.forall_mem_singleton.2 (by decide +kernel)) ⟨[0], [], (by decide +kernel : Tag.tagK views [fd 0] 2 body [0] [] = true)⟩,
      ⟨⟨rfl, rfl, by decide, fun _ _ _ _ _ _ _ _ _ => trivial⟩, 1, rfl⟩, List.forall_mem_singleton.2 ⟨rfl, fun q l ch s e => ?_⟩⟩
    obtain ⟨u, rfl⟩ := s.resolve_right fun a => a.1 rfl
    obtain rfl : fd 0 = q := List.head_eq_of_cons_eq u
    obtain rfl : ch = (0 : Fin 2) := fd_inj (d2_inj e).1
    exact ⟨one_lt_two, rfl, rfl, rfl⟩
  · have : ReferenceVerifier.strip leafBody leafBody 0 = some ([], 4) := by simp [leafBody, ReferenceVerifier.strip]
    simp only [programs, ReferenceVerifier.agreeK, this, frobenius_ok.1, frobenius_ok.2]; rfl

/-- a toy answer to a call: the sum of the two halves of the block, and the first half -/
def answer (z : Rows.In) : BlakeCipher.Cell π := (fun _ => ⟨dx z.m0 z.m1, z.m0⟩, fun _ => ⟨z.m0, z.m0⟩)
/-- the hints x, y, the root, u, v, w; under the toy answers the challenge is u -/
def hint (n : ℕ) : Q := [Q.of 2, Q.of 2 * Q.of 3, Q.of 5, Q.of 7, Q.of 3, Q.of 9, Q.of 9 * Q.of 3].getD (n - 20) 0
/-- chaining value, block and output of the three calls, in words of 128 bits -/
def call (c j : ℕ) : Q := let h := fun i => hint (20 + i); let v := ivD 2
  let z := [[q2 v.a v.b, q2 v.c v.d, h 0, h 1, 0, 0], [1, 0, h 2, h 3, h 0, h 1], [h 2 + h 0, h 3 + h 1, h 4, h 5, h 6, 0]].getD c []
  let g := (z.getD · 0); if j < 6 then g j else if j < 8 then g (j - 2) + g (j - 6) else g (j - 6) + g (j - 8)
def statement : Leaf.Dg := dg (hint 20) (hint 21)
/-- the state that the step over Keccak-f absorbs -/
def state (i : ℕ) : TowerField.K := ((ivD 0).l ++ statement.l).getD i (if i = 20 then 2 ^ 32 else 0)
def client (k : FamilyFormats.St → FamilyFormats.St) : SlotProgramsModel.Cl Unit where
  W := ⟨fun c r a b => (List.range 4).any fun l => Rows.io l ≤ r ∧ r < Rows.io l + 10 ∧ BitVec.getLsbD (call c (r - Rows.io l)) (32 * b + 4 * a + l), fun n => BitVec.getLsbD (hint n)⟩
  pub i := hint (19 + i)
  ln n := if n % 2 = 0 then state (n / 2) else k (state ·) (.ofNat 25 (n / 2))
  lp i := state (4 + i)
  val i := if i < 8 then q2 (state (4 + i % 4)) 0 else 0
  cert _ := ()
theorem own_block (z) : (BlakeCipher.own π z).1.m0 = z.m0 ∧ (BlakeCipher.own π z).1.m1 = z.m1 := by
  unfold BlakeCipher.own; split_ifs <;> exact ⟨rfl, rfl⟩
theorem merge_rows : prog.Sat (wd (client id).W (client id).pub) := by unfold Prog.Sat; decide +kernel
theorem calls : ∀ c < 3, let g := Rows.gate ((client id).W.cal c) ⟨0, 0, 0, 0⟩; (⟨dx g.1.m0 g.1.m1, g.1.m0⟩ : Rows.Out) = ⟨low g.2, dx g.2.hi g.1.cv⟩ := by decide +kernel
theorem leaf_rows (k) : leafProg.Sat (client k).ln (client k).lp (client k).val := by
  have e : ∀ i, KeccakPrograms.xs (client k).ln [2 * i] = state i := fun i => by simp [KeccakPrograms.xs, client]
  refine ⟨fun i x h => ?_, show ∀ i ∈ [8, 9, 10, 11], (client id).val i = 0 by decide, fun r m => ?_⟩
  · have l : i < 12 := by simpa [leafProg, tab] using (Array.getElem?_eq_some_iff.1 h).1
    have a : ∀ y, ap leafProg.mp 0 y = y := fun y => (Q.apl_congr y 128 fun i l => by rw [show leafProg.mp.getD 0 #[] = tab 128 fun i => Q.of (2 ^ i) from rfl, tab_getD _ _ l]).trans (Q.apl_id y)
    simp only [leafProg, tab, Array.getElem?_ofFn, dif_pos l, Option.some.injEq] at h
    subst h
    interval_cases i <;> simp only [Nat.reduceLT, if_true, if_false, KeccakPrograms.wv, a, e]
    iterate 8 rfl
    all_goals show (0 : Q) = dotV (dotV 0 [(1, (client id).val _), (1, (client id).val _)]) []; decide +kernel
  · have : ∀ r ∈ leafProg.fx, ∃ i < 25, r.1 = [2 * i] ∧ r.2.1 = [] ∧ q2 (state i) 0 = r.2.2 := by decide +kernel
    obtain ⟨i, -, a, b, c⟩ := this r m
    rw [a, b, e]; exact c
/-- The other hypotheses of Rgs.rows hold for both programs: one client meets the rows, on the toy answers and on any function in place of Keccak-f. -/
theorem satisfied (k) (f : Fin 2) : (programs P).Valid f ([hint 20, hint 21], []) [client k] ∧
    (∀ g ∈ (programs P).gates f [client k], prim π (fun e => answer e.1 = e.2) g.1) ∧ ∀ g ∈ (programs P).kg f [client k], g.1.2 = k g.1.1 := by
  refine ⟨⟨⟨statement, [[statement]], ?_, rfl, .cons ?_ .nil⟩, fun _ _ => trivial, fun _ _ => trivial⟩, fun g m => ?_, fun g m => ?_⟩
  · fin_cases f <;> rfl
  · fin_cases f
    exacts [.inl ⟨rfl, show [statement] = [⟨state 4, state 5, state 6, state 7⟩] by decide +kernel, leaf_rows k⟩, .inr ⟨nofun, rfl, rfl, merge_rows, nofun⟩]
  · refine ⟨(_, answer _), rfl, rfl, ?_⟩
    simp only [Rgs.gates, List.flatMap_singleton, List.mem_filterMap, List.mem_range, Option.map_eq_some_iff] at m
    obtain ⟨i, l, d, e, rfl⟩ := m
    have c : ctq 6 i < prog.ct.size := (Array.getElem?_eq_some_iff.1 e).1
    replace l : i < prog.ct.size * 2 ^ 6 * 2 := l
    rw [prog_ok.2.2] at c l
    simp only [answer, own_block]
    exact calls i (by unfold ctq at c; omega)
  · fin_cases f
    · obtain rfl : g = _ := List.mem_singleton.1 m
      have : (fun l : Fin 25 => (client k).ln (50 * 0 + 2 * l)) = fun l : Fin 25 => state l := funext fun l => by simp [client]
      funext l
      show (client k).ln _ = k (fun l : Fin 25 => (client k).ln (50 * 0 + 2 * l)) l
      rw [this]
      show (if (50 * 0 + 2 * l.1 + 1) % 2 = 0 then _ else k _ (.ofNat 25 ((50 * 0 + 2 * l.1 + 1) / 2))) = _
      rw [if_neg (by omega), show (50 * 0 + 2 * l.1 + 1) / 2 = l.1 by omega, Fin.ofNat_val_eq_self]
    · cases m
/-- So the rule of each format follows. -/
theorem follows (k : FamilyFormats.St → FamilyFormats.St) (f : Fin 2) : let B := fun e : Rows.In × BlakeCipher.Cell π => answer e.1 = e.2
    registry.Rel (build P).c ((build P).Is B) (fun ch S => registry.rank ch < registry.rank f ∧ (programs P).build.Nd B ch S) (Build.LfC (programs P).leaf fun g => g.2 = k g.1) f [statement] :=
  have s := satisfied P k f; Rgs.rows (checked P).1 ⟨answer, fun _ => id⟩ s.1 s.2.1 s.2.2
#print axioms checked
#print axioms follows
end TowerProofs.SlotProgramsModel.CheckedPair
