import Validator.ValidatorParts.More
import Authority.ApprovalTables.RoundPoints
import Validator.ValidatorParts.SealItems
/-! The validator, from its parts. -/
namespace ByteValidator
/-- The files of one branch; tb, tb1 are the tables of steps 0 and 1. -/
structure Files (X : Type) where
  rules : Rules
  (fd aty : Str)
  (tb tb1 : Tables)
  x : X
/-- Any data: the net and the files by branch. -/
structure Nets (X : Type) where
  net : Net
  k0 : Files X
  ks : List (Files X)
def Nets.kit {X : Type} (nf : Nets X) (b : Nat) : Files X := (nf.k0 :: nf.ks).getD b nf.k0
/-- The files with the tables of step s in tb. -/
def Files.at {X : Type} (fl : Files X) (s : Nat) : Files X := {fl with tb := if s = 0 then fl.tb else fl.tb1}
def Files.nco {X : Type} (fl : Files X) (s : Nat) : Nat := (fl.at s).tb.nco
/-- ok tests the files, with V's coins; entry is the number of the entry of a list, ver its verifier, which outputs the shape of
its trees (no roots); keep reads the first six coins. -/
structure Mods (X : Type) where
  ok : Cfg → Files X → Coin → Bool
  entry : Files X → List Item → Nat
  ver : Files X → List Item → XP Seal
  pass : Tree → F → Nat → Str → Bool
  keep : Files X → Str → Str → Str → Nat → Str → Bool
def orE {α : Type} (e : String) : Option α → Except String α
  | some a => pure a
  | none => throw e
variable {X : Type} (M : Mods X) (c : Cfg) (fl : Files X) (nf : Nets X) (g : Log)
def mkItem (s : Nat) (co : Str) (x : Stmt) : Option Item := if x.step = s ∧ x.pid = c.pid ∧ x.K = (fl.at s).tb.K then
  (if x.g < x.R then acOf g fl.aty x else some []).map fun ac => ⟨x.cut, co, ac⟩ else none
/-- An octet, what the report shows of it, its items. -/
def itemsOf (b : Nat) (o : Oc) : Option (Octet × List Item) := let s := (o.xs.headD default).step; let T := (fl.at s).tb
  (test ((o.xs.headD default).br = b ∧ b < 2 ^ 16)).bind fun _ => (T.coins 0 o.ans).bind fun co =>
    (o.xs.mapM (mkItem c fl g s co)).map (o.pub (placesOf 40 (co.drop T.n6)) (le 2 b ++ (le 1 s ++ co.take T.n6)), ·)
def split {α : Type} (p : α → Bool) (f : List α → List α) (l : List α) : List α := f (l.filter p) ++ f (l.filter (!p ·))
/-- By step, pairs first. -/
def sortL : List Item → List Item := split (·.st.step = 0) (split (·.pair) id)
/-- One seal, with its roots, and its last state. -/
def sealV (its : Array Item) (z : List Nat × Str) : Except String (Seal × Str) := do
  let l := sortL (z.1.map (its[·]!))
  let _ ← orE "fit" (test (ListOk fl.nco l))
  let sid ← orE "log" ((Tm.sid fl.fd fl.aty (M.entry fl l) l).eval g)
  let r ← orE "seal" ((M.ver fl l).verify g sid z.2)
  let _ ← orE "seal" (test (r.1.trees.length ≤ r.2.1.length))
  pure ({r.1 with roots := r.2.1}, r.2.2)
/-- The proofs of a block. -/
def proofs (k : Blk) : Except String (Report × List Str) := do
  let os ← orE "zero" (k.ys.mapM fun y => octets g y.st)
  let u ← orE "coin" (os.flatten.mapM (itemsOf c fl g k.br))
  let its := (u.flatMap (·.2)).toArray
  let w := ((rlog k.cols).map (·.1)).getD []
  let _ ← orE "items" (test ((w.flatMap (·.1)).mergeSort = List.range its.size))
  let zs ← w.mapM (sealV M fl g its)
  let ap ← orE "log" (((k.ys.flatMap (·.st)).filter fun x => x.g < x.R).mapM (apx g fl.aty))
  pure (⟨zs.map (·.1), u.map (·.1), ap.map (·.tag k.br)⟩, zs.map (·.2))
/-- The state, the report so far, the last states of the last block's seals. -/
structure VS where
  s : LS
  m : MS
  R : Report
  last : List Str
def VS.step (v : VS) (b : Str) : Except String VS := do
  let r ← orE "ledger" (v.s.step c nf.net g b)
  let _ ← orE "branch" (test (r.2.br ≤ nf.ks.length))
  let m ← more c nf.net (nf.kit r.2.br).rules g v.s r.1 v.m b r.2
  let p ← proofs M c (nf.kit r.2.br) g r.2
  let R : Report := ⟨p.1.seals ++ v.R.seals, p.1.octets ++ v.R.octets, p.1.apps ++ v.R.apps⟩
  let _ ← orE "brief" (test (R.seals.length ≤ 2 ^ 33 ∧ R.octets.length ≤ 2 ^ 41 ∧ R.apps.length ≤ 2 ^ 44))
  pure ⟨r.1, m, R, p.2⟩
def Nets.ok (r : Coin) : Bool := (nf.ks.length < 2 ^ 12 ∧ ((nf.k0 :: nf.ks).map (SealLevels.fit 32 ·.fd)).Nodup) && (nf.k0 :: nf.ks).all (M.ok c · r)
def VS.init (r : Coin) : Option VS := if nf.ok M c r then (LS.init c g).map (⟨·, .init, ⟨[], [], []⟩, []⟩) else none
/-- The state after the blocks bs. -/
def after (r : Coin) (bs : List Str) : Option VS := (VS.init M c nf g r).bind fun v => (bs.foldlM (VS.step M c nf g) v).toOption
theorem after_nil (r) : after M c nf g r [] = VS.init M c nf g r := by unfold after; cases VS.init M c nf g r <;> rfl
/-- The run may go block by block. -/
theorem after_snoc (r bs b) : after M c nf g r (bs ++ [b]) = (after M c nf g r bs).bind fun v => (v.step M c nf g b).toOption := by
  unfold after
  cases VS.init M c nf g r with
  | none => rfl
  | some v =>
    simp only [Option.bind_some, List.foldlM_append, List.foldlM_cons, List.foldlM_nil, bind_pure]
    cases bs.foldlM (VS.step M c nf g) v <;> rfl
/-- The size is tested before anything is parsed. -/
def fits (t : Nat) (b : Str) : Bool := b.length ≤ (nf.kit (c.no (c.br t).bd)).rules.cap c t
theorem VS.fits {v : VS} {b} (h : ¬ fits c nf v.s.len b) : (v.step M c nf g b).toOption = none := by
  unfold VS.step
  cases e : v.s.step c nf.net g b with
  | none => rfl
  | some r =>
    have : r.2.br = c.no (c.br v.s.len).bd := by
      iterate 15 obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
      cases e; rfl
    have u : more c nf.net (nf.kit r.2.br).rules g v.s r.1 v.m b r.2 = throw "bytes" := by
      unfold more; rw [this]; exact congrArg (need · _ >>= _) (Bool.eq_false_iff.2 h)
    show (orE _ _ >>= fun _ => more .. >>= _).toOption = _
    rw [u]; cases test (r.2.br ≤ nf.ks.length) <;> rfl
def after' (r : Coin) (bs : List Str) : Option VS := (VS.init M c nf g r).bind (bs.foldlM fun v b => if fits c nf v.s.len b then (v.step M c nf g b).toOption else none)
@[csimp] theorem after_eq : @after = @after' := by
  funext X M c nf g r bs
  refine congrArg (Option.bind _) (funext fun v => ?_)
  induction bs generalizing v with
  | nil => rfl
  | cons b _ ih =>
    rw [List.foldlM_cons, List.foldlM_cons, ite_eq_left_iff.2 fun h => (VS.fits M c nf g h).symm]
    cases v.step M c nf g b with | error => rfl | ok => exact ih _
/-- The state less the report: its three lengths. -/
structure CS where
  s : LS
  m : MS
  n : Nat × Nat × Nat
def VS.core (v : VS) : CS := ⟨v.s, v.m, v.R.seals.length, v.R.octets.length, v.R.apps.length⟩
def CS.init : Option CS := (LS.init c g).map (⟨·, .init, 0, 0, 0⟩)
def CS.step (v : CS) (b : Str) : Option CS := do
  test (fits c nf v.s.len b)
  let u ← (VS.step M c nf g ⟨v.s, v.m, ⟨[], [], []⟩, []⟩ b).toOption; let k := u.core.n; let n := (k.1 + v.n.1, k.2.1 + v.n.2.1, k.2.2 + v.n.2.2)
  test (n.1 ≤ 2 ^ 33 ∧ n.2.1 ≤ 2 ^ 41 ∧ n.2.2 ≤ 2 ^ 44)
  return ⟨u.s, u.m, n⟩
/-- Price, largest K; actions and bytes that a lone form may have. -/
structure Lim where
  (price K n bytes : Nat)
/-- Whatever V took fits: blocks in their 2^15 places, files in 342 tops. -/
def Roomy : Prop := c.E ≤ 2 ^ 15 ∧ ∀ k ∈ nf.k0 :: nf.ks, k.rules.r[7]! ≤ 2 ^ 14
instance : Decidable (Roomy c nf) := by unfold Roomy; infer_instance
/-- The ledger's limits on a branch, for a seal of L bytes beside 1,024 mints. -/
def limL (L : Nat) (br : Br) : Option Lim := let b := c.no br.bd; let k := nf.kit b; let R := fun i => k.rules.r[i]!
  let st := nf.net.steps.getD b []; let K := (st.getLastD (0, [])).1; let T := 342 * K
  let one := R 21 + R 22 + R 23 + R 24 + R 27 + R 28 + cd T (R 25) + cd T (R 29) + cd T (R 30); let fix := R 26 + cd (2 ^ 14 * c.E * (R 36 + R 37)) (1000 * c.lag)
  if Roomy c nf ∧ (b ≤ nf.ks.length ∧ br.bd.length = 32 ∧ br.rs ≤ 16 ∧ L < 2 ^ 27 ∧ (0 < R 11 ∧ 1024 < R 7 ∧ 85300 ≤ R 9) ∧ fix ≤ R 14) ∧ (st ≠ [] ∧ st.length ≤ 2) ∧
      ∀ z ∈ st.zipIdx, z.1.1 = (k.at z.2).tb.K ∧ z.1.1 ≤ K ∧ K < 1023 ∧ z.1.2.length = 32 then
    some ⟨R 5, K, min (R 7 - 1025) (2 * min (min (min (R 10) (R 12)) (min (R 15) 2047)) ((R 14 - fix) / one)), min (2 ^ 27) (R 9 - (85300 + L))⟩ else none
def mkV : Validator where
  Files := Nets X
  run c fl r g bs := (after M c fl g r bs).map (·.R)
  pass := M.pass
  keep nf o := M.keep ((nf.kit (val (o.ctx.take 2))).at (val ((o.ctx.drop 2).take 1))) ((o.ctx.drop 2).drop 1)
  ze := ZE.toList.take 16
  wt := WC.toList
  tf := TF.toList
  om := CB.toList.take 26
end ByteValidator
