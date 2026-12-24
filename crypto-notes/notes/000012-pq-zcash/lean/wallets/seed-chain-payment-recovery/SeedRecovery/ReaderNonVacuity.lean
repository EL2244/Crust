import SeedRecovery.ReaderDemoKit
import SeedRecovery.VersionedReader
import SeedRecovery.FrontierIndex
/-! Non-vacuity of the reader theorems and of true views on an accepted chain, and deletions in the reader. Kernel-checked. -/
namespace LedgerRules.Safe.ReaderScenes
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.SeedWallet LedgerRules.Safe.SeedWalletLaws LedgerRules.Safe.Demo List Fam Rdr
set_option maxRecDepth 100000
/-- 0: block 4 has a fat payment from 1 to 2 behind a stranger's copy of its cut, block 6 a thin one; 1: a fork with neither; 2: a fat payment with one word too many -/
def scene (k : Nat) : Option Sc := do
  let ([a, c], s) ← (Sc.idle {} 2).go [] [askDeposit 1 11, askDeposit 3 13 false] | none
  let s := s.idle 1; let i1 := chgOf (askDeposit 1 11) a; let i3 := chgOf (askDeposit 3 13) c; let y := fatP 2 1 1
  if k = 1 then return s.idle 4
  if k = 2 then return (← s.go [] [{ sd := 3, salt := 20, cells := [([i3, toP [] 3 y 10], some y)], h := 4, till := 9, press := false, em := fun _ m => m ++ [0] }]).2.idle 1
  let a : Ask := { sd := 1, salt := 20, cells := [([i1, toP [] 1 y 10], some y)], h := 4, till := 9 }
  let h := (← s.plan [] a).1.q.hd
  let cp (n : Nat) : Ask := { sd := 3, salt := n, cells := [([i3, void], none)], h := 4, till := 9, press := false, em := fun _ _ => h.memo }
  let n ← (range' 40 40).find? fun n => (s.plan [] (cp n)).any (·.1.q.hd.As.map (· % 4) == h.As.map (· % 4))
  let ([_, p], s) ← s.go [] [cp n, a] | none
  let s := s.idle 1; let n1 := outN p; let y := thinP 2 1 (chP 1 y n1) n1 1001 i1 0 (← s.cl 4 0 0 0 6 >>= fun _ => s.cl 4 1 0 0 6)
  pure ((← s.go [] [{ sd := 1, salt := 21, cells := [([toP [] 1 y 7, chgOf a p], some y)], h := 6, till := 10 }]).2.idle 1)
def sT : Sc := eval% (scene 0).getD {}
def sE : Sc := eval% (scene 1).getD {}
def sL : Sc := eval% (scene 2).getD {}
abbrev Ca := Cache Nat (Cut Nat)
abbrev rd (off : List Nat) (sd : Nat) := leaf o P (XD []) ZD (vr sd) 2 off.contains
def c0 : Ca := ⟨0, 0, [], [], []⟩
def Sc.fds (s : Sc) (k n : Nat) := (range' k n).map s.fd
def Sc.srv (s : Sc) (k : Nat) (q : Nat × Cut Nat) : List (Ans Nat) := ((rd [] 0).cls o (XD []) s.bods (cutOf o (XD []) ZD s.bods 2) k q).map s.an
def pass (off : List Nat) (sd : Nat) (c : Ca) (fs : List (Fd Nat)) (srv : Nat × Cut Nat → List (Ans Nat)) : Option Ca := (rd off sd).sync o P HD (XD []) (au sd) (vr sd) c fs srv
def Sc.pass (s : Sc) (off : List Nat) (sd n : Nat) (c : Ca) : Option Ca := ReaderScenes.pass off sd c (s.fds c.k n) (s.srv c.k)
def vals (l : List (ChainCircuits.SeedWallet.Ev Nat)) := (Ver.crs l).map (·.nt.v.toNat)
theorem bits : ZD.Law o (XD []) := by
  refine ⟨fun k l a b => ?_, fun k l n => ?_⟩ <;> simp only [ZD, XD]
  · rw [show 64 - k = 24 + (40 - k) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    exact congrArg (· / _ * _) (show (a * 2 ^ 24 + b % 2 ^ 24) / 2 ^ 24 = (a * 2 ^ 24 + 0) / 2 ^ 24 by omega)
  · rw [show 48 = 64 - k + (48 - (64 - k)) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
variable {s : Sc}
theorem rdD : (∀ k < s.ch.length / 2, fdC o (s.fd k) ⊆ s.D []) ∧ ∀ ρ ∈ (XD []).rows o s.bods, ansC o (s.an ρ) ⊆ s.D [] :=
  have h : s.rdC ⊆ s.D [] := fun _ m => mem_flatten.2 ⟨_, by simp, m⟩
  ⟨fun k l _ m => h (mem_append_left _ (mem_flatMap.2 ⟨k, mem_range.2 l, m⟩)), fun k l _ m => h (mem_append_right _ (mem_flatMap.2 ⟨k, l, m⟩))⟩
/-- all premises of cache_true, sync_reaches on a scene -/
theorem prem {t} (g : s.good [] t = true) : Cx o P (s.D []) ∧
    ∃ vs ZB M, chOf ZB = s.bods ∧ IXAll (s.D []) FD (· ∈ s.log) s.lx vs ZB M 2 (ixN s.ch) lnD s.bk ∧ Lists o (XD []) ZD (s.D []) (chOf ZB) 2 (ixN s.ch) (flOf o (XD []) s.bods 2) (isLong o (XD []) s.bods 2) := by
  simp only [Sc.good, Bool.and_eq_true] at g
  have c : Cx o P (s.D []) := ⟨BT.nc g.1.1, kD.num, kD.ok⟩
  obtain ⟨a, w⟩ := node_ok (off := []) g.1.2
  obtain ⟨ZB, e, I, _⟩ := a.wit (Sg := (· ∈ s.log)) c (fun _ _ _ => True) fun l r u y my f mf => let ⟨x, m, k⟩ := w l r u y my f mf; ⟨x, k, subD.2.1 _ m, trivial⟩
  rw [bods_eq] at e
  refine ⟨c, _, ZB, _, e, I.toAll, e ▸ long_ok fun _ _ => id, fun k h l q => ?_⟩
  have l : k < s.ch.length / 2 := by simp only [e, Sc.bods, length_map, length_reverse] at l; omega
  exact ⟨lst s.ch k, by rw [e]; exact trueL_mix (m := []) (by rw [append_nil]; exact reverse_perm _) nofun (by rw [lst, map_reverse, map_map]; exact reverse_perm _), by rw [ixN, show h / 2 = k by omega], rdD.1 k l (.head _)⟩
theorem read {t sd n} (g : s.good [] t = true) (le : n * 2 ≤ s.ch.length) :
    ∃ c, s.pass [] sd n c0 = some c ∧ c.k = n ∧ c.log = (XD []).Rec o P HD (au sd) (vr sd) (s.bods.take (n * 2)) := by
  obtain ⟨c, _, ZB, _, e, I, l⟩ := prem g
  have := sync_reaches (au := au sd) (vr := vr sd) (k0 := 0) (R0 := 0) (s := ⟨0, 0, [], [], []⟩) (n := n) (lst := lst s.ch) c I bits (fun _ => rfl) l
    (by rw [Nat.zero_mul, take_zero]; rfl) .init (fun _ => rfl) (by rw [Nat.zero_mul, rtOf, take_zero]; decide +kernel) (by simpa [Sc.bk])
    (fun j _ _ => by rw [ixN, show ((j + 1) * 2 - 1) / 2 = j by omega]) (fun j h _ => by have := (rdD (s := s)).1 j (by simp only at h; omega); rwa [Sc.fd] at this)
    (by have := (rdD (s := s)).2; rwa [Sc.an, ← e] at this)
  rw [e, Nat.zero_add] at this
  have a : rd [] sd = leaf o P (XD []) ZD (vr sd) 2 := rfl
  have b : s.srv 0 = fun y => ((leaf o P (XD []) ZD (vr sd) 2).cls o (XD []) s.bods (cutOf o (XD []) ZD s.bods 2) 0 y).map (mkAns o (XD []) FD.at' 2 s.bk) := by
    funext y; simp only [Sc.srv, Sc.an, cls, Rdr.unit, leaf]
  rw [Sc.pass, ReaderScenes.pass, a, show c0.k = 0 from rfl, b]; exact this
theorem good_T : sT.good [] (eval% BT.of kD (sT.D [])) = true := by decide +kernel
/-- sync_reaches applied: one pass from nothing over four units, a class of two among them, gives Rec; computed: credits 10 and 7 -/
theorem read_T : (∃ c, sT.pass [] 2 4 c0 = some c ∧ c.k = 4 ∧ c.log = (XD []).Rec o P HD (au 2) (vr 2) (sT.bods.take 8)) ∧
    (sT.pass [] 2 4 c0).map (fun c => (vals c.log, c.held.map (·.rows.length))) = some ([10, 7], [1, 2]) := by
  refine ⟨?_, by decide +kernel⟩
  exact read good_T (n := 4) (by decide +kernel)
/-- true views applied: the thin payment was planned on a cache synced to 6 -/
theorem view_T : ∃ c p, sT.pass [] 1 3 c0 = some c ∧ sT.prs.head? = some p ∧ p.ev.X = c.R ∧ vals c.log = [99, 88] ∧
    cutTo 6 c.log = (XD []).Rec o P HD (au 1) (vr 1) (sT.bods.take 6) := by
  obtain ⟨x, _, ZB, _, e, I, l⟩ := prem good_T
  have J := leaf_index x I bits (fun _ => rfl) l (vr := vr 1); rw [e] at J
  obtain ⟨ins, a, b⟩ := preF (off := []) good_T (by decide +kernel)
  obtain ⟨c, ec, p, ep, u, k, sd, v, L, eL, y, ey, m⟩ : ∃ c ∈ sT.pass [] 1 3 c0, ∃ p ∈ sT.prs.head?, p.ev.X = c.R ∧ c.k = 3 ∧ p.sd = 1 ∧ vals c.log = [99, 88] ∧
    ∃ L ∈ sT.bods[6]?, ∃ y ∈ L[0]?, p.q.hd.m o P = y.m o P := by decide +kernel
  obtain ⟨ls, pr⟩ := a.press p (mem_of_mem_head? ep); rw [sd] at pr
  refine ⟨c, p, ec, ep, u, v, (true_view law x.num J a.facts b ⟨0, 0, c, 3, _, ls, .inr (by decide), rfl, .sync .init (forall_mem_map.2 fun j h => ⟨rdD.1 j ?_, fun q =>
    forall_mem_map.2 fun ρ m => rdD.2 ρ (mem_filter.1 (mem_filter.1 m).1).1⟩) ec, by rw [u, ← k]; exact .head _, rfl, rfl, pr⟩ ⟨L, eL, ey⟩ m).1⟩
  have := (mem_range'_1.1 h).2; rw [show sT.ch.length = 8 by decide +kernel]; exact Nat.lt_succ_of_lt this
/-- the cache's root is a root of s, and its credits are not those of Rec -/
def wrong (s : Sc) (r : Option Ca) : Bool := r.any fun c => (range 9).any (c.R == rtOf o P s.lx ·) && vals c.log != vals ((XD []).Rec o P HD (au 2) (vr 2) (s.bods.take (c.k * 2)))
def lie (k : Nat) (off : List Nat) : Bool := match k with
  | 40 => wrong sT (pass off 2 c0 (sT.fds 0 3) fun q => (sT.srv 0 q).take 1)                              -- a class answered in part
  | 41 => wrong sT (pass off 2 c0 (sT.fds 0 3) fun q => let l := sT.srv 0 q; l.flatMap fun _ => l.take 1) -- the copy, twice
  | 42 => wrong sE do let c ← sT.pass off 2 3 c0; sE.pass off 2 1 ((rd off 2).back c (← c.old.head?))     -- rows held on a fork
  | 43 => let rs := sT.lx.map (root o DomainTagNumber.nd P.dI)                                            -- another unit's list
    wrong sT do pass off 2 (← sT.pass off 2 2 c0) [{ sT.fd 3 with y := rs.getD 3 0, p := pathOf o DomainTagNumber.nd P.dH rs 3 }] fun _ => []
  | 44 => wrong sT do sT.pass off 2 1 (← sE.pass off 2 3 c0)                                              -- no chaining of roots
  | _ => wrong sT (sT.pass off 2 4 c0)                                                                    -- keys opened in trip 1 not tried
theorem lies : sE.node = true ∧ [40, 41, 42, 43, 44, 45].all (fun k => lie k [k] && !lie k []) = true := by decide +kernel
/-- Accept without the test of the memo's length credits a cell that has no cut; a reader on true data misses it -/
theorem no_cut : sL.node = true ∧ vals (sL.log' [22] 2) = [10] ∧ vals (sL.log' [] 2) = [] ∧ lst sL.ch 2 = [] ∧ (sL.pass [] 2 3 c0).map (vals ·.log) = some [] := by decide +kernel
/-- computed: trips of one class with no pad give the same record; a kept answer of block 4 climbs to the root of 8 blocks; a foreign version's cut is not asked -/
theorem cut_T : ((rd [] 2).loop o P HD (XD []) (au 2) (vr 2) (sT.fds 0 4) (sT.srv 0) (pickN (rd [] 2) (sT.fds 0 4) (fun c => (rd [] 2).need ((rd [] 2).keys o P (XD []) (au 2) (vr 2) c (sT.fds 0 4))) 0)
      (fun _ => []) 9 c0).map (vals ·.log) = some [10, 7] ∧
    (((XD []).rows o sT.bods).filter (·.t == 4)).all (fun ρ => ρ.prs.all fun x => ρ.prs.all fun y => showsX o P (fun _ => false) 2
      (clOf o P (sT.fd 2) (sT.an ρ) (sT.an ρ) (sT.lx.map (root o DomainTagNumber.nd P.dI))) (rtOf o P sT.lx 8) x.1 y.1 == some 4) = true ∧
    mine (XD []) ((lst sT.ch 2).map fun c => { c with ver := c.ver + 1 }) = [] ∧ (lst sT.ch 2).length = 2 := by decide +kernel
/-- an accepted chain with its witnesses, true lists and floor rows -/
theorem premF {t} (g : s.good [] t = true) : ∃ vs ZB M, chOf ZB = s.bods ∧ IX FD (· ∈ s.log) (s.D []) s.lx vs ZB M 2 (ixN s.ch) lnD s.bk ∧
    Lists o (XD []) ZD (s.D []) (chOf ZB) 2 (ixN s.ch) (flOf o (XD []) s.bods 2) (isLong o (XD []) s.bods 2) ∧ ∀ z ∈ ZB.flatten, Flr o P (s.D []) 0 z := by
  obtain ⟨c, _, _, _, e0, _, l⟩ := prem g; rw [e0] at l
  simp only [Sc.good, Sc.floor, Bool.and_eq_true, all_eq_true] at g
  obtain ⟨n, w⟩ := node_ok (off := []) g.1.2
  obtain ⟨ZB, e, I, f⟩ := n.wit (Sg := (· ∈ s.log)) c (fun _ => FlrW o (s.D []) P 0) fun l r u y my f mf => by
    obtain ⟨x, m, k⟩ := w l r u y my f mf
    refine ⟨x, k, subD.2.1 _ m, ?_⟩
    have := g.2 _ m
    cases f <;> cases x <;> try trivial
    simp only [any_eq_true, Bool.and_eq_true, beq_iff_eq] at this
    exact let ⟨r, p, q, v⟩ := this; ⟨r, q, v, subD.2.2.1 r p⟩
  rw [bods_eq] at e
  exact ⟨_, ZB, _, e, I, e ▸ l, fun z m k lt => let ⟨_, _, h⟩ := f z m k lt; h⟩
/-- eight blocks with five bundles form a valid chain with the leaf of every unit, true lists and floor rows -/
theorem chain_T : sT.bods.map length = [0, 0, 2, 0, 2, 0, 1, 0] ∧ Cx o P (sT.D []) ∧ ∃ vs ZB M, chOf ZB = sT.bods ∧
    IX FD (· ∈ sT.log) (sT.D []) sT.lx vs ZB M 2 (ixN sT.ch) lnD sT.bk ∧ IXAll (sT.D []) FD (· ∈ sT.log) sT.lx vs ZB M 2 (ixN sT.ch) lnD sT.bk ∧
    Lists o (XD []) ZD (sT.D []) (chOf ZB) 2 (ixN sT.ch) (flOf o (XD []) sT.bods 2) (isLong o (XD []) sT.bods 2) ∧ ∀ z ∈ ZB.flatten, Flr o P (sT.D []) 0 z :=
  let ⟨vs, ZB, M, e, I, l, f⟩ := premF good_T; ⟨by decide +kernel, (prem good_T).1, vs, ZB, M, e, I, I.toAll, l, f⟩
/-- the feed of unit k with the frontier below it and the unit's block roots -/
def Sc.fdF (s : Sc) (k : Nat) : Fd Nat × Fr Nat × List Nat := let rs := s.lx.map (root o DomainTagNumber.nd P.dI)
  (s.fd k, frOf (o := o) DomainTagNumber.nd P.dH (rs.take (k * 2)), (rs.drop (k * 2)).take 2)
/-- both readers with the extra leaf are an Index of that chain, and the true feed of each unit is listed and passes -/
theorem index_T : (leaf o P (XD []) ZD (vr 2) 2).Index o (XD []) (vr 2) sT.bods (rtOf o P sT.lx) (cutOf o (XD []) ZD sT.bods 2) (fdC o · ⊆ sT.D []) (fun _ a => ansC o a ⊆ sT.D []) ∧
    (leafF o P (XD []) ZD (vr 2) 2).Index o (XD []) (vr 2) sT.bods (rtOf o P sT.lx) (cutOf o (XD []) ZD sT.bods 2) (fun f => fdC o f.1 ++ frC o f.2.1 f.2.2 ⊆ sT.D []) (fun _ a => ansC o a ⊆ sT.D []) ∧
    ∀ k < 4, let f := sT.fdF k; fdC o f.1 ++ frC o f.2.1 f.2.2 ⊆ sT.D [] ∧ f.1.R = rtOf o P sT.lx (k * 2 + 2) ∧
      (leaf o P (XD []) ZD (vr 2) 2).test k (rtOf o P sT.lx (k * 2)) f.1 = true ∧ (leafF o P (XD []) ZD (vr 2) 2).test k (rtOf o P sT.lx (k * 2)) f = true := by
  obtain ⟨x, _, ZB, _, e, I, l⟩ := prem good_T
  have J := leaf_index x I bits (fun _ => rfl) l (vr := vr 2); have K := leafF_index x I bits (fun _ => rfl) l (vr := vr 2); rw [e] at J K
  exact ⟨J, K, by decide +kernel⟩
/-- cache_true applied, on the root that the cache holds and on an older one that it keeps -/
theorem cache_T : ∃ c ∈ sT.pass [] 2 4 c0, c.R = rtOf o P sT.lx 8 ∧ (3, rtOf o P sT.lx 6) ∈ c.old ∧ vals (cutTo 8 c.log) = [10, 7] ∧ vals (cutTo 5 c.log) = [10] ∧
    cutTo 8 c.log = (XD []).Rec o P HD (au 2) (vr 2) (sT.bods.take 8) ∧ cutTo 5 c.log = (XD []).Rec o P HD (au 2) (vr 2) (sT.bods.take 5) := by
  obtain ⟨x, _, ZB, _, e, I, l⟩ := prem good_T
  obtain ⟨c, ec, k, r, m, v, w⟩ : ∃ c ∈ sT.pass [] 2 4 c0, c.k = 4 ∧ c.R = rtOf o P sT.lx 8 ∧ (3, rtOf o P sT.lx 6) ∈ c.old ∧ vals (cutTo 8 c.log) = [10, 7] ∧ vals (cutTo 5 c.log) = [10] := by decide +kernel
  have g : (leaf o P (XD []) ZD (vr 2) 2).Reach o P HD (XD []) (au 2) (vr 2) (fdC o · ⊆ sT.D []) (fun _ a => ansC o a ⊆ sT.D []) 0 0 c :=
    .sync .init (forall_mem_map.2 fun j h => ⟨rdD.1 j (by rw [show sT.ch.length = 8 by decide +kernel]; exact (mem_range'_1.1 h).2), fun q =>
      forall_mem_map.2 fun ρ m => rdD.2 ρ (mem_filter.1 (mem_filter.1 m).1).1⟩) ec
  exact ⟨c, ec, r, m, v, w, e ▸ (cache_true (b := 8) x I bits (fun _ => rfl) l (.inl rfl) rfl g (.head _) r (by rw [k])).2,
    e ▸ (cache_true (b := 5) x I bits (fun _ => rfl) l (.inl rfl) rfl g (.tail _ m) rfl (by decide)).2⟩
section
variable {β} (B : Bs Nat β (Cl Nat)) (bc : BC Nat β (Cl Nat)) (ev : Pr → Evd Nat β (Cl Nat))
abbrev PlanOn (s : Sc) := Rdr.Plan o P HD (XD []) (au 1) (vr 1) (leaf o P (XD []) ZD (vr 1) 2) s.bods (rtOf o P s.lx) (fdC o · ⊆ s.D []) (fun _ a => ansC o a ⊆ s.D []) B (s.D []) bc nfD
/-- an approval of account 1 with an input, on the root that c keeps for k units, mined in block 2 k -/
abbrev Sc.Mn (s : Sc) (c : Ca) (k : Nat) : Prop := ∃ p ∈ s.prs, p.sd = 1 ∧ p.q.acts true ≠ [] ∧ (sign o P box (fun _ _ => true) 1 p.q).isSome = true ∧ ((XD []).check o P HD B (au 1) (vr 1) p.q (ev p)).isSome = true ∧
  (k, (ev p).X) ∈ (c.k, c.R) :: c.old ∧ ∃ i < 2, ∃ L ∈ s.bods[k * 2]?, ∃ y ∈ L[i]?, p.q.hd.m o P = y.m o P
/-- two plans with inputs, on views of 4 and 6 blocks, mined at 4 and 6: both views are true, no input is shared, and the plans are ordered or concurrent -/
def Two (s : Sc) : Prop := let R n := (XD []).Rec o P HD (au 1) (vr 1) (s.bods.take n)
  ∃ q v i y q' v' i' y', PlanOn B bc s q 4 v ∧ At s.bods 4 i y ∧ q.hd.m o P = y.m o P ∧ PlanOn B bc s q' 6 v' ∧ At s.bods 6 i' y' ∧ q'.hd.m o P = y'.m o P ∧
    q.acts true ≠ [] ∧ q'.acts true ≠ [] ∧ vals v = [99] ∧ vals v' = [99, 88] ∧ v = R 4 ∧ v' = R 6 ∧ (∀ n ∈ q.acts true, n ∉ q'.acts true) ∧
    (R 5 <+: v' ∨ R 7 <+: v ∨ (6 ≤ 4 ∧ 4 ≤ q.hd.till.toNat) ∧ 4 ≤ 6 ∧ 6 ≤ q'.hd.till.toNat)
variable {B bc ev}
theorem plan_of (d : ∀ p ∈ s.prs, chkC o P (XD []) bc nfD (au p.sd) (vr p.sd) p.q (ev p) ⊆ s.D []) (l : s.ch.length = 8) {c k} (e : s.pass [] 1 3 c0 = some c) (k0 : k ≠ 0)
    (h : s.Mn B ev c k) : ∃ q i y, PlanOn B bc s q (k * 2) (cutTo (k * 2) c.log) ∧ At s.bods (k * 2) i y ∧ q.hd.m o P = y.m o P ∧ q.acts true ≠ [] := by
  obtain ⟨p, m, sd, ne, a, b, x, i, _, L, eL, y, ey, u⟩ := h
  obtain ⟨_, a⟩ := Option.isSome_iff_exists.1 a; obtain ⟨ls, b⟩ := Option.isSome_iff_exists.1 b
  have d := d p m; have r := (subD (off := []).2.2.2.1 p m).1.1; rw [sd] at d r
  refine ⟨p.q, i, y, ⟨0, 0, c, k, ev p, ls, .inr k0, rfl, .sync .init (forall_mem_map.2 fun j h => ⟨rdD.1 j ?_, fun q =>
    forall_mem_map.2 fun ρ m => rdD.2 ρ (mem_filter.1 (mem_filter.1 m).1).1⟩) e, x, rfl, rfl, ⟨P, HD, ND, box, _, _, _, kD.ok, a, r, rfl⟩, b, d⟩, ⟨L, eL, ey⟩, u, ne⟩
  have := (mem_range'_1.1 h).2; rw [l]; exact Nat.lt_succ_of_lt this
end
/-- the device takes the chain's own branch as live, and no other -/
def lbD (b : U) : Bool := b == P.branch
/-- view_true_floor and ordered_floor applied -/
theorem ordered_T : Two ((bsF o P no 2).live lbD) (bcF o) sT := by
  obtain ⟨_, ZB, _, e, I, l, f⟩ := premF good_T; have x := (prem good_T).1
  obtain ⟨c, ec, a, b, v⟩ : ∃ c ∈ sT.pass [] 1 3 c0, sT.Mn ((bsF o P no 2).live lbD) (·.ev) c 2 ∧ sT.Mn ((bsF o P no 2).live lbD) (·.ev) c 3 ∧
    vals (cutTo 4 c.log) = [99] ∧ vals (cutTo 6 c.log) = [99, 88] := by decide +kernel
  have d := fun p (m : p ∈ sT.prs) => (subD (off := []).2.2.2.1 p m).1.2
  obtain ⟨q, i, y, p1, a1, m1, n1⟩ := plan_of d (by decide +kernel) ec (by decide) a; obtain ⟨q', i', y', p2, a2, m2, n2⟩ := plan_of d (by decide +kernel) ec (by decide) b
  have u1 := p1; have u2 := p2; unfold PlanOn at u1 u2; rw [← e] at u1 u2
  have t1 := view_true_floor x I.toAll bits (fun _ => rfl) l law (fun _ => rfl) (fun z m _ => f z m) u1 (e ▸ a1) m1
  have t2 := view_true_floor x I.toAll bits (fun _ => rfl) l law (fun _ => rfl) (fun z m _ => f z m) u2 (e ▸ a2) m2
  have t := ordered_floor x I.toAll bits (fun _ => rfl) l law (fun _ => rfl) (fun z m _ => f z m) u1 (e ▸ a1) m1 u2 (e ▸ a2) m2 (by omega)
  rw [e] at t1 t2 t
  exact ⟨q, _, i, y, q', _, i', y', p1, a1, m1, p2, a2, m2, n1, n2, v.1, v.2, t1.1, t2.1, t⟩
/-- under the pin rule: a deposit at 2, a fat payment at 4, a thin one at 6 -/
def sceneP : Option Sc := do
  let ([a], s) ← (Sc.idle { pin := true } 2).go [] [askDeposit 1 11] | none
  let i1 := chgOf (askDeposit 1 11) a; let y := fatP 2 1 1
  let a : Ask := { sd := 1, salt := 20, cells := [([i1, toP [] 1 y 10], some y)], h := 4, till := 9 }
  let ([p], s) ← (s.idle 1).go [] [a] | none
  let s := s.idle 1; let n1 := outN p; let y := thinP 2 1 (chP 1 y n1) n1 1001 i1 0 (← s.cl 4 0 0 0 6)
  pure ((← s.go [] [{ sd := 1, salt := 21, cells := [([toP [] 1 y 7, chgOf a p], some y)], h := 6, till := 10 }]).2.idle 1)
def sQ : Sc := eval% sceneP.getD {}
/-- view_true_pin and ordered_pin applied -/
theorem ordered_Q : Two ((bsP o P no 2).live lbD) (bcP o P) sQ := by
  obtain ⟨x, _, ZB, _, e, I, l⟩ := prem (s := sQ) (t := eval% BT.of kD (sQ.D [])) (by decide +kernel)
  have g : sQ.pinned = true := by decide +kernel
  simp only [Sc.pinned, Bool.and_eq_true, all_eq_true, any_eq_true, beq_iff_eq, decide_eq_true_eq] at g
  have f : ∀ z ∈ ZB.flatten, lbD z.b.branch = true → Pin o P (sQ.D []) back sQ.lx z := fun z m _ => by
    obtain ⟨i, a⟩ := I.lay.atZ m; obtain ⟨L, a, b⟩ := a.at; rw [e] at a
    obtain ⟨p, m, ⟨⟨u1, u2⟩, u3⟩, u4⟩ := g (L, z.t) (mem_zipIdx_iff_getElem?.2 a) _ (mem_of_getElem? b)
    have v := (subD (off := []).2.2.2.1 p m).2; rw [u3] at u4 v
    exact .inr (.inr ⟨p.pin, _, rfl, u1, u2, u4, v⟩)
  obtain ⟨c, ec, a, b, v⟩ : ∃ c ∈ sQ.pass [] 1 3 c0, sQ.Mn ((bsP o P no 2).live lbD) (·.evP) c 2 ∧ sQ.Mn ((bsP o P no 2).live lbD) (·.evP) c 3 ∧
    vals (cutTo 4 c.log) = [99] ∧ vals (cutTo 6 c.log) = [99, 88] := by decide +kernel
  have d : ∀ p ∈ sQ.prs, chkC o P (XD []) (bcP o P) nfD (au p.sd) (vr p.sd) p.q p.evP ⊆ sQ.D [] := fun p m =>
    append_subset.2 ⟨(subD.2.2.2.1 p m).2, (append_subset.1 (subD.2.2.2.1 p m).1.2).2⟩
  obtain ⟨q, i, y, p1, a1, m1, n1⟩ := plan_of d (by decide +kernel) ec (by decide) a; obtain ⟨q', i', y', p2, a2, m2, n2⟩ := plan_of d (by decide +kernel) ec (by decide) b
  have u1 := p1; have u2 := p2; unfold PlanOn at u1 u2; rw [← e] at u1 u2
  have t1 := view_true_pin x I bits (fun _ => rfl) l law (fun _ => rfl) f u1 (e ▸ a1) m1
  have t2 := view_true_pin x I bits (fun _ => rfl) l law (fun _ => rfl) f u2 (e ▸ a2) m2
  have t := ordered_pin x I bits (fun _ => rfl) l law (fun _ => rfl) f u1 (e ▸ a1) m1 u2 (e ▸ a2) m2 (by omega)
  rw [e] at t1 t2 t
  exact ⟨q, _, i, y, q', _, i', y', p1, a1, m1, p2, a2, m2, n1, n2, v.1, v.2, t1.1, t2.1, t⟩
end LedgerRules.Safe.ReaderScenes
#print axioms LedgerRules.Safe.ReaderScenes.cut_T
#print axioms LedgerRules.Safe.ReaderScenes.read_T
#print axioms LedgerRules.Safe.ReaderScenes.view_T
#print axioms LedgerRules.Safe.ReaderScenes.lies
#print axioms LedgerRules.Safe.ReaderScenes.no_cut
#print axioms LedgerRules.Safe.ReaderScenes.chain_T
#print axioms LedgerRules.Safe.ReaderScenes.index_T
#print axioms LedgerRules.Safe.ReaderScenes.ordered_T
#print axioms LedgerRules.Safe.ReaderScenes.ordered_Q
#print axioms LedgerRules.Safe.ReaderScenes.cache_T
