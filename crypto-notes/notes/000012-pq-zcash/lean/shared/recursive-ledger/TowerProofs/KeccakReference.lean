import TowerProofs.VerifierTermSafe
import TowerProofs.KeyVerifierSpec
import TowerProofs.KeccakInstance
import TowerProofs.NlLeafSubfields
/-! The instance of RK for the Keccak verifier, and the labelled term VK. -/
open Finset
namespace TowerProofs
open IP IndexMaps
attribute [local irreducible] instFintypeQ
namespace RK
variable {K Msg Cell S : Type} [Field K] [DecidableEq K] [Fintype K] [CharP K 2] (R : RK K S Cell) (N : Core K Msg Cell S) (X : ℕ)
noncomputable def clX (v : K) (U w pb : ℕ → K) : ClX K := ⟨v, fun r => mle r U, fun j p => mle p fun J => w J ^ 2 ^ j, fun r => mle r pb⟩
noncomputable def frontX (x : S) : IP Msg Cell (Ev K × K) :=
  chal R.cg fun c => (stages N.dK N.s R.st ((List.ofFn c).take R.ln) (fun t => ∑ i ∈ range (2 ^ R.nr), ten (mon ((List.ofFn c).drop R.ln)) i * R.Rw i t) 0).bind fun g =>
  (qr N.dK N.s X R.ns (g.2.2 + mle g.1 (R.pub x g.2.1))).bind fun b => send 2 fun m =>
  (R.layers N R.dp (R.τ0 g.1 b.1) (R.o0 g.1 b.1) (R.r0 g.1 b.1) (fun y => mle b.1 (R.Vo g.2.1 · y)) (b.2 + N.dK m 0)).bind fun k =>
  batchX N.dK ⟨fun g => N.s.ch (g % 3), N.s.chv⟩ X N.sp.xg N.sp.xc N.TF 2 fun i => if i = 0 then clX (N.dK m 0) (push IX (fun y => mle b.1 (R.Vi g.2.1 · y)) fun y => some (R.ui y))
    (push (range (2 ^ R.ns) ×ˢ range (2 ^ R.ln)) (fun y => eqT b.1 y.1 * eqT g.1 y.2) fun y => R.pi y.2 y.1) 0 else clX k.v k.U k.w k.pb
noncomputable def VX (L0 : LvX K Cell S) (Ls : List (LvX K Cell S)) : IOP Msg Cell S (S × List (List K) × (ℕ → K)) :=
  L0.comX N.dK fun P => .commit 1 <| .read 1 0 fun x => .send 256 fun _ => (R.frontX N X x).andThen fun b => (opnX N.dK N.s X Ls L0 0 2 P b.1 b.2).bind fun o => .ret (x, o)
theorem vx_sim [Fintype Cell] {ε} {N : Core K Msg Cell S} (h : N.OK ε) (hx : ∀ r, r.length = 11 → (N.sp.xg r).length = 6) {L0 : LvX K Cell S} {Ls} (e0 : N.L0 = L0.toLv) (e1 : N.Ls = Ls.map (·.toLv))
    (hL : ∀ L ∈ L0 :: Ls, L.Exact) : OSim (R.VX N X L0 Ls) (R.V N) := by
  have c := h.Ls; have nv := h.nv
  have rf : ∀ {α} (p : IP Msg Cell α), Sim Eq p p := fun p _ _ x => x.mono fun a y => ⟨a, rfl, y⟩
  unfold VX V frontX front; rw [e0, e1] at *
  refine LvX.com_sim (hL L0 (by simp)) fun P hP => osim_stmt fun x => osim_skip (Sim.andThen (R := fun a b => Ext (6 + N.nJ) a.1 b.1 ∧ a.2 = b.2) (sim_chal fun _ => (rf _).bind ?_) fun b b' rb => ?_)
  · rintro g _ rfl
    refine sim_rounds fun b _ => sim_send fun m => (rf _).bind ?_
    rintro k _ rfl
    exact batch_sim hx fun i => by split_ifs <;> exact ⟨⟨rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩, rfl⟩
  · rw [rb.2]; exact (opn_sim Ls L0 hL ‹_› hP (nv ▸ rb.1)).bind _
end RK
namespace ReferenceVerifier.Vk
variable (k : Vk)
def pullQ (l : List ℕ) (a : Q × (ℕ → Q)) : Q × (ℕ → Q) := l.foldl (fun a i => match k.P.w[i]? with
  | some (KeccakPrograms.Wire.sum c ls _) => (a.1 + c * a.2 i, fun s => a.2 s + (ls.map fun t => if t.2 = s then t.1 * a.2 i else 0).sum) | _ => a) a
/-- (other operand, wire) of the products under cover entry e of level l -/
def terms (l e : ℕ) : List (ℕ × ℕ) := (List.range' (k.cov l 2)[e]! ((k.cov l 2)[e + 1]! - (k.cov l 2)[e]!)).map fun j => ((k.cov l 3)[j]!, (k.cov l 4)[j]!)
/-- the cover entry at a corner of the halving cube -/
def ent : List ℕ → ℕ → Option ℕ
  | [], y => if y = 0 then some 0 else none
  | e :: z, y => (ent z (y / 2)).bind fun i => if y % 2 = 0 then some i else if i < e / 2 then some ((e + 1) / 2 + i) else none
def stg (l : ℕ) : Stage Q := let z := halves 40 (k.cov l 1).size; let p := fun w => k.pullQ (k.cov l 0).toList (0, w)
  ⟨z.length, fun w => (p w).1, fun w => (p w).2, fun y t => (ent z y).elim 0 fun e => if (k.cov l 1)[e]! = t then 1 else 0,
    fun w y s => (ent z y).elim 0 fun e => ((k.terms l e).map fun q => if q.1 = s then (p w).2 q.2 else 0).sum⟩
def wval (ln pub : ℕ → TowerField.K) (i : ℕ) : Q := (k.P.w[i]?).elim 0 (KeccakPrograms.wv k.P ln pub fun j => if _ : j < i then wval ln pub j else 0)
/-- pulled above level n -/
def Pl (n t : ℕ) : Prop := ∃ l ∈ Ioc n k.DM, t ∈ (k.cov l 0).toList
instance (n t) : Decidable (k.Pl n t) := by unfold Pl; infer_instance
def rem (v : ℕ → Q) (n t : ℕ) : Q := ∑ l ∈ Ioc 0 n, ∑ e ∈ range (k.cov l 1).size, ((k.terms l e).map fun q => if q.2 = t then v (k.cov l 1)[e]! * v q.1 else 0).sum
def tabl (ln pub : ℕ → TowerField.K) (n t : ℕ) : Q := if t < k.P.w.size then if t ∈ k.ord then if k.Pl n t then k.rem (k.wval ln pub) n t else k.wval ln pub t else 0 else
  (k.P.fx[t - k.P.w.size]?).elim 0 fun r => SlotProgramsModel.q2 (KeccakPrograms.xs ln r.1) (KeccakPrograms.xs ln r.2.1) + r.2.2
def lnOf (a b : ℕ → Ix → Q) (L : ℕ) : TowerField.K := .ofNat 64 (Nat.ofBits fun z : Fin 64 => decide ((if L % 2 = 0 then a else b) (L / 50) (L % 50 / 2, brev 6 z) = 1))
def pubK (w : ℕ → Q) (J i : ℕ) : TowerField.K := if i % 2 = 0 then KeccakPrograms.lo (w (2 * J + i / 2)) else KeccakPrograms.hi (w (2 * J + i / 2))
def nat (j : ℕ) : ℕ := brev 3 (j / 2 ^ k.f.gg) + 8 * (j % 2 ^ k.f.gg)
def fw (w : ℕ → Q) := k.pullQ (k.cov 0 0).toList (0, w)
def lsum (ln : List ℕ) (L : ℕ) (F : ℕ → Q) : Q := (ln.zipIdx.map fun x => if x.1 ≠ 2 ^ 32 - 1 ∧ x.1 = L then F x.2 else 0).sum
/-- the weight of bit z of lane number L -/
def vw (w : ℕ → Q) (L z : ℕ) : Q := (k.ord.map fun i => match k.key[i]! with | m :: ln => (k.fw w).2 i * lsum ln L fun u => (k.P.mp[m]!)[64 * (u / 2) + z]! | _ => 0).sum +
  ∑ i ∈ range k.fx.size, w (k.P.w.size + i) * lsum k.fx[i]! L fun j => (if j = 2 ∨ j = 3 ∨ j = 5 then Q.of (2 ^ 64) else 1) * (k.P.mp[0]!)[z]!
variable {Msg Cell : Type} [Fintype Cell] (c : Coin Cell) (dK : Msg → ℕ → Q)
noncomputable def rk : RK Q Msg Cell := let g := k.f.gg
  { ln := g + 3, nr := k.NRB, ns := k.LC + 6, ne := g + k.LC, nt := k.P.w.size + k.P.fx.length, dp := 24
    ML x y := KeccakPerm.linB (fun j z => if y = (j, brev 6 z) then 1 else 0) x.1 (brev 6 x.2), RC l x := toK (x.1 = 0 ∧ (KeccakPerm.RC.getD l 0).testBit (brev 6 x.2))
    n1 := (KeccakPerm.nx · 1), n2 := (KeccakPerm.nx · 2), pp i := 3 * (i / 5) + i % 5 / 2, od := (· % 5 % 2), zr := brev 6, ui x := brev 5 x.1 + 32 * x.2
    pl i d e := if brev k.LC (e / 2 ^ g) < k.f.neu then some (blk g (i + 4 * d) (brev g (e % 2 ^ g)) (brev k.LC (e / 2 ^ g))) else none
    pi j s := if s / 64 < k.f.nU then some (blk g (brev 2 (j / 2 ^ g / 2) + 4 * (j / 2 ^ g % 2 + 2 * (s % 64))) (j % 2 ^ g) (s / 64)) else none
    fi j s := (brev 2 (j / 2 ^ g / 2), j / 2 ^ g % 2 + 2 * (s % 64), brev g (j % 2 ^ g) + 2 ^ g * brev k.LC (s / 64))
    τ0 c _ := et (c.drop (g + 1)), o0 c b := eqT ((c.drop g).take 1 ++ b.take 6), r0 c b := (c.take g).reverse ++ (b.drop 6).reverse
    Rw i t := if (if i < k.P.az.length then k.P.az.getD i 0 else k.P.w.size + (i - k.P.az.length)) = t then 1 else 0
    st := (R k.DM).map fun i => k.stg (k.DM - i)
    pub x w j := (k.fw w).1 + ∑ i ∈ range k.P.fx.length, (k.P.fx.getD i ([], [], 0)).2.2 * w (k.P.w.size + i) +
      (k.ord.map fun i => match k.P.w[i]? with | some (KeccakPrograms.Wire.pub t) => (k.fw w).2 i * SlotProgramsModel.q2 (pubK (dK x) (k.ni * k.nat j) t) 0 | _ => 0).sum
    Vi w s y := k.vw w (50 * s + 2 * y.1) (brev 6 y.2), Vo w s y := k.vw w (50 * s + 2 * y.1 + 1) (brev 6 y.2)
    val x j a b := k.tabl (lnOf a b) (pubK (dK x) (k.ni * k.nat j))
    XB i z := (XP i).eval z, c9 := c.rd (9 + k.f.X) (· 0), cg := c.rd (5 + k.f.X) fun w i => w (if i < g then g - 1 - i else i) }
noncomputable def core (L0 : LvX Q Cell Msg) (Ls : List (LvX Q Cell Msg)) : Core Q Msg Cell Msg := c.core k.f.X dK (n4 0 (fun _ _ _ _ => none) fun _ _ _ => ⟨0, 0, 0, 0⟩) (k.f.LN + 10) L0 Ls
noncomputable def VK (q : Lv) (r : List Lv) (p : LvC ⊕ UdC) (s : List LvC) := (k.rk c dK).VX (k.core c dK (lv0 c dK k.f q p) (lvs c dK k.f 1 r s)) k.f.X (lv0 c dK k.f q p) (lvs c dK k.f 1 r s)
/-- what the Keccak layers leave -/
def KO (C : Cx Msg Cell) (a : Tm × List LV) (b : Cl2 Q) : Prop := b.v = C.D a.1 ∧ b.pb = 0 ∧ ∃ apw E L r : LV, a.2 = [apw, E, L, r, eqt (r.drop k.f.gg) k.f.neu] ∧ L.length = 128 ∧ r.length = k.f.gg + k.LC ∧
  b.w = push (range 128 ×ˢ range 4 ×ˢ range (2 ^ (k.f.gg + k.LC))) (fun y => C.D (g L y.1) * (k.f.v y.2.1 * eqT (C.dl r) y.2.2)) (fun y => (k.rk C.c C.dK).pl y.2.1 y.1 y.2.2) ∧
  ∀ xi : LV, xi.length = 11 → mle (C.dl xi) b.U = C.D (ip (eqt (xi.take 5) 25) (lt apw ((R 64).map fun i => ip (E.rotateLeft i) (eqt (xi.drop 5)))))
/-- the statement for the Keccak layers -/
def KlayTr (C : Cx Msg Cell) (γ : Type) : Prop := ∀ L0 Ls, ∀ l < 24, ∀ (v : Tm) (q : Tm → LV) (tau om r tp : LV) (τ o : ℕ → Q) (U : Ix → Q),
  (∀ i < 4, τ i = C.D (g tau i)) → (om.length = 128 ∧ ∀ d < 128, o d = C.D (g om d)) → ∑ i ∈ range 4, τ i = 1 → ∑ d ∈ range 128, o d = 1 → r.length = k.f.gg + k.LC →
  C.D (sum tp) = ∑ u ∈ range k.f.neu, et ((C.dl r).drop k.f.gg) u → (∀ ti, C.D ti ≠ 0 → ∀ i < 25, C.D (g (q ti) i) = ∑ z ∈ range 64, U (i, brev 6 z) * C.D ti ^ z) →
  C.Tr γ (k.laur v >>= fun x => k.klay (l + 1) x.1 x.2.1 (kaps x.2.2 (q x.2.2)) tau om r tp) ((k.rk C.c C.dK).layers (k.core C.c C.dK L0 Ls) (l + 1) τ o (C.dl r) U (C.D v)) (k.KO C)
end ReferenceVerifier.Vk
end TowerProofs
