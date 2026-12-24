import SealedCellLedger.SupplyAndCover
/-! Enrolled accounts, presses, authority, the screen (loss summed over refs), no gain. -/
set_option linter.deprecated false
namespace SealedCell
open TowerField Leaf
variable (E : Env) (P : Par) (Q : Qy → Prop)
def ktree (f : Nat → Dg) : Nat → Nat → Dg
  | 0, o => f o
  | k+1, o => ev E (pn k, (ktree f k o).l ++ (ktree f k (o + 2 ^ k)).l)
def ktreeQ (f : Nat → Dg) : Nat → Nat → List Qy
  | 0, _ => []
  | k+1, o => (pn k, (ktree E f k o).l ++ (ktree E f k (o + 2 ^ k)).l) :: (ktreeQ f k o ++ ktreeQ f k (o + 2 ^ k))
structure Acct where
  t : K
  n : Nat
  (kd uw fill : Nat → Dg)
  s : Mask
  kmax : Nat
  nk : Dg
  snk : Mask
namespace Acct
variable (a : Acct)
def leaf (i : Nat) : Qy := if i < a.n then plQ (a.kd i) (a.uw i) else ("pl", (a.fill i).l)
def kr := ktree E (fun i => ev E (a.leaf i)) 4 0
def pol := ev E (com2 E "pol" (polM E a.t (a.kr E)) a.s)
def qs := com2Q E "pol" (polM E a.t (a.kr E)) a.s ++ ktreeQ E (fun i => ev E (a.leaf i)) 4 0 ++ (List.range 16).map a.leaf
end Acct
structure Out where
  v : K
  (rcm pk : Dg)
  s : Mask
  own : Bool
  bl : Dg
  sbl : Mask
def Out.Is (o : Out) (nf cm : Dg) : Prop := All Q (com2Q E "cm" (cmM o.v nf o.rcm o.pk) o.s) ∧ cm = ev E (com2 E "cm" (cmM o.v nf o.rcm o.pk) o.s)
/-- the note an own output makes for account a -/
def Out.note (o : Out) (a : Acct) (nf : Dg) (amt : K) : Note := ⟨a.pol E, a.nk, o.bl, nf, o.rcm, o.v, amt, 0, 0, false, a.snk, o.sbl, o.s⟩
/-- own: pk is recomputed under (nk, pol) of a -/
def Out.Own (o : Out) (a : Acct) : Prop := let N := o.note E a Z 0
  o.own → o.pk = ev E (com2 E "pk" (N.pkM E) N.sbl) ∧ All Q (com2Q E "pk" (N.pkM E) N.sbl ++ com2Q E "ow" N.owM N.snk)
def S (f : Nat → Int) : Nat → Int | 0 => 0 | n+1 => S f n + f n
def on (b : Bool) (x : Int) : Int := if b then x else 0
/-- one APPROVE -/
structure Press where
  key : Dg
  refs : List Acct
  eff : Eff
  k : Fin 3
  hash : Dg
  (mask b : Nat)
  (i0 i1 : Nat → Note)
  (o0 o1 : Nat → Out)
  (a1 a2 : K)
  home : Acct
namespace Press
variable (p : Press)
def m := P.mp p.k (P.sh p.eff) p.hash
def sum (f : Nat → Int) : Int := S (fun i => on (p.mask.testBit i) (f i)) p.eff.cells.length
def head := p.mask.testBit 0
def cap : Int := on p.head (max p.a1.toNat p.a2.toNat : Nat)
def inn : Int := p.sum (fun i => (p.i0 i).val + (p.i1 i).val) + on p.head p.eff.xin
def own : Int := p.sum fun i => on (p.o0 i).own (p.o0 i).v.toNat + on (p.o1 i).own (p.o1 i).v.toNat
def kept : Int := p.own - p.cap
def named : Int := p.sum (fun i => on (!(p.o0 i).own) (p.o0 i).v.toNat + on (!(p.o1 i).own) (p.o1 i).v.toNat) + on p.head p.eff.xout
def rest : Int := p.inn - p.kept - p.named - p.cap
def share : Int := p.sum (fun _ => 4 * p.b) + on p.head ((1 + p.eff.nX) * p.b : Nat)
def phi : Nat := (4 * p.eff.cells.length + 1 + p.eff.nX) * p.b
/-- the device's checks before it signs, less envelopes, X signatures and the dummy rule; a named line shows (o.pk, o.v) -/
structure OK : Prop where
  a1 : p.mask < 2 ^ 32 ∧ Q (msgQ (p.m P) p.mask) ∧ ∀ a ∈ p.refs, p.k.val ≤ a.kmax
  a2 : ∀ i c, p.mask.testBit i → p.eff.cells[i]? = some c → (Opens E Q (p.i0 i) ∧ (p.i0 i).nf E = c.nf0 ∧ ∃ a ∈ p.refs, (p.i0 i).pol = a.pol E) ∧
    (Opens E Q (p.i1 i) ∧ (p.i1 i).nf E = c.nf1 ∧ ∃ a ∈ p.refs, (p.i1 i).pol = a.pol E) ∧ (p.o0 i).Is E Q c.nf0 c.cm0 ∧ (p.o1 i).Is E Q c.nf1 c.cm1
  gate : p.head → ∀ c ∈ p.eff.cells.head?, Gate E Q c.lk p.a1 p.a2
  rest : p.rest ≤ p.share
  a3 : p.home ∈ p.refs ∧ ∀ i, p.mask.testBit i → (p.o0 i).Own E Q p.home ∧ (p.o1 i).Own E Q p.home
  a4 : p.head → (p.o0 0).own ∧ (p.a1.toNat = 0 ∨ p.a1.toNat = p.phi) ∧ (p.a2.toNat = 0 ∨ p.a2.toNat = 3 * p.phi)
  key : (∃ a ∈ p.refs, ∃ j < a.n, p.key = a.kd j) ∧ ∀ a ∈ p.refs, All Q (a.qs E)
/-- the press is on this transaction, class, mask and block -/
def On (x : Ctx) (tx : Tx) (M : Nat × Fin 3) : Prop := p.eff = tx.toEff ∧ p.k = M.2 ∧ p.mask = M.1 ∧ p.hash = (x.getD (tx.h - P.del M.2) (Z, Z)).2
end Press
/-- No forgery (Vf read on the rows of the derivation, see AuRel.mono): a key signs only in APPROVE or ATTEST; no collision between what devices and the validator hashed. -/
structure Honest (log : List Press) (att : Dg → Prop) (key : Dg) (x : Ctx) (tx : Tx) : Prop where
  euf : ∀ msg sig, E.Vf key msg sig → (∃ p ∈ log, p.key = key ∧ p.OK E P Q ∧ msg = ev E (msgQ (p.m P) p.mask)) ∨ ∃ a w, att a ∧ Q (msgQ a w) ∧ msg = ev E (msgQ a w)
  b2 : ∀ p ∈ log, ∀ k, p.m P = tx.m P x k → p.k = k ∧ p.eff = tx.toEff ∧ p.hash = (x.getD (tx.h - P.del k) (Z, Z)).2
  tag : ∀ k, ¬ att (tx.m P x k)
open Classical in
noncomputable def VN (y : Dg) : Nat := if c : ∃ N, Opens E Q N ∧ N.nf E = y then c.choose.val else 0
noncomputable def net (c : Cl) : Int := (VN E Q c.nf0 + VN E Q c.nf1 : Int) - VC E Q c.cm0 - VC E Q c.cm1
/-- what cell i pays in beyond its outputs, X and its share of the fee -/
noncomputable def excess (x : Ctx) (tx : Tx) (i : Nat) : Int := net E Q (tx.cells.getD i default) - 4 * tx.unit P x - on (i == 0) (tx.pub + ((1 + tx.nX) * tx.unit P x : Nat))
variable {E P Q}
theorem climb_vf {V d x p} : ∀ n, climb { E with Vf := V } d x p n = climb E d x p n
  | 0 => rfl
  | n+1 => by simp only [climb, climb_vf n]; rfl
theorem SgRel.mono {V msg g s s'} (r : SgRel E msg g s s') (v : g.act → E.Vf g.kd msg g.sig → V g.kd msg g.sig) : SgRel { E with Vf := V } msg g s s' := by
  unfold SgRel at *; split
  · next a => rw [if_pos a] at r; exact ⟨r.1, (climb_vf 4).trans r.2.1, v a r.2.2.1, r.2.2.2⟩
  · next a => rwa [if_neg a] at r
/-- Vf may be cut down to the rows that occur -/
theorem AuRel.mono {V kid w} (r : AuRel E kid w) (v : w.g.act → E.Vf w.g.kd w.msg w.g.sig → V w.g.kd w.msg w.g.sig) : AuRel { E with Vf := V } kid w := ⟨r.kid, r.part, r.ok, r.sg.mono v, r.close⟩
theorem S_congr {f g} : ∀ n, (∀ i < n, f i = g i) → S f n = S g n
  | 0, _ => rfl
  | n+1, h => by simp only [S, S_congr n fun i l => h i (by omega), h n (by omega)]
theorem S_add {f g} : ∀ n, S (fun i => f i + g i) n = S f n + S g n
  | 0 => rfl
  | n+1 => by simp only [S, S_add n]; omega
theorem S_first {y} : ∀ n, S (fun i => on (i == 0) y) (n + 1) = y
  | 0 => by simp [S, on]
  | n+1 => by rw [S, S_first n]; simp [on]
theorem S_const {y : Nat} : ∀ n, S (fun _ => y) n = (n * y : Nat)
  | 0 => by simp [S]
  | n+1 => by rw [S, S_const n, Nat.succ_mul]; omega
theorem S_cons {f} : ∀ n, S f (n + 1) = f 0 + S (fun i => f (i + 1)) n
  | 0 => by simp [S]
  | n+1 => by rw [S, S_cons n, S]; omega
theorem S_net : ∀ l : List Cl, S (fun i => net E Q (l.getD i default)) l.length = (((nfs l).map (VN E Q)).sum : Nat) - (((cms l).map (VC E Q)).sum : Nat)
  | [] => rfl
  | c :: l => by have := S_net l; simp only [List.length_cons, S_cons, List.getD_cons_succ, List.getD_cons_zero, this, net, nfs, cms, List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons, List.sum_cons] at *; omega
theorem S_masks {f : Nat → Int} {n} : ∀ H : List (Nat × Fin 3), (H.Pairwise fun M N => ∀ i, M.1.testBit i → ¬ N.1.testBit i) → (∀ M ∈ H, S (fun i => on (M.1.testBit i) (f i)) n ≤ 0) →
    S (fun i => on (H.any (·.1.testBit i)) (f i)) n ≤ 0
  | [], _, _ => by have := S_const (y := 0) n; simp [on] at *; omega
  | M :: H, a, b => by
    rw [List.pairwise_cons] at a; rw [List.forall_mem_cons] at b; have := S_masks H a.2 b.2
    rw [S_congr (g := fun i => on (M.1.testBit i) (f i) + on (H.any (·.1.testBit i)) (f i)) n fun i _ => ?_, S_add]; omega
    rw [List.any_cons]; cases e : M.1.testBit i
    · rw [Bool.false_or]; exact (Int.zero_add _).symm
    · have : H.any (·.1.testBit i) = false := by simpa using fun N k m => by simpa using a.1 (N, k) m i e
      simp [on, this]
theorem pigeon : ∀ I L : List Nat, I.Nodup → (∀ i ∈ I, i ∈ L) → I.length ≤ L.length
  | [], _, _, _ => by simp
  | x :: I, L, n, h => by
    rw [List.nodup_cons] at n; rw [List.forall_mem_cons] at h
    have := pigeon I (L.erase x) n.2 fun y m => (List.mem_erase_of_ne fun e : y = x => n.1 (e ▸ m)).2 (h.2 y m)
    rw [(List.perm_cons_erase h.1).length_eq]; simp only [List.length_cons]; omega
section
variable (J : Inj E Q)
include J
theorem key_path {x f p} : ∀ k o, All Q (climbQ E pn x p k) → All Q (ktreeQ E f k o) → climb E pn x p k = ktree E f k o → x = f (o + idxOf p k)
  | 0, o, _, _, m => m
  | k+1, o, a, b, m => by
    simp only [All, ktreeQ, climbQ, List.range_succ, List.map_append, List.map_singleton, List.forall_mem_cons, List.forall_mem_append] at a b
    have e := J.inj a.2.1 b.1 rfl m
    simp only [pairQ] at e; split at e
    · next c => rw [key_path k _ a.1 b.2.2 (l_inj2 e).2]; simp only [idxOf, c, Bool.toNat_true]; congr 1; omega
    · next c => rw [key_path k _ a.1 b.2.1 (l_inj2 e).1]; simp [idxOf, c]
/-- a met enrolled policy: t >= 1 distinct members, each with a row -/
theorem quorum {a : Acct} {msg} (q : All Q (a.qs E)) (h : Met E Q msg (a.pol E)) : 1 ≤ a.t.toNat ∧ ∃ I : List Nat, I.length = a.t.toNat ∧ I.Nodup ∧ ∀ i ∈ I, i < a.n ∧ ∃ sig, E.Vf (a.kd i) msg sig := by
  obtain ⟨_, t, kr, s, I, a1, a2, a3, a4, a5, a6⟩ := h
  simp only [All, Acct.qs, List.forall_mem_append, List.forall_mem_map] at q
  have e := J.com2 q.1.1 a1 a2; simp only [polM, List.cons_append, List.nil_append, List.cons.injEq, true_and] at e
  obtain ⟨rfl, e⟩ := e; cases l_inj1 e
  refine ⟨a3, I, a4, a5.imp Nat.ne_of_lt, fun i m => ?_⟩
  obtain ⟨kd, uw, p, sig, rfl, c, u, v, w⟩ := (a6 i m).2
  have e := key_path J 4 0 v q.1.2 c; have l := q.2 _ (List.mem_range.2 (idx_lt p 4)); simp only [Nat.zero_add, Acct.leaf] at e l
  split at e
  · next z => rw [if_pos z] at l; exact ⟨z, sig, (l_inj (J.inj u l rfl e)).1 ▸ w⟩
  · next z => rw [if_neg z] at l; cases (by simpa [plQ, D.l] using congrArg List.length (J.inj u l rfl e) : False)
/-- t members, less the leaked ones, pressed this body, mask, class and block, under a ref with this policy -/
theorem authority {x tx L M i c N log att} {a : Acct} {leak : List Nat} (C : Cover E P Q x tx L) (m : M ∈ L) (b : M.1.testBit i) (ec : tx.cells[i]? = some c) (o : Opens E Q N)
    (n : N.nf E = c.nf0 ∨ N.nf E = c.nf1) (e : N.pol = a.pol E) (q : All Q (a.qs E)) (H : ∀ j < a.n, j ∉ leak → Honest E P Q log att (a.kd j) x tx) :
    ∃ k, ∃ I : List Nat, I.length = a.t.toNat ∧ I.Nodup ∧ (leak.length < a.t.toNat → ∃ j ∈ I, j ∉ leak) ∧ ∀ j ∈ I, j < a.n ∧ (j ∉ leak →
      ∃ p ∈ log, p.key = a.kd j ∧ p.OK E P Q ∧ p.On P x tx (M.1, k) ∧ ∃ r ∈ p.refs, r.pol E = a.pol E ∧ k.val ≤ r.kmax) := by
  obtain ⟨c1, c0⟩ := C.met M m; obtain ⟨kk, c2, c3⟩ := c0 i c b ec
  obtain ⟨-, I, i1, i2, i3⟩ := quorum J q (e ▸ c3 N o n)
  refine ⟨kk, I, i1, i2, fun l => Classical.byContradiction fun z => ?_, fun j u => ⟨(i3 j u).1, fun v => ?_⟩⟩
  · have := pigeon I leak i2 fun j u => Classical.byContradiction fun v => z ⟨j, u, v⟩; omega
  · obtain ⟨l, sig, w⟩ := i3 j u; have H := H j l v
    rcases H.euf _ _ w with ⟨p, p1, p2, p3, p4⟩ | ⟨y, w, y1, y2, y3⟩
    · obtain ⟨e1, e2⟩ := l_inj (J.inj c2 p3.a1.2.1 rfl p4); obtain ⟨k, f, g⟩ := H.b2 p p1 _ e1.symm
      have := p3.a1.1; have e2 : M.1 = p.mask := n64_inj (by omega) (by omega) (List.cons.inj e2).1
      obtain ⟨⟨o0, n0, r0, s0, t0⟩, ⟨o1, n1, r1, s1, t1⟩, -⟩ := p3.a2 i c (e2 ▸ b) (f ▸ ec)
      refine ⟨p, p1, p2, p3, ⟨f, k, e2.symm, g⟩, n.elim (fun n => ⟨r0, s0, ?_, (show p.k = kk from k) ▸ p3.a1.2.2 _ s0⟩) fun n => ⟨r1, s1, ?_, (show p.k = kk from k) ▸ p3.a1.2.2 _ s1⟩⟩
      · rw [← t0, ← e, (nf_fix J o o0 (n.trans n0.symm)).1]
      · rw [← t1, ← e, (nf_fix J o o1 (n.trans n1.symm)).1]
    · exact absurd ((l_inj (J.inj c2 y2 rfl y3)).1 ▸ y1) (H.tag _)
theorem VN_open {N} (o : Opens E Q N) : VN E Q (N.nf E) = N.val := by
  have k : ∃ M, Opens E Q M ∧ M.nf E = N.nf E := ⟨N, o, rfl⟩
  rw [VN, dif_pos k]; exact (nf_fix J k.choose_spec.1 o k.choose_spec.2).2.2
/-- the values on a screen are those of the chain -/
theorem screen {p : Press} (h : p.OK E P Q) {i c} (b : p.mask.testBit i) (e : p.eff.cells[i]? = some c) :
    VN E Q c.nf0 = (p.i0 i).val ∧ VN E Q c.nf1 = (p.i1 i).val ∧ VC E Q c.cm0 = (p.o0 i).v.toNat ∧ VC E Q c.cm1 = (p.o1 i).v.toNat := by
  obtain ⟨⟨o0, n0, -⟩, ⟨o1, n1, -⟩, u, v⟩ := h.a2 i c b e
  exact ⟨n0 ▸ VN_open J o0, n1 ▸ VN_open J o1, u.2 ▸ (VC_cm J u.1).1, v.2 ▸ (VC_cm J v.1).1⟩
/-- summed over the refs: inputs less own outputs after the bump <= named + share + cap -/
theorem loss {A x tx M} {p : Press} (t : Tx.OK E P Q A x tx) (h : p.OK E P Q) (o : p.On P x tx M) :
    p.inn - (p.own - on p.head (tx.rung P x)) ≤ p.inn - p.kept ∧ p.inn - p.kept = p.named + p.rest + p.cap ∧ p.rest ≤ p.share := by
  refine ⟨?_, by unfold Press.rest; omega, h.rest⟩
  obtain ⟨_, -, -, -, u⟩ := tx_loc J t; obtain ⟨c, cs, ec⟩ := List.exists_cons_of_ne_nil t.c1.1
  have g := h.gate; rw [o.1] at g; unfold Press.kept Press.cap on; split
  · next z => have := ((u c (by rw [ec]; rfl)).2 _ _ (g z c (by rw [ec]; rfl))).1; omega
  · omega
/-- every output is a leaf worth its committed value, output 0 less the bump -/
theorem made {A s} (r : Reach E P Q A s) : ∀ a ∈ s.acc, ∀ c N, cms a.2.cells = c :: N → (∃ y ∈ s.leaves, y = ev E (leafQ c 0 (n64 (a.2.rung P a.1)) 0 0) ∧ VL E Q y + a.2.rung P a.1 = VC E Q c) ∧
    ∀ c ∈ N, ∃ y ∈ s.leaves, y = ev E (leafQ c 0 0 0 0) ∧ VL E Q y = VC E Q c := by
  intro a m c N e; obtain ⟨-, o, l⟩ := r.acc a m; obtain ⟨_, -, -, r1, r2⟩ := tx_loc J o
  have q : All Q _ := fun q m => o.q q (List.mem_append_right _ m)
  obtain ⟨c0, cs, ec⟩ := List.exists_cons_of_ne_nil o.c1.1; have := (r2 c0 (by rw [ec]; rfl)).1
  have e0 : c0.cm0 = c := by rw [ec] at e; exact (List.cons.inj e).1
  rw [e] at l q; rw [e0] at this; simp only [All, outQ, List.forall_mem_cons, List.forall_mem_map] at l q
  exact ⟨⟨_, l.1, rfl, by rw [VL_leaf J q.1, nn (by omega), if_pos (by decide)]; omega⟩, fun c m => ⟨_, l.2 c m, rfl, VL_leaf J (q.2 c m)⟩⟩
theorem excess_sum {A x tx} (t : Tx.OK E P Q A x tx) : S (excess E P Q x tx) tx.cells.length = 0 := by
  obtain ⟨ns, L, bal, -⟩ := tx_loc J t
  have a := S_net (E := E) (Q := Q) tx.cells
  rw [← L.nf, List.map_map, List.map_congr_left (f := VN E Q ∘ fun N : Note => N.nf E) (g := fun N : Note => N.val) fun N m => VN_open J (L.src N m).1] at a
  obtain ⟨n, en⟩ : ∃ n, tx.cells.length = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (List.length_pos_iff.2 t.c1.1)).symm⟩
  rw [S_congr (g := fun i => excess E P Q x tx i + ((4 * tx.unit P x : Nat) + on (i == 0) (tx.pub + ((1 + tx.nX) * tx.unit P x : Nat)))) _ fun i _ => by unfold excess; omega, S_add, S_add, S_const] at a
  have := S_first (y := tx.pub + ((1 + tx.nX) * tx.unit P x : Nat)) n; rw [← en] at this
  have : tx.phi P x = tx.cells.length * (4 * tx.unit P x) + (1 + tx.nX) * tx.unit P x := by rw [Tx.phi, Nat.add_assoc, Nat.add_mul, Nat.mul_comm 4, Nat.mul_assoc]
  unfold Tx.out at bal; omega
theorem excess_press {x tx M} {p : Press} (ne : tx.cells ≠ []) (h : p.OK E P Q) (o : p.On P x tx M) (b : p.b = tx.unit P x) : S (fun i => on (M.1.testBit i) (excess E P Q x tx i)) tx.cells.length = p.rest - p.share := by
  obtain ⟨e, -, m, -⟩ := o
  obtain ⟨n, en⟩ : ∃ n, tx.cells.length = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (List.length_pos_iff.2 ne)).symm⟩
  have f := S_first (y := on p.head (tx.pub + ((1 + tx.nX) * p.b : Nat))) n; rw [← en] at f
  have k : p.sum (fun i => (p.i0 i).val + (p.i1 i).val) = S (fun i => on (M.1.testBit i) (excess E P Q x tx i) + (on (p.mask.testBit i) (on (p.o0 i).own (p.o0 i).v.toNat + on (p.o1 i).own (p.o1 i).v.toNat) +
      (on (p.mask.testBit i) (on (!(p.o0 i).own) (p.o0 i).v.toNat + on (!(p.o1 i).own) (p.o1 i).v.toNat) + (on (p.mask.testBit i) (4 * p.b) + on (i == 0) (on p.head (tx.pub + ((1 + tx.nX) * p.b : Nat))))))) tx.cells.length := by
    rw [Press.sum, e]; refine S_congr _ fun i l => ?_
    rw [← m]; cases z : p.mask.testBit i
    · cases i <;> simp [on, Press.head, z]
    · obtain ⟨s1, s2, s3, s4⟩ := screen J h z (c := tx.cells.getD i default) (by rw [e]; simp [List.getD, l])
      rw [excess, net, s1, s2, s3, s4, ← b]
      cases (p.o0 i).own <;> cases (p.o1 i).own <;> cases i <;> simp [on, Press.head, z] <;> omega
  simp only [S_add, f] at k
  simp only [Press.rest, Press.share, Press.inn, Press.kept, Press.named, Press.own, k]; simp only [Press.sum, e, Tx.pub]
  cases p.head <;> simp only [on, if_true, Bool.false_eq_true, if_false] <;> omega
/-- the cells outside the pressed masks H pay at least their own share -/
theorem no_gain {A x tx L} {H : List (Nat × Fin 3)} (t : Tx.OK E P Q A x tx) (C : Cover E P Q x tx L) (s : H.Sublist L) (h : ∀ M ∈ H, ∃ p : Press, p.OK E P Q ∧ p.On P x tx M ∧ p.b = tx.unit P x) :
    0 ≤ S (fun i => on (!H.any (·.1.testBit i)) (excess E P Q x tx i)) tx.cells.length := by
  have a := S_masks (f := excess E P Q x tx) (n := tx.cells.length) H (C.apart.sublist s) fun M m => by
    obtain ⟨p, u, v, w⟩ := h M m; have := u.rest; rw [excess_press J t.c1.1 u v w]; omega
  have b := excess_sum J t
  rw [S_congr (g := fun i => on (H.any (·.1.testBit i)) (excess E P Q x tx i) + on (!H.any (·.1.testBit i)) (excess E P Q x tx i)) _ fun i _ => by cases H.any _ <;> simp [on], S_add] at b; omega
end
end SealedCell
