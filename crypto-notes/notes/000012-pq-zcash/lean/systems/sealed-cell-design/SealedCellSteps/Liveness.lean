import SealedCellSteps.EndToEnd
/-! The honest prover of a one-cell transaction, as functions, and the proof that the ledger accepts what it makes on just the hash inputs that it evaluates. -/
set_option linter.deprecated false
namespace SealedCell
open TowerField Leaf
variable (E : Env) (P : Par)
/-- the path of leaf i in a tree T, where T k o is the node of height k over the leaves from o -/
def pathOf (T : Nat → Nat → Dg) (i : Nat) : Cell.Path2 := fun l => (i.testBit l, T l (i / 2 ^ (l + 1) * 2 ^ (l + 1) + if i.testBit l then 0 else 2 ^ l))
/-- a request: account a, whose members j :: I sign in class k with sign, spends the note N, with its path, beside the dummy D, and pays pk -/
structure Spend where
  a : Acct
  (N D : Note)
  (h j : Nat)
  path : Cell.Path2
  I : List Nat
  k : Fin 3
  sign : Nat → Dg → Nat → K
  (pk rcm : Dg)
  sc : Mask
namespace Spend
variable (r : Spend) (x : Ctx)
def z : Mask := (Z, Z, Z)
def v : K := n64 (r.N.val - 5 * P.b x.length)
def cm (v : K) (nf : Dg) : Dg := ev E (com2 E "cm" (cmM v nf r.rcm r.pk) r.sc)
def tx : Tx := ⟨⟨[⟨r.N.nf E, r.D.nf E, r.cm E (r.v P x) (r.N.nf E), r.cm E 0 (r.D.nf E), ev E (com2 E "rk" (r.N.pol.l ++ r.D.pol.l) z), ev E (fgQ (ev E (cvQ E 0 z)) (ev E (cvQ E 0 z)))⟩], r.h, 0, 0, 0, [], 0⟩, 0, Z, Z⟩
def d : Stmt := ((r.tx E P x).ds P x).headD ⟨true, true, 0, Z, Z, Z, Z, Z, Z, Z, Z⟩
def w : PWit := let t := 0x4000000000000000
  ⟨⟨r.N, r.path, r.v P x, r.rcm, r.pk, r.sc⟩, ⟨r.D, r.path, 0, r.rcm, r.pk, r.sc⟩, t - .ofInt 64 ((r.tx E P x).out P x), t, t, 0, 0, z, z, z, z, z⟩
def ok (need last : Nat) : Ok := ⟨need, last, r.a.pol E, Z, Z, Z⟩
def sg (msg : Dg) (i : Nat) (nw : Bool) : Sg := ⟨true, nw, r.a.t, r.a.kr E, r.a.kd i, r.a.uw i, pathOf (ktree E fun i => ev E (r.a.leaf i)) i, r.sign i msg, r.a.s⟩
def step (msg : Dg) (i n l : Nat) (p : Dg) : AWit := ⟨p, ev E (okQ msg (r.ok E (n + 1) l)), msg, fun _ => Z, 0, fun _ => Z, false, true, false, true, 0, 0, r.ok E (n + 1) l, r.ok E n (i + 1), r.sg E msg i false, fun _ => default⟩
def close (msg : Dg) (l : Nat) (p : Dg) : AWit := ⟨p, ev E (okQ msg (r.ok E 0 l)), msg, (r.tx E P x).m P x, r.k, (r.tx E P x).rks, false, true, true, false, 0, 1, r.ok E 0 l, r.ok E 0 l,
  { r.sg E msg 0 false with act := false }, fun _ => (r.a.pol E, r.a.pol E, z)⟩
/-- one Au for each further signer, then one that closes -/
def steps (msg : Dg) : List Nat → Nat → Dg → List Qy
  | [], l, p => (r.close E P x msg l p).Q E
  | i :: I, l, p => (r.step E msg i I.length l p).Q E ++ steps msg I (i + 1) (ev E ((r.step E msg i I.length l p).outP E))
def msg : Dg := ev E (msgQ ((r.tx E P x).m P x r.k) 1)
/-- every hash input of P, of Au0 and the Au steps, and of the validator -/
def Q : List Qy := PQ E (r.d E P x) (r.w E P x) ++ au0Q E (r.msg E P x) [(r.sg E (r.msg E P x) r.j true, r.ok E r.I.length (r.j + 1))] (r.ok E r.I.length (r.j + 1)) ++
  r.steps E P x (r.msg E P x) r.I (r.j + 1) Z ++ (r.tx E P x).Q E P x
end Spend
variable {E P} {Q : Qy → Prop}
theorem pathOf_ok {d} {T : Nat → Nat → Dg} (s : ∀ k o, T (k + 1) o = ev E (d k, (T k o).l ++ (T k (o + 2 ^ k)).l)) (i) :
    ∀ k, climb E d (T 0 i) (pathOf T i) k = T k (i / 2 ^ k * 2 ^ k) ∧ idxOf (pathOf T i) k = i % 2 ^ k
  | 0 => by simp [climb, idxOf, Nat.mod_one]
  | k+1 => by
    have h := pathOf_ok s i k
    have e : i / 2 ^ k = 2 * (i / 2 ^ (k + 1)) + (i.testBit k).toNat := by rw [Nat.toNat_testBit, Nat.pow_succ, ← Nat.div_div_eq_div_mul]; omega
    have f : i / 2 ^ k * 2 ^ k = i / 2 ^ (k + 1) * 2 ^ (k + 1) + (i.testBit k).toNat * 2 ^ k := by rw [e, Nat.add_mul, Nat.pow_succ, Nat.mul_comm 2, Nat.mul_assoc, Nat.mul_comm 2]
    refine ⟨?_, by rw [idxOf, h.2, Nat.mod_pow_succ, ← Nat.toNat_testBit]; rfl⟩
    rw [climb, h.1, f, s]; simp only [pathOf, pairQ]; by_cases c : i.testBit k <;> simp [c]
theorem path_ex {d} {f : Nat → Dg} {T : Nat → Nat → Dg} (z : ∀ o, T 0 o = f o) (s : ∀ k o, T (k + 1) o = ev E (d k, (T k o).l ++ (T k (o + 2 ^ k)).l)) (k o i) (l : i < 2 ^ k) :
    ∃ p, climb E d (f (o + i)) p k = T k o ∧ idxOf p k = i := by
  have := pathOf_ok (E := E) (d := d) (T := fun k j => T k (o + j)) (fun k j => by rw [s, Nat.add_assoc]) i k
  rw [Nat.div_eq_of_lt l, Nat.mod_eq_of_lt l, z, Nat.zero_mul] at this; exact ⟨_, this⟩
/-- every input -/
abbrev U : Qy → Prop := fun _ => True
theorem Spend.row {r : Spend} {msg i} (nw) (n : r.a.n ≤ 16) (l : i < r.a.n) : let g := r.sg E msg i nw
    idxOf g.path 4 = i ∧ climb E pn (ev E (plQ g.kd g.uw)) g.path 4 = g.kr := by
  have := pathOf_ok (E := E) (d := pn) (T := ktree E fun i => ev E (r.a.leaf i)) (fun _ _ => rfl) i 4
  rw [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), show ktree E _ 0 i = ev E (plQ (r.a.kd i) (r.a.uw i)) by simp [ktree, Acct.leaf, l]] at this
  exact ⟨this.2, this.1⟩
theorem Spend.chain {r : Spend} {x msg} (em : msg = r.msg E P x) (n : r.a.n ≤ 16) (t : r.a.t.toNat < 16) (nz : r.a.pol E ≠ Z) (e : r.N.pol = r.a.pol E ∧ r.D.pol = r.a.pol E) : ∀ (I : List Nat) l p, I.length < 16 → l ≤ 16 →
    ObjA E Q (ev E (snQ p (ev E (okQ msg (r.ok E I.length l))))) → I.Pairwise (· < ·) → (∀ i ∈ I, l ≤ i ∧ i < r.a.n ∧ E.Vf (r.a.kd i) msg (r.sign i msg)) →
    All Q (r.steps E P x msg I l p) → ObjA E Q (ev E (snQ (ev E (partQ (0 ||| 1) (ev E (scQ ((r.tx E P x).m P x))) (ev E (rQ (r.tx E P x).rks)))) Z))
  | [], l, p, _, b, o, _, _, q => ObjA.au (w := r.close E P x msg l p) o ⟨fun _ => rfl, rfl, ⟨rfl, by simp only [Ok.rng, close, ok]; omega⟩, rfl, fun _ => ⟨rfl, show 1 < _ by omega, em, Nat.and_zero _, fun i b => by
      obtain rfl : i = 0 := by have := bit_lt (n := 1) (m := 1) (by omega) b; omega
      exact ⟨show ev E (com2 E "rk" (r.N.pol.l ++ r.D.pol.l) z) = _ by rw [e.1, e.2]; rfl, ⟨nz, .head _⟩, nz, .head _⟩⟩⟩ q
  | i :: I, l, p, c, b, o, s, h, q => by
    rw [List.pairwise_cons] at s; rw [List.forall_mem_cons] at h; obtain ⟨⟨h1, h2, v⟩, h⟩ := h; simp only [List.length_cons] at c
    obtain ⟨g1, g2⟩ := row (E := E) (msg := msg) false n h2; rw [All, steps, List.forall_mem_append] at q
    exact chain em n t nz e I (i + 1) _ (by omega) (by omega) (ObjA.au (w := r.step E msg i I.length l p) o ⟨fun _ => rfl, rfl, ⟨rfl, by simp only [Ok.rng, step, ok]; omega⟩,
      (if_pos rfl).mpr ⟨t, g2, v, (if_neg nofun).mpr ⟨rfl, Nat.le_add_left .., g1.symm ▸ h1, g1.symm ▸ rfl⟩⟩, nofun⟩ q.1) s.2 (fun j m => ⟨s.1 j m, (h j m).2⟩) q.2
/-- N is under root(h), unspent and worth the fee, D is a fresh dummy, and t members sign. Then the ledger accepts r.tx, which spends N and D and pays the value of N, less the fee, to r.pk,
on any set of hash inputs that holds those of the run so far and those of the honest prover. -/
theorem can_spend {s} (R : Reach E P Q (ObjA E Q) s) (r : Spend) (q : All Q (r.Q E P s.ctx))
    (n : r.a.n ≤ 16) (t : r.a.t.toNat < 16) (nz : r.a.pol E ≠ Z) (I1 : r.I.length + 1 = r.a.t.toNat) (I2 : (r.j :: r.I).Pairwise (· < ·))
    (sign : ∀ i ∈ r.j :: r.I, i < r.a.n ∧ E.Vf (r.a.kd i) (r.msg E P s.ctx) (r.sign i (r.msg E P s.ctx)))
    (c2 : r.h % 8 = 0 ∧ (∀ k, P.del k ≤ r.h) ∧ r.h + 11 ≤ s.ctx.length ∧ s.ctx.length ≤ r.h + 64) (b : 20 * P.b s.ctx.length < 2 ^ 51)
    (rt : climb E nt (r.N.lam E) r.path E.depth = (s.ctx.getD r.h (Z, Z)).1) (p : r.N.pol = r.a.pol E ∧ r.D.pol = r.a.pol E) (d : r.D.v = 0 ∧ r.D.amt = 0 ∧ r.D.mode = false)
    (v : r.N.v.toNat < 2 ^ 51 ∧ r.N.amt.toNat < 2 ^ 51 ∧ if r.N.mode then r.N.v = 0 else r.N.amt.toNat ≤ r.N.v.toNat) (fee : 5 * P.b s.ctx.length ≤ r.N.val)
    (new : r.N.nf E ∉ s.filed ∧ r.D.nf E ∉ s.filed ∧ r.N.nf E ≠ r.D.nf E) :
    ∃ s', Reach E P Q (ObjA E Q) s' ∧ s'.acc = s.acc ++ [(s.ctx, r.tx E P s.ctx)] := by
  have vl : r.N.val < 2 ^ 51 := by unfold Note.val; split <;> omega
  have ph : (r.tx E P s.ctx).phi P s.ctx = 5 * P.b s.ctx.length := congrArg (5 * ·) (Nat.mul_one _)
  have ou : (r.tx E P s.ctx).out P s.ctx = (5 * P.b s.ctx.length : Nat) := ph ▸ Int.zero_add _
  have u0 := a2 (o := (r.tx E P s.ctx).out P s.ctx) (by omega); have ev' : (r.v P s.ctx).toNat = _ := nn (by omega); have tp : (0x4000000000000000 : K).toNat = 2 ^ 62 := by decide
  have B : (0x4000000000000000 : K).toNat + (r.v P s.ctx).toNat = ((0x4000000000000000 : K) - .ofInt 64 ((r.tx E P s.ctx).out P s.ctx)).toNat + r.N.val := by omega
  have W : PRel E (r.d E P s.ctx) (r.w E P s.ctx) := ⟨(if_pos rfl).mpr ⟨rfl, rfl, Nat.zero_le _, Nat.zero_le _⟩, ⟨⟨rfl, v⟩, .inr rt, ⟨rfl, show (r.v P s.ctx).toNat < _ by omega⟩, congrArg (· % 2 ^ 64) B⟩,
    ⟨⟨rfl, by simp [Spend.w, d]⟩, .inl (by simp [Spend.w, Note.val, d]), ⟨rfl, show (0 : K).toNat < _ by decide⟩, by simp [Spend.w, Note.val, d]⟩, rfl, (if_pos rfl).mpr rfl⟩
  simp only [All, Spend.Q, List.forall_mem_append] at q; rw [List.pairwise_cons] at I2; rw [List.forall_mem_cons] at sign
  obtain ⟨g1, g2⟩ := Spend.row (E := E) (msg := r.msg E P s.ctx) true n sign.1.1
  have o := Spend.chain rfl n t nz p r.I (r.j + 1) Z (by omega) (by omega) (.au0 (l := [(r.sg E (r.msg E P s.ctx) r.j true, r.ok E r.I.length (r.j + 1))]) ⟨(if_pos rfl).mpr ⟨t, g2, sign.1.2, (if_pos rfl).mpr ⟨rfl, I1 ▸ Nat.le_add_left .., by
    rw [g1, show (r.sg E _ _ _).t = r.a.t from rfl, ← I1]; rfl⟩⟩, rfl⟩ q.1.1.2) I2.2 (fun i m => ⟨I2.1 i m, sign.2 i m⟩) q.1.2
  rw [Nat.zero_or] at o
  exact ⟨_, .tx (r.tx E P s.ctx) R ⟨⟨nofun, show 1 ≤ 32 by omega, show 0 < _ by omega, by omega⟩, c2, .inl ⟨List.forall_mem_singleton.2 (.inl ⟨_, _, W, q.1.1.1, rfl⟩), o⟩, fun c => absurd rfl c, q.2⟩
    (by simp [Spend.tx, nfs, new]) (by simp [Spend.tx, nfs, new]), rfl⟩
end SealedCell
