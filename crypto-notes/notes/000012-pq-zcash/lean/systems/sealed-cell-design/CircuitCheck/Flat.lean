import CircuitCheck.TowerSteps
import FlatAuthority.Words
/-! The checker for the flat authority proof A, against the relation of FlatAuthority/Relation.lean.
The circuit A of the standard-parts design is the case of one mask for all checks. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace SealedCell.Check
open TowerField RowChecker Leaf Cell ClearedLeafRows Recursion
variable [X : Ctx] (P : Cell.Par) (Γ : Gd) {Vf : Dg → Dg → (Nat → K) → Prop}
/-- signature check j on the given columns -/
abbrev SigG (Vf : Dg → Dg → (Nat → K) → Prop) := (j : Nat) → (kd msg : D Nat) → G (Wv → Nat → K) fun s w => Vf ((vrd kd).e w) ((vrd msg).e w) (s w)
structure Msg where
  (mask : Kv) (x y : Bit) (d : D Nat)
def Msg.k (g : Msg) (w : Wv) : Fin 3 := if g.y.b w then 2 else if g.x.b w then 1 else 0
instance : Inhabited Msg := ⟨⟨default, default, default, default⟩⟩
def msgG (m0 m1 m2 : D Kv) : G Msg fun g w => (vrd g.d).e w = Cell.H P "msg" ((pick3 (m0.e w) (m1.e w) (m2.e w) (g.k w)).l ++ [g.mask.e w]) := do
  let x ← bit; let y ← bit; let ⟨a, ha⟩ ← seld x m0 m1; let ⟨b, hb⟩ ← seld y a m2; let mask ← nw
  let n := 256 * (← get).nh + 184; let d : D Nat := ⟨n, n + 1, n + 2, n + 3⟩
  let ⟨g, hg⟩ ← Cell.HG P "msg" (b.l ++ [mask]); let ⟨e⟩ ← eqd (vrd d) g
  pure ⟨⟨mask, x, y, d⟩, by sp; rw [e, hg, ev_app, ev_l, hb, ha, Msg.k]; cases y.b w <;> cases x.b w <;> rfl⟩
structure Seated where
  (g : Msg) (seat t : Kv) (pol : D Kv)
  c : Wv → Bool → Bool → Flat.Check
instance : Inhabited Seated := ⟨⟨default, default, default, default, fun _ a b => ⟨0, false, false, a, b, 0, Z, Z, default, default, (Z, Z, Z)⟩⟩⟩
def Seated.Ok (Vf : Dg → Dg → (Nat → K) → Prop) (m : Fin 3 → Dg) (r : Seated) (w : Wv) : Prop := ∀ a b, let c := r.c w a b; let E := real P Vf
  c.nw = a ∧ c.nm = b ∧ c.mask = r.g.mask.e w ∧ c.x = r.g.x.b w ∧ c.y = r.g.y.b w ∧ c.t = r.t.e w ∧ c.pol E = r.pol.e w ∧ c.seat = Cell.nn r.seat w ∧
  Vf c.kd (SealedCell.ev E (c.msgIn m)) c.sig
def rowG (sig : SigG Vf) (j : Nat) (g : Msg) : G Seated fun r w => r.g = g ∧ ∀ m : Fin 3 → Dg, (vrd g.d).e w = Cell.H P "msg" ((m (g.k w)).l ++ [g.mask.e w]) → r.Ok P Vf m w := do
  let kd ← ncd; let uw ← nd; let ⟨l, hl⟩ ← Cell.HG P "pl" ((vrd kd).l ++ uw.l); let ⟨s, hs⟩ ← sig j kd g.d
  let ⟨a, ha⟩ ← keyG P 0 l; let ⟨b, hb⟩ ← keyG P 1 a.2.2; let ⟨c, hc⟩ ← keyG P 2 b.2.2; let ⟨d, hd⟩ ← keyG P 3 c.2.2
  let t ← nw; let kr ← nd; let ⟨p0, h0⟩ ← Cell.HG P "pol" ([ck (n64 P.alg), t] ++ kr.l); let ⟨e⟩ ← eqd d.2.2 kr; let ⟨pol, h1⟩ ← comN P "pol" p0
  pure ⟨⟨g, a.1.v.sc 1 ^^^ b.1.v.sc 2 ^^^ c.1.v.sc 4 ^^^ d.1.v.sc 8, t, pol.1, fun w n n' => ⟨g.mask.e w, g.x.b w, g.y.b w, n, n', t.e w, (vrd kd).e w, uw.e w,
      fun i => [(a.1.b w, a.2.1 w), (b.1.b w, b.2.1 w), (c.1.b w, c.2.1 w), (d.1.b w, d.2.1 w)].getD i default, s w, pol.2.e w⟩⟩, by
    sp; refine ⟨rfl, fun m hm n n' => ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩⟩
    · simp only [ev_app, ev_l, ev_cons, ev_nil, e_ck] at h0 hl; rw [← e, hd, hc, hb, ha, hl] at h0; rw [Flat.Check.pol, real_com2, h1, h0]; rfl
    · simp only [Cell.nn, e_xor, e_sc, a.1.h w hw, b.1.h w hw, c.1.h w hw, d.1.h w hw, idx_word]; rfl
    · rw [Flat.Check.msgIn, msgQ, real_H, ← n64_of _ _ rfl]; exact hm ▸ hs⟩
structure Link where
  (count cov : Kv) (nw nm : Bit)
instance : Inhabited Link := ⟨⟨default, default, default, default⟩⟩
omit X in theorem xor_or {a b : K} (h : a &&& b = 0) : b ^^^ a = b ||| a := BitVec.eq_of_getLsbD_eq fun i _ => by
  have := congrArg (·.getLsbD i) h; simp at this ⊢; revert this; cases a.getLsbD i <;> cases b.getLsbD i <;> simp
/-- the masks: a new one is disjoint from those before and starts a run, or else mask and class stay -/
def maskG (own : Bool) (a b : Msg) (nw : Bit) (cov : Kv) : G (Kv × Bit) fun r w => (own = false → b = a) → (r.2.b w → nw.b w ∧ b.mask.e w &&& cov.e w = 0) ∧
    (¬ r.2.b w → b.mask.e w = a.mask.e w ∧ b.x.b w = a.x.b w ∧ b.y.b w = a.y.b w) ∧ r.1.e w = (if r.2.b w then cov.e w ||| b.mask.e w else cov.e w) ∧ (own = false → r.1 = cov) :=
  if h : own then do
    let nm ← bit; let ⟨p⟩ ← nand nm nw.not; let ⟨o, ho⟩ ← alu b.mask cov (ck 0); let ⟨q⟩ ← eqIf nm o.2.2 (ck 0)
    let ⟨r⟩ ← eqIf nm.not a.mask b.mask; let ⟨s⟩ ← eqIf nm.not a.x.v b.x.v; let ⟨t⟩ ← eqIf nm.not a.y.v b.y.v; let ⟨d, hd⟩ ← gate nm b.mask
    pure ⟨(cov ^^^ d, nm), by
      sp; intro _; rw [e_xor, hd]; simp only [not_b, ho.1, e_ck, a.x.h w hw, b.x.h w hw, a.y.h w hw, b.y.h w hw] at p q r s t
      have inj : ∀ x y : Bool, bitK x = bitK y → x = y := by decide
      generalize nm.b w = c at *; cases c
      · exact ⟨nofun, fun _ => ⟨(r rfl).symm, (inj _ _ (s rfl)).symm, (inj _ _ (t rfl)).symm⟩, by simp, by simp [h]⟩
      · exact ⟨fun _ => ⟨by simpa using p, q rfl⟩, fun z => absurd rfl z, by rw [if_pos rfl, if_pos rfl, xor_or (q rfl)], by simp [h]⟩⟩
  else pure ⟨(cov, bz), fun w _ e => by rw [e (by simpa using h)]; exact ⟨nofun, fun _ => ⟨rfl, rfl, rfl⟩, rfl, fun _ => rfl⟩⟩
def linkG (own : Bool) (a b : Seated) (x : Link) : G Link fun y w => (own = false → b.g = a.g) →
    ((y.nm.b w → y.nw.b w ∧ b.g.mask.e w &&& x.cov.e w = 0) ∧ (¬ y.nm.b w → b.g.mask.e w = a.g.mask.e w ∧ b.g.x.b w = a.g.x.b w ∧ b.g.y.b w = a.g.y.b w) ∧
      y.cov.e w = (if y.nm.b w then x.cov.e w ||| b.g.mask.e w else x.cov.e w) ∧ (own = false → y.cov = x.cov)) ∧
    (y.nw.b w → y.count.e w = 1) ∧ (¬ y.nw.b w → b.pol.e w = a.pol.e w ∧ Cell.nn a.seat w < Cell.nn b.seat w ∧ y.count.e w = x.count.e w + 1) := do
  let nw ← bit; let ⟨cov, h1⟩ ← maskG own a.g b.g nw x.cov; let ⟨h2⟩ ← eqIfD nw.not a.pol b.pol
  let ⟨l, h3⟩ ← ltN a.seat b.seat; let ⟨h4⟩ ← imp nw.not l; let ⟨p, h5⟩ ← gate nw.not x.count; let ⟨n, h6⟩ ← add p (ck 1)
  pure ⟨⟨n, cov.1, nw, cov.2⟩, by
    sp; intro e; have s : n.e w = p.e w + 1 := BitVec.eq_of_toNat_eq (by simp only [zi, e_ck] at h6; rw [BitVec.toNat_add]; omega)
    refine ⟨h1 e, fun z => ?_, fun z => ⟨(h2 (by simpa using z)).symm, by simpa [h3] using h4 (by simpa using z), ?_⟩⟩ <;> rw [s, h5] <;> simp [z]⟩
/-- g times a unit vector, from n fresh bits -/
def unitG (g : Bit) (b : Nat → Bit) (n : Nat) : G (Nat → Bit) fun e w => ∃ v < 2 ^ n, ∀ j < 2 ^ n, (e j).b w = (g.b w && decide (j = v)) := do
  let ⟨e, h⟩ ← fold (fun k (e : Nat → Bit) w => ∃ v < 2 ^ k, ∀ j < 2 ^ k, (e j).b w = (g.b w && decide (j = v))) (fun _ => g) (fun k e => do
    let ⟨p, hp⟩ ← each _ (fun i => andB (e i) (b (n - 1 - k))) (2 ^ k)
    pure ⟨fun j => if j % 2 = 1 then p (j / 2) else (e (j / 2)).xor (p (j / 2)), fun w hw ⟨v, hv, ih⟩ => by
      refine ⟨2 * v + ((b (n - 1 - k)).b w).toNat, by cases (b (n - 1 - k)).b w <;> simp <;> omega, fun j hj => ?_⟩
      have a := hp w hw (j / 2) (by omega); have c := ih (j / 2) (by omega); dsimp only at a ⊢
      split <;> simp only [xor_b, a, c] <;> cases g.b w <;> cases (b (n - 1 - k)).b w <;> simp <;> omega⟩) n
  pure ⟨e, by sp; exact h ⟨0, by simp, fun j hj => by simp at hj; simp [hj]⟩⟩
/-- y is the sum of r ≤ 16 products: the last eight share a row with y, and those before have a row of their own -/
def sum3 (s : Nat → Kv) (r : Nat) (p : Nat → F3) (y : F3) : C fun w => ∀ j, Hot s r j w → y.1.e w = (p j).1.e w ∧ y.2.1.e w = (p j).2.1.e w ∧ y.2.2.e w = (p j).2.2.e w := do
  let cut := r - 8; let o ← (if cut = 0 then pure fun _ => ck 0 else many nw 3 : M (Nat → Kv))
  let one (f : Nat → Kv) (o y : Kv) : C fun w => ∀ j, Hot s r j w → y.e w = (f j).e w := do
    let ⟨a⟩ ← req (pairs s f 0 cut) o; let ⟨b⟩ ← req (pairs s f cut (r - cut)) (y ^^^ o)
    pure ⟨by
      sp; intro j g; have := g.1; rw [dot_hot g _ _ (by omega)] at a b; rw [e_xor, ← a] at b
      by_cases c : j < cut
      · rw [if_neg (by omega), if_pos (by omega)] at b; exact xz.1 b.symm
      · rw [if_pos (by omega), if_neg (by omega)] at b; simpa using b.symm⟩
  let ⟨a⟩ ← one (fun j => (p j).1) (o 0) y.1; let ⟨b⟩ ← one (fun j => (p j).2.1) (o 1) y.2.1; let ⟨c⟩ ← one (fun j => (p j).2.2) (o 2) y.2.2
  pure ⟨by sp; exact fun j g => ⟨a j g, b j g, c j g⟩⟩
def pointG (e : Nat → Bit) (r : Nat) (pol : Nat → D Kv) (y : D Kv) : C fun w => ∀ j < r, (∀ i < r, (e i).b w = decide (i = j)) → y.e w = (pol j).e w := do
  let ⟨a⟩ ← sum3 (fun i => (e i).v) r (fun j => ((pol j).a, (pol j).b, (pol j).c)) (y.a, y.b, y.c)
  let ⟨b⟩ ← sum3 (fun i => (e i).v) r (fun j => ((pol j).d, ck 0, ck 0)) (y.d, ck 0, ck 0)
  pure ⟨by
    sp; intro j hj h
    have g : Hot (fun i => (e i).v) r j w := ⟨hj, fun i hi => by rw [(e i).h w hw, h i hi]; by_cases c : i = j <;> simp [c, bitK]⟩
    simp only [D.e, a j g, b j g]⟩
structure Cover where
  (b : Bit) (e0 e1 : Nat → Bit) (s : MK)
instance : Inhabited Cover := ⟨⟨default, default, default, default⟩⟩
def Points (g : Bool) (e : Nat → Bit) (n v : Nat) (w : Wv) : Prop := v < 2 ^ n ∧ ∀ j < 2 ^ n, (e j).b w = (g && decide (j = v))
def coverG (n r : Nat) (pol : Nat → D Kv) (rk : D Kv) : G Cover fun c w => ∃ v0 v1, Points (c.b.b w) c.e0 n v0 w ∧ Points (c.b.b w) c.e1 n v1 w ∧
    (r ≤ 2 ^ n → c.b.b w → v0 < r → v1 < r → rk.e w = Com P "rk" (Cell.H P "rk" (((pol v0).e w).l ++ ((pol v1).e w).l)) (c.s.e w)) := do
  let b ← bit; let p0 ← many bit n; let ⟨e0, h0⟩ ← unitG b p0 n; let p1 ← many bit n; let ⟨e1, h1⟩ ← unitG b p1 n
  let y0 ← nd; let y1 ← nd; let ⟨h, hh⟩ ← Cell.HG P "rk" (y0.l ++ y1.l); let ⟨q0⟩ ← pointG e0 r pol y0; let ⟨q1⟩ ← pointG e1 r pol y1
  let ⟨c, hc⟩ ← comN P "rk" h; let ⟨e⟩ ← eqIfD b c.1 rk
  pure ⟨⟨b, e0, e1, c.2⟩, by
    sp; obtain ⟨v0, a0, b0⟩ := h0; obtain ⟨v1, a1, b1⟩ := h1
    exact ⟨v0, v1, ⟨a0, b0⟩, ⟨a1, b1⟩, fun le z x y => by
      rw [← e z, hc, hh, ev_app, ev_l, ev_l, q0 v0 x fun i hi => by simp [b0 i (by omega), z], q1 v1 y fun i hi => by simp [b1 i (by omega), z]]⟩⟩
/-- u has a bit for each action that points at check j -/
def closeAt (own : Bool) (r : Nat) (u count t mask : Nat → Kv) (j : Nat) : C fun w => if j < r then kmul ((u j).e w) ((count j).e w ^^^ (t j).e w) = 0 ∧
    (own → (u j).e w &&& ~~~ kmul ((mask j).e w) 0x100000001 = 0) else (u j).e w = 0 :=
  if h : j < r then do
    let ⟨a⟩ ← enf (u j) (count j ^^^ t j) (ck 0)
    if c : own then
      let ⟨o, ho⟩ ← alu (u j) ((mask j).sc 0x100000001 ^^^ ck (.allOnes 64)) (ck 0); let ⟨b⟩ ← eqk o.2.2 (ck 0)
      pure ⟨by sp; rw [ho.1] at b; simp only [e_xor, e_sc, e_ck, BitVec.xor_allOnes] at a b; rw [if_pos h]; exact ⟨a, fun _ => b⟩⟩
    else pure ⟨by sp; simp only [e_xor, e_ck] at a; rw [if_pos h]; exact ⟨a, fun z => absurd z c⟩⟩
  else do let ⟨a⟩ ← eqk (u j) (ck 0); pure ⟨by sp; rw [if_neg h, a, e_ck]⟩
def place (e : Nat → Bit) (n : Nat) (w : Wv) : Fin 16 := ((List.finRange 16).find? fun j : Fin 16 => j.1 < 2 ^ n && (e j).b w).getD 0
theorem Points.place {g e n v w} (h : Points g e n v w) (n4 : n ≤ 4) : (g → (place e n w).val = v) ∧ ∀ j, (g && (place e n w).val == j) = (decide (j < 2 ^ n) && (e j).b w) := by
  have a : g → (Check.place e n w).val = v := fun z => by
    subst z; have := h.1.trans_le (Nat.pow_le_pow_right (by omega) n4 : 2 ^ n ≤ 2 ^ 4)
    unfold Check.place; cases c : (List.finRange 16).find? fun j : Fin 16 => j.1 < 2 ^ n && (e j).b w with
    | none => have := List.find?_eq_none.1 c ⟨v, this⟩ (List.mem_finRange _); simp [h.1, h.2 v h.1] at this
    | some j => have := List.find?_some c; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; simpa [h.2 j this.1] using this.2
  refine ⟨a, fun j => ?_⟩; by_cases c : j < 2 ^ n
  · rw [h.2 j c]; cases g <;> simp [c, a, eq_comm]; rfl
  · have := h.1; cases g <;> simp [c, a]; omega
/-- r checks and pointers of n bits; own says that each check has its own mask and class -/
def flatG (sig : SigG Vf) (own : Bool) (r n : Nat) (m : Marks) : G (D Kv × (Wv → Flat.Wit)) fun o w => 0 < r → r ≤ 2 ^ n → n ≤ 4 →
    Flat.Rel (real P Vf) r (o.2 w) ∧ o.1.e w = SealedCell.ev (real P Vf) ((o.2 w).out (real P Vf) r) := do
  let rk ← many nd 32; let ⟨R, hR⟩ ← Cell.HG P "R" ((List.range 32).flatMap fun i => (rk i).l)
  let m0 ← nd; let m1 ← nd; let m2 ← nd; let ⟨S, hS⟩ ← Cell.HG P "sc" (m0.l ++ m1.l ++ m2.l)
  let ok (g : Msg) (w : Wv) := (vrd g.d).e w = Cell.H P "msg" ((pick3 (m0.e w) (m1.e w) (m2.e w) (g.k w)).l ++ [g.mask.e w])
  let ⟨sh, hsh⟩ ← (if h : own then pure ⟨default, fun _ _ c => by simp [h] at c⟩ else do let ⟨g, hg⟩ ← msgG P m0 m1 m2; pure ⟨g, fun w hw _ => hg w hw⟩ :
    G Msg fun g w => own = false → ok g w)
  let ⟨row, hrow⟩ ← each (fun j (x : Seated) w => (own = false → x.g = sh) ∧ x.Ok P Vf (pick3 (m0.e w) (m1.e w) (m2.e w)) w) (fun j => within m (2 * j) do
    let ⟨g, hg⟩ ← (if h : own then do let ⟨g, hg⟩ ← msgG P m0 m1 m2; pure ⟨g, fun w hw => ⟨hg w hw, fun c => by simp [h] at c⟩⟩
      else pure ⟨sh, fun w hw => ⟨hsh w hw (by simpa using h), fun _ => rfl⟩⟩ : G Msg fun g w => ok g w ∧ (own = false → g = sh))
    let ⟨x, hx⟩ ← rowG P sig j g
    pure ⟨x, fun w hw => ⟨fun c => (hx w hw).1.trans ((hg w hw).2 c), (hx w hw).2 _ (hg w hw).1⟩⟩) r
  let ⟨lk, hlk⟩ ← trace _ ⟨ck 1, (row 0).g.mask, b1, b1⟩ (fun j x => linkG own (row j) (row (j + 1)) x) (r - 1)
  let ⟨cv, hcv⟩ ← each _ (fun i => coverG P n r (fun j => (row j).pol) (rk i)) 32
  let cov := pw (fun i => (cv i).b) 0 0 1 32; let ⟨hc⟩ ← eqk cov (lk (r - 1)).cov
  let u := fun j => pw (fun t => if t < 32 then (cv t).e0 j else (cv (t - 32)).e1 j) 0 0 1 64
  let ⟨hu⟩ ← allC _ (closeAt own r u (fun j => (lk j).count) (fun j => (row j).t) fun j => (row j).g.mask) (2 ^ n)
  let ⟨pt, hpt⟩ ← partG P Γ cov S R; let ⟨o, ho⟩ ← snG P Γ pt (cd Z)
  pure ⟨(o, fun w => ⟨pick3 (m0.e w) (m1.e w) (m2.e w), fun i => (rk i).e w, fun j => (row j).c w ((lk j).nw.b w) ((lk j).nm.b w), fun j => (lk j).count.e w,
      fun i => (cv i).b.b w, fun i l => place (if l then (cv i).e1 else (cv i).e0) n w, fun i => (cv i).s.e w⟩), by
    sp; intro r0 rn n4
    generalize hU : (⟨pick3 (m0.e w) (m1.e w) (m2.e w), fun i => (rk i).e w, fun j => (row j).c w ((lk j).nw.b w) ((lk j).nm.b w), fun j => (lk j).count.e w,
      fun i => (cv i).b.b w, fun i l => place (if l then (cv i).e1 else (cv i).e0) n w, fun i => (cv i).s.e w⟩ : Flat.Wit) = U
    have uc : ∀ j, U.c j = (row j).c w ((lk j).nw.b w) ((lk j).nm.b w) := fun _ => hU ▸ rfl
    have un : ∀ j, U.n j = (lk j).count.e w := fun _ => hU ▸ rfl
    have ub : ∀ i, U.beta i = (cv i).b.b w := fun _ => hU ▸ rfl
    have um : U.m = pick3 (m0.e w) (m1.e w) (m2.e w) := hU ▸ rfl
    have up : ∀ i l, U.ptr i l = place (if l then (cv i).e1 else (cv i).e0) n w := fun _ _ => hU ▸ rfl
    have ro := fun j hj => (hrow j hj).2 ((lk j).nw.b w) ((lk j).nm.b w); simp only [← uc, ← um] at ro
    have st := fun j (hj : j + 1 < r) => hlk.2 j (by omega) fun c => ((hrow _ hj).1 c).trans ((hrow j (by omega)).1 c).symm
    have l0 : (lk 0).nw.b w ∧ (lk 0).nm.b w ∧ (lk 0).count.e w = 1 ∧ (lk 0).cov = (row 0).g.mask := by rw [hlk.1]; exact ⟨rfl, rfl, e_ck .., rfl⟩
    have cov' : ∀ j < r, U.cov (j + 1) = (lk j).cov.e w ∧ (own = false → (lk j).cov = (row 0).g.mask) := by
      intro j; induction j with
      | zero => intro h; rw [Flat.Wit.cov, (ro 0 h).2.1, (ro 0 h).2.2.1, if_pos l0.2.1, l0.2.2.2]; simp [Flat.Wit.cov]
      | succ j ih =>
        intro h; have := ih (by omega); have s := (st j h).1
        exact ⟨by rw [Flat.Wit.cov, (ro _ h).2.1, (ro _ h).2.2.1, this.1, s.2.2.1], fun c => (s.2.2.2 c).trans (this.2 c)⟩
    have last : U.cov r = cov.e w := by have := (cov' (r - 1) (by omega)).1; rwa [show r - 1 + 1 = r by omega, ← hc] at this
    have bits : cov.e w = Flat.word U.beta 32 := BitVec.eq_of_getLsbD_eq fun i hi => by rw [pw_bit hw, Flat.word_bit, ub]; simp [hi]
    have ue : ∀ i < 32, ∀ l j, U.e i l j = (decide (j < 2 ^ n) && ((if l then (cv i).e1 else (cv i).e0) j).b w) := fun i hi l j => by
      obtain ⟨v0, v1, p0, p1, -⟩ := hcv i hi; rw [Flat.Wit.e, ub, up]; cases l; exacts [(p0.place n4).2 j, (p1.place n4).2 j]
    have uu : ∀ j < 2 ^ n, U.u j = (u j).e w := fun j hj => BitVec.eq_of_getLsbD_eq fun i hi => by
      rw [Flat.Wit.u, Flat.word_bit, pw_bit hw]; by_cases c : i < 32
      · simp [c, hi, hj, ue i c]
      · simp [c, hi, hj, ue (i - 32) (by omega)]
    have high : ∀ j, r ≤ j → U.u j = 0 := fun j hj => by
      by_cases c : j < 2 ^ n
      · have := hu j c; rwa [if_neg (by omega), ← uu j c] at this
      · exact Flat.u_zero (w := U) fun i hi l => by simp [ue i hi, c]
    have close := fun j (hj : j < r) => by have := hu j (by omega); rw [if_pos hj, ← uu j (by omega)] at this; exact this
    refine ⟨fun k => ?_, ?_⟩
    · cases k <;> simp only [Flat.Holds]
      case sig => exact fun j hj => (ro j hj).2.2.2.2.2.2.2.2
      case first => exact ⟨(ro 0 r0).1 ▸ l0.1, (ro 0 r0).2.1 ▸ l0.2.1⟩
      case newPolicy => intro j hj; rw [(ro j hj).1, (ro j hj).2.1]; cases j; exacts [fun _ => l0.1, fun z => ((st _ hj).1.1 z).1]
      case disjoint =>
        intro j hj; rw [(ro j hj).2.1, (ro j hj).2.2.1]; cases j with
        | zero => intro _; simp [Flat.Wit.cov]
        | succ j => rw [(cov' j (by omega)).1]; exact fun z => ((st j hj).1.1 z).2
      case sameMask =>
        intro j hj; have p := ro j (by omega); have q := ro (j + 1) (by omega)
        rw [q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1]; exact (st j (by omega)).1.2.1
      case restart => intro j hj; rw [(ro j hj).1, un]; cases j; exacts [fun _ => l0.2.2.1, (st _ hj).2.1]
      case samePolicy => intro j hj; rw [(ro (j + 1) (by omega)).1, (ro (j + 1) (by omega)).2.2.2.2.2.2.1, (ro j (by omega)).2.2.2.2.2.2.1]; exact fun z => ((st j (by omega)).2.2 z).1
      case rise => intro j hj; rw [(ro (j + 1) (by omega)).1, (ro (j + 1) (by omega)).2.2.2.2.2.2.2.1, (ro j (by omega)).2.2.2.2.2.2.2.1]; exact fun z => ((st j (by omega)).2.2 z).2.1
      case step => intro j hj; rw [(ro (j + 1) (by omega)).1, un, un]; exact fun z => ((st j (by omega)).2.2 z).2.2
      case cover => exact last.trans bits
      case opens =>
        intro i hi b; obtain ⟨v0, v1, p0, p1, e⟩ := hcv i hi
        have lt : ∀ l, (U.ptr i l).val < r := fun l => by
          by_contra c; have := Flat.u_bit (w := U) (j := (U.ptr i l).val) l hi; rw [high _ (by omega)] at this; simp [Flat.Wit.e, b] at this
        have a0 : (U.ptr i false).val = v0 := by rw [up]; exact (p0.place n4).1 (ub i ▸ b)
        have a1 : (U.ptr i true).val = v1 := by rw [up]; exact (p1.place n4).1 (ub i ▸ b)
        rw [Flat.Wit.rkIn, Flat.p_eq (w := U) (b := b), Flat.p_eq (w := U) (b := b), if_pos (lt _), if_pos (lt _), a0, a1, real_com2, (ro v0 (a0 ▸ lt _)).2.2.2.2.2.2.1, (ro v1 (a1 ▸ lt _)).2.2.2.2.2.2.1, ← hU]
        exact e rn (ub i ▸ b) (a0 ▸ lt _) (a1 ▸ lt _)
      case count => intro j hj; rw [un, (ro j hj).2.2.2.2.2.1]; exact (close j hj).1
      case inMask =>
        intro j hj; rw [(ro j hj).2.2.1]; cases own; swap; exact (close j hj).2 rfl
        have em : (row j).g.mask.e w = Flat.word U.beta 32 := by rw [← bits, hc, (cov' _ (by omega)).2 rfl, (hrow j hj).1 rfl, (hrow 0 r0).1 rfl]
        refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
        have t := Flat.twice_bit (a := Flat.word U.beta 32) (fun i h => by simp [Flat.word_bit]; omega) (show i % 32 < 32 by omega)
        have b := Flat.u_bit (w := U) (j := j) (decide (32 ≤ i)) (show i % 32 < 32 by omega)
        have z : i % 32 + 32 * (decide (32 ≤ i)).toNat = i := by by_cases c : 32 ≤ i <;> simp [c] <;> omega
        have k : (kmul (Flat.word U.beta 32) 0x100000001).getLsbD i = U.beta (i % 32) := by
          rw [Flat.word_bit, decide_eq_true (by omega), decide_eq_true (by omega)] at t; by_cases c : i < 32
          · rw [← Nat.mod_eq_of_lt c, t.1]; simp
          · rw [show i = i % 32 + 32 by omega, t.2]; simp
        rw [z] at b; rw [em, BitVec.getLsbD_and, BitVec.getLsbD_not, b, k, Flat.Wit.e]; cases U.beta (i % 32) <;> simp
      case high => exact fun j _ => high j
    · have eR : R.e w = U.R (real P Vf) := by rw [← hU, Flat.Wit.R, rQ, real_H, hR, ev_flat]; rfl
      have eS : S.e w = U.M (real P Vf) := by rw [← hU, Flat.Wit.M, scQ, real_H, hS]; rfl
      have lt : Cell.nn cov w < 2 ^ 32 := Nat.lt_pow_two_of_testBit _ fun i hi => by rw [Cell.nn, BitVec.testBit_toNat, bits, Flat.word_bit]; simp; omega
      rw [ho, hpt lt, e_cd, eR, eS, Flat.Wit.out, Flat.Wit.part, last]; rfl⟩
/-- the preimage-proof signature in the slot -/
def apSig : SigG (Γ.Sat X.BS) := fun _ kd msg => do let ⟨ρ, h⟩ ← gadG Γ kd msg; pure ⟨fun w c => w (ρ c), h⟩
/-- The words of a region that each check shows to the glue. What the region's own constraints say of them is not read. -/
structure Shown where
  (head : List K) (cx : K)
  /-- the region's constant word -/
  ones : Nat
  key : Nat → List Nat
  msg : Nat → D Nat
  ctx : Nat → Nat
def Shown.Tied (s : Shown) (r : Nat) (kd msg : Dg) (w : Nat → K) : Prop := ∃ j < r,
  kd = KHw (Cell.kd P "mlk") (s.head ++ (s.key j).map w) ∧ msg = (vrd (s.msg j)).e w ∧ w (s.ctx j) = s.cx ∧ w s.ones = .allOnes 64
def regionSig (s : Shown) (r : Nat) : SigG (s.Tied P r) := fun j kd msg => do
  let ⟨hj⟩ ← (if h : j < r then pure ⟨h⟩ else throw "check" : M (PLift (j < r)))
  let ⟨d, hd⟩ ← KHwG newCP (cd (Cell.kd P "mlk")) (s.head.map ck ++ (s.key j).map vr)
  let ⟨a⟩ ← eqd d (vrd kd); let ⟨b⟩ ← eqd (vrd (s.msg j)) (vrd msg); let ⟨c⟩ ← eqk (vr (s.ctx j)) (ck s.cx); let ⟨o⟩ ← eqk (vr s.ones) (ck (.allOnes 64))
  pure ⟨id, by
    sp; refine ⟨j, hj, ?_, b.symm, by simpa only [e_vr, e_ck, id] using c, by simpa only [e_vr, e_ck, id] using o⟩
    rw [← a, hd trivial, e_cd, ev_app]; simp only [Leaf.ev, List.map_map, Function.comp_def, e_ck, e_vr, List.map_id', id]⟩
end SealedCell.Check
