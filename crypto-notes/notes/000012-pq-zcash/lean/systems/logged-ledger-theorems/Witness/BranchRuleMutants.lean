import Witness.SeamToy
/-! RuleMutants.lean for the ledger with upgrades. The rule by which a form cites its anchor is split into four clauses. -/
set_option maxRecDepth 100000
namespace BranchLedgers.Par
variable {W : Type} {P : Par W}

/-- Clauses of Rel (Step is split into fresh and step), of Tie, of Mined.Ok, of Valid (index and top are parts of mints)
and of Tr, by their names there; then the byte format, the widths of a witness's fields and the clauses of
Rules.cites. -/
inductive Rule
  | path | y0 | y1 | dummy | read | outs | chg | fee | vlt | last | bal | B | B' | po | pc | shown | close | seat | fresh | step
  | n0 | n1 | a | a' | since | till | fee0 | vbal | shape | one | eras | lam | sorted | below | names | places | once | funded
  | cap | lmx | fee1 | index | top | room | format | widths | few | branch | fit | recent | alive
  deriving DecidableEq
/-- p holds unless r is the rule left out. -/
abbrev But (k : Option Rule) (r : Rule) (p : Prop) : Prop := k ≠ some r → p

variable (R : Rules) (k : Option Rule)
def CitesBut (b l t : ℕ) : Prop := (But k .branch (b = R.br t) ∧ But k .fit (t < 2 ^ R.dT b)) ∧ ∀ u < t, R.Seam u →
  But k .recent (R.era u ≤ R.era (l - R.γ b)) ∧ But k .alive (u + 1 ≤ l ∨ R.dT (R.br u) = R.dT (R.br (u + 1)) ∧ u + 1 < l + R.Λ (R.br u))
def StepBut (acc0 rem0 acc rem : ℕ) : Option ℕ → Prop
  | some p => But k .fresh (acc0.testBit p = false) ∧ But k .step (acc = acc0 ||| 2 ^ p ∧ rem = rem0 / 2)
  | none => But k .step (acc = acc0 ∧ rem = rem0)
def RelBut (x : P.Stmt) (g : ℕ) (q : Ports W) (pc : P.Pc) (w : P.Wit) : Prop :=
  But k .path (∀ j < 2, (w.ins j).real = true → (w.ins j).β < P.X ∧ (w.ins j).path.length = P.dT x.f.sd.br + P.dP ∧
    P.climb 0 0 (P.leaf (w.op j).cm (w.ins j).β) (w.ins j).path = x.rt) ∧
  But k .y0 (∀ j < 2, q.y0 j = P.h (w.ycall j (P.ix x.f.sd.br x.f.l))) ∧
  But k .y1 (P.pb x.f.sd.br x.f.l = true → ∀ j < 2, q.y1 j = P.h (w.ycall j (P.ix x.f.sd.br x.f.l + 1))) ∧
  But k .dummy (∀ j < 2, (w.ins j).real = false → (w.ins j).v = 0) ∧
  But k .read (∀ j < 2, (w.ins j).real = true → ∀ f, (w.ins j).β ≤ f → f < P.ix x.f.sd.br x.f.l →
    ((w.ins j).read f).Gap ((w.op j).nf f) ∧ ((w.ins j).read f).path.length = P.dF ∧
    ∃ T, x.R[f]? = some T ∧ P.climb 1 0 (P.h (P.rcall ((w.ins j).read f))) ((w.ins j).read f).path ∈ T) ∧
  But k .outs (∀ j < 2, x.f.cm (2 * g + j) = P.com (w.ow j) (P.al x.f.sd.as g) j (w.v' j)) ∧
  But k .chg (w.v' 0 + (if g = 0 then x.f.fee else 0) = w.w) ∧
  But k .fee ((if g = 0 then x.f.fee else 0) ≤ w.cap) ∧ But k .cap (w.cap ≤ w.w) ∧ But k .fee1 (w.w < 2 ^ 51) ∧
  But k .vlt (∀ j < 2, (w.ins j).v < 2 ^ 51 ∧ w.v' j < 2 ^ 51) ∧
  But k .last (x.f.l ≤ w.lmax) ∧ But k .lmx (w.lmax < 2 ^ 56) ∧
  But k .bal ((w.sm : ℤ) = (w.sm' + (w.ins 0).v + (w.ins 1).v - w.v' 1 - w.w - if g = 0 then x.f.sd.vbal else 0) % 2 ^ 64) ∧
  But k .B (q.B = (w.plan x.f.sd g).B) ∧ But k .B' (q.B' = P.h (w.Bc x.f.sd g)) ∧
  But k .po (w.kd = P.h (.po w.seat.rt w.seat.hv w.seat.tm)) ∧ (w.seat.tm < 2 ^ 16 ∧ w.seat.tm % 2 = 1) ∧
  But k .pc (pc = P.Lk w.seat.k w.seat.Y) ∧ But k .shown (x.f.sd.R ≤ g → w.seat.on = false) ∧ But k .close (g = 0 → w.rem' = 0) ∧
  But k .seat (w.seat.on = true → w.seat.path.length = 4 ∧ P.climb 2 0 (P.kdp w.seat.Y w.seat.uw) w.seat.path = w.seat.rt) ∧
  StepBut k (if g = 0 then 0 else w.acc') (if g = 0 then w.seat.tm else w.rem') w.acc w.rem (if w.seat.on then some (pos w.seat.path) else none)
def TieBut (f : P.Form) (g : ℕ) (q : Ports W) : Prop :=
  But k .n0 (∀ j < 2, f.N0 (2 * g + j) = P.name (q.y0 j)) ∧ But k .n1 (P.pb f.sd.br f.l = true → ∀ j < 2, f.N1 (2 * g + j) = P.name (q.y1 j)) ∧
  But k .a (f.sd.as[g]? = some (P.name q.B)) ∧ But k .a' (f.sd.as[prev f.sd.n g]? = some (P.name q.B')) ∧ (P.pb f.sd.br f.l = false → ∀ j < 2, q.y1 j = P.zero)
def OkBut (x : P.Mined) : Prop :=
  But k .since (x.f.l ≤ x.t) ∧ (But k .till (x.t < x.f.l + P.Λ x.f.sd.br) ∧ CitesBut R k x.f.sd.br x.f.l x.t) ∧ But k .fee0 (0 < x.f.fee) ∧ But k .fee1 (x.f.fee < 2 ^ 51) ∧ But k .vbal (x.f.sd.vbal.natAbs < 2 ^ 51) ∧
  2 ≤ x.f.sd.n ∧ But k .few (x.f.sd.n < 2 ^ 12) ∧ But k .shape (x.f.sd.outs.length + 1 = x.f.sd.n) ∧ x.f.sd.as.length = groups x.f.sd.n ∧
  But k .one (P.pb x.f.sd.br x.f.l = false → ∀ i < x.f.sd.n, x.f.nf1 i = 0) ∧ But k .eras (P.era x.t + 1 < 2 ^ P.dE) ∧
  (∃ K, P.cap x.f.sd.br x.f.l = some K ∧ P.ix x.f.sd.br x.f.l ≤ K) ∧ P.ok x.t x.f.sd x.f.parts x.f.l x.f.fee = true ∧ But k .lam (x.f.sd.lams = x.f.parts.map P.lam)
def ValidBut (len : ℕ) (ch : List P.Mined) (ms : List P.Mint) : Prop :=
  But k .sorted (ch.Pairwise (·.t ≤ ·.t)) ∧ But k .below (∀ x ∈ ch, x.t < len) ∧ (∀ x ∈ ch, OkBut R k x) ∧ But k .names ((slots ch).Pairwise P.Passes) ∧
  (∀ m ∈ ms, m.t < len ∧ But k .index (m.i < 2 ^ 10) ∧ m.v < 2 ^ 51 ∧ But k .top (m.t < 2 ^ 32)) ∧
  But k .places (ms.map fun m => (m.t, m.i)).Nodup ∧ But k .room (∀ t < len, load ch t + (ms.filter (·.t + P.mat = t)).length ≤ P.room t)
/-- The tests of validator and proofs. The byte format repeats vbal, shape and few, so it goes with them. -/
def View.Passes (G : Fm P) (V : View P) (ws : List (View.Ring P)) : Prop :=
  ValidBut R k V.len V.ch V.ms ∧ But k .once (V.ch.flatMap fun x => P.tins x.f.sd.rest).Nodup ∧
  But k .funded (∀ x ∈ V.ch, x.f.sd.vbal < 0 → P.tins x.f.sd.rest ≠ []) ∧ (∀ x ∈ V.items, ∀ g < groups x.1.f.sd.n, TieBut k x.1.f g (x.2 g)) ∧
  But k .vbal (But k .shape (But k .few (But k .format (∀ x ∈ V.ch, G.tx x.f.sd x.f.parts)))) ∧ (∀ o ∈ V.named, o.Rng) ∧ (∀ φ ∈ V.files, φ.t ≤ 16) ∧
  List.Forall₂ (fun x w => ∀ g < groups x.1.f.sd.n, RelBut k (stmt V.ch V.ms x.1.f) g (x.2 g) (w g).1 (w g).2 ∧
    But k .widths ((w g).2.Rng x.1.f)) V.items ws
/-- The hypotheses of Fm.four, without the rule k. -/
structure View.Accepts (G : Fm P) (V : View P) (ws : List (View.Ring P)) : Prop where
  passes : V.Passes R k G ws
  log : ∀ z ∈ V.lg, z.2.Ok ∧ G.tx z.2.sd z.2.parts
  wide : NC P (G.only (V.all ws))
  short : TapeTheorems.NoColl (fun c => P.bits (P.h c)) (G.only V.short)
/-- Every leaf under the anchor of a form has a path to the root that the form cites. -/
def View.Placed (V : View P) : Prop := ∀ x ∈ V.ch, ∀ c β, Leaf V.ch V.ms x.f.l c β →
  ∃ zs, zs.length = P.dT x.f.sd.br + P.dP ∧ P.climb 0 0 (P.leaf c β) zs = root V.ch V.ms x.f.sd.br x.f.l
/-- The conclusion of Fm.four, and this step of the proof against freezing. -/
def View.Safe (V : View P) (ws : List (View.Ring P)) : Prop :=
  ((∀ c ⊆ V.named, ¬ V.Sup c) ∧ ¬ V.Dbl ∧ ¬ V.Dev ∧ ∀ Hon, V.Thf Hon → V.Fg Hon ws) ∧ V.Placed

theorem but_none {r p} : But none r p ↔ p := ⟨fun h => h nofun, fun h _ => h⟩
theorem rel_none {x g q pc} {w : P.Wit} : RelBut none x g q pc w ↔ Rel x g q pc w := by
  have s : ∀ a b c d p, StepBut none a b c d p ↔ Step a b c d p := fun _ _ _ _ p => by cases p <;> simp only [StepBut, Step, but_none]
  simp only [RelBut, but_none, s]
  exact ⟨fun ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w⟩ => ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w⟩,
    fun ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w⟩ => ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w⟩⟩
theorem rel_but {k x g q pc} {w : P.Wit} (r : Rel x g q pc w) : RelBut k x g q pc w :=
  have s' {a b c d} : ∀ p, Step a b c d p → StepBut k a b c d p | none, x => fun _ => x | some _, x => ⟨fun _ => x.1, fun _ => x.2⟩
  let ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w⟩ := r
  ⟨fun _ => a, fun _ => b, fun _ => c, fun _ => d, fun _ => e, fun _ => f, fun _ => g, fun _ => h, fun _ => i, fun _ => j, fun _ => k, fun _ => l,
    fun _ => m, fun _ => n, fun _ => o, fun _ => p, fun _ => q, r, fun _ => s, fun _ => t, fun _ => u, fun _ => v, s' _ w⟩
theorem cites_none {b l t} : R.cites b l t ↔ CitesBut R none b l t := by simp only [CitesBut, but_none, Rules.cites, decide_eq_true_eq]
variable {R} (hc : P.cites = R.cites)
include hc
theorem valid_none {len} {ch : List P.Mined} {ms} : ValidBut R none len ch ms ↔ Valid len ch ms := by
  have s : ∀ x : P.Mined, OkBut R none x ↔ x.Ok := fun x => by
    simp only [OkBut, ← cites_none, but_none, ← hc]
    exact ⟨fun ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n⟩ => ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n⟩,
      fun ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n⟩ => ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n⟩⟩
  simp only [ValidBut, but_none, s]
  exact ⟨fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩, fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩⟩
/-- With nothing left out, these are the predicates of the model, with no collision among the calls of the view that are in range. -/
theorem accepts_none {G : Fm P} {V : View P} {ws} : V.Accepts R none G ws ↔
    V.Clean ∧ V.Rng G ∧ V.WitsR ws ∧ NC P (G.only (V.all ws)) ∧ TapeTheorems.NoColl (fun c => P.bits (P.h c)) (G.only V.short) := by
  have t : ∀ (f : P.Form) g q, TieBut none f g q ↔ Tie f g q := fun _ _ _ => by
    simp only [TieBut, but_none]; exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩
  have p : V.Passes R none G ws ↔ Valid V.len V.ch V.ms ∧ (V.ch.flatMap fun x => P.tins x.f.sd.rest).Nodup ∧ (∀ x ∈ V.ch, x.f.sd.vbal < 0 → P.tins x.f.sd.rest ≠ []) ∧
      (∀ x ∈ V.items, ∀ g < groups x.1.f.sd.n, Tie x.1.f g (x.2 g)) ∧ (∀ x ∈ V.ch, G.tx x.f.sd x.f.parts) ∧ (∀ o ∈ V.named, o.Rng) ∧
      (∀ φ ∈ V.files, φ.t ≤ 16) ∧ V.WitsR ws := by
    simp only [View.Passes, but_none, valid_none hc, rel_none, t]; rfl
  exact ⟨fun ⟨h, l, n, s⟩ => let ⟨a, b, c, d, e, f, g, h⟩ := p.1 h; ⟨⟨a, ⟨b, c⟩, d, fun z m => (l z m).1⟩, ⟨e, fun z m => (l z m).2, f, g⟩, h, n, s⟩,
    fun ⟨c, r, w, n, s⟩ => ⟨p.2 ⟨c.valid, c.tr.once, c.tr.funded, c.tie, r.forms, r.named, r.files, w⟩, fun z m => ⟨c.approved z m, r.log z m⟩, n, s⟩⟩
theorem safe_none {G : Fm P} {V : View P} {ws} (h : V.Accepts R none G ws) : V.Safe ws := by
  obtain ⟨cl, r, w, n, s⟩ := (accepts_none hc).1 h
  exact ⟨Fm.four cl r w n s (List.Subset.refl _) (List.Subset.refl _),
    fun x hx c β m => have o := cl.valid.each x hx
      (leaf_exists _ _ _ c β (o.since.trans (P.fitT _ _ _ o.till.2).le) m fun _ l =>
        born_length cl.valid (l.trans (o.since.trans_lt (cl.valid.below x hx)))).imp fun _ x => ⟨x.1, x.2.1⟩⟩
omit hc in
/-- The relation of group 0 gives fee1, which is why the rule of that name takes wlt with it. -/
theorem Rel.fee1 {x q pc} {w : P.Wit} (r : Rel x 0 q pc w) : x.f.fee < 2 ^ 51 := (r.fee.trans r.cap).trans_lt r.wlt
end BranchLedgers.Par

namespace BranchLedgers.Toy.Rules
open Par
open Tm (z)
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
/-- What the hash reads of a call. These numbers lose their tops at the widths at which fr of ByteEncoding.lean loses them. -/
def fold : Toy.P.Cl → Toy.P.Cl
  | .fe0 o w k l => .fe0 o (w % 2 ^ 64) (k % 2 ^ 64) (l % 2 ^ 64)
  | .bm t k => .bm (t % 2 ^ 64) (k % 2 ^ 56)
  | .tx b n R v d a o l => .tx b n (R % 2 ^ 16) v d a o l
  | .fl a b c d => .fl (a % 2 ^ 256) (b % 2 ^ 256) (c % 2 ^ 256) (d % 2 ^ 256)
  | c => c
/-- No number of the call loses its top. -/
def fits : Toy.P.Cl → Bool
  | .fe0 _ w k l => w < 2 ^ 64 ∧ k < 2 ^ 64 ∧ l < 2 ^ 64
  | .bm t k => t < 2 ^ 64 ∧ k < 2 ^ 56
  | .tx _ _ R .. => R < 2 ^ 16
  | .fl a b c d => a < 2 ^ 256 ∧ b < 2 ^ 256 ∧ c < 2 ^ 256 ∧ d < 2 ^ 256
  | _ => true
theorem fold_fits (c) (h : fits c = true) : fold c = c := by
  unfold fold; split <;> simp only [fits, decide_eq_true_eq] at h <;> first | rfl | (congr 1 <;> omega)
/-- Epochs of 4 up to height 8, then of 13. At height 11 the lag rises from 1 to 8, the life from 3 to 5 and, if d, the depth from 4 to 6. -/
abbrev R (d : Bool) : Rules where
  br t := if t < 11 then 0 else 1
  cut f := if f < 2 then 4 * f else 13 * f - 18
  era t := if t < 8 then t / 4 else (t + 18) / 13
  γ b := if b = 0 then 1 else 8
  Λ b := if b = 0 then 3 else 5
  dT b := if b = 0 then 4 else if d then 6 else 4
  own b t := if b = 0 then t / 4 else if t < 8 then t / 4 else (t + 18) / 13
  era_cut _ _ := by split_ifs <;> omega
  own_mono _ _ _ _ := by dsimp only; split_ifs <;> omega
  own_eq _ _ _ := by split_ifs <;> first | omega | contradiction
  life _ := by split_ifs <;> omega
  gap _ := by split_ifs <;> omega
  deep _ := by split_ifs <;> omega
/-- The seam toy on these rules, with that hash and types that read up to 4 files; its formats, and its request r, which spends a note of a
2-of-3 policy in two groups. -/
abbrev P (d : Bool) : Par Tm := {Toy.P with
  h c := hh (fold c), cap _ _ := some 4, era := (R d).era, γ := (R d).γ, Λ := (R d).Λ, dT := (R d).dT, era_mono := (R d).mono
  cites := (R d).cites, pb := (R d).pb, win := (R d).win, lag := (R d).lag, fitT _ _ _ h := (of_decide_eq_true h).1.2}
variable {d : Bool}
theorem dT_le (b) : (P d).dT b ≤ 6 := by dsimp only; split_ifs <;> omega
def G : Fm (P d) := ⟨fun _ => True, fun _ => True, fun _ => True, fun _ _ _ _ => trivial, by decide +revert, by decide +revert,
  fun b => (dT_le b).trans (by decide), by decide +revert, by decide +revert⟩
theorem fold_in (c : (P d).Cl) (h : G.In c) : fold c = c := by
  unfold fold; split <;> simp only [Fm.In] at h <;> first | rfl | (congr 1 <;> omega)
theorem in_range {a b : (P d).Cl} (i : G.In a) (j : G.In b) (e : (P d).h a = (P d).h b) : a = b := (fold_in a i).symm.trans ((hh_inj e).trans (fold_in b j))
def φ : (P d).File := ⟨2, 3, fun p => 2 * p + 10, fun _ => z 1, z 2, fun p => if p = 1 then some (z 3) else none⟩
def note (φ : (P d).File) : (P d).Opening := ⟨φ.kd, 3, 4, 5, num (hh (.bm 0 0)), 10, 0⟩
def r : (P d).Req := ⟨0, 3, 2, 0, [], [1, 2, 3], (φ (d := d)).kd, φ, (60 + ·), fun g => if g = 0 then 2 ^ 64 - 7 else 0, fun g => 4 + g, fun g => 1 - g, 4, 2, 9,
  fun i => if i = 2 then some (note φ) else none, fun i => z (3 - i), fun i => if i < 3 then 3 else 0, fun g => if g < 2 then some (2 - 2 * g) else none⟩
theorem ok : (r (d := d)).Ok := by
  cases d <;> exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
  fun _ _ h => by simp only [r] at h; split_ifs at h with e; cases h; exact ⟨e ▸ (by decide), rfl, by decide, by decide⟩,
  fun i => by simp only [r]; split_ifs <;> decide, ⟨rfl, rfl⟩, by decide +kernel, by decide⟩
/-! Decision procedures. Words are compared by a Boolean test, which every kernel runs by evaluation. -/
def same : Tm → Tm → Bool
  | .z m, .z n => m.beq n
  | .c a b, .c a' b' => same a a' && same b b'
  | _, _ => false
theorem same_iff : ∀ a b, same a b = true ↔ a = b
  | .z _, .z _ => by simp [same]
  | .c a b, .c a' b' => by simp [same, same_iff a a', same_iff b b']
  | .z _, .c .. | .c .., .z _ => by simp [same]
instance : DecidableEq Tm := fun a b => decidable_of_iff _ (same_iff a b)
instance (a b : Slot) : Decidable ((P d).Passes a b) := by unfold Passes; infer_instance
instance (f : (P d).Form) (i : ℕ) (o : (P d).Opening) : Decidable (Shows f i o) := by unfold Shows; infer_instance
instance {α : Type} (o : Option α) (p : α → Prop) [DecidablePred p] : Decidable (∃ a, o = some a ∧ p a) :=
  match o with
  | none => isFalse nofun
  | some a => decidable_of_iff (p a) ⟨fun h => ⟨a, rfl, h⟩, fun ⟨_, e, h⟩ => Option.some.inj e ▸ h⟩
instance (ρ : Read Tm) (x) : Decidable (ρ.Gap x) := by unfold Read.Gap; infer_instance
instance (ρ : Read Tm) : Decidable ρ.Small := by unfold Read.Small; infer_instance
instance (k a b c d p) : Decidable (StepBut k a b c d p) := by cases p <;> unfold StepBut <;> infer_instance
instance (k x g q pc) (w : (P d).Wit) : Decidable (RelBut k x g q pc w) := by unfold RelBut; infer_instance
instance (k) (f : (P d).Form) (g q) : Decidable (TieBut k f g q) := by unfold TieBut; infer_instance
instance (k b l t) : Decidable (CitesBut (R d) k b l t) := by unfold CitesBut; infer_instance
instance (k) (x : (P d).Mined) : Decidable (OkBut (R d) k x) := by unfold OkBut; infer_instance
/-- Only the heights with a form or a mint are tested for room. -/
instance (len) (ch : List (P d).Mined) (ms : List (P d).Mint) : Decidable (∀ t < len, load ch t + (ms.filter (·.t + (P d).mat = t)).length ≤ (P d).room t) :=
  decidable_of_iff (∀ t ∈ ch.map (·.t) ++ ms.map (·.t + (P d).mat), t < len → load ch t + (ms.filter (·.t + (P d).mat = t)).length ≤ (P d).room t)
    ⟨fun h t l => by
      by_cases m : t ∈ ch.map (·.t) ++ ms.map (·.t + (P d).mat)
      · exact h t m l
      · simp only [List.mem_append, List.mem_map, not_or, not_exists, not_and] at m
        rw [load, List.filter_eq_nil_iff.2 fun x y => by simpa using m.1 x y, List.filter_eq_nil_iff.2 fun x y => by simpa using m.2 x y]
        exact Nat.zero_le _, fun h t _ => h t⟩
instance (k len) (ch : List (P d).Mined) (ms) : Decidable (ValidBut (R d) k len ch ms) := by unfold ValidBut; infer_instance
instance (o : (P d).Opening) : Decidable o.Rng := by unfold Opening.Rng; infer_instance
instance (w : (P d).Wit) (f) : Decidable (w.Rng f) := decidable_of_iff (_ ∧ _) ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩
instance (s ps) : Decidable ((G (d := d)).tx s ps) := decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
  ⟨fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g, trivial, fun _ _ => trivial⟩, fun ⟨a, b, c, d, e, f, g, _, _⟩ => ⟨a, b, c, d, e, f, g⟩⟩
/-- Keys, files and statements with insertion sort, which the kernel can run, in place of merge sort. -/
def key (d : Bool) (l : List ℕ) (j : ℕ) : ℕ := (0 :: l.insertionSort (· ≤ ·)).getD j (P d).top
def fcall (d : Bool) (l : List ℕ) (j : ℕ) : (P d).Cl := .fl (key d l (3 * j)) (key d l (3 * j + 1)) (key d l (3 * j + 2)) (key d l (3 * j + 3))
theorem fcall_eq : Par.fcall (P d) = fcall d := by
  funext l j; simp only [Par.fcall, fcall, Par.key, key, List.mergeSort_eq_insertionSort (· ≤ · : ℕ → ℕ → Prop)]
def stmt' (ch : List (P d).Mined) (ms : List (P d).Mint) (f : (P d).Form) : (P d).Stmt := ⟨{f with parts := []}, root ch ms f.sd.br f.l, (List.range ((P d).ix f.sd.br f.l)).map fun g =>
  let l := F (pre ch f.l) g; (List.range ((P d).ntop l)).map ((P d).tn 1 (fun j => (P d).h (fcall d l j)) (P d).dF)⟩
theorem stmt_eq : stmt (P := P d) = stmt' := by
  funext ch ms f
  simp only [stmt, stmt', fileRoot, Par.fcall, fcall, Par.key, key, List.mergeSort_eq_insertionSort (· ≤ · : ℕ → ℕ → Prop)]
instance (k) (V : View (P d)) (ws) : Decidable (V.Passes (R d) k G ws) := by
  refine @decidable_of_iff' _ ?p ?h ?d
  case h => unfold View.Passes; rw [stmt_eq]
  infer_instance

/-- A request released at anchor l with a fee and mined at height t, with dummies from s and its real input at place q of the note tree.
The last four fields change the form, the ports, the witness and the key on the inner port. -/
structure Spend (d : Bool) where
  r : (P d).Req
  (t l : ℕ)
  fee : ℕ := 1
  s : ℕ := 90
  q : ℕ := 4
  form : (P d).Form → (P d).Form := id
  ports : Ports Tm → Ports Tm := id
  wit : (P d).Wit → (P d).Wit := id
  key : ℕ → ℕ := id
def Spend.item (x : Spend d) : (P d).Mined × (ℕ → Ports Tm) := (⟨x.t, x.form (x.r.form (x.s + ·) x.l x.fee)⟩, fun g => x.ports (x.r.ports (x.s + ·) x.l g))
/-- The read of the file l at the first leaf with a gap around y, if there is one. -/
def read (d : Bool) (l : List ℕ) (y : ℕ) : Read Tm :=
  let ρ j : Read Tm := ⟨key d l (3 * j), key d l (3 * j + 1), key d l (3 * j + 2), key d l (3 * j + 3), path (P d) 1 (fun i => (P d).h (fcall d l i)) 0 1 j⟩
  ρ (((List.range 4).find? fun j => (ρ j).Gap y).getD 0)
def seat (φ : (P d).File) (p : Option ℕ) : (P d).Seat := ⟨φ.rt, φ.hv, 2 ^ φ.t - 1, p.isSome, p.elim 50 φ.Y, φ.uw (p.getD 0), path (P d) 2 φ.lf 0 4 (p.getD 0), 0⟩
/-- The witness that the request names, on the chain ch. -/
def Spend.ring (ch : List (P d).Mined) (ms : List (P d).Mint) (x : Spend d) : View.Ring (P d) := fun g =>
  let r := x.r; let g' := prev r.n g
  let w := x.wit ⟨r.kd, r.θ g, r.θ g', r.sm g, r.acc g, r.rem g, r.sm g', r.acc g', r.rem g', (r.plan g').D2, r.wg g, if g = 0 then r.cap else 0, r.lmax,
    fun j => r.ow (2 * g + j), fun j => if 2 * g + j = 0 then r.w - x.fee else r.v (2 * g + j),
    fun j => match r.ins (2 * g + j) with
      | none => ⟨false, 0, 0, 0, 0, 0, 0, 0, r.pad (x.s + ·) (2 * g + j), [], fun _ => ⟨0, 0, 0, 0, []⟩⟩
      | some o => ⟨true, o.bl, o.nk, o.rcm, o.a, o.v, o.j, 0, 0, path (P d) 0 (nleaf ch ms x.l) 0 ((P d).dT r.br + 2) x.q, fun f => read d (F (pre ch x.l) f) (o.nf f)⟩,
    seat r.file (r.seat g)⟩
  ((0, x.key w.seat.Y), w)
inductive Event | sup | dbl | dev | thf | lost
/-- A chain: its length, spends, mints, log (r or nothing), named openings and files, and the event that it shows. -/
structure Case (d : Bool) where
  event : Event
  len : ℕ
  spends : List (Spend d)
  ms : List (P d).Mint := []
  logged : Bool := false
  named : List (P d).Opening := []
  files : List (P d).File := []
def Case.view (c : Case d) : View (P d) := ⟨c.len, c.spends.map (·.item), c.ms, if c.logged then [(14, r)] else [], c.named, c.files⟩
def Case.ws (c : Case d) : List (View.Ring (P d)) := c.spends.map (·.ring c.view.ch c.ms)
/-- Theft is from the key 10, with no forged approval. -/
def Case.Shows (c : Case d) : Prop := match c.event with
  | .sup => c.view.Sup c.view.named
  | .dbl => c.view.Dbl
  | .dev => c.view.Dev
  | .thf => c.view.Thf (· = 10) ∧ ¬ c.view.Fg (· = 10) c.ws
  | .lost => ¬ c.view.Placed

/-- The policy t of N on the keys Y, and a mint of the note of 10 in block 0. The attacker holds the key 50. -/
def file (t N : ℕ) (Y : ℕ → ℕ) : (P d).File := ⟨t, N, Y, fun _ => z 1, z 2, fun _ => none⟩
def own : (P d).File := file 1 1 fun _ => 50
def victim : (P d).File := file 1 1 fun _ => 10
def shared : (P d).File := file 2 2 fun p => if p = 0 then 10 else 50
def mintTo (φ : (P d).File) : List (P d).Mint := minted 0 [((note φ).ow, (), 10)]
/-- The opening of output j of r at the value v. -/
def out (r : (P d).Req) (j v : ℕ) : (P d).Opening := ⟨(own (d := d)).kd, 3, 4, 6, (P d).al r.as 0, v, j⟩
/-- Two actions under one seat of φ: the input i, vbal taken out, w for fee and change, v paid. -/
def pay (φ : (P d).File) (i : Option (P d).Opening) (vbal : ℤ) (w v : ℕ) (θ : ℕ := 60) : (P d).Req :=
  ⟨0, 2, 1, vbal, [], [1, 2], φ.kd, φ, fun _ => θ, fun _ => 0, fun _ => 1, fun _ => 0, w, w, 99, fun j => if j = 0 then i else none,
    fun _ => (out (d := d) r 0 0).ow, fun j => if j = 1 then v else 0, fun _ => some 0⟩
/-- Take out 9 and pay a fee of 1: from the minted note, or from nothing. -/
def take (φ : (P d).File) (θ : ℕ := 60) := pay φ (some (note φ)) 9 1 0 θ
def void : (P d).Req := pay own none 9 1 0
def void10 : (P d).Req := {void with sm := fun _ => 10}
def deposit : (P d).Req := {pay own none (-11) 1 10 with rest := [7]}
def again (t l : ℕ) : Spend d := {r := take own 61, t, l, s := 70}
def at0 {α : Type} (a : α) (f : ℕ → α) (j : ℕ) : α := if j = 0 then a else f j
def twice (x y : Spend d) : Case d := ⟨.sup, y.t + 1, [x, y], mintTo own, false, [], []⟩
def empty (x : Spend d) : Case d := ⟨.sup, 6, [x], [], false, [], []⟩
def claim (x : Spend d) (o : (P d).Opening) : Case d := ⟨.sup, 6, [x], mintTo own, false, [o], []⟩
def replay (r : (P d).Req) (fee : ℕ) : Case d := ⟨.dbl, 7, [{r, t := 5, l := 5, fee}, {r, t := 6, l := 5, fee, s := 70}], [], false, [], []⟩
def alter (x : Spend d) : Case d := ⟨.dev, x.t + 1, [x], mintTo φ, true, [], []⟩
def mints (e : Event) (len : ℕ) (l : List (ℕ × ℕ × ℕ)) : Case d :=
  ⟨e, len, [], l.map fun (t, i, v) => ⟨t, i, (note (d := d) own).ow, (), v⟩, false, [{note own with j := 4}], []⟩
/-- r on the minted note of φ, with these seats. -/
def ring (φ : (P d).File) (seat : ℕ → Option ℕ) (acc : ℕ → ℕ) : (P d).Req :=
  {r with kd := φ.kd, file := φ, ins := fun i => if i = 2 then some (note φ) else none, seat, acc}
def steal (x : Spend d) : Case d := ⟨.thf, 6, [x], mintTo x.r.file, false, [note x.r.file], [x.r.file]⟩

/-- A request of the second branch. -/
def new (r : (P d).Req) : (P d).Req := {r with br := 1}

def case : (k : Rule) → Case (k != .fit)
  | .path => empty {r := take own, t := 5, l := 5}
  | .y0 => twice {r := take own, t := 5, l := 5} {again 6 5 with
      form := fun f => {f with nf0 := at0 ((P true).name (z 7)) f.nf0}, ports := fun q => {q with y0 := at0 (z 7) q.y0}}
  | .y1 => twice {again 4 2 with
      form := fun f => {f with nf1 := at0 ((P true).name (z 7)) f.nf1}, ports := fun q => {q with y1 := at0 (z 7) q.y1}} {r := take own, t := 5, l := 5}
  | .dummy => empty {r := void, t := 5, l := 5, wit := fun w => {w with ins := at0 {w.ins 0 with v := 10} w.ins}}
  | .read => twice {r := take own, t := 2, l := 2} (again 5 5)
  | .outs => let r := pay own (some (note own)) 0 1 9
      claim {r, t := 5, l := 5, form := fun f => {f with sd := {f.sd with outs := [(out r 1 100).cm]}}} (out r 1 100)
  | .chg => let o := out (take own) 0 100
      claim {r := take own, t := 5, l := 5, form := fun f => {f with cm0 := o.cm}, wit := fun w => {w with v' := at0 100 w.v'}} o
  | .fee => alter {r, t := 8, l := 6, fee := 3}
  | .vlt => empty {r := pay own none 9 1 (2 ^ 64 - 10), t := 5, l := 5}
  | .last => alter {r, t := 10, l := 10}
  | .bal | .few => empty {r := void, t := 5, l := 5}
  | .B => empty {r := void10, t := 5, l := 5, wit := fun w => {w with sm := 0}}
  | .B' => empty {r := void, t := 5, l := 5, wit := fun w => {w with sm' := 10}}
  | .po => steal {r := take victim, t := 5, l := 5, wit := fun w => {w with seat := seat own (some 0)}}
  | .pc => steal {r := take victim, t := 5, l := 5, key := fun _ => 50}
  | .shown => steal {r := {take victim with R := 0}, t := 5, l := 5}
  | .close => steal {r := {take victim with seat := fun _ => none, acc := fun _ => 0, rem := fun _ => 1}, t := 5, l := 5}
  | .seat => steal {r := take victim, t := 5, l := 5, wit := fun w => {w with seat := {w.seat with Y := 50}}}
  | .fresh => steal {r := ring shared (fun _ => some 1) fun _ => 2, t := 5, l := 5}
  | .step => steal {r := {take victim with seat := fun _ => none, acc := fun _ => 0}, t := 5, l := 5}
  | .n0 => twice {r := take own, t := 5, l := 5} {again 6 5 with form := fun f => {f with nf0 := at0 7 f.nf0}}
  | .n1 => twice {r := take own, t := 4, l := 2, form := fun f => {f with nf1 := at0 7 f.nf1}} (again 5 5)
  | .a => empty {r := void10, t := 5, l := 5, wit := fun w => {w with sm := 0}, ports := fun q => {q with B := ((void (d := true)).plan 0).B}}
  | .a' => empty {r := void, t := 5, l := 5, wit := fun w => {w with sm' := 10}, ports := fun q => {q with B' := ((void10 (d := true)).plan 0).B}}
  | .since => twice {r := take own, t := 2, l := 5} (again 5 5)
  | .till => twice {r := take own, t := 8, l := 5} (again 9 5)
  | .fee0 => replay (pay own none 0 0 0) 0
  | .vbal => empty {r := pay own none (2 ^ 64 - 1) 1 0, t := 5, l := 5}
  | .shape => let o := out (take own) 2 100
      claim {r := take own, t := 5, l := 5, form := fun f => {f with sd := {f.sd with outs := f.sd.outs ++ [o.cm]}}} o
  | .one => ⟨.dbl, 6, [{r := take own, t := 5, l := 5, form := fun f => {f with nf1 := fun _ => (note (d := true) own).nf 0}}], mintTo own, false, [note own], []⟩
  | .eras => ⟨.sup, 35, [{r := new (take own), t := 34, l := 34}], mintTo own, false, [note own], []⟩
  | .lam => alter {r, t := 8, l := 6, form := fun f => {f with parts := [1, 2, 4]}}
  | .sorted => let i := some (out deposit 1 10)
      ⟨.sup, 5, [{r := deposit, t := 0, l := 0}, {r := pay own i 9 1 0 61, t := 4, l := 4, s := 70, q := 1},
        {r := pay own i 9 1 0 62, t := 3, l := 1, s := 80, q := 1}], [], false, [], []⟩
  | .below => ⟨.sup, 1, [{r := take own, t := 5, l := 5}], mintTo own, false, [], []⟩
  | .names => twice {r := take own, t := 5, l := 5} (again 6 5)
  | .places => ⟨.dbl, 2, [], mintTo own ++ mintTo own, false, [], []⟩
  | .once => replay deposit 1
  | .funded => replay (pay own none (-1) 1 0) 1
  | .cap => alter {r, t := 8, l := 6, fee := 3, wit := fun w => {w with cap := w.cap + 2 ^ 64}}
  | .lmx => alter {r, t := 10, l := 10, wit := fun w => {w with lmax := w.lmax + 2 ^ 64}}
  | .fee1 => empty {r := pay own none 9 (2 ^ 64 - 9) 0, t := 5, l := 5, fee := 2 ^ 64 - 9}
  | .index => mints .dbl 2 [(0, 0, 10), (0, 2 ^ 64, 10)]
  | .top => mints .dbl (2 ^ 64 + 1) [(0, 0, 10), (2 ^ 64, 0, 10)]
  | .room => {mints .lost 3 ((List.range 5).map ((0, ·, 10))) with spends := [{r := deposit, t := 2, l := 2}]}
  | .format => alter {r, t := 8, l := 6, form := fun f => {f with sd := {f.sd with R := 2 + 2 ^ 16}}}
  | .widths => let up k := if k = (note (d := true) own).nf 0 then k + 2 ^ 256 else k
      twice {r := take own, t := 2, l := 2} {again 5 5 with wit := fun w => {w with ins := at0 {w.ins 0 with
        read := fun f => let ρ := (w.ins 0).read f; {ρ with k1 := up ρ.k1, k2 := up ρ.k2, k3 := up ρ.k3}} w.ins}}
  | .branch => twice {r := new (take own), t := 8, l := 8} (again 9 9)
  | .fit => ⟨.lost, 18, [{r := new deposit, t := 16, l := 16}, {r := new {deposit with rest := [8]}, t := 17, l := 17, s := 70}], [], false,
      [out (new deposit) 1 10], []⟩
  | .recent | .alive => twice {r := new (take own), t := 11, l := 11} {r := new (take own 61), t := 16, l := 16, s := 70}

/-! The events, decided. -/
instance (ch : List (P d).Mined) (ms l c β) : Decidable (Leaf ch ms l c β) := by unfold Leaf; infer_instance
instance (len) (ch : List (P d).Mined) (ms o) : Decidable (Live len ch ms o) :=
  decidable_of_iff (∃ β < len, Leaf ch ms len o.cm β ∧ ∀ f, β ≤ f → f < 2 ^ (P d).dE → o.nf f ∉ F ch f)
    ⟨fun ⟨β, _, h⟩ => ⟨β, h⟩, fun ⟨β, ⟨t, a, b, c⟩, h⟩ => ⟨β, b ▸ (show (P d).era t ≤ t by dsimp only; split_ifs <;> omega).trans_lt a, ⟨t, a, b, c⟩, h⟩⟩
/-- A test that implies the event. -/
def Case.Test (c : Case d) : Prop := let V := c.view; match c.event with
  | .sup => V.named.Nodup ∧ (∀ o ∈ V.named, Live V.len V.ch V.ms o) ∧ pool V.ch (V.ms.filter (·.t + (P d).mat < V.len)) < ((V.named.map (·.v)).sum : ℕ)
  | .dbl => (∃ o ∈ V.named, ∃ k : Fin V.ch.length, Par.Shows V.ch[k].f 0 o ∧ Par.Shows V.ch[k].f 1 o) ∨
      (∃ k k' : Fin V.ch.length, k ≠ k' ∧ (P d).tid V.ch[k].f.sd = (P d).tid V.ch[k'].f.sd) ∨ ¬ (V.ms.map (·.cm) ++ V.ch.flatMap (·.f.cms)).Nodup
  | .dev => ∃ x ∈ V.ch, ∃ z ∈ V.lg, (P d).tid x.f.sd = (P d).tid z.2.sd ∧ 
      ((x.f.sd.R ≠ z.2.R ∨ x.f.parts ≠ z.2.parts) ∨ z.2.cap < x.f.fee ∨ z.2.lmax < x.f.l ∨ x.f.cm0 ≠ z.2.out x.f.fee 0)
  | .thf => c.logged = false ∧ (∃ φ ∈ V.files, ∃ o ∈ V.named, o.kd = φ.kd ∧ (∃ x ∈ V.ch, ∃ i < 3, Par.Shows x.f i o) ∧
      ((Finset.range φ.N).filter fun p => ¬ (φ.raw p = none ∧ φ.Y p = 10)).card < φ.t) ∧
      ∀ z ∈ V.ch.zip c.ws, ∀ g < groups z.1.f.sd.n, g < z.1.f.sd.R → (z.2 g).1.2 ≠ 10
  | .lost => ∃ x ∈ V.ch, ∃ o ∈ V.named, ∃ β < 4, Leaf V.ch V.ms x.f.l o.cm β ∧
      ∀ q < 2 ^ ((P d).dT x.f.sd.br + (P d).dP), (P d).leaf o.cm β ≠ nleaf V.ch V.ms x.f.l q
theorem Case.shows (c : Case d) (h : c.Test) : c.Shows := by
  unfold Case.Test at h; unfold Case.Shows
  generalize c.event = e at h ⊢
  cases e
  · exact h
  · exact h.imp_left fun ⟨o, m, k, a, b⟩ => ⟨o, m, k, k, 0, 1, by simp, a, b⟩
  · exact let ⟨x, a, y, b, e, h⟩ := h; ⟨x, a, y, b, e, h.imp (·.imp_left fun n e => n (congrArg (·.R) e)) (·.imp_right (·.imp_right .inl))⟩
  · obtain ⟨l, ⟨φ, a, o, b, e, ⟨x, m, i, -, s⟩, n⟩, f⟩ := h
    refine ⟨⟨φ, a, o, b, e, x, m, i, s, fun S h => (Finset.card_le_card fun p q => ?_).trans_lt n⟩,
      fun ⟨u, a, g, b, d, _, _, y, e, _⟩ => f u a g b d (by rw [e]; exact y)⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (h p q).1, (h p q).2.resolve_right fun ⟨_, x, _⟩ => by simp [Case.view, l] at x⟩
  · obtain ⟨u, m, o, -, β, -, a, b⟩ := h
    intro p
    obtain ⟨zs, l, e⟩ := p u m _ β a
    have s : zs.length ≤ 8 := l ▸ Nat.add_le_add_right (dT_le _) 2
    have i := (G (d := d)).app (G.climbs 0 zs 0 ((P d).leaf o.cm β) (by omega)) (G.tree 0 (nleaf c.view.ch c.view.ms u.f.l) (0 + zs.length) 0 (by omega))
    obtain ⟨q, ⟨x, -⟩, y, -⟩ := descend (fun a m b n => in_range (i a m) (i b n)) 0 _ zs 0 _ 0 (by rw [e, l, Nat.zero_add]; rfl)
      (List.subset_append_left _ _) (List.subset_append_right _ _)
    exact b q (by simpa [l] using x) y
instance : DecidableEq (P d).Opening := fun a b => decidable_of_iff ((a.kd, a.bl, a.nk, a.rcm, a.a, a.v, a.j) = (b.kd, b.bl, b.nk, b.rcm, b.a, b.v, b.j))
  ⟨fun h => by cases a; cases b; cases h; rfl, fun h => h ▸ rfl⟩
instance (c : Case d) : Decidable c.Test := by unfold Case.Test; split <;> infer_instance
theorem Case.not_safe (c : Case d) (h : c.Shows) : ¬ c.view.Safe c.ws := fun ⟨⟨a, b, d, e⟩, f⟩ => by
  unfold Case.Shows at h
  split at h
  exacts [a _ (List.Subset.refl _) h, b h, d h, h.2 (e _ h.1), h f]
/-- No collision on the short cut; the logged request has the format. -/
def Case.Apart (c : Case d) : Prop := (∀ a ∈ c.view.short.map (P d).h, ∀ b ∈ c.view.short.map (P d).h, (P d).bits a = (P d).bits b → a = b) ∧
  ∀ z ∈ c.view.lg, G.tx z.2.sd z.2.parts
instance (c : Case d) : Decidable c.Apart := by unfold Case.Apart; infer_instance
theorem Case.accepts {k} (c : Case d) (h : c.view.Passes (R d) k G c.ws) (s : c.Apart) : c.view.Accepts (R d) k G c.ws :=
  ⟨h, fun z m => ⟨by
      simp only [Case.view] at m; split_ifs at m
      exacts [List.mem_singleton.1 m ▸ ok, nomatch m], s.2 z m⟩,
    fun _ a _ b e => in_range (G.mem_only.1 a).2 (G.mem_only.1 b).2 e, fun _ a _ b e => in_range (G.mem_only.1 a).2 (G.mem_only.1 b).2
      (s.1 _ (List.mem_map_of_mem (G.mem_only.1 a).1) _ (List.mem_map_of_mem (G.mem_only.1 b).1) e)⟩

/-- **Each rule but alive is needed for safety** (for few, see ManyActions.lean): without it, the chain case k is accepted with witnesses and no collision in range, and shows its event. -/
theorem needs (k : Rule) (h : k ≠ .alive) (h' : k ≠ .few) :
    (case k).view.Accepts (R (k != .fit)) (some k) G (case k).ws ∧ (case k).Shows ∧ ¬ (case k).view.Safe (case k).ws := by
  have : (case k).view.Passes (R (k != .fit)) (some k) G (case k).ws ∧ (case k).Apart ∧ (case k).Test := by
    cases k <;> first | exact absurd rfl h | exact absurd rfl h' | decide +kernel
  exact ⟨Case.accepts _ this.1 this.2.1, Case.shows _ this.2.2, Case.not_safe _ (Case.shows _ this.2.2)⟩
instance (c : Case d) : Decidable ((c.view.all c.ws ++ c.view.short).all fits = true) := by
  refine @decidable_of_iff' _ ?p ?h ?d
  case h => unfold View.all View.wide vcalls fileCalls; rw [fcall_eq]
  infer_instance
/-- Six chains use a number that loses its top. The others show no collision among any of their calls. -/
theorem no_collision (k : Rule) (h : k ∉ [.alive, .few, .cap, .lmx, .index, .top, .format, .widths]) : NC (P (k != .fit)) ((case k).view.all (case k).ws) ∧
    TapeTheorems.NoColl (fun c => (P (k != .fit)).bits ((P (k != .fit)).h c)) (case k).view.short := by
  have : ((case k).view.all (case k).ws ++ (case k).view.short).all fits = true ∧ (case k).Apart := by
    cases k <;> first | exact absurd (by decide) h | decide +kernel
  have i {a b} (x : a ∈ _) (y : b ∈ _) (e : hh (fold a) = hh (fold b)) : a = b :=
    (fold_fits a (List.all_eq_true.1 this.1 a x)).symm.trans ((hh_inj e).trans (fold_fits b (List.all_eq_true.1 this.1 b y)))
  exact ⟨fun _ a _ b e => i (List.mem_append_left _ a) (List.mem_append_left _ b) e, fun _ a _ b e => i (List.mem_append_right _ a)
    (List.mem_append_right _ b) (this.2.1 _ (List.mem_map_of_mem a) _ (List.mem_map_of_mem b) e)⟩
/-- **Pruning needs alive.** At height 40,000 the life grows from 4,096 to 8,000, or the depth from 25 to 26. Without alive, a form may then cite a root
that the validator has dropped, or holds at the old depth. -/
theorem needs_alive : (let R := Rules.two 40000 100 8000 25 (by decide)
      CitesBut R (some .alive) 1 33000 40000 ∧ 40000 < 33000 + R.Λ 1 ∧ ¬ R.KeepR 100 39999 33000 ∧ ¬ R.cites 1 33000 40000) ∧
    let R := Rules.two 40000 100 1000 26 (by decide)
    CitesBut R (some .alive) 1 39999 40000 ∧ 40000 < 39999 + R.Λ 1 ∧ R.dT (R.br 39999) ≠ R.dT 1 ∧ ¬ R.cites 1 39999 40000 := by
  have s : ∀ L D h u, (Rules.two 40000 100 L D h).Seam u ↔ u = 39999 := fun _ _ _ u => by
    simp only [Rules.two, Rules.Seam, Rules.tm, Ne, Prod.mk.injEq]; split_ifs <;> first | omega | contradiction | (simp; omega)
  simp only [CitesBut, Rules.cites, Rules.KeepR, s, decide_eq_true_eq]
  refine ⟨⟨⟨by decide, ?_⟩, by decide, fun h => h.elim (by decide) (by omega), fun h => absurd (h.2 _ (by decide) rfl).2 (by decide)⟩,
    ⟨by decide, ?_⟩, by decide, by decide, fun h => absurd (h.2 _ (by decide) rfl).2 (by decide)⟩ <;> (rintro _ _ rfl; decide)
/-- Control: a deposit, a spend of its output and, after the upgrade, a spend of a mint pass all the rules. -/
def honest : Case true := ⟨.sup, 17, [{r := deposit, t := 0, l := 0}, {r := pay own (some (out deposit 1 10)) 9 1 0 61, t := 4, l := 4, s := 70, q := 1},
  {r := new (take own 62), t := 16, l := 16, s := 80}], mintTo own, false, [note own], [own]⟩
theorem control : honest.view.Accepts (R true) none G honest.ws := honest.accepts (by decide +kernel) (by decide +kernel)
end BranchLedgers.Toy.Rules
#print axioms BranchLedgers.Par.accepts_none
#print axioms BranchLedgers.Par.safe_none
#print axioms BranchLedgers.Toy.Rules.needs
#print axioms BranchLedgers.Toy.Rules.needs_alive
#print axioms BranchLedgers.Toy.Rules.no_collision
#print axioms BranchLedgers.Toy.Rules.control
