import FlatLedger.CompilerBridge
import FlatLedger.SizedErrors
import FlatLedger.PrunedForms
import FlatLedger.WordLevelRows
/-! In one statement: the compiler, the six-round IOP at the chosen sizes, the word-level lemma, the ledger.
The error condition and the coding step are proved in this development. -/
open Classical TapeTheorems
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 1300
namespace FlatLedger
open Par
section pay
variable {k B K F Inst Msg Sym Chal Wit : Type} [Field k] [Field B] [Field K] [Field F] [Algebra k B] [Algebra k K] [Algebra B F]
  [Fintype K] [Fintype F] [Fintype Chal] (Q : PaymentProof.Par k B K F Inst)
/-- Parsed challenges are uniform. -/
def Unif (pc : Chal → Q.Chal) (law : ℕ → Law Chal) : Prop :=
  ∀ i E, (law i).P (fun ρ => E (pc ρ)) = (Law.uniform Q.Chal).P E
noncomputable def pay (half : Q.Half) (pm : Msg → Q.Msg) (ps : Sym → Q.Col) (pc : Chal → Q.Chal) (law : ℕ → Law Chal)
    (hl : Unif Q pc law) (out : Q.Wit → Wit) (R : Inst → Wit → Prop) (rows : ∀ X w, Q.Rel X w → R X (out w)) :
    IOP Inst Msg Sym Chal Wit := pull (Q.iop half) pm ps pc law hl (fun _ => out) R rows
theorem pay_facts (half pm ps pc law hl out R rows) :
    let I : IOP Inst Msg Sym Chal Wit := pay Q half pm ps pc law hl out R rows
    I.last = 5 ∧ I.ℓ = Q.t * Q.n ∧ I.ε = Q.ε ∧ I.R = R := ⟨rfl, rfl, rfl, rfl⟩
end pay
variable {W : Type} [AddCommGroup W] [Module Gate.F W] (P : Par W) [AddCommGroup P.K] [Module Gate.F P.K]
  (FB FK FF : Type) [Field FB] [Field FK] [Field FF] [Algebra PaymentProof.F2 FB] [Algebra PaymentProof.F2 FK] [Algebra FB FF] [Fintype FK] [Fintype FF]

/-- A finite family of types on common carriers (bytes), with the formats of h's inputs. -/
structure Build where
  (Ty Stmt Port Msg Sym Chal Nonce Salt Str Dig : Type)
  [finTy : Fintype Ty] [finChal : Fintype Chal] [inhSym : Inhabited Sym] [inhStr : Inhabited Str]
  Φ : Gate.Fmt P
  stm : Stmt → P.Stmt
  port : Port → P.Ports
  /-- ANY parameters of the IOP of these sizes -/
  iop : Ty → PaymentProof.Par PaymentProof.F2 FB FK FF (Stmt × Port)
  sized : ∀ ty, (iop ty).Sized
  K : Ty → ℕ
  small : ∀ ty, K ty < 2 ^ 12
  /-- the type that the validator computes -/
  type : P.Form → Option Ty
  classes : ∀ f ty, type f = some ty → P.cap f.sd.rest f.sd.n f.l = some (K ty) ∧ f.sd.n ≤ 16 ∧ f.l < 2 ^ 64
  pm : ∀ ty, Msg → (iop ty).Msg
  ps : ∀ ty, Sym → (iop ty).Col
  pc : ∀ ty, Chal → (iop ty).Chal
  law : Ty → ℕ → Law Chal
  uniform : ∀ ty, Unif (iop ty) (pc ty) (law ty)
  read : ∀ ty, (iop ty).Wit → Gate.Bits P
  /-- the tables of the type are the gate equations -/
  tables : ∀ ty X wt, (iop ty).Rel X wt → type (stm X.1).f = some ty →
    Gate.Rows Φ (K ty) (stm X.1) (port X.2) (read ty wt)
  h : Str → W
  enc : P.Cl → Str
  G : Fm P
  enc_inj : ∀ a b, G.In a → G.In b → enc a = enc b → a = b
  h_eq : ∀ c, G.In c → P.h c = h (enc c)
  col : Salt × Sym → Str
  col_inj : Function.Injective col
  nd : ℕ → W × W → Str
  nd_inj : ∀ i, Function.Injective (nd i)
  dig : (Port × HX W × Nonce) ⊕ (W × Msg × Nonce) → Str
  dig_inj : Function.Injective dig
  cut : W → Dig
attribute [instance] Build.finTy Build.finChal Build.inhSym Build.inhStr

namespace Build
variable {P FB FK FF} (D : Build P FB FK FF)
noncomputable def comp : Comp W where
  Ty := D.Ty
  Stmt := D.Stmt
  Port := D.Port
  Msg := D.Msg
  Sym := D.Sym
  Chal := D.Chal
  Wit := Gate.Bits P
  Nonce := D.Nonce
  Salt := D.Salt
  Str := D.Str
  Dig := D.Dig
  iop ty := pay (D.iop ty) (D.sized ty).half (D.pm ty) (D.ps ty) (D.pc ty) (D.law ty) (D.uniform ty) (D.read ty)
    (fun X b => D.type (D.stm X.1).f = some ty → Gate.Rows D.Φ (D.K ty) (D.stm X.1) (D.port X.2) b) (D.tables ty)
  h := D.h
  col := D.col
  col_inj := D.col_inj
  nd := D.nd
  nd_inj := D.nd_inj
  lo := 9
  hi := 7
  dig := D.dig
  dig_inj := D.dig_inj
  cut _ _ := D.cut
  b _ i := if i = 0 then 19 else if i = 5 then 20 else 18
noncomputable abbrev sys : Sys := D.comp.sys

/-- The main line: as Play, but chain and statements are those of the pruned validator on any moves, and each record has the type that the validator computes. -/
structure Line (t : Tree D.sys.Query D.sys.Ans) where
  fresh : ∀ H, ((t.qlog H).map Prod.fst).Nodup
  (Acc Reader Clash : t.Run → Prop)
  view : t.Run → View P
  claims : t.Run → List P.Opening
  claims_named : ∀ H, claims H ⊆ (view H).named
  Rev : t.Run → ℕ → Prop
  job : t.Run → Job P
  proofs : t.Run → List D.sys.Proof
  δ : ℕ
  ops : t.Run → List (Op P)
  pruned : ∀ H, Acc H → (view H).len = (trail δ (ops H)).1.len ∧ (view H).ch = (trail δ (ops H)).2.map (·.1)
  tr : ∀ H, Acc H → Tr (view H).ch
  approved : ∀ H, ∀ z ∈ (view H).lg, z.2.Ok
  ranged : ∀ H, Acc H → (view H).Rng D.G
  read : ∀ H, Acc H → Reader H ∧ ¬ Clash H → List.Forall₂ (fun x π =>
    ((x.1, D.stm π.x) ∈ (trail δ (ops H)).2 ∧ D.port π.y = x.2 ∧ π.trace ⊆ t.qlog H ∧ π.β = none ∧ π.Check ∧ Tie x.1.f x.2) ∧
    D.type x.1.f = some π.id) (view H).items (proofs H)

theorem pub {ch : List P.Mined} {x : P.Mined} (ok : x.Ok) {ty} (c : D.type x.f = some ty) :
    Gate.Pub (D.K ty) (stmt ch x.f) := by
  obtain ⟨k, e, le⟩ := ok.ty
  obtain ⟨c, a, b⟩ := D.classes _ _ c
  obtain rfl := Option.some.inj (c.symm.trans e)
  have s := D.small ty
  have sh := ok.shape
  exact ⟨by show 0 < x.f.sd.n; omega, a, by simp [stmt], le, by omega, le.trans_lt s, b, ok.fee1, ok.vbal⟩

variable {D} {t : Tree D.sys.Query D.sys.Ans}
theorem Line.native (L : D.Line t) (H) (a : L.Acc H) : Valid (L.view H).len (L.view H).ch := by
  rw [(L.pruned H a).1, (L.pruned H a).2]; exact (trail_ok _ _).1
theorem Line.derived (L : D.Line t) {H} (a : L.Acc H) {x s} (h : (x, s) ∈ (trail L.δ (L.ops H)).2) :
    s = stmt (L.view H).ch x.f := by rw [(L.pruned H a).2]; exact (trail_ok _ _).2 _ h
noncomputable def Line.play (L : D.Line t) : Play D.sys P t where
  Str := D.Str
  h := D.h
  enc := D.enc
  G := D.G
  enc_inj := D.enc_inj
  h_eq := D.h_eq
  emb x := (D.comp.real x.1, D.comp.real x.2)
  emb_ok := D.comp.emb_ok
  stm := D.stm
  port := D.port
  wit := Gate.Bits.wit
  nolab _ := rfl
  fresh := L.fresh
  Acc := L.Acc
  Reader := L.Reader
  Clash := L.Clash
  view := L.view
  claims := L.claims
  claims_named := L.claims_named
  Rev := L.Rev
  job := L.job
  proofs := L.proofs
  rows H a r π hπ w hw := by
    obtain ⟨x, hx, z, c⟩ := forall₂_right (L.read H a r) π hπ
    have e := L.derived a z.1
    exact Gate.rows_sound (e ▸ D.pub ((L.native H a).each _ (List.mem_map_of_mem hx)) c) (hw (by rw [e]; exact c))
  native := L.native
  tr := L.tr
  approved := L.approved
  ranged := L.ranged
  read H a r := (L.read H a r).imp fun _ _ h => ⟨L.derived a h.1.1, h.1.2⟩

/-- What is assumed at Q <= T <= 2^113: the reader's error, the clash bound, work factors 2^((n-1)/2) on 416, 456, 254 bits. -/
structure Line.At (L : D.Line t) (Q : ℕ) (T : ℝ) : Prop where
  QT : Q ≤ T
  T4 : 4 ≤ T
  T113 : T ≤ 2 ^ 113
  types : Fintype.card D.Ty ≤ 2 ^ 10
  queries : ∀ H, t.nq H ≤ Q
  reader : L.play.game.line.law.P (fun H => L.Acc H ∧ ¬ L.Reader H) ≤ T / 2 ^ 116 + 2 * (T + 1) ^ 2 / 2 ^ 256
  clash : L.play.game.line.law.P L.Clash ≤ 2 * T ^ 2 / 2 ^ 256
  digest : ∀ ty, ∀ i ≤ 5, L.play.game.line.PP.real (L.play.game.line.Ev (D.comp.FColl L.play.game.line ty i)) ≤
    T * (L.play.game.line.MeanU fun H tp => L.play.game.line.FRuns ty i H tp).toReal / (√2 * 2 ^ 207)
  wide : L.play.game.line.PP.real (L.play.game.line.Ev fun H tp => L.play.brk.Solved (L.play.game.line.ExtBrk L.play.brk H tp)) ≤
    T * (L.play.game.line.MeanU L.play.game.line.ExtBrkTime).toReal / (√2 * 2 ^ 227)
  short : L.play.game.line.law.P L.play.ShortCol ≤ T / (√2 * 2 ^ 126)
/-- A bound on eps_0 at T = x 2^112. -/
noncomputable def mx (x : ℝ) : ℝ := max (0.1251 + 0.188 * x) (max (0.0001 + 0.3537 * x) (0.2775 + 0.0885 * x))
noncomputable def bound (T : ℝ) : ℝ := T / 2 ^ 112 * (0.0626 + mx (T / 2 ^ 112))
theorem bound_mono {T T' : ℝ} (h0 : 0 ≤ T) (h : T ≤ T') : bound T ≤ bound T' := by
  have : 0 ≤ T' := h0.trans h
  unfold bound mx; gcongr
theorem numbers {T : ℝ} (h0 : 0 ≤ T) : (T ≤ 2 ^ 112 → bound T ≤ 0.43) ∧ (T ^ 10 ≤ 2 ^ 1121 → bound T ≤ 1 / 2) ∧
    (T ^ 2 ≤ 2 ^ 187 → bound T ≤ 1 / 2 ^ 20) := by
  refine ⟨fun h => (bound_mono h0 h).trans ?_, fun h => (bound_mono h0 (T' := 1.072 * 2 ^ 112)
    (le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity) (h.trans (by norm_num)))).trans ?_,
    fun h => (bound_mono h0 (T' := 1.4143 * 2 ^ 93)
    (le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) (h.trans (by norm_num)))).trans ?_⟩ <;>
  norm_num [bound, mx]

theorem root2 {a c : ℝ} (a0 : 0 ≤ a) (c0 : 0 < c) : a / (√2 * c) ≤ a / (1.414 * c) :=
  div_le_div_of_nonneg_left a0 (by positivity) (mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le (by norm_num)) c0.le)
theorem Line.At.premises {L : D.Line t} {Q T} (h : L.At Q T) :
    L.play.Premises Q (T / 2 ^ 116 + 2 * (T + 1) ^ 2 / 2 ^ 256) T (√2 * 2 ^ 227) (mx (T / 2 ^ 112) / 2 ^ 112)
      (√2 * 2 ^ 126) (fun _ _ => √2 * 2 ^ 207) ∧
    Play.epsC D.sys Q (T / 2 ^ 116 + 2 * (T + 1) ^ 2 / 2 ^ 256) T (√2 * 2 ^ 227) (mx (T / 2 ^ 112) / 2 ^ 112)
      (fun _ _ => √2 * 2 ^ 207) + T / (√2 * 2 ^ 126) ≤ bound T := by
  have t4 := h.T4
  have t0 : 0 ≤ T := by linarith
  have o1 := root2 (a := T) (c := 2 ^ 207) t0 (by positivity)
  have o2 := mul_le_mul_of_nonneg_right (root2 (a := 65537) (c := 2 ^ 227) (by positivity) (by positivity)) t0
  have o3 := root2 (a := 2 * T) (c := 2 ^ 227) (by positivity) (by positivity)
  have o4 := root2 (a := T) (c := 2 ^ 126) t0 (by positivity)
  have m1 : _ ≤ mx (T / 2 ^ 112) := le_max_left _ _
  have m2 : _ ≤ mx (T / 2 ^ 112) := (le_max_left _ _).trans (le_max_right _ _)
  have m3 : _ ≤ mx (T / 2 ^ 112) := (le_max_right _ _).trans (le_max_right _ _)
  have m0 : 0 ≤ mx (T / 2 ^ 112) := le_trans (by positivity) m1
  refine ⟨⟨h.queries, h.QT, t4, Fintype.card_fin _, fun _ _ => rfl, h.reader, h.clash, by positivity,
    fun ty i hi => ?_, fun _ _ => by positivity, by positivity,
    fun ty i hi => (D.comp.fwin_eq _ ty i hi).symm ▸ h.digest ty i hi, h.wide, h.short⟩, ?_⟩
  · obtain ⟨e0, e1, e2, e3, e4, e5⟩ := (D.sized ty).errors
    change i ≤ 5 at hi
    change 1 / 2 ^ (if i = 0 then 19 else if i = 5 then 20 else 18) * ((D.iop ty).ε i + T / (√2 * 2 ^ 207) +
      (if i = 0 then ((((D.iop ty).t * (D.iop ty).n : ℕ) : ℝ) + 1) / (√2 * 2 ^ 227) else 0) * T) ≤ _
    rw [(D.sized ty).t, (D.sized ty).n, show (((128 * 512 : ℕ) : ℝ) + 1) = 65537 by norm_num]
    generalize T / (√2 * 2 ^ 207) = u at *
    generalize 65537 / (√2 * 2 ^ 227) = v at *
    generalize mx _ = m at *
    clear o3 o4
    interval_cases i <;> norm_num at * <;> linarith
  · have k : D.sys.sumKinds (fun _ _ => T / (√2 * 2 ^ 207)) = ∑ _ : D.Ty, ∑ _ ∈ Finset.range 6, T / (√2 * 2 ^ 207) := rfl
    have c : (Fintype.card D.Ty : ℝ) ≤ 2 ^ 10 := by exact_mod_cast h.types
    have p : (0 : ℝ) ≤ T / (√2 * 2 ^ 207) := by positivity
    have q := mul_le_mul_of_nonneg_right h.QT m0
    have s := mul_le_mul_of_nonneg_left h.T113 t0
    rw [Play.epsC, k, Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul, bound]
    generalize T / (√2 * 2 ^ 207) = u at *
    generalize 2 * T / (√2 * 2 ^ 227) = v at *
    generalize T / (√2 * 2 ^ 126) = y at *
    generalize mx _ = m at *
    have := mul_le_mul_of_nonneg_right c (mul_nonneg (Nat.cast_nonneg 6) p)
    clear o2 m1 m2 m3 k
    norm_num at *; linarith

/-- The witness of the honest release gives bits that meet the equations. -/
theorem honest_rows {ch : List P.Mined} {x : P.Mined} (ok : x.Ok) {ty} (c : D.type x.f = some ty)
    {q w} (h : Rel (stmt ch x.f) q w) (f : w.Rng x.f) : ∃ b, Gate.Rows D.Φ (D.K ty) (stmt ch x.f) q b :=
  Gate.rows_complete (D.pub ok c) h f
end Build
end FlatLedger
