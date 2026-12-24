import Ledger.Toy
import Premises.FoundShownPlace
import Premises.Coins
import Premises.Ids
import Wallet.OnceOnWitnesses
import Wallet.SweepPassesTests
/-! Non-idle instances on a COMPRESSING h (61 bits): once, sweep, TxidRuns.once. -/
open TapeTheorems
set_option linter.deprecated false
set_option maxRecDepth 100000
namespace WitnessLedger.MetInstances
open Par Toy Toy.Tm
abbrev Q : Par Tm := {P with h := fun x => z (num (hh x)), E := 8, dE := 1, E_pos := by decide, lag := by decide, fitT := by decide, X_ge := by decide}
theorem squeezes : ¬ Function.Injective Q.h := fun h => absurd (h (a₁ := .pp 0) (a₂ := .pp 2305843009213693951) (by decide +kernel)) (by simp)
def force (n : ℕ) (k : ℕ → Bool) : Bool := match n with | 0 => k 0 | m + 1 => k (m + 1)
theorem force_eq (n k) : force n k = k n := by cases n <;> rfl
def norm : Tm → (Tm → Bool) → Bool
  | z n, k => force n fun m => k (z m)
  | c a b, k => norm a fun a' => norm b fun b' => k (c a' b')
theorem norm_eq : ∀ a k, norm a k = k a
  | z _, _ => force_eq _ _
  | c a b, k => by rw [norm, norm_eq a, norm_eq b]
def tb : Tm → Tm → Bool
  | z n, z m => Nat.beq n m
  | c a b, c a' b' => tb a a' && tb b b'
  | _, _ => false
theorem tb_eq : ∀ a b, tb a b = true → a = b
  | z _, z _, h => congrArg z (Nat.eq_of_beq_eq_true h)
  | c a b, c a' b', h => by rw [tb, Bool.and_eq_true] at h; rw [tb_eq a a' h.1, tb_eq b b' h.2]
  | z _, c _ _, h | c _ _, z _, h => nomatch h
def free (g : Tm → ℕ) : List Tm → List (ℕ × Tm) → Bool
  | [], _ => true
  | a :: l, s => norm a fun a => force (g a) fun x => s.all (fun p => !Nat.beq p.1 x || tb p.2 a) && free g l ((x, a) :: s)
theorem free_spec {g} : ∀ l s, free g l s = true → (∀ a ∈ l, ∀ p ∈ s, p.1 = g a → p.2 = a) ∧ ∀ a ∈ l, ∀ b ∈ l, g a = g b → a = b
  | [], _, _ => by simp
  | a :: l, s, h => by
    rw [free, norm_eq, force_eq, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨u, v⟩ := free_spec l _ h.2
    have w := fun b m => u b m _ (.head _)
    exact ⟨List.forall_mem_cons.mpr ⟨fun p m e => tb_eq _ _ (by simpa [e] using h.1 p m), fun b m p n => u b m p (.tail _ n)⟩,
      List.forall_mem_cons.mpr ⟨List.forall_mem_cons.mpr ⟨fun _ => rfl, w⟩, fun b m => List.forall_mem_cons.mpr ⟨fun e => (w b m e.symm).symm, v b m⟩⟩⟩
theorem free_ok {α : Type} {g l} {k : Q.Cl → α} (e : ∀ a b, k a = k b → g (hh a) = g (hh b)) (h : free g (List.map hh l) [] = true) : NoColl k l :=
  fun a ha b hb x => hh_inj ((free_spec _ _ h).2 _ (List.mem_map_of_mem ha) _ (List.mem_map_of_mem hb) (e a b x))
instance (a b : Slot) : Decidable (Q.Passes a b) := by unfold Passes; infer_instance
instance (a b c d p) : Decidable (Step a b c d p) := by cases p <;> unfold Step <;> infer_instance
def A : Wal Q where
  Vr := ℕ; Pr := Unit; Lb := Unit; Ek := Unit; Dk := Unit; Ct := Unit; Ss := Unit; Txt := Unit
  A1 := ℕ × Unit; A2 := Unit; Iv := Unit; Sr := Bool; A3 := ℕ; Ok := ℕ; Eta := ℕ
  adr _ v _ := (v, v + 1, v + 2, 0)
  key _ _ _ := ((), ())
  dec _ _ _ := ()
  ss _ _ s _ _ _ _ := s
  ch s a m j := (s + a + m + j) % 1000
  m1 _ _ _ x := x
  m2 _ _ _ _ _ x := x
  i1 _ _ _ _ := rfl
  i2 _ _ _ _ _ _ := rfl
  vt := id; tv := id; lz := id; zl := some
  tv_vt _ _ := rfl
  zl_lz _ := rfl
  enc _ x := x.1.1
  cut _ e := some ((e, ()), (), ())
  cut_enc _ _ := rfl
  layout _ _ _ _ _ a b := congrArg (·.1) (Option.some.inj (a.symm.trans b))
  chg _ v _ := (v + 3, v + 4)
  ok _ v := v + 5
  eta _ w s := 2 * w + s.toNat
  ch0 a b := (a + b) % 1000
  m3 _ _ _ := not
  m4 o _ _ x := o ^^^ x
  i3 _ _ _ := Bool.not_not
  i4 _ _ _ _ := Nat.xor_xor_cancel_left ..
  wz := id; zw := some
  zw_wz _ _ := rfl
  enc0 _ x := 2 * x.2.1 + x.1.toNat
  cut0 _ e := some (e % 2 = 1, e / 2, ())
  cut_enc0 := by rintro _ ⟨_ | _, w, _⟩ <;> (simp; try omega)
  hdl _ v _ := (v, v, v)
def ψ : Q.File := ⟨1, 1, fun _ => 14, fun _ => z 1, z 2, fun _ => none⟩
def kd : Tm := z 438170136949259923
theorem kd_eq : kd = ψ.kd := by decide +kernel
def note (i : ℕ) : Q.Opening := ⟨kd, 3, 4, 5 + i, 2004407101716933226, 10, i⟩
def ms : List Q.Mint := minted 0 [((note 0).ow, (), 10), ((note 1).ow, (), 10)]
/-- Note i pays 3 away and keeps 7 less the fee. -/
def rq (i lmax : ℕ) : Q.Req := ⟨0, 2, 1, 0, [], [2 * (12 ^^^ 7), 9], kd, ψ, (60 + i + ·), 0, 1, 0, 7, 2, lmax,
  fun j => if j = 0 then some (note i) else none, fun j => if j = 0 then z 511751981611199756 else z (2 - j), fun j => if j = 1 then 3 else 0,
  fun g => if g = 0 then some 0 else none⟩
def fm (i l : ℕ) : Q.Mined := ⟨l, (rq i l).form (90 + 2 * i + ·) l 1⟩
def en (i l : ℕ) : En Q := ⟨fm i l, (rq i l).ports (90 + 2 * i + ·) l, fun _ => ((8, 14), ⟨kd, 60 + i, 60 + i, 0, 1, 0, 0, 1, 0, ((rq i l).plan 0).D2, 7, 2, l,
  (rq i l).ow, fun j => if j = 0 then 6 else 3, fun j => if j = 0 then ⟨true, 3, 4, 5 + i, (note i).a, 10, i, 0, 0,
    path Q 0 (nleaf [fm 0 2, fm 1 5] ms l) 0 6 (4 + i), fun _ => ⟨0, 0, 0, 0, []⟩⟩ else ⟨false, 0, 0, 0, 0, 0, 0, 0, 91 + 2 * i, [], fun _ => ⟨0, 0, 0, 0, []⟩⟩,
  ⟨z 721360794096213830, z 2, 1, true, 14, z 1, path Q 2 ψ.lf 0 4 0, 8⟩⟩)⟩
def es : List (En Q) := [en 0 2, en 1 5]
def lg : Log Q := [(14, rq 0 2), (14, rq 1 5)]
def C : List Q.Cl := (es.flatMap fun e => (e.w 0).calls e.x.f 0 ++ vcalls (chain es) ms e.x.f) ++ (ms.map (·.call) ++ (ψ.calls ++ lg.flatMap (·.2.wide)))
def C1 : List Q.Cl := (es.flatMap fun e => tieCalls e.x.f e.q) ++ (ms.map (·.alc) ++ lg.flatMap (·.2.short))
theorem okq (i l) (h : i < 2 ∧ l < 9) : (rq i l).Ok := by
  refine ⟨le_rfl, by simp [rq], by simp [rq], by simp [rq], h.2.trans (by decide), by simp [rq], fun j o e => ?_, fun j => ?_, ⟨rfl, rfl⟩,
    fun g hg => ?_, fun _ _ => by simp [rq]⟩
  · simp only [rq] at e; split_ifs at e with x; cases e
    exact ⟨x ▸ two_pos, rfl, by simp [note], h.1.trans (by decide)⟩
  · simp only [rq]; split_ifs <;> decide
  · obtain rfl : g = 0 := by simpa [rq, groups] using hg
    simp [rq, Req.vin, Req.wg, note]
theorem nc : NC Q C := free_ok (g := num) (fun _ _ e => z.inj e) (by decide +kernel)
theorem s1 : NoColl (fun c => Q.bits (Q.h c)) C1 := free_ok (g := fun t => Q.bits (z (num t))) (fun _ _ e => e) (by decide +kernel)
theorem valid : Valid 6 (chain es) ms := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem rel : ∀ e ∈ es, Rel (stmt (chain es) ms e.x.f) 0 (e.q 0) (e.r 0).1 (e.w 0) := by
  simp only [es, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  constructor <;> constructor <;> first | decide +kernel | exact fun _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
theorem g0 {e} (h : e ∈ es) {g} (l : g < groups e.n) : g = 0 := by
  have : ∀ e ∈ es, groups e.n = 1 := by decide +kernel
  have := this e h
  omega
theorem ctx : Ctx 6 es ms C C1 := ⟨valid, ⟨by decide +kernel, by decide +kernel⟩, fun e h _ l => g0 h l ▸ rel e h,
  List.forall_mem_cons.mpr ⟨fun _ => tie_holds (okq 0 2 (by decide)) _ _ _, List.forall_mem_singleton.mpr fun _ => tie_holds (okq 1 5 (by decide)) _ _ _⟩, nc, s1,
  fun e h _ l _ c => List.mem_append_left _ (List.mem_flatMap.mpr ⟨e, h, List.mem_append_left _ (g0 h l ▸ c)⟩),
  fun e h _ c => List.mem_append_left _ (List.mem_flatMap.mpr ⟨e, h, List.mem_append_right _ c⟩),
  fun e h _ c => List.mem_append_left _ (List.mem_flatMap.mpr ⟨e, h, c⟩),
  fun _ h => ⟨List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem h)), List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem h))⟩⟩
theorem logged : ∀ y ∈ lg, y.2.wide ⊆ C ∧ y.2.short ⊆ C1 := fun y h => ⟨fun _ c => List.mem_append_right _ (List.mem_append_right _
  (List.mem_append_right _ (List.mem_flatMap.mpr ⟨y, h, c⟩))), fun _ c => List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨y, h, c⟩))⟩
theorem apart : (rq 0 2).as ≠ (rq 1 5).as := by decide +kernel
theorem few (S : Finset ℕ) (h : ∀ q ∈ S, q < ψ.N ∧ ¬ (ψ.raw q = none ∧ ψ.Y q = 14)) : S.card < ψ.t := by
  rw [Finset.eq_empty_of_forall_notMem fun q m => (h q m).2 ⟨rfl, rfl⟩]; decide
/-- The account and text that the wallet scans, and the one release of q. -/
def scans : A.Pr → Tm → A.Vr → Prop := fun _ k vr => k = kd ∧ vr = (7 : ℕ)
def relq : ℕ → Tm → Prop := fun l rt => l = 5 ∧ rt = root (chain es) ms 5
theorem tree5 : tree (chain es) ms 5 ⊆ C := fun _ c => ctx.vsub (en 1 5) (by simp [es]) (List.mem_append_left _ c)
theorem nofg : NoFg es (· = 14) lg := List.forall_mem_cons.mpr ⟨fun _ _ _ _ _ e _ => ⟨_, e ▸ .head _, rfl⟩,
  List.forall_mem_singleton.mpr fun _ _ _ _ _ e _ => ⟨_, e ▸ .tail _ (.head _), rfl⟩⟩
theorem guarded : Guarded (rq 0 2) (· = 14) lg C C1 := ⟨kd_eq, fun _ c => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ c)),
  few, logged, List.forall_mem_cons.mpr ⟨fun _ _ => rfl, List.forall_mem_singleton.mpr fun _ e => absurd e.symm apart⟩⟩
theorem only_q : Only es ms (rq 1 5) relq :=
  List.forall_mem_cons.mpr ⟨fun e => absurd e apart, List.forall_mem_singleton.mpr fun _ => ⟨rfl, rfl, rfl⟩⟩
/-- Every hypothesis of once: h* = 1, near 1, life 3, and two different plans, p mined at 2 and q at 5. -/
theorem once_met : OnceHyp 6 6 es es ms ms C C1 A 1 1 5 scans (Rows A scans es 5) (rq 1 5) relq (rq 0 2) () kd (7 : ℕ) () true (en 1 5) (en 0 2) ∧
    1 + 1 + Q.Λ ≤ 5 ∧ (rq 0 2).as ≠ (rq 1 5).as ∧ (en 0 2).x.t = 2 ∧ (en 1 5).x.t = 5 :=
  ⟨⟨ctx, ctx, rows_rows _ _ _ _, tree5, only_q, by rintro _ _ ⟨rfl, rfl⟩; exact ⟨le_rfl, chain es, ms, rfl, rfl, tree5, tree5⟩, okq 0 2 (by decide),
    (logged _ (.head _)).1, (logged _ (.head _)).2, ⟨rfl, by decide +kernel⟩, ⟨rfl, rfl⟩, .near (· = 14) lg guarded nofg nofg le_rfl,
    .tail _ (.head _), rfl, .head _, rfl⟩, le_rfl, apart, rfl, rfl⟩
/-- The row is there: the trial passes on p's change. -/
theorem row_met : ∃ o, A.Pass0 () kd (7 : ℕ) (en 0 2).x.f o () 7 true := credited A ctx (okq 0 2 (by decide)) (logged _ (.head _)).1
  (logged _ (.head _)).2 (par := ()) (kd := kd) (vr := (7 : ℕ)) (iv := ()) (sr := true) ⟨rfl, by decide +kernel⟩ (.head _) rfl
def B : Br Q := ⟨0, 2, 1, fun _ _ _ => 1, (· = []), fun _ => True, fun _ => by simp, fun _ => one_pos, fun _ _ _ => one_pos, fun _ _ _ => le_rfl,
  fun _ h => h, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
def V0 : View Q := ⟨2, [], ms, [], [note 0, note 1], [ψ]⟩
theorem born0 : ∀ o ∈ [note 0, note 1], o.cm ∈ born ([] : List Q.Mined) ms 1 := by decide +kernel
/-- Every hypothesis of sweep: two mints, one seat. -/
theorem sweep_met : SweepHyp B V0 (· = 14) (fun _ => True) (fun _ => True) (rq 0 2) [note 0, note 1] [0] 2 1 C :=
  ⟨⟨⟨.nil, by simp [V0, View.ch], by simp [V0, View.ch], .nil, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨.nil, by simp [V0, View.ch]⟩, by simp [V0], by simp [V0]⟩, by simp [View.Dev, V0, View.ch],
    ⟨fun _ => id, .head _⟩, fun o m => ⟨by revert o; simp [note, rq, kd_eq], by revert o; simp [note, Opening.Rng], trivial,
      ⟨0, ⟨1, by decide, rfl, born0 o m⟩, by simp [V0, View.ch, F, slots]⟩, 0, 1, by decide, rfl, born0 o m⟩, by simp [note],
    nc, List.forall_mem_cons.mpr ⟨ctx.opSub (.head _) (i := 0) two_pos, List.forall_mem_singleton.mpr (ctx.opSub (.tail _ (.head _)) (i := 0) two_pos)⟩,
    by decide, by decide, few, by decide, by decide, by decide, by decide, rfl, ⟨trivial, rfl⟩, rfl, by decide, by decide, ⟨rfl, trivial⟩,
    ⟨2, rfl, by decide⟩, by decide +kernel, by decide⟩
/-- TxidRuns.once: a coinbase, then its spend. -/
theorem ids_met : ∃ l U, TxidRuns.Run (D := ℕ) l U ∧ l.flatMap (·.ins) ≠ [] ∧ (∀ x ∈ l, 0 < x.h) ∧
    ∀ x ∈ l, ∀ y ∈ l, x.ins ≠ [] → y.ins ≠ [] → x.txid = y.txid → x.ins = y.ins :=
  ⟨_, _, .cons ⟨2, 8, [(7, 0, 1)], 1⟩ (.cons ⟨1, 7, [], 1⟩ .nil .nil nofun nofun) (by decide) (by decide) (by decide), by decide, by decide, by decide⟩
end WitnessLedger.MetInstances
#print axioms WitnessLedger.MetInstances.squeezes
#print axioms WitnessLedger.MetInstances.ctx
#print axioms WitnessLedger.MetInstances.once_met
#print axioms WitnessLedger.MetInstances.row_met
#print axioms WitnessLedger.MetInstances.sweep_met
#print axioms WitnessLedger.MetInstances.ids_met
