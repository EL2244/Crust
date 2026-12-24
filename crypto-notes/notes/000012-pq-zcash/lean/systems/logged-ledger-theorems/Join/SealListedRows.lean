import Join.SealGame
import Seal.BuiltTowers
/-! The seal at the listed entries is a Seals: labels are no part of the verifier, the first tree names ONE table. -/
open Finset Module Classical
open scoped NNReal
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine WitnessLedger Seal BlockRowFolds
section
variable {Pos Col Str A O O' : Type}
/-- The same rounds under any labels. -/
inductive Like : PolyMultLevels.Iop Pos Col O → PolyMultLevels.Iop Pos Col O → Prop
  | done (o) : Like (.done o) (.done o)
  | send {M k k'} : (∀ m, Like (k m) (k' m)) → Like (.send M k) (.send M k')
  | coin {ε ε' C} [Fintype C] {k k'} : (∀ c, Like (k c) (k' c)) → Like (.coin ε C k) (.coin ε' C k')
  | commit {k k'} : Like k k' → Like (.commit k) (.commit k')
  | read {j x k k'} : (∀ c, Like (k c) (k' c)) → Like (.read j x k) (.read j x k')
theorem Like.refl (p : PolyMultLevels.Iop Pos Col O) : Like p p := by induction p <;> constructor <;> assumption
theorem Like.bind {p p' : PolyMultLevels.Iop Pos Col O} {f f' : O → PolyMultLevels.Iop Pos Col O'} (h : Like p p') (k : ∀ o, Like (f o) (f' o)) :
    Like (p.bind f) (p'.bind f') := by
  induction h with
  | done o => exact k o
  | _ => constructor; assumption
theorem lift_bind (p : PolyMultLevels.Proto O) (f : O → PolyMultLevels.Proto O') :
    (PolyMultLevels.Iop.lift (p.bind f) : PolyMultLevels.Iop Pos Col O') = (PolyMultLevels.Iop.lift p).bind fun o => .lift (f o) := by
  induction p with
  | done => rfl
  | send _ _ ih => exact congrArg _ (funext ih)
  | coin _ _ _ ih => exact congrArg _ (funext ih)
def IAll (G : O → Prop) : PolyMultLevels.Iop Pos Col O → Prop
  | .done o => G o
  | .send _ k => ∀ m, IAll G (k m)
  | @PolyMultLevels.Iop.coin _ _ _ _ _ _ k => ∀ c, IAll G (k c)
  | .commit k => IAll G k
  | .read _ _ k => ∀ c, IAll G (k c)
theorem IAll.bind {G G'} {f : O → PolyMultLevels.Iop Pos Col O'} (k : ∀ o, G o → IAll G' (f o)) (p : PolyMultLevels.Iop Pos Col O) : IAll G p → IAll G' (p.bind f) := by
  induction p with
  | done o => exact k o
  | commit _ ih => exact ih
  | _ => rename_i ih; exact fun h m => ih m (h m)
theorem iall {G} {p : PolyMultLevels.Iop Pos Col O} {f : O → PolyMultLevels.Iop Pos Col O'} (k : ∀ o, IAll G (f o)) : IAll G (p.bind f) :=
  IAll.bind (G := fun _ => True) (fun o _ => k o) p (by induction p <;> trivial)
variable [Fintype A] [Inhabited Col] (ν : Law A)
/-- An answer gives each coin of a round with b ground bits with chance at most 2^-b / (number of coins). -/
def Grinds : (π : PolyMultLevels.Iop Pos Col O) → π.Format Str A → List ℕ → Prop
  | .done _, _, _ => True
  | .send _ k, f, bs => ∀ m, Grinds (k m) (f.2 m) bs
  | @PolyMultLevels.Iop.coin _ _ _ _ C _ k, f, bs => ∀ c, ν.P (f.1 · = some c) ≤ 1 / 2 ^ bs.headD 0 / Fintype.card C ∧ Grinds (k c) (f.2 c) bs.tail
  | .commit k, f, bs => Grinds k f bs
  | .read _ _ k, f, bs => ∀ c, Grinds (k c) (f c) bs
variable {ν}
theorem Like.safe {lam G good good'} (k : ∀ o, G o.1 → good o → good' o) {p p' : PolyMultLevels.Iop Pos Col O} (h : Like p p') :
    ∀ (f : p'.Format Str A) bs Us, IGr lam p bs → Grinds ν p' f bs → IAll G p → (p.toProto Us).RBR good →
    Safe ν (1 / 2 ^ lam) good' p' f Us := by
  induction h with
  | done o => exact fun _ _ _ _ _ => k (o, _)
  | send _ ih => exact fun _ _ _ a b c d m => ih m _ _ _ (a m) (b m) (c m) (d m)
  | commit _ ih => exact fun _ _ _ a b c d U => ih _ _ _ a b c (d U)
  | read _ ih => exact fun _ _ _ a b c d => ih _ _ _ _ (a _) (b _) (c _) d
  | @coin ε _ C =>
    rename_i ih
    rintro f _ Us ⟨b, bs, rfl, le, a⟩ g c ⟨bad, d, e⟩
    refine (ν.P_mono fun _ ⟨x, y, z⟩ => ⟨x, mem_filter.2 ⟨mem_univ _, by_contra fun n => z (ih x _ _ _ (a x) (g x).2 (c x) (e x n))⟩, y⟩).trans
      ((ν.P_exists {x | bad x} _).trans ((sum_le_card_nsmul _ _ _ fun x _ => (g x).1).trans ?_))
    rw [nsmul_eq_mul, mul_div_left_comm]
    exact (mul_le_mul_of_nonneg_left (d.trans (NNReal.coe_le_coe.2 le)) (by positivity)).trans_eq (by simp; field_simp)
end
variable {B K K' St J Pos Col : Type} [Field B] [Fintype B] [Field K] [Fintype K] [Algebra B K] [Inhabited Col]
theorem like_run (l : Lvl B K) {τ} (a b c a' b' c' : ℝ≥0) : ∀ {h} (z : l.c.Pts τ (h + 1)) v s w cl,
    Like (Pos := Pos) (Col := Col) (.lift (l.run a b c z v s w cl)) (.lift (l.run a' b' c' z v s w cl))
  | 0, _, _, _, _, _ => .send fun _ => .coin fun _ => .send fun _ => .coin fun _ => by
    simp only [lift_bind]
    exact ((Like.refl _).bind fun _ => .send fun _ => .coin fun _ => .refl _).bind fun _ => .refl _
  | _ + 1, _, _, _, _, _ => .send fun _ => .coin fun _ => .send fun _ => by
    simp only [lift_bind]
    exact (like_run l a b c a' b' c' _ _ _ _ _).bind fun _ => .refl _
variable {top l Y} {Sg : (ℕ → ℝ≥0) → Stage K Y × IStage Pos Col K Y} (h : Seal.Built B top l Y Sg)
include h in
/-- Labels are no part of the verifier. -/
theorem built_like : ∀ ε ε' j cl cl', Like cl cl' → Like ((Sg ε).2 j cl) ((Sg ε').2 j cl') := by
  induction h with
  | last => exact fun _ _ _ _ _ h => .commit (.coin fun _ => .send fun _ => h.bind fun _ => (Like.refl _).bind fun _ => (Like.refl _).bind
      fun _ => .send fun _ => .coin fun _ => .send fun _ => .coin fun _ => .send fun _ => .coin fun _ => .refl _)
  | inner =>
    rename_i ih
    exact fun _ _ _ _ _ h => .commit (.coin fun _ => .send fun _ => h.bind fun _ => (like_run _ _ _ _ _ _ _ _ _ _ _ _).bind fun _ =>
      (ih _ _ _ _ _ (.coin fun _ => .refl _)).bind fun _ => .refl _)
include h in
/-- An oracle names at most one table. -/
theorem built_one (hB : Fintype.card B = 2 ^ 32) {d} (H : (top.last d).Holds) (ε j cl) :
    IAll (fun o => ∀ U φ φ', o.2 U φ → o.2 U φ' → φ = φ') ((Sg ε).2 j cl) := by
  cases h with
  | last L a D hn =>
    intro _ _
    refine iall fun _ => iall fun _ => iall fun _ => ?_
    intro _ _ _ _ _ _
    refine iall fun _ => ?_
    rintro U _ _ ⟨n, φ, χ, f, rfl, s, e⟩ ⟨-, φ', χ', f', rfl, s', e'⟩
    have c := BlockRowProofs.cross L ((BlockRowFolds.last_row H hB L a.1 (by have := a.2.1; show _ = top.k - 1; omega) a.2.2.1 a.2.2.2.1
      (by have := a.2.2.2.2.2.2.2; omega) D hn.le 0).2.1.trans n) s s'
    rw [ProjQuotientTest.frac_unique f f' f'.1.ne_zero (Prod.ext (mul_comm _ _) (funext fun i => mul_left_cancel₀ (mul_ne_zero s.1 s'.1)
      (show χ.1 * χ'.1 * (φ'.1 * φ.2 i) = χ.1 * χ'.1 * (φ.1 * φ'.2 i) by
        linear_combination χ'.1 * φ'.1 * e i - χ.1 * φ.1 * e' i - φ.1 * φ'.1 * c i)))]
  | inner =>
    intro _ _
    refine iall fun _ => iall fun _ => iall fun _ => ?_
    rintro U _ _ ⟨φ, e, rfl⟩ ⟨φ', e', rfl⟩
    rw [Set.singleton_injective (e.symm.trans e')]

variable [Algebra F2 K] [Field K'] [Fintype K'] [Algebra F2 K'] [Fintype St] [Fintype J]
  {S : Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash}
theorem dim7 (h : Fintype.card K = 2 ^ 128) : finrank F2 K = 2 ^ 7 := Nat.pow_right_injective le_rfl
  ((by simpa using (Module.card_eq_pow_finrank (K := F2) (V := K)).symm : 2 ^ finrank F2 K = Fintype.card K).trans h)
variable (B K K' St J Pos Col) in
/-- Lists x that fit: an entry, a verifier built to its sizes, a plan, places. eq says, with binding to key y, list by list, that inputs that meet the rows give data
that pass; it can be derived from types. -/
structure Lists (Z : Reads (F.heads is) P) where
  Sh : Type
  E : Sh → Seal.Ent
  hE : ∀ x, E x ∈ ents
  Y : Sh → Type
  [fY : ∀ x, Fintype (Y x)]
  Sg : ∀ x, (ℕ → ℝ≥0) → Stage K (Y x) × IStage Pos Col K (Y x)
  built : ∀ x, Seal.Built B (E x).top (E x).ins (Y x) (Sg x)
  l : Sh → ℕ
  T : ∀ x, Plan K K' St (l x)
  hD : ∀ x, (T x).D ≤ 32
  bd : Sh → List ℕ
  hb : ∀ x c, ((T x).prog c).ds.flatMap (Depth.bits ((T x).prog c).us 5 ((T x).prog c).n) = bd x
  loc : ∀ x, Cube (l x) × St → Option (Y x × J)
  e : Basis J F2 K
  es : J → K
  dual : ∀ j j', Algebra.trace F2 K (es j * e j') = if j' = j then 1 else 0
  cards : Fintype.card B = 2 ^ 32 ∧ Fintype.card K = 2 ^ 128
  has : Sh → Shown S → Prop
  dec : ∀ x, (Cube (l x) → St → F2) → Shown S → Data F
  eq : ∀ x w y, (T x).Rows w → has x y → Z.Passes (y.fill (dec x w y))
attribute [instance] Lists.fY
namespace Lists
variable {Z : Reads (F.heads is) P} (Λ : Lists B K K' St J Pos Col Z)
abbrev O := Σ x, Prop × ((Pos → Col) → (Λ.Y x → K) → Prop)
noncomputable def on (ε : ℕ → ℝ≥0) (x : Λ.Sh) : PolyMultLevels.Iop Pos Col Λ.O :=
  ((Λ.Sg x ε).2 0 (.lift ((Λ.T x).front 7 Λ.es (Λ.loc x)))).bind fun o => .done ⟨x, o⟩
/-- The verifier: the list, the root of level 0, steps 0 to 5. -/
noncomputable def ver : PolyMultLevels.Iop Pos Col Λ.O := .send Λ.Sh (Λ.on 0)
def bits (x : Λ.Sh) : List ℕ := (Λ.E x).lv0.gf :: ((Λ.T x).bits 5 7 (Λ.bd x) ++ Seal.bits (Λ.E x).top (Λ.E x).ins)
/-- The table spelled by THE words that the first oracle names. -/
noncomputable def table (o : Λ.O) (Us : List (Pos → Col)) : Cube (Λ.l o.1) → St → F2 :=
  Plan.table Λ.e (Λ.loc o.1) (if h : ∃ φ, o.2.2 (Us.headD default) φ then h.choose else 0)
variable {A Str : Type} [Fintype A] (V : Wires A Pos Col Str) (fmt : Λ.ver.Format Str A) (grinds : ∀ x, Grinds V.ν _ (fmt.2 x) (Λ.bits x))
include grinds in
/-- Round by round, with error 2^-133: on an accepted run that table meets all rows of the list. -/
theorem rows_safe {good} (k : ∀ o Us, (o.2.1 → (Λ.T o.1).Rows (Λ.table o Us)) → good (o, Us)) : Safe V.ν (1 / 2 ^ 133) good Λ.ver fmt [] := fun x => by
  obtain ⟨ε, t, i, g⟩ := (Λ.built x).lst Λ.cards.1 Λ.cards.2 (Λ.hE x) Λ.es (Λ.T x) (Λ.hD x) (Λ.hb x) (Λ.loc x)
  refine Like.safe (G := fun o : Λ.O => ∀ U φ φ', o.2.2 U φ → o.2.2 U φ' → φ = φ')
    (good := fun o => ∃ U, [U] <+: o.2 ∧ (o.1.2.1 → ∃ φ, o.1.2.2 U φ ∧ (Λ.T o.1.1).Rows (Plan.table Λ.e (Λ.loc o.1.1) φ))) ?_
    (p := Λ.on ε x) ((built_like (Λ.built x) _ _ _ _ _ (.refl _)).bind fun _ => .refl _) _ _ _ (g.map _) (grinds x)
    (IAll.bind (fun _ => id) _ (built_one (Λ.built x) Λ.cards.1 (ents_hold _ (Λ.hE x)).last _ _ _))
    (PolyMultLevels.iop_compose (i.rbr [] _ _ (fun _ => PolyMultLevels.iop_lift _ _) _ ((Λ.T x).tower_rbr Λ.e (Λ.loc x) (dim7 Λ.cards.2) Λ.dual t)))
  rintro ⟨o, _⟩ u ⟨U, ⟨_, rfl⟩, h⟩
  refine k _ _ fun a => ?_
  obtain ⟨φ, c, d⟩ := h a
  have e : ∃ φ, o.2.2 U φ := ⟨φ, c⟩
  exact (congrArg (fun φ => (Λ.T o.1).Rows (Plan.table Λ.e (Λ.loc o.1) φ)) ((u U _ _ c e.choose_spec).trans (dif_pos e).symm)).mp d
/-- The reader takes that table, then bodies. -/
noncomputable def seals : Seals Z A (1 / 2 ^ 133) where
  Pos := Pos
  Col := Col
  Str := Str
  O := Λ.O
  V := V
  π := Λ.ver
  fmt := fmt
  has o y := o.2.1 ∧ Λ.has o.1 y
  rd o Us := Λ.dec o.1 (Λ.table o Us)
  safe := Λ.rows_safe V fmt grinds fun _ _ h _ a => Λ.eq _ _ _ (h a.1) a.2
end Lists
end LoggedLedger
