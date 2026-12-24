import Join.TiedBounds
import Join.SealClosing
/-! Oracles that answer in bytes. A challenge drawn from a set whose size is no power of two cannot be exactly uniform, so such an
oracle refuses some answers that pass the grinding test. A run against it equals a run against the specified calls. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car TapeTheorems.CompiledLine.Sys WitnessLedger WitnessLedger.Par PolyMultLevels.Iop
section
variable {α : Type} [Fintype α]
/-- A draw s that gives each x with chance at most γ ν(x) is filled up to the exact law by a second draw, read where s gives nothing. -/
theorem exists_spare (s : Law (Option α)) (ν : Law α) {γ : ℝ} (γ1 : γ ≤ 1) (le : ∀ x, s.w (some x) ≤ γ * ν.w x) :
    ∃ t : Law (Option α), ∀ h : Option α → ℝ, s.E (fun y => t.E fun z => h (y.or z)) = (1 - γ) * h none + γ * ν.E fun x => h (some x) := by
  have tot : s.w none + ∑ x, s.w (some x) = 1 := by simpa [Fintype.sum_option] using s.total
  have gap : ∑ x, (γ * ν.w x - s.w (some x)) = γ - 1 + s.w none := by rw [sum_sub_distrib, ← mul_sum, ν.total]; linarith
  have nn : ∀ x ∈ univ, 0 ≤ γ * ν.w x - s.w (some x) := fun x _ => sub_nonneg.mpr (le x)
  obtain ⟨t, t0, t1⟩ : ∃ t : Law (Option α), s.w none * t.w none = 1 - γ ∧ ∀ x, s.w none * t.w (some x) = γ * ν.w x - s.w (some x) := by
    by_cases z : s.w none = 0
    · have g0 := sum_nonneg nn
      have e : ∑ x, (γ * ν.w x - s.w (some x)) = 0 := by linarith
      exact ⟨s, by rw [z, zero_mul]; linarith, fun x => by rw [z, zero_mul]; exact ((sum_eq_zero_iff_of_nonneg nn).mp e x (mem_univ _)).symm⟩
    · refine ⟨⟨fun y => y.elim (1 - γ) (fun x => γ * ν.w x - s.w (some x)) / s.w none, fun y => div_nonneg ?_ (s.nonneg _), ?_⟩,
        mul_div_cancel₀ _ z, fun _ => mul_div_cancel₀ _ z⟩
      · cases y; exacts [sub_nonneg.mpr γ1, nn _ (mem_univ _)]
      · rw [← sum_div, Fintype.sum_option, div_eq_one_iff_eq z]
        simp only [Option.elim_none, Option.elim_some]; linarith
  refine ⟨t, fun h => ?_⟩
  have c : ∀ x, t.E (fun z => h ((some x).or z)) = h (some x) := fun x => (t.E_congr fun z => by rw [Option.some_or]).trans (t.E_const _)
  rw [Law.E, Fintype.sum_option]
  simp only [c]
  simp only [Law.E, Fintype.sum_option, Option.none_or, mul_add, mul_sum, ← mul_assoc, t0, t1, add_assoc, ← sum_add_distrib]
  exact congrArg _ (sum_congr rfl fun x _ => by ring)
theorem P_count (μ : Law α) {c : ℝ} (h : ∀ a, μ.w a = c) (E : α → Prop) : μ.P E = c * #{a | E a} := by
  simp only [Law.P, Law.E, h, ← mul_sum, ind]
  exact congrArg _ (sum_boole _ _)
/-- The first of m uniform draws that lies in D, if any, gives no point more often than a uniform draw from D. With m = 1, a draw off D is refused. -/
theorem first_le [Nonempty α] (D : Finset α) {x} (hx : x ∈ D) (m : ℕ) :
    (Law.uniform α).Ex m (fun l => ind (l.find? (· ∈ D) = some x)) ≤ 1 / #D := by
  have d0 : (0 : ℝ) < #D := by exact_mod_cast card_pos.mpr ⟨x, hx⟩
  have q0 : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  induction m with
  | zero => rw [Law.Ex_zero, ind_neg (by simp)]; positivity
  | succ m ih =>
    rw [Law.Ex_succ]
    refine (Law.E_mono _ (g := fun a => ind (a = x) + 1 / #D * ind (¬ a ∈ D)) fun a => ?_).trans_eq ?_
    · by_cases c : a ∈ D
      · simp [c, Law.Ex_const, ind_neg]
      · simpa [c, ind_pos, ind_neg fun e : a = x => c (e ▸ hx)] using ih
    · have e := (Law.uniform α).P_not (· ∈ D)
      rw [P_count _ (c := 1 / Fintype.card α) (fun _ => rfl) (· ∈ D)] at e
      simp only [filter_mem_eq_inter, univ_inter] at e
      rw [Law.E_add, Law.E_mul, show (Law.uniform α).E (fun a => ind (a = x)) = _ from Law.P_uniform_eq x,
        show (Law.uniform α).E (fun a => ind (¬ a ∈ D)) = _ from e]
      field_simp; ring
/-- Weights c of sum at most 1, rounded down to multiples of 1/(n + 1), are read from a uniform number below n + 1. -/
theorem exists_round (c : α → ℝ) (c0 : ∀ x, 0 ≤ c x) (c1 : ∑ x, c x ≤ 1) (n : ℕ) : ∃ r : Fin (n + 1) → Option α, ∀ x,
    (Law.uniform _).P (r · = some x) ≤ c x ∧ c x - 1 / (n + 1) ≤ (Law.uniform _).P (r · = some x) := by
  let k : α → ℕ := fun x => ⌊(n + 1 : ℝ) * c x⌋₊
  have n0 : (0 : ℝ) < n + 1 := by positivity
  have k1 : ∀ x, (k x : ℝ) ≤ (n + 1) * c x := fun x => Nat.floor_le (mul_nonneg n0.le (c0 x))
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Σ x, Fin (k x)) (β := Fin (n + 1)) (by
    have : ((∑ x, k x : ℕ) : ℝ) ≤ (n + 1 : ℕ) := by
      push_cast
      exact (sum_le_sum fun x _ => k1 x).trans (by rw [← mul_sum]; exact mul_le_of_le_one_right n0.le c1)
    simpa using (Nat.cast_le (α := ℝ)).mp this)
  refine ⟨fun u => (Function.partialInv e u).map Sigma.fst, fun x => ?_⟩
  have ct : #{u | (Function.partialInv e u).map Sigma.fst = some x} = k x := by
    rw [← Fintype.card_fin (k x), ← card_univ, ← card_map ((Function.Embedding.sigmaMk (β := fun x => Fin (k x)) x).trans e)]
    refine congrArg _ (Finset.ext fun u => ?_)
    simp only [mem_filter, mem_univ, true_and, mem_map, Option.map_eq_some_iff]
    constructor
    · rintro ⟨⟨y, i⟩, a, rfl⟩
      exact ⟨i, ((Function.partialInv_of_injective e.injective) _ _).mp a⟩
    · rintro ⟨i, rfl⟩
      exact ⟨⟨x, i⟩, Function.partialInv_left e.injective _, rfl⟩
  have p : (Law.uniform (Fin (n + 1))).P (fun u => (Function.partialInv e u).map Sigma.fst = some x) = k x / (n + 1) := by
    rw [P_count _ (c := 1 / (n + 1)) (fun _ => by simp [Law.uniform]), one_div_mul_eq_div, ← ct]; congr!
  rw [p]
  have k2 : (n + 1 : ℝ) * c x < k x + 1 := Nat.lt_floor_add_one _
  exact ⟨by rw [div_le_iff₀ n0]; linarith [k1 x], by rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ n0]; linarith⟩
end

/-- The program p, on longer answers whose second part it does not read. -/
def Wp.blind {W A O : Type} (U : Type) : Wp W A O → Wp W (A × U) O
  | .done o => .done o
  | .coin n ν nx => .coin n ν fun i => blind U (nx i)
  | .ask w nx => .ask w fun a => blind U (nx a.1)
/-- The first parts of a table. -/
def cut {W A U : Type} (tr : W → Option (A × U)) (w : W) : Option A := (tr w).map Prod.fst
theorem Wp.val_blind {W A U O : Type} [Fintype A] [Fintype U] (μ : Law A) (ν : Law U) (k) (p : Wp W A O) :
    ∀ tr, (p.blind U).val (fun _ => μ.prod ν) (fun tb o => k (cut tb) o) tr = p.val (fun _ => μ) k (cut tr) := by
  induction p with
  | done => exact fun _ => rfl
  | coin _ ν _ ih => exact fun _ => ν.E_congr fun i => ih i _
  | ask w nx ih =>
    intro tr
    rw [blind, val, val, cut]
    cases e : tr w with
    | some a => exact ih a.1 tr
    | none =>
      refine (Law.E_prod _ _ _).trans (μ.E_congr fun a => (ν.E_congr fun z => (ih a _).trans (congrArg _ (funext fun u => ?_))).trans (ν.E_const _))
      by_cases c : u = w
      · subst c; simp [cut]
      · simp [cut, Function.update_of_ne c]
theorem Wp.costs_blind {W A O : Type} (U : Type) {c} (p : Wp W A O) : ∀ n m, p.Costs c n m → (p.blind U).Costs c n m := by
  induction p with
  | done => exact fun _ _ _ => trivial
  | coin _ _ _ ih => exact fun _ _ h i => ih i _ _ (h i)
  | ask _ _ ih => exact fun _ _ h => ⟨h.1, h.2.1, fun a => ih a.1 _ _ (h.2.2 a.1)⟩

section
variable {Pos Col Str O A A' : Type}
/-- The format reads an answer a only through φ a. -/
def Blind (φ : A → A') : (π : PolyMultLevels.Iop Pos Col O) → π.Format Str A → Prop
  | .done _, _ => True
  | .send _ k, f => ∀ m, Blind φ (k m) (f.2 m)
  | @PolyMultLevels.Iop.coin _ _ _ _ _ _ k, f => (∀ a a', φ a = φ a' → f.1 a = f.1 a') ∧ ∀ c, Blind φ (k c) (f.2 c)
  | .commit k, f => Blind φ k f
  | .read _ _ k, f => ∀ c, Blind φ (k c) (f c)
theorem Blind.step {φ : A → A'} {Lab : Type} {op : Lab → Pos → Col → Prop} {s : Str} {rt : Lab} {a a' : A} (e : φ a = φ a') {p}
    (π : PolyMultLevels.Iop Pos Col O) : ∀ f rs, Blind φ π f → Step op s rt a p π f rs → Step op s rt a' p π f rs ∧ Blind φ p.1 p.2.1 := by
  induction π with
  | done => exact fun _ _ _ h => h.elim
  | send _ _ ih => exact fun _ _ b ⟨m, x, v⟩ => (ih m _ _ (b m) v).imp_left fun y => ⟨m, x, y⟩
  | coin => exact fun _ _ b ⟨c, x, v⟩ => ⟨⟨c, (b.1 _ _ e).symm.trans x, v⟩, by subst v; exact b.2 c⟩
  | commit _ ih => exact fun f _ b h => ih f _ b h
  | read _ _ _ ih => exact fun _ _ b ⟨l, c, x, y, v⟩ => (ih c _ _ (b c) v).imp_left fun z => ⟨l, c, x, y, z⟩
/-- A format on A', read on A through φ. -/
def through (φ : A → A') : (π : PolyMultLevels.Iop Pos Col O) → π.Format Str A' → π.Format Str A
  | .done _, _ => ()
  | .send _ k, f => (f.1, fun m => through φ (k m) (f.2 m))
  | @PolyMultLevels.Iop.coin _ _ _ _ _ _ k, f => (f.1 ∘ φ, fun c => through φ (k c) (f.2 c))
  | .commit k, f => through φ k f
  | .read _ _ k, f => fun c => through φ (k c) (f c)
theorem blind_through (φ : A → A') (π : PolyMultLevels.Iop Pos Col O) : ∀ f : π.Format Str A', Blind φ π (through φ π f) := by
  induction π with
  | done => exact fun _ => trivial
  | send _ _ ih => exact fun _ m => ih m _
  | coin _ _ _ ih => exact fun f => ⟨fun _ _ e => congrArg f.1 e, fun c => ih c _⟩
  | commit _ ih => exact ih
  | read _ _ _ ih => exact fun _ c => ih c _
theorem grinds_through [Fintype A] [Fintype A'] [Inhabited Col] (μ : Law A) (ν : Law A') (π : PolyMultLevels.Iop Pos Col O) :
    ∀ (f : π.Format Str A) bs, Grinds μ π f bs → Grinds (μ.prod ν) π (through Prod.fst π f) bs := by
  induction π with
  | done => exact fun _ _ _ => trivial
  | send _ _ ih => exact fun _ _ h m => ih m _ _ (h m)
  | coin _ _ _ ih => exact fun f _ h c => ⟨((Law.E_prod _ _ _).trans (μ.E_congr fun a => ν.E_const (ind (f.1 a = some c)))).trans_le (h c).1, ih c _ _ (h c).2⟩
  | commit _ ih => exact ih
  | read _ _ _ ih => exact fun _ _ h c => ih c _ _ (h c)
theorem fair_through {X Wd Bk : Type} [Fintype A] [Fintype A'] (μ : Law A) (ν : Law A') (n : ℕ) (π : PolyMultLevels.Iop ℕ (List Bk) O) :
    ∀ (f : π.Format (X × List Wd) A) pre, Fair n μ π f pre → Fair n (μ.prod ν) π (through Prod.fst π f) pre := by
  induction π with
  | done => exact fun _ _ _ => trivial
  | send _ _ ih => exact fun _ _ h m => (h m).imp fun _ => .imp_right (ih m _ _)
  | coin _ _ _ ih => exact fun f _ h => ⟨fun x => (h.1 x).trans_eq ((Law.E_prod _ _ _).trans (μ.E_congr fun a => ν.E_const (ind (f.1 a ≠ none)))).symm,
      fun c => ih c _ _ (h.2 c)⟩
  | commit _ ih => exact ih
  | read _ _ _ ih => exact fun _ _ h c => ih c _ _ (h c)
/-- Two tables that agree under φ hold the same runs of the verifier. -/
theorem Wires.Holds.blind [Fintype A] [Inhabited Col] {V : Wires A Pos Col Str} {φ : A → A'} (lab : ∀ a a', φ a = φ a' → V.lab a = V.lab a')
    {π : PolyMultLevels.Iop Pos Col O} {f} (b : Blind φ π f) {ts ts' : V.Tab} (e : ∀ w, (ts w).map φ = (ts' w).map φ) {o rs}
    (h : V.Holds π f ts o rs) : V.Holds π f ts' o rs := by
  have ex : ∀ {t t' : V.Tab}, (∀ w, (t w).map φ = (t' w).map φ) → ∀ w a, t w = some a → ∃ a', t' w = some a' ∧ φ a' = φ a :=
    fun e w a x => Option.map_eq_some_iff.mp ((e w).symm.trans (congrArg _ x))
  have g : V.gr ts = V.gr ts' := funext₂ fun w k => propext
    ⟨fun ⟨a, x, y⟩ => (ex e w a x).imp fun _ z => ⟨z.1, (lab _ _ z.2).trans y⟩,
      fun ⟨a, x, y⟩ => (ex (fun w => (e w).symm) w a x).imp fun _ z => ⟨z.1, (lab _ _ z.2).trans y⟩⟩
  have ch : ∀ {op l p}, V.Chain π f ts op l p → V.Chain π f ts' op l p ∧ Blind φ p.1 p.2.1 := fun h => by
    induction h with
    | init => exact ⟨.init, b⟩
    | step _ s x t ih =>
      obtain ⟨a', y, z⟩ := ex e _ _ x
      obtain ⟨t', b'⟩ := Blind.step z.symm _ _ _ ih.2 t
      exact ⟨lab _ _ z ▸ .step ih.1 (g ▸ s) y t', b'⟩
  obtain ⟨l, p, s, c, r⟩ := h
  exact ⟨l, p, s, g ▸ (ch c).1, g ▸ r⟩
end

/-- The specified calls on an oracle that may refuse more than grinding does. The fields up to par are those of Spec. -/
structure Loose (S : Sys) extends Short S where
  (Lb Nu Gi A : Type)
  [finA : Fintype A]
  (ty tid : S.Ty → Tm Lb)
  iT : Function.Injective ty
  iI : Function.Injective tid
  num : Option (S.Ty → Nu)
  (nvL nvA : Gi → S.Sl → S.NV)
  iL : Function.Injective nvL
  μ : Law A
  lk : A → S.Link
  par : S.Ty → ℕ → A → Option S.Chal
  unif : ∀ f : S.Link → ℝ, μ.E (fun a => f (lk a)) = (Law.uniform _).E f
  /-- the link is independent of the zero bits and coins -/
  apart : ∀ id i (f : S.Link → Option S.Chal → ℝ), μ.E (fun a => f (lk a) (par id i a)) = (Law.uniform _).E fun k => μ.E fun a => f k (par id i a)
  /-- no coin comes more often than it is due -/
  coins : ∀ id, ∀ i ≤ S.last id, ∀ x, μ.P (par id i · = some x) ≤ (1 / 2) ^ S.b id i * (S.law id i).w x
attribute [instance] Loose.finA
namespace Loose
variable {S : Sys} [Fintype S.Ty] (Z : Loose S)
/-- A spare coin, or none, for each type and round. -/
abbrev Spare (S : Sys) := (Σ id, Fin (S.last id + 1)) → Option S.Chal
theorem fills (z : Σ id, Fin (S.last id + 1)) : ∃ t : Law (Option S.Chal), ∀ h : Option S.Chal → ℝ,
    Z.μ.E (fun a => t.E fun y => h ((Z.par z.1 z.2 a).or y)) = (1 - (1 / 2) ^ S.b z.1 z.2) * h none + (1 / 2) ^ S.b z.1 z.2 * (S.law z.1 z.2).E fun x => h (some x) :=
  (exists_spare (Z.μ.map (Z.par z.1 z.2)) (S.law z.1 z.2) (pow_le_one₀ (by norm_num) (by norm_num)) fun x => le_of_eq_of_le
    (sum_congr rfl fun a _ => by simp [ind]) (Z.coins z.1 z.2 (Nat.le_of_lt_succ z.2.2) x)).imp fun t e v => (Law.E_map _ _ fun y : Option S.Chal => t.E fun u => v (y.or u)).symm.trans (e v)
noncomputable def spare : Law (Spare S) := Law.pi fun z => (Z.fills z).choose
/-- The exact oracle: each answer comes with spare coins, which stand in where the answer is refused. -/
noncomputable def pad : Spec S :=
  { Z with
    A := Z.A × Spare S, finA := inferInstance, μ := Z.μ.prod Z.spare, lk := fun a => Z.lk a.1
    par := fun id i a => (Z.par id i a.1).or (if x : i < S.last id + 1 then a.2 ⟨id, i, x⟩ else none)
    unif := fun f => (Law.E_prod _ _ _).trans ((Law.E_congr _ fun a => Law.E_const _ (f (Z.lk a))).trans (Z.unif f))
    coins := fun id i hi f => by
      let z : Σ id, Fin (S.last id + 1) := ⟨id, i, Nat.lt_succ_of_le hi⟩
      simp only [dif_pos (Nat.lt_succ_of_le hi)]
      rw [Law.E_prod, Law.E_prod, ← Law.E_const (Law.uniform S.Link) (_ * f none), ← Law.E_mul, ← Law.E_add]
      refine (Law.E_congr _ fun a => Law.E_pi _ z fun y => f (((Z.par id i a).or y).map (Z.lk a, ·))).trans ?_
      refine (Z.apart id i fun k u => (Z.fills z).choose.E fun y => f ((u.or y).map (k, ·))).trans (Law.E_congr _ fun k => ?_)
      exact (Z.fills z).choose_spec fun y => f (y.map (k, ·)) }
/-- A table of the refusing oracle, with no spare coin. -/
def blank (tr : Z.pad.W → Option Z.A) : Z.pad.calls.Tab := fun w => (tr w).map (·, fun _ => none)
/-- On such a table the validator reads the link and the coins of the refusing oracle. -/
theorem read_blank (id i a) : Z.pad.lk (a, fun _ => none) = Z.lk a ∧ Z.pad.par id i (a, fun _ => none) = Z.par id i a :=
  ⟨rfl, by simp [pad]⟩
variable {Z}
theorem cut_blank (tr : Z.pad.calls.Tab) (w) : (Z.blank (cut tr) w).map Prod.fst = (tr w).map Prod.fst := by
  unfold blank cut; cases tr w <;> rfl
theorem gr_blank (tr : Z.pad.calls.Tab) : Z.pad.calls.gr (Z.blank (cut tr)) = Z.pad.calls.gr tr := funext₂ fun w k => by
  unfold Calls.gr blank cut
  cases tr w with
  | none => rfl
  | some a => exact propext ⟨fun ⟨_, e, l⟩ => ⟨a, rfl, by cases e; exact l⟩, fun ⟨_, e, l⟩ => ⟨_, rfl, by cases e; exact l⟩⟩
/-- What passes without spare coins passes with them. -/
theorem v7_blank {tr : Z.pad.calls.Tab} {o} (h : Z.pad.V7 (Z.blank (cut tr)) o) : Z.pad.V7 tr o := by
  induction o with
  | mk rc cnt kid ih =>
    obtain ⟨⟨⟨a0, a1⟩, a2⟩, k⟩ := h
    rw [gr_blank] at a1 a2
    refine ⟨⟨⟨a0, fun i hi => ?_⟩, a2⟩, fun c j => ih c j (k c j)⟩
    obtain ⟨w, a, c, x, y, z⟩ := a1 i hi
    obtain ⟨b, x1, e⟩ := Option.map_eq_some_iff.mp x
    subst e
    obtain ⟨u, x2, e⟩ := Option.map_eq_some_iff.mp (show (tr w).map Prod.fst = some b from x1)
    subst e
    exact ⟨w, u, c, x2, y, (congrArg (Option.or · _) ((Z.read_blank _ _ _).2.symm.trans z)).trans Option.some_or⟩
variable {F : Fmt S} (is : F.Is) (P : Par S.Hash) (Z) in
/-- Any program against the refusing oracle. -/
structure Told extends Reads (F.heads is) P where
  p : Wp Z.pad.W Z.A (Out F P)
  (Q Fd δ : ℕ)
  d0 : S.Rec × F.Head
  apart : ∀ id b l, typed id b l → ¬ appr id
  costs : p.Costs (fun w => (Z.pad.flds w).length) Q Fd
variable {F : Fmt S} {is : F.Is} {P : Par S.Hash}
/-- A further test t of blocks. -/
def also (t : List (Ent F) → Bool) (o : Out F P) : Out F P := {o with moves := o.moves.map (Option.map fun b => {b with more := b.more && t b.ents})}
/-- The same program on the exact oracle: it ignores the spare coins, and drops the blocks that pass only with them. -/
noncomputable def Told.told (X : Z.Told is P) : LoggedLedger.Told is P Z.pad :=
  {X with
    p := (X.p.blind _).track (fun tr => also fun l => decide (∀ z ∈ l.flatMap (·.shown), Z.pad.V7 (Z.blank (cut tr)) z.1)) fun _ => none
    costs := Wp.costs_track _ _ _ _ _ (Wp.costs_blind _ _ _ _ X.costs)}
/-- **The run against the refusing oracle is a run against the exact one.** Λ is a verifier of block proofs that reads no spare coin. -/
theorem Told.same (X : Z.Told is P) {ε} (Λ : Seals X.toReads Z.pad.A ε) (em : Λ.V.W → Z.pad.W) (lab : ∀ a a', a.1 = a'.1 → Λ.V.lab a = Λ.V.lab a')
    (b : Blind Prod.fst Λ.π Λ.fmt) (t : List (Ent F) → Bool) :
    X.p.val (fun _ => Z.μ) (fun tr o => ind (X.told.bare.Broken (Z.blank tr) (Λ.v9 (Z.blank tr ∘ em) id (also t o)))) (fun _ => none) =
    X.told.p.val (fun _ => Z.pad.μ) (fun tr o => ind (X.told.bare.Broken tr (Λ.v9 (tr ∘ em) id (also t o)))) (fun _ => none) := by
  refine Eq.symm ((Wp.val_track _ _ _ _ _).trans (Eq.trans (congrArg (fun k => Wp.val _ k _ _) (funext₂ fun tr o => ?_)) (Wp.val_blind Z.μ Z.spare
    (fun tr o => ind (X.told.bare.Broken (Z.blank tr) (Λ.v9 (Z.blank tr ∘ em) id (also t o)))) X.p fun _ => none)))
  have v9 : Λ.V9 (tr ∘ em) = Λ.V9 (Z.blank (cut tr) ∘ em) := funext fun y => propext
    ⟨.imp fun _ => .imp_left (·.blind lab b fun w => (cut_blank tr _).symm), .imp fun _ => .imp_left (·.blind lab b fun w => cut_blank tr _)⟩
  have : X.told.bare.moves tr (Λ.v9 (tr ∘ em) id (also t (also (fun l => decide (∀ z ∈ l.flatMap (·.shown), Z.pad.V7 (Z.blank (cut tr)) z.1)) o))) =
      X.told.bare.moves (Z.blank (cut tr)) (Λ.v9 (Z.blank (cut tr) ∘ em) id (also t o)) := by
    simp only [Bare.moves, Seals.v9, also, List.map_map, v9]
    refine List.map_congr_left ?_
    rintro (_ | u) -
    · rfl
    refine congrArg (Op.apply _ _) (funext fun xs => decide_eq_decide.mpr ?_)
    simp only [Bare.Covers, Blk.shown, List.map_id, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨⟨⟨⟨a, v⟩, c⟩, d⟩, _, e⟩ => ⟨⟨⟨a, c⟩, d⟩, v, e⟩, fun ⟨⟨⟨a, c⟩, d⟩, v, e⟩ => ⟨⟨⟨⟨a, v⟩, c⟩, d⟩, fun z m => v7_blank (v z m), e⟩⟩
  unfold Bare.Broken; rw [this]; rfl
theorem also_true (o : Out F P) : also (fun _ => true) o = o := by
  simp [also]
/-- An oracle that answers with a link and a uniform number below n + 1, with more roles L; each coin falls short of its due by at most 1/(n + 1). -/
theorem exists_bits (X : Short S) (L : Type) (n : ℕ) : ∃ (Z : Loose S) (_ : L ↪ Z.Lb) (e : Z.A ≃ S.Link × Fin (n + 1)),
    Z.toShort = X ∧ (∀ a, Z.μ.w a = 1 / (Fintype.card S.Link * (n + 1))) ∧ (∀ E, Z.μ.P (fun a => E (e a).2) = (Law.uniform _).P E) ∧
    ∀ id i x, (1 / 2) ^ S.b id i * (S.law id i).w x - 1 / (n + 1) ≤ Z.μ.P (Z.par id i · = some x) := by
  choose r a b using fun id i => exists_round (fun x => (1 / 2) ^ S.b id i * (S.law id i).w x) (fun x => mul_nonneg (by positivity) (Law.nonneg _ x))
    (by rw [← mul_sum, Law.total, mul_one]; exact pow_le_one₀ (by norm_num) (by norm_num)) n
  have snd : ∀ f : Fin (n + 1) → ℝ, ((Law.uniform S.Link).prod (Law.uniform _)).E (fun a => f a.2) = (Law.uniform _).E f :=
    fun f => (Law.E_prod _ _ _).trans (Law.E_const _ ((Law.uniform _).E f))
  let G := Spec.std X (none : Option (S.Ty → Unit))
  exact ⟨{toShort := X, Lb := G.Lb ⊕ L, Nu := Unit, Gi := G.Gi, A := S.Link × Fin (n + 1)
          ty := fun i => (G.ty i).map .inl, tid := fun i => (G.tid i).map .inl
          iT := (Tm.map_inj Sum.inl_injective).comp G.iT, iI := (Tm.map_inj Sum.inl_injective).comp G.iI
          num := none, nvL := G.nvL, nvA := G.nvA, iL := G.iL
          μ := (Law.uniform _).prod (Law.uniform _), lk := Prod.fst, par := fun id i a => r id i a.2
          unif := fun f => (Law.E_prod _ _ _).trans (Law.E_congr _ fun k => Law.E_const _ (f k))
          apart := fun id i f => (Law.E_prod _ _ _).trans (Law.E_congr _ fun k => (snd fun u => f k (r id i u)).symm)
          coins := fun id i _ x => (snd fun u => ind (r id i u = some x)).trans_le (a id i x)},
    .inr, .refl _, rfl, fun _ => by simp [Law.prod, Law.uniform, mul_comm], fun E => snd fun u => ind (E u),
    fun id i x => (b id i x).trans_eq (snd fun u => ind (r id i u = some x)).symm⟩
end Loose
/-- The exact oracle cannot answer in bytes: if a uniform answer has 2^n values, the size of any set from which a challenge is drawn divides 2^n. -/
theorem Spec.size_dvd {S : Sys} (G : Spec S) {n : ℕ} (h : ∀ a, G.μ.w a = 1 / 2 ^ n) {id i} (hi : i ≤ S.last id) {β : Type} [Fintype β] [Nonempty β]
    {c : S.Chal → β} (u : Unif (S.law id i) c) : Fintype.card β ∣ 2 ^ n := by
  obtain ⟨y⟩ := ‹Nonempty β›
  have a := G.coins id i hi fun x => ind (∃ z ∈ x, c z.2 = y)
  have b := u (· ≠ y)
  simp only [not_not] at b
  replace b := b.trans (congrArg (· / _) (Nat.cast_eq_one.mpr (card_eq_one.mpr ⟨y, Finset.ext fun _ => by simp⟩)))
  have d : ((Law.uniform S.Link).prod (S.law id i)).E (fun x => ind (∃ z ∈ some x, c z.2 = y)) = 1 / Fintype.card β :=
    (Law.E_prod _ _ _).trans (((Law.uniform _).E_congr fun _ => ((S.law id i).E_congr fun _ => by simp).trans b).trans (Law.E_const _ _))
  rw [d, ind_neg (by simp), mul_zero, zero_add] at a
  replace a := (P_count G.μ h _).symm.trans a
  generalize #_ = k at a
  have : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  refine ⟨2 ^ S.b id i * k, ?_⟩
  have e : (2 : ℝ) ^ n = Fintype.card β * (2 ^ S.b id i * k) := by
    rw [one_div_pow] at a
    field_simp at a
    linarith
  exact_mod_cast e
/-- The field of 2^128 elements less a subfield or an axis is no such set. -/
theorem not_dvd {m : ℕ} (lo : 2 ^ 127 < m) (hi : m < 2 ^ 128) (n : ℕ) : ¬ m ∣ 2 ^ n := fun h => by
  obtain ⟨k, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h
  have a := (Nat.pow_lt_pow_iff_right one_lt_two).mp lo
  have b := (Nat.pow_lt_pow_iff_right one_lt_two).mp hi
  omega

open TapeTheorems.NodeRounds LoggedLedger.Frame ApprovalProof WitnessLedger.Real
variable {Bs Ks Kt Yy J L Bk : Type} [Field Ks] [Fintype Ks] [Algebra Seal.F2 Ks] [Field Bs] [Fintype Bs] [Algebra Bs Ks] [Field Kt] [Fintype Kt]
  [Algebra Seal.F2 Kt] [CharP Kt 2] [Fintype Yy] [DecidableEq Yy] [Fintype J] [Field L]
namespace Loose.Told
variable {S : CompiledLine.Sys} [Fintype S.Ty] {G : Loose S} {F : Fmt S} {is : F.Is} {P : Par S.Hash} (X : G.Told is P) (Θ : Closer Bs Ks Kt Yy J X.toReads G.pad Bk)
/-- The chance of Sup, Dbl or Dev against the refusing oracle, with the output tested by f first. -/
noncomputable def breaks (f : Out F P → Out F P) : ℝ :=
  X.p.val (fun _ => G.μ) (fun tr o => ind (X.told.bare.Broken (G.blank tr) (Θ.seals.v9 (G.blank tr ∘ Θ.call) id (f o)))) fun _ => none
variable (b : Blind Prod.fst _ Θ.fmt)
include b
theorem breaks_id : X.breaks Θ id =
    X.told.p.val (fun _ => G.pad.μ) (fun tr o => ind (X.told.bare.Broken tr (Θ.seals.v9 (tr ∘ Θ.call) id o))) fun _ => none := by
  have := X.same Θ.seals Θ.call (fun _ _ e => congrArg G.lk e) b fun _ => true
  simp only [also_true] at this
  exact this
theorem breaks_whole : X.breaks Θ X.toReads.whole =
    X.told.p.val (fun _ => G.pad.μ) (fun tr o => ind (X.told.bare.Broken tr (Θ.seals.v9 (tr ∘ Θ.call) id (X.toReads.whole o)))) fun _ => none :=
  X.same Θ.seals Θ.call (fun _ _ e => congrArg G.lk e) b fun l => decide (X.toReads.Whole (l.map Ent.bare))
end Loose.Told
/-- Any types of block proofs have a closer on an oracle that answers with a link and a uniform number below n + 1. From some n on, it closes every
list whose rows are met. -/
theorem Types.bits {S : CompiledLine.Sys} [Fintype S.Ty] {F : Fmt S} {is : F.Is} {P : Par S.Hash} {Z : Reads (F.heads is) P}
    (Θ : Types Ks Bs Kt Yy J ℕ (List Bk) Z) (d0 : Data F) (X : Short S) : ∃ (G : ℕ → Loose S) (c : ∀ n, Closer Bs Ks Kt Yy J Z (G n).pad Bk),
    (∀ n, (c n).toTypes = Θ ∧ Blind Prod.fst _ (c n).fmt ∧ (∀ a, (G n).μ.w a = 1 / (Fintype.card S.Link * (n + 1))) ∧
      ∀ id i x, (1 / 2) ^ S.b id i * (S.law id i).w x - 1 / (n + 1) ≤ (G n).μ.P ((G n).par id i · = some x)) ∧
    ∀ x : Θ.Sh, Θ.Honest → Θ.Met x → ∀ᶠ n : ℕ in .atTop, ∀ H : (c n).seals.V.W → _, (∀ st d E, 0 < (G n).pad.μ.P E → ∃ i, E (H (.round 0 0 st d i))) →
      ∃ y, HEq y x ∧ (c n).Takes y H := by
  choose G role e _ w u near using fun n => Loose.exists_bits X (Sq Θ.Sh (Θ.Wd d0) Bk S.Link) n
  choose f g fair using fun n x => exists_fmt (X := Option Θ.Sh) (Wd := Θ.Wd d0) (ν := (G n).μ) (u := fun a => (e n a).2) (fun E => (u n E).trans (by
    simp only [Law.P, Law.E, TapeTheorems.Law.uniform, PolyMultLevels.Pr, ← mul_sum, sum_ind]; rw [one_div_mul_eq_div])) ((Θ.lists d0).on 0 x)
    (((Function.Embedding.sigmaMk (β := fun x => Msgs ((Θ.lists d0).on 0 x)) x).trans .inr).trans .some) ((Θ.lists d0).bits x) []
  let c : ∀ n, Closer Bs Ks Kt Yy J Z (G n).pad Bk := fun n =>
    { Θ with
      Lb := Θ.Sh, Wd := Θ.Wd d0, d0 := d0, tm := .c0, it := fun _ _ => Tm3.c0.inj, role := role n
      fmt := (Prod.fst, fun x => through Prod.fst _ (f n x)), grinds := fun x => grinds_through _ _ _ _ _ (g n x) }
  refine ⟨G, c, fun n => ⟨rfl, fun x => blind_through _ _ _, w n, near n⟩, fun x hon met => ?_⟩
  obtain ⟨m, h⟩ := (Θ.closes d0 x hon met).fin.exists
  exact (Filter.eventually_ge_atTop _).mono fun n le H luck => have : Inhabited (c n).Wd := ⟨none⟩; ⟨x, .rfl, (c n).complete x rfl h
    (fair_through _ _ _ _ _ _ (fair n x m ((Nat.lt_succ_of_le le).trans_eq (Fintype.card_fin _).symm))) H luck⟩
section
variable {C : Car} {B K4 K1 Cp : Type} [Field B] [Algebra F2 B] [Algebra F2 C.K] [Algebra B C.K] [IsScalarTower F2 B C.K]
  [Fintype B] [Field K4] [Algebra B K4] [Algebra K4 C.K] [IsScalarTower B K4 C.K] [Fintype K4] [Field K1] [Algebra B K1]
  [Algebra K1 C.K] [IsScalarTower B K1 C.K] [Fintype K1] [Fintype Cp] {Z : Sponge B C.K Cp} (R : Kit (bytes C)) (V : Side L)
  {R0 : Kit (bytes C)} {Y : Bytes R0.sys Z}
/-- **sealed_spec for any reader**, with the widths tied: at every row, those for kits with no merge proof included. -/
theorem sealed_tied {D : Std C} (hn : ∀ id, D.node id = false ↔ R.leaf id) {G} (X : Told (framed_is R D.w) V.par G)
    (Θ : Closer Bs Ks Kt Yy J X.toReads G Bk) (ρ : Θ.Reader) {r : NRow} (row : r ∈ srows) {π ap} (built : (framed R D.w).Built K4 K1 Y r π ap)
    (N : ℝ) (n : ℕ) : (n : ℝ) ^ 10 ≤ 2 ^ r.bits → N ≤ 2 ^ 46 → X.Fd ≤ 8 * n → let Γ := (X.bare.reading ρ.seals Θ.call).game
    (Γ.ledgerGame.use.Hyp X.Q n N (r.W (cutBytes V)) fun k => r.W (D.w.width k)) → Γ.M.law.P Γ.ledgerGame.ShortCol ≤ r.ch * n / 2 ^ 127 →
    X.p.val (fun _ => G.μ) (fun tr o => ind (X.bare.Broken tr (Θ.seals.v9 (tr ∘ Θ.call) id o))) (fun _ => none) + 1 / 2 ^ 69 ≤ r.level := by
  intro hT hN fields Γ w
  have t := WideNodeRig.Rig.tied (D := D) V row
  exact sealed_calls X.bare ρ.seals Θ.beside built.lk (srows_sealed r row) built
    (std_widths _ hn r le_rfl ⟨(srows_sealed r row).holds.W0 _, (srows_sealed r row).holds.W0 _⟩) hT hN fields
    ((congrArg₂ (Γ.ledgerGame.use.Hyp X.Q n N) t.1 t.2).mp w)
/-- **sealed_tied against an oracle that refuses.** -/
theorem sealed_refused {D : Std C} (hn : ∀ id, D.node id = false ↔ R.leaf id) [Fintype (framed R D.w).sys.Ty] {G : Loose _} (X : G.Told (framed_is R D.w) V.par)
    (Θ : Closer Bs Ks Kt Yy J X.toReads G.pad Bk) (b : Blind Prod.fst _ Θ.fmt) (ρ : Θ.Reader) {r : NRow} (row : r ∈ srows) {π ap}
    (built : (framed R D.w).Built K4 K1 Y r π ap) (N : ℝ) (n : ℕ) : (n : ℝ) ^ 10 ≤ 2 ^ r.bits → N ≤ 2 ^ 46 → X.Fd ≤ 8 * n →
    let Γ := (X.told.bare.reading ρ.seals Θ.call).game
    (Γ.ledgerGame.use.Hyp X.Q n N (r.W (cutBytes V)) fun k => r.W (D.w.width k)) → Γ.M.law.P Γ.ledgerGame.ShortCol ≤ r.ch * n / 2 ^ 127 →
    X.breaks Θ id + 1 / 2 ^ 69 ≤ r.level :=
  X.breaks_id Θ b ▸ sealed_tied R V hn X.told Θ ρ row built N n
/-- **The first stage against an oracle that refuses.** -/
theorem stage1_refused {fill gap lM mid cgap lO lI lC lS dep plc nx g} :
    let w := Wire.std C (fun _ => false) fill gap lM mid cgap lO lI lC lS dep plc nx g
    ∀ [Fintype (framed R w).sys.Ty] {G : Loose _} (X : G.Told (framed_is R w) V.par) (Θ : Closer Bs Ks Kt Yy J X.toReads G.pad Bk) (_ : Blind Prod.fst _ Θ.fmt)
    (ρ : Θ.Reader) {r : NRow} (kit : r.Holds) (K0 : r.K = 0) {π ap} (built : (framed R w).Built K4 K1 Y r π ap), (∀ id b l, X.typed id b l → ¬ ap id) →
    ∀ c ∈ crows, ∀ T : ℕ, (T : ℝ) ^ 10 ≤ 2 ^ c.bits → X.Fd ≤ 8 * T → let Γ := (X.told.bare.whole.reading ρ.seals Θ.call).game
    (X.told.bare.stage1 ρ.seals Θ.call (k := false) (no_node (built.sized kit) K0) fun _ _ _ _ => rfl).flat.Hyp X.Q T (c.W (w.width false)) (c.W (cutBytes V)) →
    Γ.M.law.P Γ.ShortCol ≤ c.ch * T / 2 ^ 127 → X.breaks Θ X.toReads.whole + 1 / 2 ^ 69 ≤ c.level := by
  intro w _ G X Θ b ρ r kit K0 π ap built
  rw [X.breaks_whole Θ b]
  exact stage1_tied R V X.told Θ ρ kit K0 built
end
namespace WideNodeRig.Rig
variable {B K' K1 ι E Gc Gs Cs Sp Tg : Type} {C : Car} [Field B] [Field K'] [Algebra F2 B] [Algebra F2 C.K] [Algebra B C.K] [Algebra B K']
  [Algebra K' C.K] [IsScalarTower B K' C.K] [IsScalarTower F2 B C.K] [Fintype B] [Fintype K'] [Fintype ι] [Field K1] [Algebra B K1]
  [Algebra K1 C.K] [IsScalarTower B K1 C.K] [Fintype K1] [Field E] [Algebra E B] [Algebra E C.K] [CharP B 2] [Fintype E] [Fintype Gc]
  [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup Tg] [Fintype Tg] {T : Rig B K' C.K ι} {x : Fin (4 * 31 + 3) ↪ C.K}
  {D : Std C} {R0 S : Kit (bytes C)} {hR : R0.h = hB T.sy T.P.p} {r0 : (bytes C).Rec} {p : Plan E B C.K Gc Gs Cs Sp Tg rowP} {k2 kind emb π ap slice}
/-- **The second stage against an oracle that refuses.** -/
theorem both_refused {r} (row : r ∈ srows) (h : Both K1 T x D hR r0 p (framed (sizes S k2 kind emb S.slice) D.w) k2 kind emb r π ap)
    (hn : ∀ id, D.node id = false ↔ (kind id).isLeft) (u : Parsed K1 T x D hR r0 p (framed (sizes S k2 kind emb S.slice) D.w) k2 kind emb slice)
    (V : Side L) [Fintype (framed (sizes S k2 kind emb slice) D.w).sys.Ty] (G : Loose _) (X : G.Told (framed_is (sizes S k2 kind emb slice) D.w) V.par)
    (Θ : Closer Bs Ks Kt Yy J X.toReads G.pad Bk) (b : Blind Prod.fst _ Θ.fmt) (ρ : Θ.Reader) (N : ℝ) (n : ℕ) :
    (n : ℝ) ^ 10 ≤ 2 ^ r.bits → N ≤ 2 ^ 46 → X.Fd ≤ 8 * n → let Γ := (X.told.bare.reading ρ.seals Θ.call).game
    (Γ.ledgerGame.use.Hyp X.Q n N (r.W (cutBytes V)) fun k => r.W (D.w.width k)) → Γ.M.law.P Γ.ledgerGame.ShortCol ≤ r.ch * n / 2 ^ 127 →
    X.breaks Θ id + 1 / 2 ^ 69 ≤ r.level :=
  X.breaks_id Θ b ▸ both_tied row h hn u V G.pad X.told Θ ρ N n
/-- **The same at 2^111 with no bound on the number of items.** -/
theorem unsized_refused (h : Both K1 T x D hR r0 p (framed (sizes S k2 kind emb S.slice) D.w) k2 kind emb s35_60_1a π ap)
    (hn : ∀ id, D.node id = false ↔ (kind id).isLeft) (u : Parsed K1 T x D hR r0 p (framed (sizes S k2 kind emb S.slice) D.w) k2 kind emb slice)
    (V : Side L) [Fintype (framed (sizes S k2 kind emb slice) D.w).sys.Ty] (G : Loose _) (X : G.Told (framed_is (sizes S k2 kind emb slice) D.w) V.par)
    (Θ : Closer Bs Ks Kt Yy J X.toReads G.pad Bk) (b : Blind Prod.fst _ Θ.fmt) (ρ : Θ.Reader) (n : ℕ) :
    n ≤ 2 ^ 111 → X.Q ≤ n → X.Fd ≤ 8 * n → let Γ := (X.told.bare.reading ρ.seals Θ.call).game
    ((∀ H, (#(Γ.M.Need H) : ℝ) ≤ 8 * n) → Γ.ledgerGame.use.Hyp X.Q n (8 * n) (s35_60_1a.W (cutBytes V)) fun k => s35_60_1a.W (D.w.width k)) →
    Γ.M.law.P Γ.ledgerGame.ShortCol ≤ n / 2 ^ 127 → X.breaks Θ id + 1 / 2 ^ 69 ≤ 1 / 2 :=
  X.breaks_id Θ b ▸ both_unsized h hn u V G.pad X.told Θ ρ n
end WideNodeRig.Rig
end LoggedLedger
