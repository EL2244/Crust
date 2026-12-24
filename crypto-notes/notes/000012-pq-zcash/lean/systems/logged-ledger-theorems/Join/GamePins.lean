import Join.SealRows
import Join.SheafStubBound
import Join.Raid
import Join.ProverCrew
import Ledger.Toy
import Ledger.ByteEncoding
import BranchLedger.Events
/-! Short statements that fix what the budgets, the oracle, the validator, the events and the rows mean. -/
open Classical
set_option linter.deprecated false
set_option maxRecDepth 100000
namespace WitnessLedger.Par
variable {W : Type} {P : Par W}
/-- The pruned validator does drop data: every name, root and mint that it holds is recent. -/
theorem drops (δ : ℕ) (ops : List (Op P)) : let s := (trail δ ops).1
    (∀ a ∈ s.held, s.hi + 1 < a.1 + P.E + P.γ + P.Λ + δ) ∧ (∀ m ∈ s.ms, s.hi ≤ m.t + P.mat + δ) ∧ ∀ a ∈ s.roots, a.1 = 0 ∧ s.hi = 0 ∨ s.hi < a.1 + P.Λ + δ := by
  have : ∀ u : St P × Trail P, Inv δ u ∧ (∀ a ∈ u.1.roots, a.1 = 0 ∧ u.1.hi = 0 ∨ u.1.hi < a.1 + P.Λ + δ) →
      let v := ops.foldl (trailStep δ) u; Inv δ v ∧ ∀ a ∈ v.1.roots, a.1 = 0 ∧ v.1.hi = 0 ∨ v.1.hi < a.1 + P.Λ + δ := by
    induction ops with
    | nil => exact fun _ h => h
    | cons o ops ih =>
      refine fun u h => ih _ ⟨h.1.step o, ?_⟩
      cases o with
      | undo => simp only [trailStep]; split_ifs; exacts [fun a m => h.2 a (List.mem_filter.mp m).1, h.2]
      | apply b n ev =>
        simp only [trailStep]
        cases e : u.1.apply δ b n with
        | none => exact h.2
        | some r =>
          simp only []; split_ifs; swap; · exact h.2
          rw [St.apply] at e; split_ifs at e <;> obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp e <;>
          exact fun a m => .inr (of_decide_eq_true (List.mem_filter.mp m).2)
  obtain ⟨⟨R, -⟩, r⟩ := this (P.st0, [], []) ⟨⟨rep0 δ, by simp⟩, by simp [st0]⟩
  exact ⟨fun a m => (R.window a m).2, fun m h => of_decide_eq_true ((List.mem_filter (p := P.keepW δ _)).mp (R.ws ▸ h)).2, r⟩
end WitnessLedger.Par
/-- On schedules too, a surplus of one unit is Sup. -/
theorem BranchLedgers.Par.View.sup_one {W : Type} {P : BranchLedgers.Par W} (V : BranchLedgers.Par.View P) {cl : List P.Opening} (nd : cl.Nodup)
    (lv : ∀ o ∈ cl, BranchLedgers.Par.Live V.len V.ch V.ms o)
    (h : ((cl.map (·.v)).sum : ℕ) = BranchLedgers.Par.pool V.ch (V.ms.filter (·.t + P.mat < V.len)) + 1) : V.Sup cl := ⟨nd, lv, by omega⟩
namespace WitnessLedger.Toy
open Par Tm
/-- A note of value 10 that the spend did not pay for. -/
def o1 : P.Opening := ⟨φ.kd, 3, 4, 6, 7, 10, 0⟩
def on (ch : List P.Mined) (lg : Log P) : View P := ⟨9, ch.map (·, r.ports (90 + ·) 6), V.ms, lg, [o0, o1], [φ]⟩
/-- **Each event can occur on a chain that passes the native rules**, so only the proofs exclude it: a change of 10 from a pool of 9; one txid
twice, under new names; a fee above the cap; a spend from the 2-of-3 policy, one seat being unopened, with no approval. With one approval, or
with one more key revealed, the same spend is no theft. -/
theorem events : (let U := on [⟨8, {f with cm0 := o1.cm}⟩] []; Valid 9 U.ch U.ms ∧ U.Sup [o1]) ∧
    (let U := on [⟨7, f⟩, ⟨8, {f with nf0 := (2 * · + 1), nf1 := (2 * · + 7)}⟩] []; Valid 9 U.ch U.ms ∧ U.Dbl) ∧
    (let U := on [⟨8, {f with fee := 3}⟩] [(14, r)]; Valid 9 U.ch U.ms ∧ U.Dev) ∧
    (on V.ch []).Thf (fun y => y = 10 ∨ y = 14) ∧ ¬ (on V.ch [(14, r)]).Thf (fun y => y = 10 ∨ y = 14) ∧ ¬ (on V.ch []).Thf (· = 10) := by
  have no : ∀ lg (Hon : ℕ → Prop), (∀ i, Shows f i o0 → (on V.ch lg).Moved Hon φ f i o0 2) → ¬ (on V.ch lg).Thf Hon := by
    rintro lg Hon m ⟨_, a, o, b, -, x, c, i, s, h⟩
    obtain rfl := List.mem_singleton.mp a
    obtain rfl : x = ⟨8, f⟩ := List.mem_singleton.mp c
    have n : ∀ i < 3, ¬ Shows f i o1 := by decide +kernel
    rcases List.mem_pair.mp b with rfl | rfl
    · refine absurd (h {1, 2} fun p y => ?_) (by decide)
      rcases Finset.mem_insert.mp y with rfl | y
      · exact ⟨by decide, .inl fun x => nomatch x.1⟩
      · exact Finset.mem_singleton.mp y ▸ ⟨by decide, m i s⟩
    · exact n i s.1 s
  have v2 : Valid (P := P) 8 [⟨7, f⟩] V.ms := (valid_ext (v1.pre (l := 7) (by decide)) [f] []).mpr (by decide +kernel)
  refine ⟨⟨(valid_ext v1 [_] []).mpr (by decide +kernel), by simp, List.forall_mem_singleton.mpr ⟨2, ⟨8, by decide, by decide, by decide +kernel⟩,
      by decide +kernel⟩, by decide +kernel⟩, ⟨(valid_ext v2 [_] []).mpr (by decide +kernel), .inr (.inl ⟨⟨0, two_pos⟩, ⟨1, one_lt_two⟩, nofun, by decide +kernel⟩)⟩,
    ⟨(valid_ext v1 [_] []).mpr (by decide +kernel), _, .head _, _, .head _, by decide +kernel, .inr (.inl (by decide +kernel))⟩,
    ⟨φ, .head _, o0, .head _, rfl, _, .head _, 2, by decide +kernel, fun S h => ?_⟩, no _ _ fun i s => ?_, no _ _ fun _ _ => .inl fun x => nomatch x.2⟩
  · refine (Finset.card_le_card (t := {1}) fun p m => ?_).trans_lt (by decide)
    obtain ⟨l, x | ⟨_, x, -⟩⟩ := h p m
    · change p < 3 at l; interval_cases p
      exacts [absurd ⟨rfl, .inl rfl⟩ x, Finset.mem_singleton_self _, absurd ⟨rfl, .inr rfl⟩ x]
    · cases x
  · have n : ∀ i < 3, Shows f i o0 → i = 2 := by decide +kernel
    exact .inr ⟨r, .head _, by decide +kernel, n i s.1 s ▸ rfl⟩
end WitnessLedger.Toy
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine WitnessLedger WitnessLedger.Par WitnessLedger.Real Frame
namespace Wp
variable {W A O : Type}
/-- The calls l in turn, then o. -/
def calls (o : O) : List W → Wp W A O
  | [] => .done o
  | w :: l => .ask w fun _ => calls o l
/-- **The budget counts every call and every field once**, repeats included. -/
theorem costs_calls [Nonempty A] (c : W → ℕ) (o : O) : ∀ (l : List W) n m, (calls (A := A) o l).Costs c n m ↔ l.length ≤ n ∧ (l.map c).sum ≤ m
  | [], _, _ => by simp [calls, Costs]
  | w :: l, n, m => by simp only [calls, Costs, costs_calls c o l, forall_const, List.length_cons, List.map_cons, List.sum_cons]; omega
/-- Every program has a budget. -/
theorem costs_exist [Fintype A] (c : W → ℕ) (p : Wp W A O) : ∃ n m, ∀ n' ≥ n, ∀ m' ≥ m, p.Costs c n' m' := by
  induction p with
  | done => exact ⟨0, 0, fun _ _ _ _ => trivial⟩
  | coin k _ nx ih =>
    choose n m h using ih
    exact ⟨_, _, fun _ a _ b i => h i _ ((Finset.le_sup (Finset.mem_univ i)).trans a) _ ((Finset.le_sup (Finset.mem_univ i)).trans b)⟩
  | ask w nx ih =>
    choose n m h using ih
    exact ⟨Finset.univ.sup n + 1, Finset.univ.sup m + c w, fun _ a _ b => ⟨by omega, by omega, fun i => h i _
      ((Finset.le_sup (Finset.mem_univ i)).trans (by omega)) _ ((Finset.le_sup (Finset.mem_univ i)).trans (by omega))⟩⟩
/-- **The oracle is a random function**: two calls get one answer if they are equal, and independent answers if not; the table holds both. -/
theorem val_two [Fintype A] (μ : W → Law A) (w w' : W) (g : A → A → ℝ) :
    (Wp.ask w fun a => .ask w' fun b => .done (a, b)).val μ (fun tr o => ind (tr w = some o.1 ∧ tr w' = some o.2) * g o.1 o.2) (fun _ => none) =
      if w = w' then (μ w).E fun a => g a a else (μ w).E fun a => (μ w').E (g a) := by
  split_ifs with e
  · subst e; simp [val, ind]
  · simp [val, ind, e, Ne.symm e]
end Wp
section
variable {S : Sys} [Fintype S.Salt] [Fintype S.Hash] [Nonempty S.Hash] {G : Spec S} {O : Type}
/-- **With devices**, a call costs one, and an approval costs the device's calls for its type and header and twice its rounds. -/
theorem Pw.budget {P : Prover S} {n m} : (∀ w (nx : _ → Pw G P O), (∀ a, (nx a).Costs n m) → (Pw.ask w nx).Costs (n + 1) (m + (G.flds w).length)) ∧
    (∀ w (nx : _ → Pw G P O), ¬ (Pw.ask w nx).Costs 0 m) ∧ ∀ e (nx : _ → Pw G P O), let x := P.x e; let s := (G.ty P.id).size; let l := S.last P.id + 1
      ((∀ r, (nx r).Costs n m) → (Pw.press e nx).Costs (n + ((G.need x).length + s + 2 * l))
        (m + (((G.need x).map (·.1.length)).sum + (s - 1) + l * ((G.roots (G.sh x)).length + 1)))) ∧ ((Pw.press e nx).Costs n m → 2 * l ≤ n) :=
  ⟨fun _ _ h => ⟨by omega, by omega, by simpa using h⟩, fun _ _ h => lt_irrefl _ h.1, fun e _ =>
    ⟨fun h => ⟨_, _, n, m, Spec.ready_costs e, (add_comm _ _).le, (add_comm _ _).le, h⟩, fun ⟨_, _, _, _, _, h, _⟩ => by omega⟩⟩
/-- The same for devices of several types. -/
theorem BranchTops.Pw.budget {P : BranchTops.Crew S} {n m} : (∀ w (nx : _ → BranchTops.Pw G P O), (∀ a, (nx a).Costs n m) → (BranchTops.Pw.ask w nx).Costs (n + 1) (m + (G.flds w).length)) ∧
    (∀ w (nx : _ → BranchTops.Pw G P O), ¬ (BranchTops.Pw.ask w nx).Costs 0 m) ∧ ∀ e (nx : _ → BranchTops.Pw G P O), let x := (P.at e.1).x e.2; let s := (G.ty (P.at e.1).id).size; let l := S.last (P.at e.1).id + 1
      ((∀ r, (nx r).Costs n m) → (BranchTops.Pw.press e nx).Costs (n + ((G.need x).length + s + 2 * l))
        (m + (((G.need x).map (·.1.length)).sum + (s - 1) + l * ((G.roots (G.sh x)).length + 1)))) ∧ ((BranchTops.Pw.press e nx).Costs n m → 2 * l ≤ n) :=
  ⟨fun _ _ h => ⟨by omega, by omega, by simpa using h⟩, fun _ _ h => lt_irrefl _ h.1, fun e _ =>
    ⟨fun h => ⟨_, _, n, m, Spec.ready_costs e.2, (add_comm _ _).le, (add_comm _ _).le, h⟩, fun ⟨_, _, _, _, _, h, _⟩ => by omega⟩⟩
end
/-- **Without proofs the bound fails**: if the test of evidence passes a bundle that takes value out of an empty pool, the event of the bounds occurs. -/
theorem Bare.bad_unproved {S : Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash} (Y : Bare is P) {f : P.Form} (v : Valid 1 [⟨0, f⟩] [])
    (fm : Y.G.tx f.sd f.parts) (tp : P.tins f.sd.rest = []) (out : 0 ≤ f.sd.vbal) {o : Out F P} (e : o.lg = [] ∧ o.claims = [] ∧ o.named = [] ∧ o.files = []) :
    Y.Bad [.apply [f] [] fun _ => true] o ∧ ¬ Y.Bad [.apply [f] [] fun _ => false] o := by
  obtain ⟨⟨s, xs⟩, a⟩ := Option.isSome_iff_exists.mp (((rep0 Y.δ).apply [f] []).2 v)
  obtain ⟨-, x, -⟩ := ((rep0 Y.δ).apply [f] []).1 _ a
  have := (v.each _ (.head _)).fee0
  dsimp only at x this
  constructor <;> simp only [Bare.Bad, trail, List.foldl, trailStep, a, e, x]
  · refine ⟨⟨⟨by simp [View.ch, block, tp], by simp [View.ch, block]; omega⟩, by simpa [View.ch, block], nofun, nofun, nofun⟩, .inl ⟨.nil, nofun, ?_⟩⟩
    simp [View.ch, block, pool, minted]; omega
  · simp [View.Sup, View.Dbl, Dbl, View.Dev, View.ch, pool]
/-- On bytes there is such a bundle, of 2^50, wherever the remaining tests pass. -/
theorem unproved_exists {L : Type} [Field L] (V : Side L) (cap : (V.cap 0 0).isSome) (ok : ∀ s ps, V.ok 0 s ps 0 1 = true) (tp : V.tins (0, []) = []) :
    ∃ f : V.par.Form, Valid 1 [⟨0, f⟩] [] ∧ V.fm.tx f.sd f.parts ∧ V.tins f.sd.rest = [] ∧ f.sd.vbal = 2 ^ 50 := by
  let c : Wd 62 := ⟨zero 62, zero_len _⟩
  obtain ⟨K, k⟩ := Option.isSome_iff_exists.mp cap
  refine ⟨⟨⟨0, 2, 1, 2 ^ 50, (0, []), [1], [c], [V.par.lam [], V.par.lam []]⟩, 0, 1, c, (· + 1), 0, [[], []]⟩,
    (valid_ext (rep0 0).valid [_] []).mpr ⟨⟨List.forall_mem_singleton.mpr ⟨le_rfl, (by decide : 0 < 0 + 4096), one_pos, (by decide : 1 < 2 ^ 51),
      (by decide : (2 ^ 50 : ℤ).natAbs < 2 ^ 51), le_rfl, (by decide : 2 < 2 ^ 12), rfl, (by decide : 1 = (2 + 1) / 2), fun _ _ _ => rfl, (by decide : 0 / 2 ^ 15 + 1 < 2 ^ 10), ⟨K, k, (Nat.zero_div _).trans_le (Nat.zero_le _)⟩, ok _ _, rfl⟩, by simp [minted], nofun⟩, nofun, ?_⟩,
    ⟨by simp, by simp, by simp, (by decide : (2 ^ 50 : ℤ).natAbs < 2 ^ 51), ⟨(by decide : 1 = (2 + 1) / 2), by simp⟩, rfl, rfl, by simp [Side.fm], by simp [Side.fm]⟩, tp, rfl⟩
  simp [slots, block, Mined.slots, Mined.slot, Passes, filed, era, ix, pb, st0, List.range_succ]
/-- **The figures**: rows with ideal oracles, by cap in bytes, room K = 13 j, tenths of bits and level; and their work factors. -/
theorem figures : (∀ z ∈ [(60, 455, 1111, (1 / 2 : ℝ)), (60, 468, 1014, 1 / 2 ^ 20), (64, 468, 1163, 1 / 2), (64, 468, 1049, 1 / 2 ^ 20),
      (60, 0, 1127, 1 / 2), (60, 0, 1032, 1 / 2 ^ 20), (64, 0, 1189, 1 / 2), (64, 0, 1049, 1 / 2 ^ 20)],
      ∃ r ∈ srows, (r.cap, r.K, r.bits, r.level) = z ∧ r.ch = 1 ∧ r.W r.dg = 0.7071 * 2 ^ 240 ∧
        (r.W r.cm, r.W 64) = if z.1 = 60 then (0.7071 * 2 ^ 240, 0.7071 * 2 ^ 240) else (0.7071 * 2 ^ 248, 2 ^ 255)) ∧
    ∀ z ∈ [(60, 1202, (1 / 2 : ℝ)), (60, 1068, 1 / 2 ^ 20), (64, 1239, 1 / 2), (64, 1068, 1 / 2 ^ 20)],
      ∃ c ∈ crows, (c.cap, c.bits, c.level) = z ∧ c.ch = 1 ∧ c.W 60 = 0.7071 * 2 ^ 240 ∧ c.W 62 = 0.7071 * 2 ^ (if z.1 = 60 then 240 else 248) := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨⟨⟨s35_60_1a, ?_, ?_⟩, ⟨i36d, ?_, ?_⟩, ⟨i36a, ?_, ?_⟩, ⟨s36_64_1b, ?_, ?_⟩, ⟨n0_60_1a, ?_, ?_⟩, ⟨n0_60_1b, ?_, ?_⟩, ⟨n0_64_1a, ?_, ?_⟩, n0_64_1b, ?_, ?_⟩,
    ⟨_, .head _, ?_⟩, ⟨_, .tail _ (.head _), ?_⟩, ⟨_, .tail _ (.tail _ (.head _)), ?_⟩, _, .tail _ (.tail _ (.tail _ (.head _))), ?_⟩
  all_goals first | (simp [srows, nrows]; done) | norm_num [NRow.W, CRow.W, wf, s35_60_1a, i36d, i36a, s36_64_1b, n0_60_1a, n0_60_1b, n0_64_1a, n0_64_1b,
    r31_60_1b, r31_64_1a]
end LoggedLedger
