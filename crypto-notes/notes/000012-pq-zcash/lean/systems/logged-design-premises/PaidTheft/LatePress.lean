import Premises.OneApprovalRuns
import PayingToy.MineFromEmpty
/-! Parties that first run any program whose leaf calls avoid the device's clear part, then ask for one approval. -/
open Finset Module Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car WitnessLedger WitnessLedger.Par Prog
variable {S : Sys} [Fintype S.Salt] [Fintype S.Hash] [Nonempty S.Hash]
namespace Prover
variable {P : Prover S} {Gb O Out : Type} [Fintype Gb] (c0 : S.Cl) (D : O → Prop)
/-- No query with the clear part c0. -/
def Clear (tb : Table S.Qry S.Ans Gb) : Prop := ∀ id i p d, tb (.step id i p d c0) = none
/-- Coins and queries without c0, then at most one press. -/
inductive Late : P.Adv Gb O → Prop
  | once {A} : OnePress D A → Late A
  | coin {n μ nx} : (∀ i, Late (nx i)) → Late (.coin n μ nx)
  | query {q nx} : #{x | S.Field x q} ≤ 2 → (∀ id i p d, q ≠ .step id i p d c0) → (∀ a, Late (nx a)) → Late (.query q nx)
variable {c0 D} {fin : Option O → List (P.Req × S.Root) → Out} {fl : S.Ask → Law (Gb × S.Ans)} {K : Table S.Qry S.Ans Gb → Out → ℝ}
local notation "V" => Prog.val S.oracle fl K
variable (c0 fl K) in
def Calm' (impl : P.Impl Gb Out) : Prop := ∀ e stop k tb, Clear c0 tb → (∀ rt r tb, V (k rt r) tb ≤ 0) → V (impl e stop k) tb ≤ 0
variable (hc : ∀ τ, P.cl τ = c0)
include hc
theorem Clear.qry {tb : Table S.Qry S.Ans Gb} (h : Clear c0 tb) (i p t) : tb (P.qry i p t) = none := by rw [Prover.qry, hc]; exact h _ _ _ _
theorem view_calm' (leaf l v) : Calm' c0 fl K (P.fromView leaf l v) := fun e stop k tb c h => by
  simp only [fromView, val_draw]
  exact Law.E_le _ fun _ => Law.E_le _ fun _ => Law.E_le _ fun _ => loop_new (fun _ _ => h _ _) _ _ _ _ _ fun _ _ _ _ => c.qry hc _ _ _
theorem mid_calm' (coins leaf) : Calm' c0 fl K (P.mid coins leaf) := fun e stop k tb c h => by
  simp only [mid, val_draw, val_chals]
  exact (EC_mono _ _ fun _ _ => Law.E_le _ fun _ => view_calm' hc _ _ _ _ _ _ _ c h).trans_eq (EC_const _ _ _)
theorem sim_calm' : Calm' c0 fl K P.sim := fun e stop k tb c h => by
  simp only [sim, val_draw, val_chals]
  exact (EC_mono _ _ fun _ _ => Law.E_le _ fun _ => view_calm' hc _ _ _ _ _ _ _ c h).trans_eq (EC_const _ _ _)
theorem shadow_calm' {K : Table S.Qry S.Ans Gb → Prop → ℝ} : Calm' c0 fl K (P.shadow P.kl P.first) := fun e stop k tb c h => by
  simp only [shadow, val_draw, val_chals, Prog.val, first, c.qry hc, Option.isSome_none, Bool.false_eq_true, if_false]
  exact (EC_mono _ _ fun _ _ => Law.E_le _ fun _ => Law.E_le _ fun _ => Law.E_le _ fun _ => Law.E_le _ fun _ => Law.E_le _ fun _ =>
    loop_new (fun _ _ => h _ _) _ _ _ _ _ fun _ _ _ _ => c.qry hc _ _ _).trans_eq (EC_const _ _ _)
omit hc
theorem Late.val (k : ∀ tb o hs, D o → K tb (fin (some o) hs) ≤ 0) {impl} (c : Calm' c0 fl K impl) {A : P.Adv Gb O} (h : Late c0 D A) :
    ∀ tb, Clear c0 tb → V (A.run fin impl []) tb ≤ 0 := by
  induction h with
  | once h =>
    intro tb u
    induction h with
    | done d => exact k _ _ _ d
    | coin _ ih => exact Law.E_le _ ih
    | press h => exact c _ _ _ _ u fun _ r _ => (h r).val k _ _
  | coin _ ih => exact fun _ u => Law.E_le _ fun i => ih i _ u
  | @query q _ _ n _ ih =>
    intro tb u
    have up : ∀ a, Clear c0 (Function.update tb q a) := fun a _ _ _ _ => (Function.update_of_ne (n _ _ _ _).symm _ _).trans (u _ _ _ _)
    simp only [Adv.run, Prog.val]
    cases tb q
    exacts [add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (S.oracle.γ1 _)) (Law.E_le _ fun _ => ih _ _ (up _)))
      (mul_nonpos_of_nonneg_of_nonpos (S.oracle.γ0 _) (Law.E_le _ fun _ => ih _ _ (up _))), ih _ _ u]
theorem Late.runs {A : P.Adv Gb O} (h : Late c0 D A) : ∀ tb L o, Runs (A.run fin P.sim []) tb L o →
    ∃ x hs, o = fin x hs ∧ (∀ y ∈ x, D y) ∧ (hs = [] ∨ ∃ e κ lv, hs = [(e, P.root e κ lv)]) := by
  induction h with
  | once h => exact h.runs
  | coin _ ih => exact fun _ _ _ ⟨i, r⟩ => ih i _ _ _ r
  | query _ _ _ ih => exact fun _ _ _ ⟨a, _, _, r, _⟩ => ih a _ _ _ r
theorem Late.asks {A : P.Adv Gb O} (h : Late c0 D A) : ∀ n, A.Asks n → (A.run fin P.sim []).Asks (fun q => #{x | S.Field x q.1} ≤ 2) n := by
  induction h with
  | once h => exact h.asks
  | coin _ ih => exact fun _ a i => ih i _ (a i)
  | query f _ _ ih => exact fun _ a => ⟨f, a.1, fun x => ih x _ (a.2 x)⟩
end Prover
open Prover
section
variable {G : Spec S} {P : Prover S} {O O' Out : Type}
/-- Run p, then f. -/
def Pw.lift (f : O' → Pw G P O) : Wp G.W G.A O' → Pw G P O
  | .done o => f o
  | .coin n ν nx => .coin n ν fun i => lift f (nx i)
  | .ask w nx => .ask w fun a => lift f (nx a)
/-- Run p, ask the device, drop its answer and output what p gave. -/
def Pw.thenPress (p : Wp G.W G.A O) (e : P.Req) : Pw G P O := Pw.lift (fun o => .press e fun _ => .done o) p
theorem Pw.lift_costs {f : O' → Pw G P O} {n' m'} (h : ∀ o n m, n' ≤ n → m' ≤ m → (f o).Costs n m) (p : Wp G.W G.A O') :
    ∀ n m, p.Costs (fun w => (G.flds w).length) n m → (Pw.lift f p).Costs (n + n') (m + m') := by
  induction p with
  | done => exact fun _ _ _ => h _ _ _ (by omega) (by omega)
  | coin _ _ _ ih => exact fun _ _ c i => ih i _ _ (c i)
  | ask w _ ih =>
    intro n m ⟨a, b, c⟩
    dsimp only at b c
    refine ⟨by omega, by omega, fun x => ?_⟩
    rw [show n + n' - 1 = n - 1 + n' by omega, show m + m' - (G.flds w).length = m - (G.flds w).length + m' by omega]
    exact ih x _ _ (c x)
theorem Pw.lift_all {f : O' → Pw G P O} {A D} (h : ∀ o, A o → (f o).All D) (p : Wp G.W G.A O') : p.Outs A → (Pw.lift f p).All D := by
  induction p with
  | done => exact h _
  | coin _ _ _ ih => exact fun c i => ih i (c i)
  | ask _ _ ih => exact fun c i => ih i (c i)
theorem Pw.lift_real {f : O' → Pw G P O} {fin : Option O → _ → Out} {coins hs k} (p : Wp G.W G.A O') : ∀ tr,
    ((Pw.lift f p).real fin coins hs).val (fun _ => G.μ) k tr = p.val (fun _ => G.μ) (fun tb o => ((f o).real fin coins hs).val (fun _ => G.μ) k tb) tr := by
  induction p with
  | done => exact fun _ => rfl
  | coin _ ν _ ih => exact fun tr => Law.E_congr _ fun i => ih i tr
  | ask w _ ih => intro tr; simp only [Pw.lift, Pw.real, Wp.val, ih]
/-- A call that is no leaf call with the clear part c0. -/
def Spec.Off (G : Spec S) (c0 : S.Cl) (w : G.W) : Prop := ∀ k i p d, w ≠ .leaf k i p d c0
theorem late_flat (lf : ∀ id, S.leaf id) {c0} (g : G.calls.Tab → O → O') (e : P.Req) {A} (p : Wp G.W G.A O) : ∀ n, p.Within (G.Off c0) n → p.Outs A →
    ∀ tr tm, Late c0 (fun x => ∃ tr o, A o ∧ x = g tr o) ((Pw.thenPress p e).flat g tr tm) := by
  induction p with
  | done o =>
    exact fun _ _ a tr tm => .once (via_once (X := G.calls) (by
      rintro (_ | k) tr tm
      exacts [.done ⟨_, _, a, rfl⟩, .press fun _ => via_after (X := G.calls) (fun _ _ _ => Spec.two lf) (fun _ _ _ => .done ⟨_, _, a, rfl⟩) _ _ _]) _ (ready_only e) _ _)
  | coin _ _ _ ih => exact fun n w a tr tm => .coin fun i => ih i n (w i) (a i) tr tm
  | ask w nx ih =>
    intro n u a tr tm
    change Late _ _ (G.calls.via (fun a => (Pw.thenPress (nx a) e).flat g) (@Wp.ask G.calls.W G.calls.A _ w .done) tr tm)
    rw [Calls.via.eq_def]
    dsimp only
    cases tr w with
    | some x => exact ih x _ (u.2.2 x) (a x) _ _
    | none =>
      simp only [Option.elim_none]
      split_ifs with x
      · refine .query (Spec.two lf x.choose_spec.1) (fun id i p d q => ?_) fun _ => .coin fun _ => ih _ _ (u.2.2 _) (a _) _ _
        have m : G.Means _ w _ := q ▸ x.choose_spec.1
        cases m with
        | l0 => exact u.1 _ _ _ _ rfl
        | l1 => exact u.1 _ _ _ _ rfl
        | n0 n => exact n (lf _)
        | n1 n => exact n (lf _)
      · exact .coin fun _ => ih _ _ (u.2.2 _) (a _) _ _
/-- The calls of a device are not those of a seal. -/
def Spec.Plain (G : Spec S) (w : G.W) : Prop := ∀ l, w ≠ .other l
/-- The real device answers: from a table without its calls, the run ends on o with one entry, on a larger table. -/
theorem press_real {c0} (hc : ∀ τ, P.cl τ = c0) {fin : Option O → _ → Out} {coins} (e : P.Req) (o : O) (ok : G.full (P.x e) ∧ G.need (P.x e) = [])
    {E : G.calls.Tab → Out → Prop} {tb : G.calls.Tab} (fr : ∀ k i p d, tb (.leaf k i p d c0) = none)
    (h : ∀ tb' rt, Wp.Ext G.Plain tb tb' → E tb' (fin (some o) [(e, rt)])) :
    1 ≤ ((Pw.press (G := G) e fun _ => .done o).real fin coins []).val (fun _ => G.μ) (fun tb o => ind (E tb o)) tb := by
  let I := fun (j : ℕ) (t : G.calls.Tab) => Wp.Ext G.Plain tb t ∧ ∀ k i p d, j ≤ i → t (.leaf k i p d c0) = none
  have ge : ∀ {α : Type} [Fintype α] (ν : Law α) {f : α → ℝ}, (∀ a, 1 ≤ f a) → 1 ≤ ν.E f := fun ν _ x => (ν.E_const 1).ge.trans (ν.E_mono x)
  have rd : ∀ k rt msg n prev τ (c : List S.Chal) t, c.length + n ≤ S.last P.id + 1 → I c.length t →
      1 ≤ (G.calls.rounds P (G.round P k) (fin none [(e, rt)]) msg (fun _ _ => .done (fin (some o) [(e, rt)])) n prev τ c).val (fun _ => G.μ)
        (fun tb o => ind (E tb o)) t := fun k rt msg n => by
    induction n with
    | zero => exact fun _ _ _ t _ i => (ind_pos (h t rt i.1)).ge
    | succ n ih =>
      intro prev τ c t l i
      have z : t (G.round P k c.length prev τ) = none := by rw [Spec.round, hc]; exact i.2 _ _ _ _ le_rfl
      change 1 ≤ (t (G.round P k c.length prev τ)).elim _ _
      rw [z]
      have co := G.coins P.id c.length (by omega) fun x => ind (x ≠ none)
      rw [P.plain, pow_zero, sub_self, zero_mul, zero_add, one_mul, Law.E_congr _ (g := fun _ => 1) (fun _ => ind_pos (Option.some_ne_none _)), Law.E_const] at co
      refine co.ge.trans (Law.E_mono _ fun a => ?_)
      change ind (G.calls.read (P.qry c.length prev τ) a ≠ none) ≤ _
      dsimp only
      cases G.calls.read (P.qry c.length prev τ) a with
      | none => exact (ind_neg (by simp)).le.trans (ind_nonneg _)
      | some x =>
        refine (ind_le_one _).trans (ih _ _ _ _ (by simp; omega) ⟨i.1.trans (.update z nofun a), fun k' j p d u => ?_⟩)
        rw [List.length_cons] at u
        exact (Function.update_of_ne (fun q => by have := (Wq.leaf.inj q).2.1; omega) _ _).trans (i.2 _ _ _ _ (by omega))
  have con : ∀ l ks (nx : G.A → Wp G.W G.A Out) t, I 0 t → (∀ a t, I 0 t → 1 ≤ (nx a).val (fun _ => G.μ) (fun tb o => ind (E tb o)) t) →
      1 ≤ (Wp.ask (.con l ks) nx).val (fun _ => G.μ) (fun tb o => ind (E tb o)) t := fun l ks nx t i x => by
    change 1 ≤ (t (.con l ks)).elim _ _
    cases z : t (.con l ks) with
    | some a => exact x a t i
    | none => exact ge _ fun a => x a _ ⟨i.1.trans (.update z nofun a), fun _ _ _ _ u => (Function.update_of_ne (by intro q; cases q) _ _).trans (i.2 _ _ _ _ u)⟩
  have ev : ∀ (f : Option S.Link → Wp G.W G.A Out) (u : Tm G.Lb) (k : _ → Wp G.W G.A (Option S.Link)) t, I 0 t →
      (∀ x t, I 0 t → 1 ≤ ((k x).bind f).val (fun _ => G.μ) (fun tb o => ind (E tb o)) t) →
      1 ≤ ((G.ev u k).bind f).val (fun _ => G.μ) (fun tb o => ind (E tb o)) t := fun f u => by
    induction u with
    | c0 => exact fun _ _ i x => con _ _ _ _ i fun _ => x _
    | c1 _ _ a => exact fun _ _ i x => a _ _ i fun _ _ i => con _ _ _ _ i fun _ => x _
    | c2 _ _ _ a b => exact fun _ _ i x => a _ _ i fun _ _ i => b _ _ i fun _ _ i => con _ _ _ _ i fun _ => x _
  refine ev _ _ _ _ ⟨.refl _, fun _ _ _ _ _ => fr _ _ _ _⟩ fun k t i => ?_
  rw [if_pos ok.1, ok.2]
  exact ge _ fun _ => ge _ fun _ => ge _ fun _ => rd _ _ _ _ _ _ [] _ (by simp) i
end
section
open Seal
variable {B K K' Yy J Bk : Type} [Field K] [Fintype K] [Algebra F2 K] [Field B] [Fintype B] [Algebra B K] [Field K'] [Fintype K']
  [Algebra F2 K'] [CharP K' 2] [Fintype Yy] [DecidableEq Yy] [Fintype J] {F : Fmt S} {is : F.Is} {P : Par S.Hash} {Z : Reads (F.heads is) P}
/-- Types.mine, with no leaf call on the clear part ν 0, and an end that holds on larger tables. -/
theorem Types.mine0 (Θ : Types K B K' Yy J ℕ (List Bk) Z) (d0 : Data F) {G : Spec S} (hon : Θ.Honest') (L L' : Lp G) (ν : ℕ ↪ S.Cl)
    (sh : S.Rec → S.Rec → Θ.Sh) (met : ∀ r r', L.Gives r → L'.Gives r' → Θ.Met (sh r r') ∧ (GroupPlan.bits (Θ.ord (sh r r').1.1) 5).length ≤ 2 ^ 20)
    {O : Type} (out : S.Rec → S.Rec → O) (idle : O) : ∃ m, let c := Θ.closer' d0 G m; let W := Θ.wide' d0 G m
    ∃ p : Wp W.W W.A O, p.Costs (fun w => (W.flds w).length) (2 ^ 101) (2 ^ 102) ∧ p.Within (W.Off (ν 0)) (2 ^ 101) ∧
      p.Outs (fun o => o = idle ∨ ∃ r r', L.Gives r ∧ L'.Gives r' ∧ o = out r r') ∧
      ∀ k : W.calls.Tab → O → Prop, (∀ tb r r', L.Gives r → L'.Gives r' → W.Asked tb r → W.Asked tb r' →
        (∀ y z, Θ.At (sh r r') y z → c.seals.V9 (tb ∘ c.call) y) → k tb (out r r')) →
      1 - 1 / 2 ^ 8 ≤ p.val (fun _ => W.μ) (fun tb o => ind (k tb o)) fun _ => none := by
  let μ : ℕ ↪ S.Cl := Function.Embedding.trans ⟨fun n => if n % 2 = 1 then n + 1 else n - 1, fun a b e => by dsimp only at e; split_ifs at e <;> omega⟩ ν
  have m1 : ∀ n, μ (2 * n + (1 : Fin 2)) = ν (2 * (n + 1) + (0 : Fin 2)) := fun n => congrArg ν (if_pos (by simp))
  have m0 : μ (2 * 0 + (0 : Fin 2)) = ν 0 := rfl
  let M := fun (L : Lp G) (ν : ℕ ↪ S.Cl) => {r | Made L.id L.hd L.nv (fun l n => (L.dg l, ν (2 * n + (1 : Fin 2)))) (2 ^ (32 + 1 + 13)) r ∧ L.Gives r}
  have f : ∀ L ν, (M L ν).Finite := fun L ν => (Made.finite L.id L.hd L.nv (fun l n => (L.dg l, ν (2 * n + (1 : Fin 2)))) (2 ^ (32 + 1 + 13))).subset fun _ h => h.1
  obtain ⟨m, h⟩ := Θ.shut d0 G hon ((f L ν).image2 sh (f L' μ)) (by rintro _ ⟨r, a, r', b, rfl⟩; exact met r r' a.2 b.2)
  refine ⟨m, ?_⟩
  intro c W
  let Q := fun (tb : W.calls.Tab) (z : S.Rec × S.Rec) => L.Gives z.1 ∧ L'.Gives z.2 ∧ W.Asked tb z.1 ∧ W.Asked tb z.2 ∧
    ∀ y i, Θ.At (sh z.1 z.2) y i → c.seals.V9 (tb ∘ c.call) y
  have r : Wp.Reach (fun _ => W.μ) (fun w => (W.flds w).length ≤ 2 ∧ W.Off (ν 0) w) (fun _ => none) (2 ^ 101) (1 / 2 ^ 8) fun tb => ∃ z, Q tb z :=
    ((L.reach ν 1 _ m _ fun _ _ _ _ _ => rfl).bind (fun _ x => ⟨x.1, fun _ _ _ _ e => absurd (x.2.2 _ _ _ _ 0 0 e) (by decide)⟩) (by positivity) fun t1 g1 ⟨r, a1, a2, a3⟩ =>
      (L'.reach μ 1 _ m t1 fun _ _ _ _ n => g1.2 _ fun x => absurd (x.2.2 _ _ _ _ _ _ (by rw [m1])) (by decide)).bind
        (fun _ x => ⟨x.1, fun _ _ _ _ e => absurd (x.2.2 _ _ _ _ 0 0 (m0 ▸ e)) (by decide)⟩) (by positivity)
        fun t2 g2 ⟨r', b1, b2, b3⟩ => (h _ ⟨r, ⟨a1, a2⟩, r', ⟨b1, b2⟩, rfl⟩ t2 fun l => (g2.2 _ fun x => x.2.1 l rfl).trans (g1.2 _ fun x => x.2.1 l rfl)).mono
          (by rintro _ ⟨_, rfl⟩; exact ⟨Nat.zero_le _, nofun⟩) le_rfl le_rfl fun t3 g3 v => ⟨(r, r'), a2, b2, (a3.grow g2).grow g3, b3.grow g3, v⟩).le
      (by norm_num) (by norm_num)
  obtain ⟨p, a, b, e⟩ := r.run fun tb => (pick (Q tb)).elim idle fun z => out z.1 z.2
  have om : ∀ {A A' : O → Prop}, (∀ o, A o → A' o) → ∀ p : Wp W.W W.A O, p.Outs A → p.Outs A' := fun k p => by
    induction p with
    | done => exact k _
    | coin _ _ _ ih => exact fun h i => ih i (h i)
    | ask _ _ ih => exact fun h i => ih i (h i)
  refine ⟨p, a.costs (fun _ => And.left) (by norm_num), a.mono (fun _ => And.right) le_rfl, om ?_ _ b, fun k hk => e k fun tb _ q => ?_⟩
  · rintro _ ⟨tb, rfl⟩
    cases x : pick (Q tb) with
    | none => exact .inl rfl
    | some z => exact .inr ⟨_, _, (pick_mem x).1, (pick_mem x).2.1, rfl⟩
  · rw [pick, dif_pos q]
    obtain ⟨x1, x2, x3, x4, x5⟩ := q.choose_spec
    exact hk _ _ _ x1 x2 x3 x4 x5
end
end LoggedLedger
