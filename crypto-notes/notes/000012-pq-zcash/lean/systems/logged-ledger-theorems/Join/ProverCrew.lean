import Join.Raid
/-! Devices of several types: the simulation and the lift to calls, with one prover a type. This generalizes the definitions of Join/Raid.lean. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger.BranchTops
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car TapeTheorems.CompiledLine.Sys Prog Prover Calls
/-- One prover a type. -/
structure Crew (S : Sys) [Fintype S.Salt] where
  I : Type
  «at» : I → Prover S
variable {S : Sys} [Fintype S.Salt] [Fintype S.Hash] [Nonempty S.Hash] {Gb Out : Type} [Fintype Gb]
namespace Crew
variable (P : Crew S)
abbrev Req := Σ j, (P.at j).Req
abbrev Coins := ∀ j, (P.at j).Req → Law (P.at j).Rc
abbrev Impl (Gb Out : Type) := ∀ j, (P.at j).Impl Gb Out
abbrev x (e : P.Req) := (P.at e.1).x e.2
abbrev y (e : P.Req) := (P.at e.1).y e.2
abbrev root (e : P.Req) := (P.at e.1).root e.2
abbrev first (e : P.Req) := (P.at e.1).first e.2
noncomputable def real (c : P.Coins) (h : Bool) : P.Impl Gb Out := fun j => (P.at j).real (c j) h
noncomputable def mid (c : P.Coins) (leaf : P.I × S.Sym → Law S.Hash) : P.Impl Gb Out := fun j => (P.at j).mid (c j) fun s => leaf (j, s)
noncomputable def hashLeaf (z : P.I × S.Sym) := (P.at z.1).hashLeaf z.2
noncomputable def sim : P.Impl Gb Out := fun j => (P.at j).sim
noncomputable def shadow {α : P.I → Type} [∀ j, Fintype (α j)] (ν : ∀ j, Law (α j)) (qf : ∀ e : P.Req, ((P.at e.1).Pos → S.Hash) → α e.1 → S.Qry) :
    P.Impl Gb Prop :=
  fun j => (P.at j).shadow (ν j) fun e => qf ⟨j, e⟩
def Z1 (c : P.Coins) : Prop := ∀ j, (P.at j).Z1 (c j)
/-- All other parties. The output may read the list of presses. -/
inductive Adv (P : Crew S) (Gb O : Type) where
  | done (o : O)
  | coin (n : ℕ) (μ : Law (Fin n)) (next : Fin n → Adv P Gb O)
  | query (q : S.Qry) (next : Option Gb × S.Ans → Adv P Gb O)
  | press (e : P.Req) (next : (P.at e.1).Resp → Adv P Gb O)
variable {P} {O : Type} (fin : Option O → List (P.Req × S.Root) → Out)
def Adv.run (impl : P.Impl Gb Out) : P.Adv Gb O → List (P.Req × S.Root) → Pg S Gb Out
  | .done o, hs => .done (fin (some o) hs)
  | .coin n μ nx, hs => .coin n μ fun i => (nx i).run impl hs
  | .query q nx, hs => .ask (q, none) fun a => (nx a).run impl hs
  | .press e nx, hs => impl e.1 e.2 (fun rt => fin none ((e, rt) :: hs)) fun rt r => (nx r).run impl ((e, rt) :: hs)
/-- At most n queries, a press counting one a round. -/
def Adv.Asks : P.Adv Gb O → ℕ → Prop
  | .done _, _ => True
  | .coin _ _ nx, n => ∀ i, (nx i).Asks n
  | .query _ nx, n => 0 < n ∧ ∀ a, (nx a).Asks (n - 1)
  | .press e nx, n => S.last (P.at e.1).id + 1 ≤ n ∧ ∀ a, (nx a).Asks (n - (S.last (P.at e.1).id + 1))

variable (P) in
/-- Programmed queries are of the type; a first one is that of a press in hs; a later one holds a programmed link. -/
def Marked (p0 : Option S.Qry) (L : List (S.Ask × S.Ans)) (hs : List (P.Req × S.Root)) : Prop := ∀ q ρ a, ((q, some ρ), a) ∈ L →
  some q = p0 ∨ (∃ z ∈ hs, (∃ κ lv, z.2 = P.root z.1 κ lv) ∧ q = (P.at z.1.1).qry 0 (.inl (P.x z.1)) (.first (P.y z.1) z.2)) ∨
    ∃ j i lk τ, q = (P.at j).qry i (.inr lk) τ ∧ ∃ q' ρ' ρ'', ((q', some ρ'), lk, ρ'') ∈ L
theorem Marked.programs {L hs} (m : P.Marked none L hs) : Programs L := fun q ρ a y => by
  rcases m q ρ a y with u | ⟨z, -, -, rfl⟩ | ⟨j, i, lk, t, rfl, w⟩
  exacts [(nomatch u), ⟨_, _, _, _, _, rfl, (P.at _).leaf, by simp⟩, ⟨_, _, _, _, _, rfl, (P.at _).leaf, fun _ e => Sum.inr.inj e ▸ w⟩]
noncomputable def Adv.draw {Gb α : Type} [Fintype α] (ν : Law α) (nx : α → P.Adv Gb O) : P.Adv Gb O :=
  .coin _ (ν.map (Fintype.equivFin α)) fun i => nx ((Fintype.equivFin α).symm i)
variable {O' A Pos Col Str : Type}
  [Fintype A] [Inhabited Col] {V : Wires A Pos Col Str} {D : V.Tab → O' → Prop} {ts : V.Tab} {n : ℕ}
variable (V) in
/-- As Wires.Lazy, for the parties beside the devices. -/
inductive Adv.Lazy (D : V.Tab → O → Prop) : P.Adv Gb O → V.Tab → ℕ → Prop
  | done {o ts n} : D ts o → Lazy D (.done o) ts n
  | coin {k μ nx ts n} : (∀ i, Lazy D (nx i) ts n) → Lazy D (.coin k μ nx) ts n
  | query {q nx ts n n'} : n < n' → (∀ a, Lazy D (nx a) ts n) → Lazy D (.query q nx) ts n'
  | press {e : P.Req} {nx ts n n'} : n + (S.last (P.at e.1).id + 1) ≤ n' → (∀ a, Lazy D (nx a) ts n) → Lazy D (.press e nx) ts n'
  | call {nx : A → _} {ts n n'} (w) : ts w = none → n < n' → (∀ a, Lazy D (nx a) (Function.update ts w (some a)) n) →
      Lazy D (.coin _ (V.ν.map (Fintype.equivFin A)) fun i => nx ((Fintype.equivFin A).symm i)) ts n'
theorem Adv.Lazy.run {D0 : V.Tab → O → Prop} {fin : Option O → _ → O'} (d1 : ∀ ts o hs, D0 ts o → D ts (fin (some o) hs))
    (d0 : ∀ ts hs, D ts (fin none hs)) {a : P.Adv Gb O} (h : a.Lazy V D0 ts n) : ∀ hs, V.Lazy D (a.run fin P.sim hs) ts n := by
  induction h with
  | done x => exact fun _ => .done (d1 _ _ _ x)
  | coin _ ih => exact fun _ => .coin fun i => ih i _
  | query lt _ ih => exact fun _ => .ask lt fun a => ih a _
  | press le _ ih => exact fun _ => (sim_lazy (fun _ => d0 _ _) fun _ r => ih r _).mono le
  | @call nx _ _ _ w x lt _ ih => exact fun hs => .call (nx := fun a => (nx a).run fin P.sim hs) w x lt fun a => ih a _
end Crew
section
variable {P : Crew S} {O : Type} (fin : Option O → List (P.Req × S.Root) → Out)
variable {fl : S.Ask → Law (Gb × S.Ans)} {K : Table S.Qry S.Ans Gb → Out → ℝ}
local notation "V" => Prog.val S.oracle fl K
theorem run_mono {i i' : P.Impl Gb Out} (h : ∀ (e : P.Req) (hs : S.Root → _) k k', (∀ rt r tb, V (k rt r) tb ≤ V (k' rt r) tb) → ∀ tb,
    V (i e.1 e.2 (fun rt => fin none (hs rt)) k) tb ≤ V (i' e.1 e.2 (fun rt => fin none (hs rt)) k') tb) (A : P.Adv Gb O) :
    ∀ hs tb, V (A.run fin i hs) tb ≤ V (A.run fin i' hs) tb := by
  induction A with
  | done o => exact fun _ _ => le_rfl
  | coin n μ nx ih => exact fun hs tb => Law.E_mono _ fun j => ih j hs tb
  | query q nx ih => exact fun hs => ask_mono _ _ fun a => ih a hs
  | press e nx ih => exact fun hs => h e _ _ _ fun rt r => ih r _
/-- First half: the real run against the distinguisher with true leaves, stops counted as wins. -/
theorem to_mid (h1 : ∀ tb o, K tb o ≤ 1) (h2 : ∀ tb hs, K tb (fin none hs) = 1) (coins) (A : P.Adv Gb O) (hs tb) :
    V (A.run fin (P.real coins false) hs) tb ≤ V (A.run fin (P.mid coins P.hashLeaf) hs) tb :=
  run_mono fin (fun e hs k k' hk tb => le_trans (by
    simp only [Crew.real, real, val_draw]
    exact Law.E_mono _ fun _ => Law.E_mono _ fun _ => Law.E_mono _ fun _ =>
      loop_mono (fun _ _ => hk _ _) (.inr ⟨rfl, h1, fun _ => h2 _ _⟩) _ _ _ _ _) (real_mid _ e.2 _ k' tb).le) A hs tb
/-- Second half: with uniform leaves the simulator serves. -/
theorem to_sim {coins} (z : P.Z1 coins) (A : P.Adv Gb O) (hs tb) :
    V (A.run fin (P.mid coins fun _ => Law.uniform _) hs) tb ≤ V (A.run fin P.sim hs) tb :=
  run_mono fin (fun e hs k k' hk tb => by
    simp only [Crew.mid, Crew.sim, mid, sim, val_draw, val_chals]
    exact EC_mono _ _ fun l n => (z e.1 e.2 l (fun v => V ((P.at e.1).fromView _ l v e.2 _ k) tb) n).ge.trans (Law.E_mono _ fun _ => view_mono hk tb))
    A hs tb

def Ends (p0 : Option S.Qry) (hs : List (P.Req × S.Root)) (L : List (S.Ask × S.Ans)) (o : Out) : Prop :=
  ∃ x hs', o = fin x hs' ∧ hs ⊆ hs' ∧ P.Marked p0 L hs'
theorem loop_ends {j hs msg} {k : _ → _ → Pg S Gb Out} (hk : ∀ τ c tb L o, Runs (k τ c) tb L o → Ends fin none hs L o) (l : List S.Chal) :
    ∀ prev τ c tb L o, Runs ((P.at j).loop true (fin none hs) msg k (l.map some) prev τ c) tb L o →
      Ends fin (some ((P.at j).qry c.length prev τ)) hs L o := by
  induction l with
  | nil => exact fun _ τ c tb L o h => (hk τ c tb L o h).imp fun _ => Exists.imp fun _ x =>
      ⟨x.1, x.2.1, fun q ρ a m => (x.2.2 q ρ a m).imp_left (by simp)⟩
  | cons ρ l ih =>
    intro prev τ c tb L o h
    have st : ∀ {tb L}, Runs (.done (fin none hs) : Pg S Gb Out) tb L o → Ends fin (some ((P.at j).qry c.length prev τ)) hs L o :=
      fun x => ⟨_, _, x.2, List.Subset.refl _, by simp [Crew.Marked, x.1]⟩
    rw [List.map_cons, loop, Runs] at h
    by_cases z : true = true ∧ (tb ((P.at j).qry c.length prev τ)).isSome = true
    · rw [if_pos z] at h; exact st h
    rw [if_neg z] at h
    obtain ⟨a, tb', L', r, e⟩ := h
    dsimp only at r
    by_cases g : a.1 = none
    swap
    · rw [if_neg g] at r; rw [if_neg fun x => g x.2] at e; exact e ▸ st r
    rw [if_pos g] at r
    rw [if_pos ⟨by simpa using z, g⟩] at e
    obtain ⟨x, hs', e1, s, m⟩ := ih _ _ _ _ _ _ r
    refine ⟨x, hs', e1, s, fun q ρ' b mem => ?_⟩
    rw [e] at mem ⊢
    rcases List.mem_cons.mp mem with y | y
    · exact .inl (congrArg (some ·.1.1) y)
    · rcases m q ρ' b y with u | u | ⟨j, i, lk, t, u, q', r1, r2, w⟩
      exacts [.inr (.inr ⟨_, _, _, _, Option.some.inj u, _, _, _, List.mem_cons_self⟩), .inr (.inl u),
        .inr (.inr ⟨j, i, lk, t, u, q', r1, r2, List.mem_cons_of_mem _ w⟩)]
theorem sim_ends (A : P.Adv Gb O) : ∀ hs tb L o, Runs (A.run fin P.sim hs) tb L o → Ends fin none hs L o := by
  induction A with
  | done o => exact fun hs _ _ _ x => ⟨_, _, x.2, List.Subset.refl _, by simp [Crew.Marked, x.1]⟩
  | coin n μ nx ih => exact fun hs _ _ _ ⟨i, x⟩ => ih i _ _ _ _ x
  | query q nx ih =>
    rintro hs tb L o ⟨a, tb', L', r, e⟩
    obtain ⟨x, hs', e1, s, m⟩ := ih _ _ _ _ _ r
    split_ifs at e <;> subst e
    · refine ⟨x, hs', e1, s, fun q ρ b y => (m q ρ b ((List.mem_cons.mp y).resolve_left (by simp))).imp_right (.imp_right ?_)⟩
      exact fun ⟨j, i, lk, t, u, q', r1, r2, w⟩ => ⟨j, i, lk, t, u, q', r1, r2, List.mem_cons_of_mem _ w⟩
    · exact ⟨x, hs', e1, s, m⟩
  | press e nx ih =>
    intro hs tb L o h
    obtain ⟨l, _, _, _, _, h⟩ := chals_runs _ _ _ h
    obtain ⟨x, hs', e1, s, m⟩ := loop_ends fin (fun _ _ => ih _ _) _ _ _ _ _ _ _ h
    exact ⟨x, hs', e1, List.subset_of_cons_subset s, fun q ρ a y => .inr ((m q ρ a y).elim
      (fun u => .inl ⟨_, s List.mem_cons_self, ⟨_, _, rfl⟩, Option.some.inj u⟩) _root_.id)⟩
theorem sim_asks {C : S.Ask → Prop} (c0 : ∀ q, C (q, none)) (c1 : ∀ j i x τ m, C ((P.at j).qry i x τ, m)) (A : P.Adv Gb O) :
    ∀ hs n, A.Asks n → (A.run fin P.sim hs).Asks C n := by
  have lp : ∀ j stop msg (k : _ → _ → Pg S Gb Out) n, (∀ τ c, (k τ c).Asks C n) → ∀ ms prev τ c,
      ((P.at j).loop true stop msg k ms prev τ c).Asks C (n + ms.length) := fun j stop msg k n hk ms => by
    induction ms with
    | nil => exact fun _ => hk
    | cons m ms ih =>
      intro prev τ c b
      cases b
      swap; · trivial
      refine ⟨c1 _ _ _ _ _, Nat.succ_pos _, fun a => ?_⟩
      by_cases g : a.1 = none <;> simp only [g, if_true, if_false]
      exacts [ih _ _ _, trivial]
  have ch : ∀ j N n i (k : _ → Pg S Gb Out), (∀ l, l.length = n → (k l).Asks C N) → ((P.at j).chals n i k).Asks C N := fun j N n => by
    induction n with
    | zero => exact fun _ _ h => h _ rfl
    | succ n ih => exact fun _ _ h _ => ih _ _ fun l e => h _ (congrArg (· + 1) e)
  induction A with
  | done o => exact fun _ _ _ => trivial
  | coin n μ nx ih => exact fun hs n h i => ih i hs n (h i)
  | query q nx ih => exact fun hs n h => ⟨c0 q, h.1, fun a => ih a hs _ (h.2 a)⟩
  | press e nx ih =>
    refine fun hs n h => ch _ _ _ _ _ fun l len _ _ _ _ => ?_
    rw [show n = n - (S.last (P.at e.1).id + 1) + (l.map some).length by have := h.1; simp [len]; omega]
    exact lp _ _ _ _ _ (fun _ _ => ih _ _ _ (h.2 _)) _ _ _ _
local notation "W" => Prog.val S.oracle fl fun _ (o : Prop) => ind o
variable {α : Type} [Fintype α] {T : ℕ} (K1 : ∀ tb o, K tb o ≤ 1)
include K1
/-- The simulator stops at most twice as often as the shadow hits, but for links named before they are drawn. -/
theorem stop_le {fin : Option O → _ → Out} (K0 : ∀ tb o hs, K tb (fin (some o) hs) = 0) (A : P.Adv Gb O) : ∀ hs tb n m, A.Asks m →
    Few tb n → n + m ≤ T → V (A.run fin P.sim hs) tb ≤
      2 * W (A.run (fun _ _ => False) (P.shadow (fun j => (P.at j).kl) P.first) hs) tb + m * (T / Fintype.card S.Link) := by
  have u : (0 : ℝ) ≤ T / Fintype.card S.Link := by positivity
  induction A with
  | done o => exact fun _ _ _ _ _ _ _ => (K0 _ _ _).trans_le (add_nonneg (mul_nonneg zero_le_two (W0 _ _)) (by positivity))
  | coin _ μ nx ih => exact fun hs tb n m h f le => E_rel _ fun i => ih i hs tb n m (h i) f le
  | query q nx ih =>
    exact fun hs tb n m h f le => ask_rel f fun a tb f => (ih a hs tb _ _ (h.2 a) f (by have := h.1; omega)).trans
      (by gcongr; exact Nat.sub_le _ _)
  | press e nx ih =>
    intro hs tb n m h f le
    have h1 := h.1
    simp only [Crew.Adv.run, Crew.sim, Crew.shadow, sim, Prover.shadow, fromView, val_chals, val_draw]
    refine EC_rel _ _ fun l len => E_rel _ fun z => (Law.E_comm _ _ _).trans_le (E_rel _ fun s => (Law.E_comm _ _ _).trans_le
      (E_rel _ fun u => ?_))
    generalize (fun p => (((P.at e.1).sv z).2 p).elim (u p) fun c => S.h ((P.at e.1).col (s p) c)) = lv
    have key : ∀ (a b : (P.at e.1).Key → ℝ) (c : ℝ), 0 ≤ c → (∀ κ, a κ ≤ 1 ∧ 0 ≤ b κ ∧ (tb (P.first e lv κ) = none → a κ ≤ 2 * b κ + c)) →
        (P.at e.1).kl.E a ≤ 2 * (P.at e.1).kl.E (fun κ => if (tb (P.first e lv κ)).isSome then 1 else (P.at e.1).kl.E b) + c := fun a b c c0 h => by
      let p := fun κ => ind (tb (P.first e lv κ) ≠ none)
      have p1 : (P.at e.1).kl.E p ≤ 1 := Law.E_le _ fun _ => ind_le_one _
      have p0 : 0 ≤ (P.at e.1).kl.E p := Law.E_nonneg _ fun _ => ind_nonneg _
      have a1 : (P.at e.1).kl.E a ≤ 1 := Law.E_le _ fun κ => (h κ).1
      have a2 : (P.at e.1).kl.E a ≤ 2 * (P.at e.1).kl.E b + c + (P.at e.1).kl.E p := (Law.E_mono _ fun κ => by
        by_cases z : tb (P.first e lv κ) = none
        exacts [le_add_of_le_of_nonneg ((h κ).2.2 z) (ind_nonneg _), by simp only [p, ind_pos z]; linarith [h κ]]).trans
        ((Law.E_add _ _ _).trans_le (add_le_add (E_rel _ fun _ => le_rfl) le_rfl))
      rw [show (fun κ => if (tb (P.first e lv κ)).isSome then 1 else (P.at e.1).kl.E b) = fun κ => (1 - (P.at e.1).kl.E b) * p κ + (P.at e.1).kl.E b from
        funext fun κ => by cases z : tb (P.first e lv κ) <;> simp [p, z, ind], Law.E_add, Law.E_mul, Law.E_const]
      nlinarith [mul_le_mul_of_nonneg_left a2 (sub_nonneg.mpr p1), mul_le_mul_of_nonneg_left a1 p0, mul_nonneg p0 c0, mul_nonneg p0 p0]
    refine (key _ _ _ (by positivity) fun κ => ⟨val_le _ _ K1 _ _, W0 _ _, fun new => (loop_rel K1 (stop' := False) (by positivity)
      (by omega : n + (S.last (P.at e.1).id + 1) ≤ T) (fun _ _ tb f => ih _ _ tb _ _ (h.2 _) f (by omega)) l _ _ [] tb n f (by omega) new).trans_eq
      (by rw [len, ← add_mul, ← Nat.cast_add, Nat.sub_add_cancel h1])⟩).trans_eq (congrArg (2 * · + _) (Law.E_congr _ fun κ => ?_))
    rw [Prog.val]
    split_ifs
    exacts [(ind_pos trivial).symm, (val_draw _ _ _ _ _ _).symm]
omit K1
/-- A shadow with a uniform digest. -/
theorem shadow_le [Nonempty α] {qf : ∀ _ : P.Req, _ → α → S.Qry} (inj : ∀ e lv, Function.Injective (qf e lv)) (A : P.Adv Gb O) :
    ∀ hs tb n m, A.Asks m → Few tb n → n + m ≤ T →
      W (A.run (fun _ _ => False) (P.shadow (fun _ => Law.uniform α) qf) hs) tb ≤ m * (T / Fintype.card α) := by
  have ask : ∀ {tb n q} {nx : _ → Pg S Gb Prop} {c : ℝ}, Few tb n → (∀ a tb, Few tb (n + 1) → W (nx a) tb ≤ c) → W (.ask q nx) tb ≤ c :=
    fun f h => by simpa using ask_rel (x := 0) (nx' := fun _ => .done True) f fun a tb f => by simpa using h a tb f
  have lp : ∀ (e : P.Req) msg (k : _ → _ → Pg S Gb Prop) N (c : ℝ), 0 ≤ c → (∀ τ x tb, Few tb N → W (k τ x) tb ≤ c) → ∀ ms prev τ x tb n,
      Few tb n → n + ms.length ≤ N → W ((P.at e.1).loop true False msg k ms prev τ x) tb ≤ c := fun e msg k N c c0 hk ms => by
    induction ms with
    | nil => exact fun _ τ x tb n f le => hk τ x tb (f.mono le)
    | cons m ms ih =>
      intro prev τ x tb n f le
      rw [loop, Prog.val]
      cases (tb _).isSome
      swap; · exact (ind_neg not_false).trans_le c0
      refine ask f fun a tb f => ?_
      by_cases g : a.1 = none <;> simp only [g, if_true, if_false]
      exacts [ih _ _ _ _ _ f (by rw [List.length_cons] at le; omega), (ind_neg not_false).trans_le c0]
  induction A with
  | done o => exact fun _ _ _ _ _ _ _ => (ind_neg not_false).trans_le (by positivity)
  | coin _ μ nx ih => exact fun hs tb n m h f le => Law.E_le _ fun i => ih i hs tb n m (h i) f le
  | query q nx ih =>
    exact fun hs tb n m h f le => ask f fun a tb f => (ih a hs tb _ _ (h.2 a) f (by have := h.1; omega)).trans
      (by gcongr; exact Nat.sub_le _ _)
  | press e nx ih =>
    intro hs tb n m h f le
    have h1 := h.1
    simp only [Crew.Adv.run, Crew.sim, Crew.shadow, Prover.shadow, val_chals, val_draw]
    refine (EC_mono _ _ fun l len => Law.E_le _ fun z => Law.E_le _ fun s => Law.E_le _ fun u => ?_).trans_eq (EC_const _ _ _)
    generalize (fun p => (((P.at e.1).sv z).2 p).elim (u p) fun c => S.h ((P.at e.1).col (s p) c)) = lv
    refine (E_rel _ (x := 1) (c := (m - 1 : ℕ) * (T / Fintype.card α)) fun a => ?_).trans ((add_le_add ((one_mul _).trans_le
      ((f.mono (by omega : n ≤ T)).hit (inj e lv))) le_rfl).trans_eq (by rw [Nat.cast_pred (by omega)]; ring))
    rw [Prog.val, one_mul]
    split_ifs with c
    · exact le_add_of_le_of_nonneg (ind_mono fun _ => Option.isSome_iff_ne_none.mp c) (by positivity)
    · exact le_add_of_nonneg_of_le (ind_nonneg _) ((val_draw _ _ _ _ _ _).trans_le (Law.E_le _ fun κ => lp e _ _ (n + (S.last (P.at e.1).id + 1)) _
        (by positivity) (fun _ _ tb f => (ih _ _ tb _ _ (h.2 _) f (by omega)).trans (by gcongr; omega)) _ _ _ _ _ _ f (by simp [len])))
end
section
variable {P : Crew S} {O β : Type} (X : Calls S) {Q : Prover S} {call : ℕ → S.Hd ⊕ S.Link → S.T → X.W}
/-- Calls.lift, for the parties beside the devices; then k. -/
noncomputable def via (k : β → X.Tab → Calls.Tm S → P.Adv Unit O) : Wp X.W X.A β → X.Tab → Calls.Tm S → P.Adv Unit O
  | .done b, tr, tm => k b tr tm
  | .coin n ν nx, tr, tm => .coin n ν fun i => via k (nx i) tr tm
  | .ask w nx, tr, tm => (tr w).elim (if h : ∃ q, X.Means (X.gr tr) w q ∧ tm q = none then
      .query h.choose fun y => .draw (given (X.μ w) (X.read h.choose) (y.1.elim (some y.2) fun _ => none)) fun a =>
        via k (nx a) (Function.update tr w (some a)) (Function.update tm h.choose (some y))
    else .draw (X.μ w) fun a => via k (nx a) (Function.update tr w (some a)) tm) fun a => via k (nx a) tr tm
variable {X} {fin : Option O → List (P.Req × S.Root) → Out} {impl : P.Impl Unit Out} {hs}
theorem via_ask (k : β → X.Tab → Calls.Tm S → P.Adv Unit O) (w nx tr tm) : (via X k (.ask w nx) tr tm).run fin impl hs =
    X.one (fun a tr tm => (via X k (nx a) tr tm).run fin impl hs) w tr tm := by
  rw [via, Calls.one]
  cases tr w with
  | some a => rfl
  | none => simp only [Option.elim_none]; split_ifs <;> rfl
variable {kk : Calls.Tm S → Out → ℝ} (k0 : ∀ tm o, 0 ≤ kk tm o) {c : ℕ}
local notation "V" => Prog.val S.oracle (fl S) kk
include k0
variable {k : X.Tab → Out → ℝ} (k1 : ∀ tr o, k tr o ≤ 1) {z : ℕ} {b : ℝ} (b0 : 0 ≤ b)
include k1 b0
theorem via_le {E} {f : β → Wp X.W X.A Out} {g : β → X.Tab → Calls.Tm S → P.Adv Unit O} (hk : ∀ x tr tm seen, X.Inv seen tr tm → E tr x →
    seen.length + z ≤ c → (f x).val X.μ k tr ≤ V ((g x tr tm).run fin impl hs) tm + b) (p : Wp X.W X.A β) : ∀ tr tm seen n m,
    X.Inv seen tr tm → p.Ens E tr → p.Costs (fun w => (X.flds w).length) n m → seen.length + m + n + z ≤ c →
    (p.bind f).val X.μ k tr ≤ V ((via X g p tr tm).run fin impl hs) tm + (b + n * (c / Fintype.card S.Link)) := by
  induction p with
  | done x => exact fun _ _ _ _ _ h e _ le => (hk x _ _ _ h e (by omega)).trans (add_le_add le_rfl (le_add_of_nonneg_right (by positivity)))
  | coin n ν nx ih =>
    exact fun tr tm _ _ _ h e x le => (ν.E_mono fun i => ih i _ _ _ _ _ h (e i) (x i) le).trans_eq
      ((ν.E_add _ _).trans (congrArg _ (ν.E_const _)))
  | ask w nx ih =>
    intro tr tm seen n m h e ⟨n0, cm, x⟩ le
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero n0.ne'
    dsimp only at cm
    rw [via_ask]
    exact (one_le k0 h (c := c) (f := fun a => ((nx a).bind f).val X.μ k) (fun _ => Wp.val_le _ k1 _) (b := b + n * (c / Fintype.card S.Link))
      (by positivity) (by omega) fun a _ _ u i l => ih a _ _ _ _ _ i (e a u) (x a) (by dsimp only; omega)).trans_eq (by push_cast; ring)
theorem rounds_le {stop msg φ} {f : S.T → List S.Chal → Wp X.W X.A Out} {g : S.T → List S.Chal → X.Tab → Calls.Tm S → P.Adv Unit O}
    (st : ∀ tr tm, k tr stop ≤ kk tm stop) (hk : ∀ τ l tr tm seen, X.Inv seen tr tm → seen.length + z ≤ c →
      (f τ l).val X.μ k tr ≤ V ((g τ l tr tm).run fin impl hs) tm + b) (n) : ∀ prev τ l tr tm seen, X.Inv seen tr tm →
    (0 < n → (pre τ).length = l.length + 1) → (∀ i x τ, i < l.length + n → x = prev ∧ i = l.length ∨ x.isRight →
      (X.flds (call i x τ)).length ≤ φ ∧ X.Means (X.gr tr) (call i x τ) (Q.qry i x τ)) → seen.length + n * (φ + 1) + z ≤ c →
    (X.rounds Q call stop msg f n prev τ l).val X.μ k tr ≤ V (Q.loop false stop msg (fun τ' l' =>
      (via X (fun _ => g τ' l') (X.redo Q call τ' n l.length prev) tr tm).run fin impl hs) (List.replicate n none) prev τ l) tm +
      (b + n * (c / Fintype.card S.Link)) := by
  induction n with
  | zero => exact fun _ _ _ _ _ _ h _ _ le => (hk _ _ _ _ _ h (by omega)).trans_eq (by simp; rfl)
  | succ n ih =>
    intro prev τ l tr tm seen h len mn le
    obtain ⟨fd, m1⟩ := mn _ prev τ (by omega) (.inl ⟨rfl, rfl⟩)
    rw [Nat.succ_mul] at le
    let R := fun a (tr' : X.Tab) (tm' : Calls.Tm S) τ' l' => (via X (fun _ => g τ' l') ((X.read (Q.qry l.length prev τ) a).elim (.done ())
      fun x => X.redo Q call τ' n (l.length + 1) (.inr x.1)) tr' tm').run fin impl hs
    let L := fun k (y : Option Unit × S.Ans) => if y.1 = none then Q.loop false stop msg k (List.replicate n none) (.inr y.2.1)
      (if List.replicate n (none : Option S.Chal) = [] then τ else .next τ (msg (y.2.2 :: l))) (y.2.2 :: l) else (.done stop : Pg S Unit Out)
    refine (one_le k0 h (c := c) (f := fun a => Wp.val X.μ k _) (fun _ => Wp.val_le _ k1 _) (b := b + n * (c / Fintype.card S.Link))
      (k := fun a tr' tm' => (tm' (Q.qry l.length prev τ)).elim (.done stop) (L (R a tr' tm'))) (by positivity) (by omega)
      fun a _ _ u i ln => ?_).trans_eq (congrArg₂ _ ?_ (by push_cast; ring))
    · have up := fun w q m => X.reach (X.gr tr) (X.gr (Function.update tr _ (some a))) w q (fun _ => True) m (fun _ _ => trivial) fun _ _ e _ => ⟨means_up u e, fun _ _ => trivial⟩
      rw [i.agree _ a _ (Function.update_self _ _ _) (up _ _ m1)]
      dsimp only [R]
      cases X.read (Q.qry l.length prev τ) a with
      | none => exact (st _ _).trans (le_add_of_nonneg_right (by positivity))
      | some x =>
        simp only [L, wr, Option.elim_some, if_true, List.replicate_eq_nil_iff]
        refine ih _ _ (x.2 :: l) _ _ _ i (fun p => ?_) (fun j y t lt e => (mn j y t (by rw [List.length_cons] at lt; omega)
          (.inr (e.elim (fun e => e.1 ▸ rfl) _root_.id))).imp_right (up _ _)) (by omega)
        rw [if_neg p.ne', pre, List.length_append, len n.succ_pos]; rfl
    have cm : ∀ (ν : Law X.A) (k' : X.A → S.T → List S.Chal → Pg S Unit Out) y tb, tb (Q.qry l.length prev τ) = some y → (∀ τ' l' tb, tb (Q.qry l.length prev τ) = some y →
        V (X.one (fun a tr tm => R a tr tm τ' l') (call l.length prev τ) tr tm) tb = ν.E fun a => V (k' a τ' l') tb) →
        V (L (fun τ' l' => (via X (fun _ => g τ' l') (X.redo Q call τ' (n + 1) l.length prev) tr tm).run fin impl hs) y) tb =
        ν.E fun a => V (L (k' a) y) tb := fun ν k' y tb e x => by
      by_cases u : y.1 = none <;> simp only [L, u, if_true, if_false]
      swap; · exact (ν.E_const _).symm
      refine loop_comm ν (l := pre τ) (fun τ' l' tb p e => ?_) _ _ _ _ _ (by split_ifs; exacts [List.prefix_rfl, List.prefix_append _ _]) e
      rw [redo, via_ask, pre_at (len n.succ_pos) p]
      exact x τ' l' tb e
    show _ = V (.ask (Q.qry l.length prev τ, none) (L _)) tm
    unfold Calls.one at cm ⊢
    cases nw : tr (call l.length prev τ) with
    | some a =>
      have e := h.agree _ _ _ nw m1
      rw [nw] at cm
      rw [Prog.val, e, Option.elim_some, Option.elim_some, cm (X.μ (call 0 prev τ)) (fun _ => R a tr tm) _ _ e fun _ _ _ _ => (Law.E_const _ _).symm,
        Law.E_const]
      dsimp only
      rw [e]; rfl
    | none =>
      have m2 : tm (Q.qry l.length prev τ) = none := by_contra fun y => (h.src _ y).elim fun u e => e.1 (X.func _ _ _ _ h.bij m1 e.2 ▸ nw)
      have ex : ∃ q, X.Means (X.gr tr) (call l.length prev τ) q ∧ tm q = none := ⟨_, m1, m2⟩
      simp only [nw, Option.elim_none, dif_pos ex, X.uniq _ _ _ _ h.bij ex.choose_spec.1 m1] at cm ⊢
      have e := fun y => cm _ (fun a => R a (Function.update tr _ (some a)) (Function.update tm _ (some y))) y _
        (Function.update_self _ _ tm) fun _ _ _ e => by rw [Prog.val, e, Option.elim_some, val_draw]
      simp only [Prog.val, m2, Option.elim_none, val_draw, Function.update_self, Option.elim_some, e]
omit k0 k1 b0
theorem adv_mono {Gb : Type} (a : P.Adv Gb O) : ∀ {n n'}, n ≤ n' → a.Asks n → a.Asks n' := by
  induction a with
  | done => exact fun _ => _root_.id
  | coin _ _ _ ih => exact fun le h i => ih i le (h i)
  | query _ _ ih => exact fun le h => ⟨h.1.trans_le le, fun x => ih x (by omega) (h.2 x)⟩
  | press _ _ ih => exact fun le h => ⟨h.1.trans le, fun x => ih x (by omega) (h.2 x)⟩
theorem via_asks {g : β → X.Tab → Calls.Tm S → P.Adv Unit O} (hk : ∀ x tr tm, (g x tr tm).Asks z) {κ} (p : Wp X.W X.A β) :
    ∀ tr tm n m n', p.Costs κ n m → n + z ≤ n' → (via X g p tr tm).Asks n' := by
  induction p with
  | done => exact fun _ _ _ _ _ _ le => adv_mono _ (by omega) (hk _ _ _)
  | coin _ _ _ ih => exact fun _ _ _ _ _ h le i => ih i _ _ _ _ _ (h i) le
  | ask w nx ih =>
    intro tr tm n m n' ⟨n0, _, x⟩ le
    rw [via]
    cases tr w with
    | some a => exact ih _ _ _ _ _ _ (x _) (by omega)
    | none =>
      simp only [Option.elim_none]
      split_ifs
      exacts [⟨by omega, fun _ _ => ih _ _ _ _ _ _ (x _) (by omega)⟩, fun _ => ih _ _ _ _ _ _ (x _) (by omega)]
variable {Pos Col Str : Type} [Inhabited Col] {U : Wires X.A Pos Col Str} {em} {D : U.Tab → O → Prop}
theorem lazy_mono {Gb : Type} {a : P.Adv Gb O} {ts n} (h : a.Lazy U D ts n) : ∀ {n'}, n ≤ n' → a.Lazy U D ts n' := by
  induction h with
  | done x => exact fun _ => .done x
  | coin _ ih => exact fun le => .coin fun i => ih i le
  | query lt h => exact fun le => .query (lt.trans_le le) h
  | press lt h => exact fun le => .press (lt.trans le) h
  | call w x lt h => exact fun le => .call w x (lt.trans_le le) h
theorem beside_via (h : X.Beside U em) {g : β → X.Tab → Calls.Tm S → P.Adv Unit O} (hk : ∀ x tr tm, (g x tr tm).Lazy U D (tr ∘ em) z) {κ}
    (p : Wp X.W X.A β) : ∀ tr tm n m n', p.Costs κ n m → n + z ≤ n' → (via X g p tr tm).Lazy U D (tr ∘ em) n' := by
  induction p with
  | done => exact fun _ _ _ _ _ _ le => lazy_mono (hk _ _ _) (by omega)
  | coin _ _ _ ih => exact fun _ _ _ _ _ x le => .coin fun i => ih i _ _ _ _ _ (x i) le
  | ask w nx ih =>
    intro tr tm n m n' ⟨n0, _, x⟩ le
    rw [via]
    cases e : tr w with
    | some a => exact ih _ _ _ _ _ _ (x _) (by omega)
    | none =>
      rw [Option.elim_none]
      by_cases r : ∃ u, em u = w
      · obtain ⟨u, rfl⟩ := r
        rw [dif_neg fun ⟨_, y, _⟩ => h.apart _ _ _ y, h.law]
        exact .call (nx := fun a => via X g (nx a) (Function.update tr _ (some a)) tm) u e (by omega : n - 1 + z < n') fun a =>
          Function.update_comp_eq_of_injective tr h.inj u _ ▸ ih a _ _ _ _ _ (x a) le_rfl
      · have k := fun a tm => Function.update_comp_eq_of_forall_ne tr (some a) (fun u y => r ⟨u, y⟩) ▸ ih a _ tm _ _ _ (x a) le_rfl
        split_ifs
        exacts [.query (by omega) fun _ => .coin fun _ => k _ _, .coin fun _ => lazy_mono (k _ _) (by omega)]
end
variable (G : Spec S) (P : Crew S) {O O' : Type}
variable (O) in
/-- All parties but the devices, on calls. -/
inductive Pw where
  | done (o : O)
  | coin (n : ℕ) (ν : Law (Fin n)) (nx : Fin n → Pw)
  | ask (w : G.W) (nx : G.A → Pw)
  | press (e : P.Req) (nx : Option (P.at e.1).Resp → Pw)
namespace Pw
variable {G P}
/-- The real run: Prover.real with every query a specified call. -/
noncomputable def real (fin : Option O → List (P.Req × S.Root) → Out) (coins : P.Coins) :
    Pw G P O → List (P.Req × S.Root) → Wp G.W G.A Out
  | done o, hs => .done (fin (some o) hs)
  | coin n ν nx, hs => .coin n ν fun i => (nx i).real fin coins hs
  | ask w nx, hs => .ask w fun a => (nx a).real fin coins hs
  | press e nx, hs => (G.ready (P.at e.1) e.2).bind fun t => t.elim ((nx none).real fin coins hs) fun k =>
      .draw (coins e.1 e.2) fun r => .draw (P.at e.1).kl fun κ => .draw (Law.pi fun _ : (P.at e.1).Pos => (P.at e.1).sl) fun s =>
      let lv := fun p : (P.at e.1).Pos => S.h ((P.at e.1).col (s p) ((P.at e.1).f r p))
      G.calls.rounds (P.at e.1) (G.round (P.at e.1) k) (fin none ((e, P.root e κ lv) :: hs)) ((P.at e.1).msg r)
        (fun τ c => (nx (some (τ, lv, fun p => ((P.at e.1).cols r c p).map (·, s p)))).real fin coins ((e, P.root e κ lv) :: hs))
        (S.last (P.at e.1).id + 1) (.inl (P.x e)) (.first (P.y e) (P.root e κ lv)) []
/-- The same parties in World's game; g is their last step, on the copy of the table. -/
noncomputable def flat (g : G.calls.Tab → O → O') : Pw G P O → G.calls.Tab → Calls.Tm S → P.Adv Unit O'
  | done o, tr, _ => .done (g tr o)
  | coin n ν nx, tr, tm => .coin n ν fun i => (nx i).flat g tr tm
  | ask w nx, tr, tm => via G.calls (fun a => (nx a).flat g) (.ask w .done) tr tm
  | press e nx, tr, tm => via G.calls (fun t tr tm => t.elim ((nx none).flat g tr tm) fun k => .press e fun r =>
      via G.calls (fun _ => (nx (some r)).flat g) (G.calls.redo (P.at e.1) (G.round (P.at e.1) k) r.1 (S.last (P.at e.1).id + 1) 0 (.inl (P.x e))) tr tm)
      (G.ready (P.at e.1) e.2) tr tm
/-- At most n calls with m fields; a press counts its calls, the rounds twice. -/
def Costs : Pw G P O → ℕ → ℕ → Prop
  | done _, _, _ => True
  | coin _ _ nx, n, m => ∀ i, (nx i).Costs n m
  | ask w nx, n, m => 0 < n ∧ (G.flds w).length ≤ m ∧ ∀ a, (nx a).Costs (n - 1) (m - (G.flds w).length)
  | press e nx, n, m => ∃ n0 m0 n' m', (G.ready (P.at e.1) e.2).Costs (fun w => (G.flds w).length) n0 m0 ∧ n0 + 2 * (S.last (P.at e.1).id + 1) + n' ≤ n ∧
      m0 + (S.last (P.at e.1).id + 1) * ((G.roots (G.sh (P.x e))).length + 1) + m' ≤ m ∧ ∀ r, (nx r).Costs n' m'
variable {g : G.calls.Tab → O → O'}
theorem asks (a : Pw G P O) : ∀ tr tm n m, a.Costs n m → (a.flat g tr tm).Asks n := by
  induction a with
  | done => exact fun _ _ _ _ _ => trivial
  | coin _ _ _ ih => exact fun _ _ _ _ h i => ih i _ _ _ _ (h i)
  | ask _ _ ih =>
    exact fun _ _ _ _ h => via_asks (κ := fun _ => 0) (fun a _ _ => ih a _ _ _ _ (h.2.2 a)) _ _ _ 1 0 _ ⟨one_pos, le_rfl, fun _ => trivial⟩
      (by have := h.1; omega)
  | press e _ ih =>
    rintro _ _ _ _ ⟨n0, _, n', _, x, le, -, h⟩
    refine via_asks (z := 2 * (S.last (P.at e.1).id + 1) + n') ?_ _ _ _ _ _ _ x (by omega)
    rintro (_ | k) _ _
    exacts [adv_mono _ (by omega) (ih _ _ _ _ _ (h _)), ⟨by omega, fun r => via_asks (fun _ _ _ => ih _ _ _ _ _ (h _)) _ _ _ _ _ _
      (Calls.redo_costs _ _ _ _) (by omega)⟩]
theorem lazy {Pos Col Str : Type} [Inhabited Col] {U : Wires G.A Pos Col Str} {em D} (b : G.calls.Beside U em)
    (d : ∀ tr o, D (tr ∘ em) (g tr o)) (a : Pw G P O) : ∀ tr tm n m, a.Costs n m → (a.flat g tr tm).Lazy U D (tr ∘ em) n := by
  induction a with
  | done => exact fun _ _ _ _ _ => .done (d _ _)
  | coin _ _ _ ih => exact fun _ _ _ _ h => .coin fun i => ih i _ _ _ _ (h i)
  | ask _ _ ih =>
    exact fun _ _ _ _ h => beside_via b (κ := fun _ => 0) (fun a _ _ => ih a _ _ _ _ (h.2.2 a)) _ _ _ 1 0 _ ⟨one_pos, le_rfl, fun _ => trivial⟩
      (by have := h.1; omega)
  | press e _ ih =>
    rintro _ _ _ _ ⟨n0, _, n', _, x, le, -, h⟩
    refine beside_via b (z := 2 * (S.last (P.at e.1).id + 1) + n') ?_ _ _ _ _ _ _ x (by omega)
    rintro (_ | k) _ _
    exacts [lazy_mono (X := G.calls) (ih _ _ _ _ _ (h _)) (Nat.le_add_left _ _), .press (by omega) fun r => beside_via b (fun _ _ _ => ih _ _ _ _ _ (h _)) _ _ _ _ _ _
      (Calls.redo_costs _ _ _ _) le_rfl]
/-- The real run against World's: n calls, c links ever seen. -/
theorem lifted {g : G.calls.Tab → O → O} {fin : Option O → _ → Out} {coins} {k : G.calls.Tab → Out → ℝ} {kk : Calls.Tm S → Out → ℝ}
    (k1 : ∀ tr o, k tr o ≤ 1) (k0 : ∀ tm o, 0 ≤ kk tm o) (st : ∀ tr tm hs, k tr (fin none hs) ≤ kk tm (fin none hs))
    (hk : ∀ tr tm o hs, (∀ q x, G.calls.Sees tr q x → tm q = some (none, x)) → k tr (fin (some o) hs) ≤ kk tm (fin (some (g tr o)) hs))
    (c : ℕ) (a : Pw G P O) : ∀ hs tr tm seen n m, G.calls.Inv seen tr tm → a.Costs n m → seen.length + m + n ≤ c →
    (a.real fin coins hs).val G.calls.μ k tr ≤ Prog.val S.oracle (Calls.fl S) kk ((a.flat g tr tm).run fin (P.real coins false) hs) tm +
      n * (c / Fintype.card S.Link) := by
  have ea : ∀ {α : Type} [Fintype α] (ν : Law α) {f f' : α → ℝ} {b : ℝ}, (∀ i, f i ≤ f' i + b) → ν.E f ≤ ν.E f' + b := fun ν _ _ _ h =>
    (ν.E_mono h).trans_eq ((ν.E_add _ _).trans (congrArg _ (ν.E_const _)))
  have up : ∀ {x y : ℝ} (i j : ℕ) {n : ℕ}, i + j ≤ n → x ≤ y + (i * (c / Fintype.card S.Link) + j * (c / Fintype.card S.Link)) →
      x ≤ y + n * (c / Fintype.card S.Link) := fun _ _ _ le h => h.trans (by rw [← add_mul, ← Nat.cast_add]; gcongr)
  induction a with
  | done o =>
    exact fun _ tr tm _ n _ h _ _ => (hk tr tm o _ fun q x ⟨_, _, m, e, r⟩ => by rw [h.agree _ _ _ e m, r]; rfl).trans
      (le_add_of_nonneg_right (by positivity))
  | coin n ν nx ih => exact fun _ _ _ _ _ _ h x le => ea ν fun i => ih i _ _ _ _ _ _ h (x i) le
  | ask w nx ih =>
    intro hs tr tm seen n m h ⟨n0, cm, x⟩ le
    exact up (n - 1) 1 (by omega) (via_le k0 k1 (z := m - (G.flds w).length + (n - 1)) (E := fun _ _ => True) (by positivity)
      (fun a _ _ _ i _ l => ih a hs _ _ _ _ _ i (x a) (by omega)) (.ask w .done) _ _ _ 1 _ h (fun _ _ => trivial)
      ⟨one_pos, le_rfl, fun _ => trivial⟩ (by show _ + (G.flds w).length + _ + _ ≤ _; omega))
  | press e nx ih =>
    rintro hs tr tm seen n m h ⟨n0, m0, n', m', x, ln, lm, y⟩ le
    refine up (n' + (S.last (P.at e.1).id + 1)) n0 (by omega) ?_
    rw [real, flat]
    refine via_le k0 k1 (z := (S.last (P.at e.1).id + 1) * ((G.roots (G.sh (P.x e))).length + 1 + 1) + (m' + n')) (by positivity) ?_ _ _ _ _ _ _ h
      (Spec.ready_ens e.2 tr) x (by rw [Nat.mul_succ]; omega)
    rintro (_ | t) tr tm seen h v le <;> refine up n' (S.last (P.at e.1).id + 1) le_rfl ?_
    · exact (ih _ _ _ _ _ _ _ h (y _) (by omega)).trans (add_le_add le_rfl (le_add_of_nonneg_right (by positivity)))
    refine ea _ fun _ => ea _ fun _ => ea _ fun _ => ?_
    refine rounds_le k0 k1 (z := m' + n') (φ := (G.roots (G.sh (P.x e))).length + 1) (by positivity) (st · · _)
      (fun _ _ _ _ _ i l => ih _ _ _ _ _ _ _ i (y _) (by omega)) _ _ (.first _ _) [] _ _ _ h (fun _ => rfl) ?_ (by omega)
    rintro i (hd | l) τ lt u
    · obtain ⟨e1, rfl⟩ := u.resolve_right nofun
      obtain rfl := Sum.inl.inj e1
      exact ⟨le_rfl, .l0 (P.at e.1).leaf (v t rfl).1 (v t rfl).2 rfl⟩
    · exact ⟨Nat.le_add_left 1 _, .l1 (P.at e.1).leaf (v t rfl).1 (by simp at lt; omega)⟩
end Pw
end LoggedLedger.BranchTops
