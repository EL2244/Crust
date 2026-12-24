import Join.ProgrammedTable
/-! Simulating a plain leaf (no ground bits) on programs: the last game is again a program. -/
open Finset BigOperators Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car TapeTheorems.CompiledLine.Sys
namespace Prog
variable {Q Md Ans Gb Out : Type} [Fintype Ans] [Fintype Gb] (O : Oracle (Q × Md) Ans) (fl : Q × Md → Law (Gb × Ans))
/-- The mean of k on the last table and the output. -/
noncomputable def val (k : Table Q Ans Gb → Out → ℝ) : Prog Q Md Ans Gb Out → Table Q Ans Gb → ℝ
  | done o, tb => k tb o
  | coin _ μ nx, tb => μ.E fun i => val k (nx i) tb
  | ask q nx, tb => (tb q.1).elim
      ((1 - O.γ q) * (fl q).E (fun a => val k (nx (some a.1, a.2)) (Function.update tb q.1 (some (some a.1, a.2)))) +
        O.γ q * (O.law q).E fun a => val k (nx (none, a)) (Function.update tb q.1 (some (none, a)))) fun a => val k (nx a) tb
  | peek q nx, tb => val k (nx (tb q).isSome) tb
def ValT (k : Table Q Ans Gb → Out → ℝ) (v : ℝ) (c : Σ t : Tree (Q × Md) Ans, t.Run → Table Q Ans Gb × Out) : Prop :=
  (Tree.law O c.1).E (fun H => k (c.2 H).1 (c.2 H).2) = v
theorem val_tree (k) (p : Prog Q Md Ans Gb Out) : ∀ tb, ValT O k (val O fl k p tb) (tree fl p tb) := by
  induction p with
  | done o => exact fun tb => Law.E_const _ (k tb o)
  | peek q nx ih => exact fun tb => ih _ tb
  | coin n μ nx ih => exact fun tb => (Tree.E_coin _ _).trans (sum_congr rfl fun i _ => congrArg _ (ih i tb))
  | ask q nx ih =>
    intro tb
    show ValT O k (Option.elim (tb q.1) _ _) (Option.elim (tb q.1) _ _)
    cases tb q.1 with
    | some a => exact ih a tb
    | none =>
      refine (Tree.E_sample _ _).trans (congrArg₂ _ (congrArg _ ((Tree.E_coin _ _).trans ((sum_congr rfl fun i _ =>
        congrArg _ (ih _ _)).trans ((Law.E_map _ _ _).trans ?_)))) (congrArg _ (sum_congr rfl fun a _ => congrArg _ (ih _ _))))
      simp only [failed, Equiv.symm_apply_apply]; rfl
theorem val_le {k} (h : ∀ tb o, k tb o ≤ 1) (p : Prog Q Md Ans Gb Out) (tb) : val O fl k p tb ≤ 1 :=
  (val_tree O fl k p tb).ge.trans (Law.E_le _ fun _ => h _ _)
theorem ask_mono {k} {q} {nx nx' : _ → Prog Q Md Ans Gb Out} (h : ∀ a tb, val O fl k (nx a) tb ≤ val O fl k (nx' a) tb) (tb) :
    val O fl k (ask q nx) tb ≤ val O fl k (ask q nx') tb := by
  simp only [val]
  cases tb q.1
  exacts [add_le_add (mul_le_mul_of_nonneg_left (Law.E_mono _ fun _ => h _ _) (sub_nonneg.mpr (O.γ1 q)))
    (mul_le_mul_of_nonneg_left (Law.E_mono _ fun _ => h _ _) (O.γ0 q)), h _ _]
noncomputable def draw {α : Type} [Fintype α] (μ : Law α) (nx : α → Prog Q Md Ans Gb Out) : Prog Q Md Ans Gb Out :=
  coin _ (μ.map (Fintype.equivFin α)) fun i => nx ((Fintype.equivFin α).symm i)
theorem val_draw {α : Type} [Fintype α] (μ : Law α) (nx : α → Prog Q Md Ans Gb Out) (k) (tb : Table Q Ans Gb) :
    val O fl k (draw μ nx) tb = μ.E fun a => val O fl k (nx a) tb := by simp only [draw, val, Law.E_map, Equiv.symm_apply_apply]
/-- Log and output of a path. -/
def Runs : Prog Q Md Ans Gb Out → Table Q Ans Gb → List ((Q × Md) × Ans) → Out → Prop
  | done o, _, L, o' => L = [] ∧ o' = o
  | coin _ _ nx, tb, L, o => ∃ i, Runs (nx i) tb L o
  | ask q nx, tb, L, o => ∃ a tb' L', Runs (nx a) tb' L' o ∧ if tb q.1 = none ∧ a.1 = none then L = (q, a.2) :: L' else L = L'
  | peek q nx, tb, L, o => Runs (nx (tb q).isSome) tb L o
def RunsT (p : Prog Q Md Ans Gb Out) (tb : Table Q Ans Gb) (c : Σ t : Tree (Q × Md) Ans, t.Run → Table Q Ans Gb × Out) : Prop :=
  ∀ H, Runs p tb (c.1.qlog H) (c.2 H).2
theorem runs (p : Prog Q Md Ans Gb Out) : ∀ tb, RunsT p tb (tree fl p tb) := by
  induction p with
  | done o => exact fun _ _ => ⟨rfl, rfl⟩
  | peek q nx ih => exact fun tb => ih _ tb
  | coin n μ nx ih => exact fun tb ⟨i, H⟩ => ⟨i, (congrArg (Runs _ _ · _) List.map_map).mpr (ih i tb H)⟩
  | ask q nx ih =>
    intro tb
    show RunsT _ tb (Option.elim (tb q.1) _ _)
    cases h : tb q.1 with
    | some a => exact fun H => ⟨a, _, _, ih a tb H, (if_neg (by simp [h])).mpr rfl⟩
    | none =>
      rintro (⟨i, H⟩ | ⟨a, H⟩)
      · exact ⟨_, _, _, ih _ _ H, (if_neg (by simp [failed])).mpr (List.map_map.trans List.map_map)⟩
      · exact ⟨_, _, _, ih _ _ H, (if_pos ⟨h, rfl⟩).mpr (congrArg (List.cons _) List.map_map)⟩
end Prog
theorem pi_split {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β] (μ : Law α) (φ : ι → α → β)
    (A : ι → Prop) (F : (ι → α) → (ι → β) → ℝ)
    (hF : ∀ s s' u u', (∀ p, A p → s p = s' p) → (∀ p, ¬ A p → u p = u' p) → F s u = F s' u') :
    (Law.pi fun _ => μ).E (fun s => (Law.pi fun p => μ.map (φ p)).E (F s)) =
    (Law.pi fun _ => μ).E fun s => F s fun p => φ p (s p) := by
  have m : ∀ G : (ι → β) → ℝ, (Law.pi fun p => μ.map (φ p)).E G = (Law.pi fun _ => μ).E fun t => G fun p => φ p (t p) := by
    intro G
    rw [← Law.E_map (Law.pi fun _ => μ) (fun t p => φ p (t p)) G]
    refine sum_congr rfl fun u _ => congrArg (· * G u) ?_
    simp only [Law.pi, Law.map]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine sum_congr rfl fun t _ => ?_
    rw [prod_ite_zero]; simp [funext_iff]
  have inv : Function.Involutive fun z : (ι → α) × (ι → α) =>
      ((fun p => if A p then z.1 p else z.2 p), fun p => if A p then z.2 p else z.1 p) := fun z => by
    ext p <;> by_cases h : A p <;> simp [h]
  simp only [m]
  refine (Law.E_prod _ _ fun z : (ι → α) × (ι → α) => F z.1 fun p => φ p (z.2 p)).symm.trans (Eq.trans ?_
    ((Law.E_prod _ (Law.pi fun _ : ι => μ) fun z => F z.1 fun p => φ p (z.1 p)).trans
      (Law.E_congr _ fun s => Law.E_const _ (F s fun p => φ p (s p)))))
  unfold Law.E
  rw [← inv.bijective.sum_comp]
  refine sum_congr rfl fun z _ => congrArg₂ _ ?_ (hF _ _ _ _ (fun p h => if_pos h) fun p h => by simp [h])
  simp only [Law.prod, Law.pi, ← prod_mul_distrib]
  exact prod_congr rfl fun p _ => by split_ifs; exacts [rfl, mul_comm _ _]

/-- A leaf type with its honest prover, and a simulator of its views. Challenges are listed newest first. -/
structure Prover (S : Sys) [Fintype S.Salt] where
  id : S.Ty
  leaf : S.leaf id
  plain : ∀ i, S.b id i = 0
  (Req Rc Sc Key : Type)
  [finR : Fintype Rc] [finS : Fintype Sc] [finK : Fintype Key]
  sl : Law S.Salt
  kl : Law Key
  /-- the string hashed for a column; rt from key and leaves; the clear part of a query -/
  col : S.Salt → S.Sym → S.Str
  root : Req → Key → (Fin (S.ℓ id) → S.Hash) → S.Root
  cl : S.T → S.Cl
  (x : Req → S.Hd) (y : Req → S.Port)
  f : Rc → ℕ → S.Sym
  msg : Rc → List S.Chal → S.Msg
  sc : Req → List S.Chal → Law Sc
  sv : Sc → (ℕ → S.Msg) × (Fin (S.ℓ id) → Option S.Sym)
attribute [instance] Prover.finR Prover.finS Prover.finK
namespace Prover
open Prog
variable {S : Sys} [Fintype S.Salt] [Fintype S.Hash] [Nonempty S.Hash] (P : Prover S) {Gb Out : Type} [Fintype Gb]
abbrev Pos := Fin (S.ℓ P.id)
abbrev View := (ℕ → S.Msg) × (P.Pos → Option S.Sym)
/-- τ_r, all leaves, the opened columns with salts: stub and body follow. -/
abbrev Resp := S.T × (P.Pos → S.Hash) × (P.Pos → Option (S.Sym × S.Salt))
abbrev Pg (S : Sys) (Gb Out : Type) := Prog S.Qry (Option S.Chal) S.Ans Gb Out
def qry (i : ℕ) (prev : S.Hd ⊕ S.Link) (τ : S.T) : S.Qry := .step P.id i prev (S.D P.id i τ) (P.cl τ)
/-- The rounds, one mode each. With halt, the run stops at a query that was asked before. -/
noncomputable def loop (halt : Bool) (stop : Out) (msg : List S.Chal → S.Msg) (k : S.T → List S.Chal → Pg S Gb Out) :
    List (Option S.Chal) → S.Hd ⊕ S.Link → S.T → List S.Chal → Pg S Gb Out
  | [], _, τ, c => k τ c
  | m :: ms, prev, τ, c => .peek (P.qry c.length prev τ) fun b => if halt ∧ b then .done stop else
      .ask (P.qry c.length prev τ, m) fun a => if a.1 = none then
        loop halt stop msg k ms (.inr a.2.1) (if ms = [] then τ else .next τ (msg (a.2.2 :: c))) (a.2.2 :: c) else .done stop
noncomputable def chals : ℕ → ℕ → (List S.Chal → Pg S Gb Out) → Pg S Gb Out
  | 0, _, k => k []
  | n+1, i, k => draw (S.law P.id i) fun ρ => chals n (i + 1) fun l => k (ρ :: l)
noncomputable def cols (r : P.Rc) (c : List S.Chal) (p : P.Pos) : Option S.Sym :=
  if p.val ∈ S.pos P.id (c.headD default) then some (P.f r p) else none
/-- The honest view on challenges l, oldest first. -/
noncomputable def view (r : P.Rc) (l : List S.Chal) : P.View :=
  (fun i => P.msg r (l.take (max 1 (min i (S.last P.id)))).reverse, P.cols r l.reverse)
/-- A way to answer a press: it gets the stop output and the rest of the run, both as functions of rt. -/
abbrev Impl (Gb Out : Type) := P.Req → (S.Root → Out) → (S.Root → P.Resp → Pg S Gb Out) → Pg S Gb Out
noncomputable def real (coins : P.Req → Law P.Rc) (halt : Bool) : P.Impl Gb Out := fun e stop k =>
  draw (coins e) fun r => draw P.kl fun κ => draw (Law.pi fun _ : P.Pos => P.sl) fun s =>
    let lv := fun p : P.Pos => S.h (P.col (s p) (P.f r p))
    P.loop halt (stop (P.root e κ lv)) (P.msg r) (fun τ c => k (P.root e κ lv) (τ, lv, fun p => (P.cols r c p).map (·, s p)))
      (List.replicate (S.last P.id + 1) none) (.inl (P.x e)) (.first (P.y e) (P.root e κ lv)) []
noncomputable def fromView (leaf : P.Pos → Law S.Hash) (l : List S.Chal) (v : P.View) : P.Impl Gb Out := fun e stop k =>
  draw P.kl fun κ => draw (Law.pi fun _ : P.Pos => P.sl) fun s => draw (Law.pi leaf) fun u =>
    let lv := fun p => (v.2 p).elim (u p) fun c => S.h (P.col (s p) c)
    P.loop true (stop (P.root e κ lv)) (fun c => v.1 c.length) (fun τ _ => k (P.root e κ lv) (τ, lv, fun p => (v.2 p).map (·, s p)))
      (l.map some) (.inl (P.x e)) (.first (P.y e) (P.root e κ lv)) []
/-- The distinguisher for salts: unopened leaves come from a leaf oracle on the column. -/
noncomputable def mid (coins : P.Req → Law P.Rc) (leaf : S.Sym → Law S.Hash) : P.Impl Gb Out := fun e stop k =>
  P.chals (S.last P.id + 1) 0 fun l => draw (coins e) fun r => P.fromView (fun p => leaf (P.f r p)) l (P.view r l) e stop k
noncomputable def hashLeaf (c : S.Sym) : Law S.Hash := P.sl.map fun s => S.h (P.col s c)
noncomputable def sim : P.Impl Gb Out := fun e stop k =>
  P.chals (S.last P.id + 1) 0 fun l => draw (P.sc e l) fun z => P.fromView (fun _ => Law.uniform _) l (P.sv z) e stop k
/-- Z1: what a run shows has the law of the simulator. -/
def Z1 (coins : P.Req → Law P.Rc) : Prop := ∀ e l (g : P.View → ℝ), l.length = S.last P.id + 1 →
  (P.sc e l).E (fun z => g (P.sv z)) = (coins e).E fun r => g (P.view r l)
/-- All other parties. The output may read the list of presses. -/
inductive Adv (P : Prover S) (Gb O : Type) where
  | done (o : O)
  | coin (n : ℕ) (μ : Law (Fin n)) (next : Fin n → Adv P Gb O)
  | query (q : S.Qry) (next : Option Gb × S.Ans → Adv P Gb O)
  | press (e : P.Req) (next : P.Resp → Adv P Gb O)
variable {P} {O : Type} (fin : Option O → List (P.Req × S.Root) → Out)
def Adv.run (impl : P.Impl Gb Out) : P.Adv Gb O → List (P.Req × S.Root) → Pg S Gb Out
  | .done o, hs => .done (fin (some o) hs)
  | .coin n μ nx, hs => .coin n μ fun i => (nx i).run impl hs
  | .query q nx, hs => .ask (q, none) fun a => (nx a).run impl hs
  | .press e nx, hs => impl e (fun rt => fin none ((e, rt) :: hs)) fun rt r => (nx r).run impl ((e, rt) :: hs)
/-- At most n queries, a press counting one a round. -/
def Adv.Asks : P.Adv Gb O → ℕ → Prop
  | .done _, _ => True
  | .coin _ _ nx, n => ∀ i, (nx i).Asks n
  | .query _ nx, n => 0 < n ∧ ∀ a, (nx a).Asks (n - 1)
  | .press _ nx, n => S.last P.id + 1 ≤ n ∧ ∀ a, (nx a).Asks (n - (S.last P.id + 1))

variable {fl : S.Ask → Law (Gb × S.Ans)} {K : Table S.Qry S.Ans Gb → Out → ℝ}
local notation "V" => Prog.val S.oracle fl K
theorem run_mono {i i' : P.Impl Gb Out} (h : ∀ e (hs : S.Root → _) k k', (∀ rt r tb, V (k rt r) tb ≤ V (k' rt r) tb) → ∀ tb,
    V (i e (fun rt => fin none (hs rt)) k) tb ≤ V (i' e (fun rt => fin none (hs rt)) k') tb) (A : P.Adv Gb O) :
    ∀ hs tb, V (A.run fin i hs) tb ≤ V (A.run fin i' hs) tb := by
  induction A with
  | done o => exact fun _ _ => le_rfl
  | coin n μ nx ih => exact fun hs tb => Law.E_mono _ fun j => ih j hs tb
  | query q nx ih => exact fun hs => ask_mono _ _ fun a => ih a hs
  | press e nx ih => exact fun hs => h e _ _ _ fun rt r => ih r _
theorem loop_mono {h h' stop msg k k'} (hk : ∀ τ c tb, V (k τ c) tb ≤ V (k' τ c) tb)
    (hh : h = h' ∨ (h = false ∧ (∀ tb o, K tb o ≤ 1) ∧ ∀ tb, K tb stop = 1)) (ms) : ∀ prev τ c tb,
    V (P.loop h stop msg k ms prev τ c) tb ≤ V (P.loop h' stop msg k' ms prev τ c) tb := by
  induction ms with
  | nil => exact fun _ => hk
  | cons m ms ih =>
    intro prev τ c tb
    have a := ask_mono S.oracle fl (k := K) (q := (P.qry c.length prev τ, m)) (fun a tb => show V (if a.1 = none then
      P.loop h stop msg k ms (.inr a.2.1) (if ms = [] then τ else .next τ (msg (a.2.2 :: c))) (a.2.2 :: c) else .done stop) tb ≤
      V (if a.1 = none then P.loop h' stop msg k' ms (.inr a.2.1) (if ms = [] then τ else .next τ (msg (a.2.2 :: c))) (a.2.2 :: c)
        else .done stop) tb by by_cases z : a.1 = none <;> simp only [z, if_true, if_false, ih, le_refl]) tb
    rw [loop, loop, Prog.val, Prog.val]
    rcases hh with rfl | ⟨rfl, h1, h2⟩
    · by_cases z : h = true ∧ (tb (P.qry c.length prev τ)).isSome = true
      exacts [by rw [if_pos z, if_pos z], by rwa [if_neg z, if_neg z]]
    · rw [if_neg (by simp)]
      by_cases z : h' = true ∧ (tb (P.qry c.length prev τ)).isSome = true
      exacts [by rw [if_pos z]; exact (val_le _ _ h1 _ _).trans_eq (h2 _).symm, by rwa [if_neg z]]
variable (P) in
noncomputable def EC : ℕ → ℕ → (List S.Chal → ℝ) → ℝ
  | 0, _, k => k []
  | n+1, i, k => (S.law P.id i).E fun ρ => EC n (i + 1) fun l => k (ρ :: l)
theorem val_chals (tb n) : ∀ i k, V (P.chals n i k) tb = P.EC n i fun l => V (k l) tb := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih => intro i k; simp only [chals, EC, val_draw, ih]
theorem EC_mono (n) : ∀ i {k k'}, (∀ l, l.length = n → k l ≤ k' l) → P.EC n i k ≤ P.EC n i k' := by
  induction n with
  | zero => exact fun _ _ _ h => h _ rfl
  | succ n ih => exact fun i _ _ h => Law.E_mono _ fun ρ => ih _ fun l e => h _ (congrArg (· + 1) e)
theorem EC_comm {α : Type} [Fintype α] (μ : Law α) (n) : ∀ i (k : List S.Chal → α → ℝ),
    P.EC n i (fun l => μ.E (k l)) = μ.E fun a => P.EC n i fun l => k l a := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih => intro i k; simp only [EC, ih]; exact Law.E_comm _ _ _
theorem EC_const (x : ℝ) (n) : ∀ i, P.EC n i (fun _ => x) = x := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih => intro i; simp only [EC, ih, Law.E_const]
/-- Until a stop all queries are new: drawing the challenges first and programming them keeps the law. -/
theorem loop_first {stop msg k} (n) : ∀ prev τ c tb (msg' : List S.Chal → List S.Chal → S.Msg),
    (∀ l j, 0 < j → j < n → l.length = n → msg' l ((l.take j).reverse ++ c) = msg ((l.take j).reverse ++ c)) →
    V (P.loop true stop msg k (List.replicate n none) prev τ c) tb = P.EC n c.length fun l =>
      V (P.loop true stop (msg' l) (fun τ _ => k τ (l.reverse ++ c)) (l.map some) prev τ c) tb := by
  induction n with
  | zero => exact fun _ _ _ _ _ _ => rfl
  | succ n ih =>
    intro prev τ c tb msg' hm
    simp only [List.replicate_succ, EC, List.map_cons, loop, Prog.val, true_and]
    cases h : tb (P.qry c.length prev τ) with
    | some a => simp only [Option.isSome_some, if_true, EC_const, Law.E_const]
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, if_false, Prog.val, h, Option.elim_none, if_true]
      simp only [qry, oracle, P.plain, pow_zero, sub_self, zero_mul, zero_add, one_mul, Law.E_prod, Law.E_dirac, Option.getD_some,
        EC_comm]
      refine (Law.E_comm _ _ _).trans (Law.E_congr _ fun ρ => Law.E_congr _ fun lk => (ih _ _ _ _ (fun l => msg' (ρ :: l))
        fun l j j0 jn e => by simpa using hm (ρ :: l) (j + 1) (by omega) (by omega) (congrArg (· + 1) e)).trans
        (le_antisymm ?_ ?_)) <;> refine EC_mono _ _ fun l e => le_of_eq ?_ <;>
      · have : (if List.replicate n (none : Option S.Chal) = [] then τ else τ.next (msg (ρ :: c))) =
            if l.map some = [] then τ else τ.next (msg' (ρ :: l) (ρ :: c)) := ite_congr (by simp [← e]) (fun _ => rfl) fun x =>
          congrArg _ (hm (ρ :: l) 1 one_pos (by cases l <;> simp_all; omega) (congrArg (· + 1) e)).symm
        simp only [this, List.reverse_cons, List.append_assoc, List.singleton_append]
        rfl
theorem view_mono {leaf l v e stop k k'} (hk : ∀ rt r tb, V (k rt r) tb ≤ V (k' rt r) tb) (tb) :
    V (P.fromView leaf l v e stop k) tb ≤ V (P.fromView leaf l v e stop k') tb := by
  simp only [fromView, val_draw]
  exact Law.E_mono _ fun _ => Law.E_mono _ fun _ => Law.E_mono _ fun _ => loop_mono (fun _ _ => hk _ _) (.inl rfl) _ _ _ _ _
theorem real_mid (coins e stop k tb) : V (P.real coins true e stop k) tb = V (P.mid coins P.hashLeaf e stop k) tb := by
  simp only [real, mid, fromView, val_draw, val_chals]
  rw [EC_comm]
  refine Law.E_congr _ fun r => ?_
  rw [EC_comm]
  refine Law.E_congr _ fun κ => Eq.trans ?_ (congrArg _ (funext fun l => (pi_split P.sl (fun (p : P.Pos) s => S.h (P.col s (P.f r p)))
    (fun p => p.val ∈ S.pos P.id (l.reverse.headD default)) _ fun s s' u u' h1 h2 => ?_).symm))
  · rw [EC_comm]
    refine Law.E_congr _ fun s => (loop_first _ _ _ _ _ (fun l c => (P.view r l).1 c.length) fun l j j0 jn e => ?_).trans
      (congrArg _ (funext fun l => ?_))
    · simp only [view, List.append_nil, List.length_reverse, List.length_take]; congr 3; omega
    have : (fun p => ((P.view r l).2 p).elim (S.h (P.col (s p) (P.f r p))) fun c => S.h (P.col (s p) c)) =
        fun p : P.Pos => S.h (P.col (s p) (P.f r p)) := funext fun p => by simp only [view, cols]; split_ifs <;> rfl
    simp only [this, List.append_nil]
    rfl
  · have a : (fun p => ((P.view r l).2 p).elim (u p) fun c => S.h (P.col (s p) c)) =
        fun p => ((P.view r l).2 p).elim (u' p) fun c => S.h (P.col (s' p) c) := funext fun p => by
      simp only [view, cols]; split_ifs with h; exacts [by rw [h1 p h]; rfl, h2 p h]
    have b : (fun p => ((P.view r l).2 p).map (·, s p)) = fun p => ((P.view r l).2 p).map (·, s' p) := funext fun p => by
      simp only [view, cols]; split_ifs with h; exacts [by rw [h1 p h], rfl]
    simp only [a, b]
/-- First half: the real run against the distinguisher with true leaves, stops counted as wins. -/
theorem to_mid (h1 : ∀ tb o, K tb o ≤ 1) (h2 : ∀ tb hs, K tb (fin none hs) = 1) (coins) (A : P.Adv Gb O) (hs tb) :
    V (A.run fin (P.real coins false) hs) tb ≤ V (A.run fin (P.mid coins P.hashLeaf) hs) tb :=
  run_mono fin (fun e hs k k' hk tb => le_trans (by
    simp only [real, val_draw]
    exact Law.E_mono _ fun _ => Law.E_mono _ fun _ => Law.E_mono _ fun _ =>
      loop_mono (fun _ _ => hk _ _) (.inr ⟨rfl, h1, fun _ => h2 _ _⟩) _ _ _ _ _) (real_mid coins e _ k' tb).le) A hs tb
/-- Second half: with uniform leaves the simulator serves. -/
theorem to_sim {coins} (z : P.Z1 coins) (A : P.Adv Gb O) (hs tb) :
    V (A.run fin (P.mid coins fun _ => Law.uniform _) hs) tb ≤ V (A.run fin P.sim hs) tb :=
  run_mono fin (fun e hs k k' hk tb => by
    simp only [mid, sim, val_draw, val_chals]
    exact EC_mono _ _ fun l n => (z e l (fun v => V (P.fromView _ l v e _ k) tb) n).ge.trans (Law.E_mono _ fun _ => view_mono hk tb))
    A hs tb

/-! The simulated run as a main line -/
variable (P) in
/-- Programmed queries are of the type; a first one is that of a press in hs; a later one holds a programmed link. -/
def Marked (p0 : Option S.Qry) (L : List (S.Ask × S.Ans)) (hs : List (P.Req × S.Root)) : Prop := ∀ q ρ a, ((q, some ρ), a) ∈ L →
  some q = p0 ∨ (∃ z ∈ hs, (∃ κ lv, z.2 = P.root z.1 κ lv) ∧ q = P.qry 0 (.inl (P.x z.1)) (.first (P.y z.1) z.2)) ∨
    ∃ i lk τ, q = P.qry i (.inr lk) τ ∧ ∃ q' ρ' ρ'', ((q', some ρ'), lk, ρ'') ∈ L
def Ends (p0 : Option S.Qry) (hs : List (P.Req × S.Root)) (L : List (S.Ask × S.Ans)) (o : Out) : Prop :=
  ∃ x hs', o = fin x hs' ∧ hs ⊆ hs' ∧ P.Marked p0 L hs'
theorem loop_ends {hs msg} {k : _ → _ → Pg S Gb Out} (hk : ∀ τ c tb L o, Runs (k τ c) tb L o → Ends fin none hs L o) (l : List S.Chal) :
    ∀ prev τ c tb L o, Runs (P.loop true (fin none hs) msg k (l.map some) prev τ c) tb L o →
      Ends fin (some (P.qry c.length prev τ)) hs L o := by
  induction l with
  | nil => exact fun _ τ c tb L o h => (hk τ c tb L o h).imp fun _ => Exists.imp fun _ x =>
      ⟨x.1, x.2.1, fun q ρ a m => (x.2.2 q ρ a m).imp_left (by simp)⟩
  | cons ρ l ih =>
    intro prev τ c tb L o h
    have st : ∀ {tb L}, Runs (.done (fin none hs) : Pg S Gb Out) tb L o → Ends fin (some (P.qry c.length prev τ)) hs L o :=
      fun x => ⟨_, _, x.2, List.Subset.refl _, by simp [Marked, x.1]⟩
    rw [List.map_cons, loop, Runs] at h
    by_cases z : true = true ∧ (tb (P.qry c.length prev τ)).isSome = true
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
    · rcases m q ρ' b y with u | u | ⟨i, lk, t, u, q', r1, r2, w⟩
      exacts [.inr (.inr ⟨_, _, _, Option.some.inj u, _, _, _, List.mem_cons_self⟩), .inr (.inl u),
        .inr (.inr ⟨i, lk, t, u, q', r1, r2, List.mem_cons_of_mem _ w⟩)]
theorem chals_runs {tb L o} (n) : ∀ i (k : _ → Pg S Gb Out), Runs (P.chals n i k) tb L o → ∃ l, Runs (k l) tb L o := by
  induction n with
  | zero => exact fun _ _ h => ⟨_, h⟩
  | succ n ih => exact fun _ _ ⟨_, h⟩ => (ih _ _ h).elim fun _ x => ⟨_, x⟩
theorem sim_ends (A : P.Adv Gb O) : ∀ hs tb L o, Runs (A.run fin P.sim hs) tb L o → Ends fin none hs L o := by
  induction A with
  | done o => exact fun hs _ _ _ x => ⟨_, _, x.2, List.Subset.refl _, by simp [Marked, x.1]⟩
  | coin n μ nx ih => exact fun hs _ _ _ ⟨i, x⟩ => ih i _ _ _ _ x
  | query q nx ih =>
    rintro hs tb L o ⟨a, tb', L', r, e⟩
    obtain ⟨x, hs', e1, s, m⟩ := ih _ _ _ _ _ r
    split_ifs at e <;> subst e
    · refine ⟨x, hs', e1, s, fun q ρ b y => (m q ρ b ((List.mem_cons.mp y).resolve_left (by simp))).imp_right (.imp_right ?_)⟩
      exact fun ⟨i, lk, t, u, q', r1, r2, w⟩ => ⟨i, lk, t, u, q', r1, r2, List.mem_cons_of_mem _ w⟩
    · exact ⟨x, hs', e1, s, m⟩
  | press e nx ih =>
    intro hs tb L o h
    obtain ⟨l, _, _, _, _, h⟩ := chals_runs _ _ _ h
    obtain ⟨x, hs', e1, s, m⟩ := loop_ends fin (fun _ _ => ih _ _) _ _ _ _ _ _ _ h
    exact ⟨x, hs', e1, List.subset_of_cons_subset s, fun q ρ a y => .inr ((m q ρ a y).elim
      (fun u => .inl ⟨_, s List.mem_cons_self, ⟨_, _, rfl⟩, Option.some.inj u⟩) _root_.id)⟩
theorem Marked.programs {L hs} (m : P.Marked none L hs) : Programs L := fun q ρ a y => by
  rcases m q ρ a y with u | ⟨z, -, -, rfl⟩ | ⟨i, lk, t, rfl, w⟩
  exacts [(nomatch u), ⟨_, _, _, _, _, rfl, P.leaf, by simp⟩, ⟨_, _, _, _, _, rfl, P.leaf, fun _ e => Sum.inr.inj e ▸ w⟩]
theorem sim_asks {C : S.Ask → Prop} (c0 : ∀ q, C (q, none)) (c1 : ∀ i x τ m, C (P.qry i x τ, m)) (A : P.Adv Gb O) :
    ∀ hs n, A.Asks n → (A.run fin P.sim hs).Asks C n := by
  have lp : ∀ stop msg (k : _ → _ → Pg S Gb Out) n, (∀ τ c, (k τ c).Asks C n) → ∀ ms prev τ c,
      (P.loop true stop msg k ms prev τ c).Asks C (n + ms.length) := fun stop msg k n hk ms => by
    induction ms with
    | nil => exact fun _ => hk
    | cons m ms ih =>
      intro prev τ c b
      cases b
      swap; · trivial
      refine ⟨c1 _ _ _ _, Nat.succ_pos _, fun a => ?_⟩
      by_cases g : a.1 = none <;> simp only [g, if_true, if_false]
      exacts [ih _ _ _, trivial]
  have ch : ∀ N n i (k : _ → Pg S Gb Out), (∀ l, l.length = n → (k l).Asks C N) → (P.chals n i k).Asks C N := fun N n => by
    induction n with
    | zero => exact fun _ _ h => h _ rfl
    | succ n ih => exact fun _ _ h _ => ih _ _ fun l e => h _ (congrArg (· + 1) e)
  induction A with
  | done o => exact fun _ _ _ => trivial
  | coin n μ nx ih => exact fun hs n h i => ih i hs n (h i)
  | query q nx ih => exact fun hs n h => ⟨c0 q, h.1, fun a => ih a hs _ (h.2 a)⟩
  | press e nx ih =>
    refine fun hs n h => ch _ _ _ _ fun l len _ _ _ _ => ?_
    rw [show n = n - (S.last P.id + 1) + (l.map some).length by have := h.1; simp [len]; omega]
    exact lp _ _ _ _ (fun _ _ => ih _ _ _ (h.2 _)) _ _ _ _
end Prover
end LoggedLedger
