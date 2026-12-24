import NodeHiding.LedgerPrivacy
import NodeHiding.NodeProverStops
import NodeHiding.NamedChainRelease
/-! ledger_priv: an instance of its premises, and runs of the splice rule on the toy ledger. -/
open Classical
noncomputable section
namespace NodeHiding.HidingResults
open Reproofs Law MaskedHiding NodeHiding World
open PrunedLedger (Adv2 pairsStop tbl Form gameR moveR)

section
variable {Q : ℕ} {Tau Td Ξ St In X Str Os D₁ D₂ Pt Rc Ob : Type}
  (w : World 2 Q Tau Td Ξ Unit St In X Str Os D₁ D₂ Pt Rc Ob) (τ : Tau) (ξ : Ξ) (a : Fin Q → St → List Rc × Option Ob)
/-- side s of the game on bytes ends with v, on the toy hash and fixed seeds -/
def ends (hl : Halt 2) (s : Bool) (v : Option Bool) (A : Adv2 2) : Bool := (w.byte PrunedLedger.ToySizeRuns.P PrunedLedger.ToySizeRuns.S hl s v τ ξ toyE (lift A)
  ⟨[], [], [], [], [], []⟩ ⟨[], [], []⟩ ⟨[], []⟩ 0).eval id fun q => a q.1 q.2.1
/-- output of side s under the rule of the ledger model; a stop gives false -/
def ruled (s : Bool) (A : Adv2 2) : Bool := gameR PrunedLedger.ToySizeRuns.P PrunedLedger.ToySizeRuns.S toyE (A.side PrunedLedger.ToySizeRuns.P s) ⟨[], [], []⟩ ⟨[], []⟩
variable (hc : ∀ m, w.chk τ m ()) (hQ : 5 ≤ Q)
include hc hQ

/-- All these pairs agree and count.  The rule lets pass a foreign form, a copy, and the commitment of an opened
note; it stops a released action word, a change commitment, another fee, a listed nullifier. -/
theorem splice_runs (s) :
    let pass : List (Bool × (Form → ℕ → Form)) :=
      [(false, fun _ _ => foreign 12), (false, fun Y _ => Y), (true, fun Y _ => foreign (Y.shows.headD 0))]
    let stop : List (Bool × (Form → ℕ → Form)) := [(false, fun Y _ => foreign (Y.shows.headD 0)),
      (false, fun Y _ => foreign Y.cms), (false, fun Y _ => {Y with fee := 2}), (false, fun _ nf => foreign nf)]
    (∀ p ∈ pass ++ stop, ends w τ ξ a never s (some true) (goesOn p.1 p.2) = true) ∧
    (∀ p ∈ pass, ruled s (goesOn p.1 p.2) = true) ∧ ∀ p ∈ stop, ruled s (goesOn p.1 p.2) = false := by
  have e : ∀ o f, ends w τ ξ a never s (some true) (goesOn o f) = (twoRuns (goesOn o f) s).2 := fun o f => by
    rw [ends, byte_eval, run_lift _ _ w hc _ 5 _ _ _ _ (moves_goes o f) (by omega)]; simp [twoRuns]
  have r : ∀ A, ruled s A = (twoRuns A s).1 := fun _ => rfl
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := runs s
  simp only [List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    e, r, r1, r2, r3, r4, r5, r6, r7, and_self]

/-- the premise on splices is needed: one splice tells the sides apart; it is what the premise halts -/
theorem splice_wins : (∀ s, ends w τ ξ a never s (some true) spliced = !s) ∧ ends w τ ξ a splice false none spliced = true := by
  have e := fun s => (run_lift PrunedLedger.ToySizeRuns.P PrunedLedger.ToySizeRuns.S w hc (s := s) (ξ := ξ) (E := toyE) (a := fun q => a q.1 q.2.1) _ 5 0
    ⟨[], [], [], [], [], []⟩ ⟨[], [], []⟩ ⟨[], []⟩ moves_spliced (by omega)).trans (congrArg some (raw_spliced s))
  refine ⟨fun s => by rw [ends, byte_eval, e]; cases s <;> rfl, ?_⟩
  rw [ends, byte_eval, decide_eq_true_eq]
  refine (w.halt_or _ _ (g := splice) _ _ _ _ _ (e false)).resolve_left fun c => ?_
  have := w.drop _ _ (hl := never.or splice) (fun _ _ _ _ h => Or.inr h.1) a _ _ _ _ _ c
  rw [prog_lift w hc _ _ 5 0 moves_spliced (by omega)] at this
  exact Bool.false_ne_true (rule_spliced.symm.trans this)
end

variable {K F Zd Tau Td : Type} [Field K] [Finite K] [Field F] [CharP F 2] [Finite F] [Algebra K F] (Su : Setup K F)
  (b : Module.Basis (Fin 3) K F) (R₀ : Reg K F Bool K F ((K × K) × Option Td) Zd 8) (hn : R₀.n false ≤ R₀.n true)
  (h : Bool → Hsh (Fin 8 → K) (Option (Vw K F)) (Coin F) (Fin n0) K Zd 55 8) (Fn : Td → Tau) (stm : Form → ℕ → K)
/-- a checked child on the root r -/
def kid (τ : Tau) (r : K) : Inp Bool K F F ((K × K) × Option Td) :=
  let R := (Toy.nodeB b R₀ hn h Fn τ).R
  ([⟨false, r, R.acc false 0, R.val (R.n false) fun _ => 1⟩], 0, none)
/-- releases are steps of the toy id with a slot; the adversary plays two plans and two releases -/
def toyW : World 2 5 Tau Td Unit Unit K (Inp Bool K F F ((K × K) × Option Td)) (Tau × K) Unit Unit (Pads K F 8)
    (Dr (Mask K F) (Fin n0) K 55 8) (ℕ → F) (((ℕ → F) × F) × PRec (Option (Vw K F)) (Coin F) (Fin n0) K Zd 55 8)
    (Option (Obj Bool K F F)) where
  T τ := at' ((Toy.nodeB b R₀ hn h Fn τ).node Su).two true
  dec x := (x.1, x.2, kid b R₀ hn h Fn x.1 x.2)
  chk _ _ _ := True
  stm := stm
  coins := ret ()
  inner τ _ E hon _ m _ := ((τ, match (moveR PrunedLedger.ToySizeRuns.P PrunedLedger.ToySizeRuns.S E hon ⟨[], []⟩ (m.move false)).1 with
    | .form Y an => stm Y an | _ => 0), ((), ()), ())
  Fn := Fn
  base td := ret (some fun _ => simIn td (kid b R₀ hn h Fn (Fn td) 0))
  A _ := lift pairsStop

/-- The premises of ledger_priv under the premise on splices hold, with P_stop = ε* = 0, for any N, H, 𝖥 and seeding; ℬ is pairsStop,
which the rule does not stop on the toy hash (pairsStop_run).  No value of prf, col, prg, e, e' is shown small. -/
theorem ledger_priv_instance {Wd Dg Seed Sd Tb Key : Type} [Finite Tau] [Nonempty Tau] [Finite Td] [Nonempty Td]
    [Finite Wd] [Nonempty Wd] [Finite Dg] [Finite Seed] [Nonempty Seed] [Finite Sd] [Nonempty Sd] [Finite Tb]
    [Finite Key] [Nonempty Key] (N : ℕ) [NeZero N] (H) (R : Rows (Tau × K) Unit Wd Dg Seed Sd Unit Tb Key _ _ 8) :
    let Nd := Toy.nodeB b R₀ hn h Fn
    let w := toyW Su b R₀ hn h Fn stm
    let Z := PrunedLedger.cZ 99999 60
    (∀ τ, (Nd τ).R.app = branch Toy.app w.Fn τ ∧ (Nd τ).ZSC Su) ∧
    (∀ td i, (w.base td).w (some i) ≠ 0 → ∃ x r, (Nd (w.Fn td)).R.Valid (true, r) x ∧ i = fun _ => simIn td x) ∧
    (∃ prf col prg, w.Terms PrunedLedger.ToySizeRuns.P PrunedLedger.ToySizeRuns.S N H (tbl Z).atom R splice never prf col prg 0 0) ∧
    (∀ td i D, w.B 8 td i D = pairsStop) ∧ ∃ e e', Ledger PrunedLedger.ToySizeRuns.P PrunedLedger.ToySizeRuns.S N H pairsStop (PrunedLedger.cQ 60) Z e e' := by
  intro Nd w Z
  have v : ∀ τ r, (Nd τ).R.Valid (true, r) (kid b R₀ hn h Fn τ r) := fun τ r =>
    ⟨trivial, .cons ⟨trivial, rfl, acc_true (Nd τ).R false 0⟩ .nil, rfl⟩
  have bd : ∀ f : Bool → Bool → ℝ, ∃ c, ∀ s t, f s t ≤ c := fun f =>
    (Finite.exists_le fun p : Bool × Bool => f p.1 p.2).imp fun c q s t => q (s, t)
  refine ⟨fun τ => ⟨rfl, (toy_branch Su b R₀ hn h Fn τ).2.1⟩, fun td i e => ⟨_, 0, v _ 0, (Option.some.inj (supp_ret e)).symm⟩,
    ?_, fun td i D => prog_lift w (fun _ => trivial) _ _ 5 0 moves_pairsStop le_rfl, ?_⟩
  · obtain ⟨a, e⟩ := w.pr0_eq PrunedLedger.ToySizeRuns.P PrunedLedger.ToySizeRuns.S N H (tbl Z).atom R
    have z : ∀ (p t : Prop) s, w.pr0 PrunedLedger.ToySizeRuns.P PrunedLedger.ToySizeRuns.S N H (tbl Z).atom R ⟨p, fun R cm _ Y => t ∧ R.Splice cm Y⟩ s none = 0 := by
      intro p t s
      have n : ∀ ω a, ¬ w.fin (cap := 8) PrunedLedger.ToySizeRuns.P PrunedLedger.ToySizeRuns.S N H (tbl Z).atom ⟨p, fun R cm _ Y => t ∧ R.Splice cm Y⟩ s ω a = none :=
        fun ω a => no_halt _ _ w p t (fun hon B n m Y an q => ⟨_, by simp only [w, toyW, form_same _ _ _ _ _ _ _ q], v _ _⟩)
          pairsStop _ _ _ _ copies_pairsStop
      simp only [e, Pr, n, if_false, E_const]
    refine ⟨_, _, _, (bd _).choose_spec, (bd _).choose_spec, (bd _).choose_spec, fun s => le_of_eq ?_, fun s => le_of_eq ?_⟩
    · have := z True False s
      simp only [false_and] at this
      rw [invalid, this, w_bind, zero_add]
      exact (E_congr _ fun td => by_contra fun c => by cases supp_ret c).trans (E_const _ 0)
    · have := z False True s
      simp only [true_and] at this
      rw [splice, this, (w.never_zero _ _ N H _ R s).2, add_zero]
  · have sh : ∀ s, PrunedLedger.Short 99999 (PrunedLedger.play' PrunedLedger.ToySizeRuns.P PrunedLedger.ToySizeRuns.S (pairsStop.side PrunedLedger.ToySizeRuns.P s)) 60 :=
      fun | false => PrunedLedger.short0' | true => PrunedLedger.short1'
    obtain ⟨e, e0, he⟩ := bound_list (fun x : Bool × Bool × List (PrunedLedger.Nm Z) => x.2.2.head?.elim 0 fun K =>
      KeyedHops.redAdv N H PrunedLedger.keyPos x.2.2.tail K (PrunedLedger.vacant K.1) ((PrunedLedger.gameG PrunedLedger.ToySizeRuns.P PrunedLedger.ToySizeRuns.S H Z (pairsStop.side PrunedLedger.ToySizeRuns.P x.1)).pg x.2.1))
      ([false, true] ×ˢ [false, true] ×ˢ (PrunedLedger.keyList Z).tails)
    obtain ⟨e', -, he'⟩ := bound_list (fun x : Bool × ℕ => Hide.avg N fun y =>
      (PrunedLedger.gameG PrunedLedger.ToySizeRuns.P PrunedLedger.ToySizeRuns.S H Z (pairsStop.side PrunedLedger.ToySizeRuns.P x.1)).find H N y (some x.2)) ([false, true] ×ˢ List.range Z)
    have bl : ∀ s, s ∈ [false, true] := by decide
    refine ⟨e, e', e0, fun K => K.2.1 ≤ PrunedLedger.cB 99999 60, PrunedLedger.keys_low, PrunedLedger.pairsStop_keeps, fun s => (PrunedLedger.counters (sh s)).1,
      fun s => (PrunedLedger.counters (sh s)).2.1, fun s t K T q => ?_,
      fun s j q => he' (s, j) (List.pair_mem_product.2 ⟨bl s, List.mem_range.2 q⟩)⟩
    split
    · exact he (s, t, K :: T) (List.pair_mem_product.2 ⟨bl s, List.pair_mem_product.2 ⟨bl t, (List.mem_tails _ _).2 q⟩⟩)
    · exact (PrunedLedger.counters (sh s)).2.2 t T K (Nat.lt_of_not_le fun q => ‹¬ _ = true› (decide_eq_true q))

/-- ledger_priv applied to that instance -/
theorem ledger_priv_applies {Wd Dg Seed Sd Tb Key : Type} [Finite Zd] [Finite Tau] [Nonempty Tau] [Finite Td] [Nonempty Td]
    [Finite Wd] [Nonempty Wd] [Finite Dg] [Finite Seed] [Nonempty Seed] [Finite Sd] [Nonempty Sd] [Finite Tb]
    [Finite Key] [Nonempty Key] (hZ : Nat.card Zd = 2 ^ 256) (N : ℕ) [NeZero N] (H)
    (R : Rows (Tau × K) Unit Wd Dg Seed Sd Unit Tb Key _ _ 8) :
    let w := toyW Su b R₀ hn h Fn stm
    let Z := PrunedLedger.cZ 99999 60
    let p := fun s => w.pr0 PrunedLedger.ToySizeRuns.P PrunedLedger.ToySizeRuns.S N H (tbl Z).atom R never s (some true)
    ∀ prf col prg (e e' : ℚ), w.Terms PrunedLedger.ToySizeRuns.P PrunedLedger.ToySizeRuns.S N H (tbl Z).atom R splice never prf col prg 0 0 →
      Ledger PrunedLedger.ToySizeRuns.P PrunedLedger.ToySizeRuns.S N H pairsStop (PrunedLedger.cQ 60) Z e e' →
      |p false - p true| ≤ 2 * Z * (e + e' + 3 * PrunedLedger.cQ 60 / N) + 2 * (prf + col + prg + ε 40) := by
  intro w Z p prf col prg e e' t L
  obtain ⟨a, c, -, d, -⟩ := ledger_priv_instance Su b R₀ hn h Fn stm N H R
  refine (ledger_priv _ _ N H PrunedLedger.ToySizeRuns.P_ok PrunedLedger.ToySizeRuns.S_ok Su hZ _ true w rfl (fun _ => Toy.app) (fun τ => (a τ).1)
    (fun td => (a _).2) c R .Y t (fun _ _ _ => e) (fun _ _ _ => e') fun td i D _ => (d td i D).symm ▸ L).trans (le_of_eq ?_)
  simp only [World.mean, w, toyW, E_ret, Option.elim_some, E_const, add_zero]
  norm_num
end NodeHiding.HidingResults
