import NodeHiding.SecretAtNode
/-! Tests on the game of unseen inner steps. -/
open Classical
noncomputable section
namespace NodeHiding.HidingResults
open Reproofs Law MaskedHiding Adv NodeHiding
variable {Rq Rc Ob Nm X Str Wd Dg Seed Sd Os Tb Key D₁ D₂ I J : Type} {cap : ℕ}

/-- P_b is needed: an operation that fails on one side only is seen -/
theorem fail_needed [Finite Nm] [Finite Wd] [Nonempty Wd] (R : Rows X Str Wd Dg Seed Sd Os Tb Key D₁ D₂ cap)
    (G : OpGame Unit Unit Unit Rq Unit Rc Ob Nm Str Os X I J) (res att q)
    (hA : ∀ ω, G.A ω = .req () fun a => .done a.isSome) (h : G.op = fun b _ => if b then .last q else .fail) :
    adv ((G.side res cap false).real R att) ((G.side res cap true).real R att) = 1 := by
  simp [Side.real, OpGame.side, hA, h, host, Prg.ask, ask_eval, eval, adv, w_eq]

/-- The toy node at the main sizes: one re-mask of a given object against two in a row, the first unseen.
All premises of seeded_ops_sided hold (pub = id), and no inner step fails. -/
theorem seeded_ops_depth (R : Rows (Option (Fin 54 → F192)) Unit Wd Dg Seed Sd Unit Tb Key _ _ 8) :
    ∃ (S : Setup K64 F192) (N : NodeFormat K64 F192 Bool K64 F192 (K64 × K64) (Fin 4 → K64) Unit 8)
      (dec : Option (Fin 54 → F192) → (Bool × K64) × Inp Bool K64 F192 F192 (K64 × K64)),
      (∃ b R₀ hn h, N = Toy.node b R₀ hn h) ∧ N.ZSC S ∧ N.R.n true = 54 ∧ ∀ guess : _ → Bool,
      let T := (N.node S).two
      let G : OpGame Unit Unit Unit (Option (Fin 54 → F192)) Unit _ _ Bool Unit Unit _ Bool Unit :=
        ⟨ret (), fun _ => .req () fun a => .done (guess a), id, fun _ => 2, Option.isSome, fun _ => ((), ()), fun _ => (),
          id, fun q => (q.isSome, ()), fun b _ => if b then .inner none fun o : Option (Obj Bool K64 F192 F192) =>
            o.elim .fail fun o => .last (some fun i => o.acc.1 i) else .last (some 0)⟩
      let res := fun q => T.res (dec q).1
      (∀ q, (true, 1) = (dec q).1 ∧ N.R.Valid (dec q).1 (dec q).2) ∧
      (∀ d d', ∃ o, res none (T.att (dec none).1 (dec none).2 d d') = some (some o) ∧
        (dec (some fun i => o.acc.1 i)).2.1 = [o]) ∧
      (∀ b, (G.op b ()).Last fun q => G.cls q = (true, ())) ∧ (∀ b, ((G.side res 8 b).A ()).Reqs 16) ∧
      ∀ b, G.fail' R id (fun x => T.att (dec x).1 (dec x).2) res b = 0 := by
  obtain ⟨S⟩ := setup_exists
  have : Module.Finite K64 F192 := Module.Finite.of_finite
  obtain ⟨R₀, hn, h54⟩ : ∃ R₀ : Reg K64 F192 Bool K64 F192 (K64 × K64) (Fin 4 → K64) 8,
      R₀.n false ≤ R₀.n true ∧ R₀.n true = 54 :=
    ⟨⟨0, fun _ => [], fun _ => True, fun i => if i then 54 else 42, fun _ => 1, 0, 0, 0, 0, fun _ _ _ _ => True,
      fun _ _ _ _ => True, 0, Prod.fst, 0, by decide, by simp, fun _ p => p, pos_first _⟩, by decide, rfl⟩
  let N := Toy.node (Module.finBasisOfFinrankEq _ _ rank3) R₀ hn fun _ => ⟨0, fun _ _ _ _ => ⟨0, 0, none⟩⟩
  obtain ⟨a, -, -, d, n⟩ := toy_family S (Module.finBasisOfFinrankEq _ _ rank3) R₀ hn
    fun _ => ⟨0, fun _ _ _ _ => ⟨0, 0, none⟩⟩
  let ob := fun p : ℕ → F192 => (⟨true, 1, N.R.acc true p, N.R.val (N.R.n true) fun _ => 1⟩ : Obj Bool K64 F192 F192)
  have c : ∀ p, N.R.Check (ob p) := fun p => ⟨rfl, acc_true _ _ _⟩
  have r : ∀ i d d', (N.node S).two.res (true, 1) ((N.node S).two.att (true, 1) i d d')
      = some (some (ob (N.R.pt (true, 1) i d))) := fun i d d' =>
    congrArg some (Option.filter_eq_some_iff.mpr ⟨rfl, decide_eq_true (c _)⟩)
  refine ⟨S, N, fun q => ((true, 1), [ob (nat (q.getD 0))], 0), ⟨_, _, _, _, rfl⟩, a, h54, fun guess => ⟨fun q => ⟨rfl, d _ _ (c _)⟩,
    fun d d' => ⟨_, r _ d d', congrArg (fun p => [ob p]) (funext fun i => ?_)⟩, fun b => ?_, fun b => ?_, fun b => ?_⟩⟩
  · simp only [nat, Option.getD_some, ob, Reg.acc, if_neg n]
    split_ifs with h
    exacts [rfl, ((fold_point_close card64 (by rw [Nat.card_fun, card64, Nat.card_fin, ← pow_mul]) N.R (true, 1) _ n).2 d i
      (h54.le.trans (not_lt.mp h))).symm]
  · cases b
    exacts [rfl, fun o => by cases o; exacts [trivial, rfl]]
  · have l : ∀ n, n + 8 = n + (List.finRange 8).length := fun n => by simp
    cases b <;> simp only [OpGame.side, host, Prg.ask, if_true, Bool.false_eq_true, if_false] <;>
      rw [show 16 = 8 + 8 from rfl, l] <;> refine ask_reqs _ _ 8 _ _ fun o => ?_
    · trivial
    · rcases o.2 with _ | _ | o
      · trivial
      · trivial
      · simp only [Option.elim_some, Prg.ask]
        refine reqs_mono _ _ _ (l 0).ge (ask_reqs _ _ 0 _ _ fun _ => ?_)
        trivial
  · refine (E_congr _ fun ω => Pr_false _ fun F => ?_).trans (E_const _ 0)
    cases b <;> simp [cutA, host, Prg.ask, ask_eval, eval, List.finRange_succ, stepD, r]
end NodeHiding.HidingResults
