import NodeHiding.FamilyUnlinkability
import NodeHiding.SatisfactionFacts
import NodeHiding.SetupInstance
/-! Instances and emptiness tests for digest_hides and the node bounds. -/
open Finset Classical
noncomputable section
namespace NodeHiding.HidingResults
open Reproofs Law NodeHiding
section
variable {K F Z : Type} [Field K] [Field F] [CharP F 2] [Algebra K F] (S : Setup K F) {e : ℕ}
  (b : Module.Basis (Fin 3) K F) (R₀ : Reg K F Bool K F (K × K) Z e) (hn h)

/-- The toy family meets ZSC for any 𝖬, sizes and hashes.  A root has two valid inputs without slot;
no attempt stops or fails Check; every checked object of either id is a valid child (a cycle). -/
theorem toy_family [Finite K] [Finite F] : let N := Toy.node b R₀ hn h
    N.ZSC S ∧ (∀ r, N.R.Valid (false, r) ([], r, 1) ∧ N.R.Valid (false, r) ([], 1, r)) ∧
    (∀ st inp d₁ d₂, ∃ o, (N.node S).two.res st ((N.node S).two.att st inp d₁ d₂) = some (some o) ∧
      (o.id, o.root) = st ∧ N.R.Check o) ∧
    (∀ o dt, N.R.Check o → N.R.Valid (true, o.root) ([o], dt)) ∧ N.R.slots true ≠ [] := by
  refine ⟨Toy.zsc S b R₀ hn h, fun r => ⟨⟨trivial, .nil, (mul_one r).symm⟩, trivial, .nil, (one_mul r).symm⟩,
    fun st inp d₁ d₂ => ?_, fun o dt c => ⟨trivial, .cons ⟨trivial, c⟩ .nil, rfl⟩, List.cons_ne_nil _ _⟩
  have c : (Toy.reg R₀ hn).Check ⟨st.1, st.2, (Toy.reg R₀ hn).acc st.1 ((Toy.reg R₀ hn).pt st inp d₁),
      (Toy.reg R₀ hn).val ((Toy.reg R₀ hn).n st.1) fun _ => 1⟩ := ⟨rfl, acc_true _ _ _⟩
  exact ⟨_, congrArg some (Option.filter_eq_some_iff.mpr ⟨rfl, decide_eq_true c⟩), rfl, c⟩

/-- fold_valid needs Check: a child that passes part of Check with a false acc breaks the constraint -/
theorem toy_no_check (h0 : ∀ i, R₀.n i = 0) (hG : ∀ st i κ k d l, R₀.G st i κ k d l = 1) (d) :
    let N := Toy.node b R₀ hn h
    let inp : Inp Bool K F F (K × K) := ([⟨false, 0, (0, R₀.tab 0 0 + 1), R₀.tab 0 0⟩], 0)
    N.R.KidsRun (true, 0) inp ∧ N.R.app true (inp.1.map Obj.root) inp.2 0 ∧
      ¬ Sat S (N.circ true) (N.R.pub (true, 0) inp d) (N.P.table (true, 0) inp d) := by
  intro N inp
  refine ⟨.cons ⟨trivial, Nat.zero_le _, ?_⟩ .nil, rfl, fun c => ?_⟩
  · simp [N, Reg.Runs, Toy.node, Toy.reg, Reg.val, Reg.tab, Reg.wts, h0]
  · have := (Toy.sat_iff S b ((Toy.reg R₀ hn).pub (true, 0) inp d) (Toy.vals (Toy.reg R₀ hn) (true, 0) inp d)).mp c
    simp [Toy.vals, Reg.fold, Reg.foldG, Reg.claims, Toy.reg, inp, h0, hG, foldP, ext_zero, Reg.val, Reg.tab, Reg.lift, Reg.wts,
      sum_range_succ, eqn, filter_singleton] at this
    exact one_ne_zero (α := F) (by linear_combination -this)
end

/-- the toy node at |K| = 2^64, |F| = 2^192, n° = 42 and 54 -/
theorem toy_instance : ∃ (S : Setup K64 F192) (N : NodeFormat K64 F192 Bool K64 F192 (K64 × K64) (Fin 4 → K64) Unit 8),
    (∃ b R₀ hn h, N = Toy.node b R₀ hn h) ∧ Nat.card (Fin 4 → K64) = 2 ^ 256 ∧ N.ZSC S ∧ N.R.n false = 42 ∧ N.R.n true = 54 ∧ ∃ o o' dt,
      o.id = false ∧ o'.id = true ∧ N.R.Valid (true, 1) ([o], dt) ∧ N.R.Valid (true, 1) ([o'], dt) := by
  obtain ⟨S⟩ := setup_exists
  have : Module.Finite K64 F192 := Module.Finite.of_finite
  let R₀ : Reg K64 F192 Bool K64 F192 (K64 × K64) (Fin 4 → K64) 8 :=
    ⟨0, fun _ => [], fun _ => True, fun i => if i then 54 else 42, fun _ => 1, 0, 0, 0, 0, fun _ _ _ _ => True,
      fun _ _ _ _ => True, 0, Prod.fst, 0, by decide, by simp, fun _ p => p, pos_first _⟩
  obtain ⟨a, -, c, d, -⟩ := toy_family S (Module.finBasisOfFinrankEq _ _ rank3) R₀ (by decide)
    fun _ => ⟨0, fun _ _ _ _ => ⟨0, 0, none⟩⟩
  obtain ⟨o, -, e, k⟩ := c (false, 1) ([], 0) 0 0
  obtain ⟨o', -, e', k'⟩ := c (true, 1) ([], 0) 0 0
  refine ⟨S, _, ⟨_, _, _, _, rfl⟩, by rw [Nat.card_fun, card64, Nat.card_fin, ← pow_mul], a, rfl, rfl, o, o', 0,
    congrArg Prod.fst e, congrArg Prod.fst e', ?_, ?_⟩
  · have := d o 0 k; rwa [show o.root = 1 from congrArg Prod.snd e] at this
  · have := d o' 0 k'; rwa [show o'.root = 1 from congrArg Prod.snd e'] at this

/-- digest_hides needs the key: with T = 0 and h(s, u) = u the digest is more than 1 nat from its mean.
fold_point_close needs a slot: the zero point is as far from uniform. -/
theorem key_needed {A V : Type} [AddCommGroup A] [AddCommGroup V] [Finite A] [Finite V] (h : 3 ≤ Nat.card A) (u : A) :
    ¬ KLle (leafLaw (unif V) Prod.fst 0 u) (meanLaw (unif V) Prod.fst) 1 ∧ ¬ KLle (ret 0) (unif A) 1 := by
  rw [show leafLaw (unif V) Prod.fst 0 u = ret u from ext_E fun f => by simp [leafLaw],
    show meanLaw (unif V) (Prod.fst : A × V → A) = unif A from ext_E fun f => by simp [meanLaw]]
  exact ⟨not_kl_ret h u, not_kl_ret h 0⟩

/-- the games are not empty: a record that shows the input, or an inner step that fails on one side only,
gives advantage 1 -/
theorem games_can_be_won :
    (∃ A : Adversary Unit _, adv (stepG A (fun _ => ret false) (fun _ => some) 8 1 1)
      (stepG A (fun _ => ret true) (fun _ => some) 8 1 1) = 1) ∧
    ∃ A : Adversary Unit Bool,
      let g := fun b : Bool => releases A
        (fun _ => (Op.inner (ret (if b then some () else none)) fun _ => .last ()).run) (fun _ => ret false)
        (fun _ _ => ret ()) (fun _ => some) (fun _ _ => ret true) 8 1 1
      adv ((g false).map Prod.fst) ((g true).map Prod.fst) = 1 ∧ ((g false).Pr fun o => o.2.2 = true) = 1 :=
  ⟨⟨⟨fun _ => ret (some ()), fun l => ret (l.any fun a => a.2.2 == some true)⟩,
      by simp [adv, w_eq, stepG, playS, retry]⟩,
    ⟨fun _ => ret (some ()), fun l => ret (l.any fun a => a.2)⟩,
      by simp [adv, w_eq, releases, playS, retry, Op.run, Pr]⟩

/-- sim_branch_range needs the stretch; under a τ that is not 𝖥(td) Sim's input is refused -/
theorem branch_tests {Id Rt Dt Td Tau : Type} [Finite Tau] [Nonempty Tau] (app : Id → List Rt → Dt → Rt → Prop)
    (Fn : Td → Tau) : ((unif Tau).Pr fun τ => ∃ td, id td = τ) = 1 ∧
    ∀ τ td i rs d r, Fn td ≠ τ → ¬ branch app Fn τ i rs (simIn td ((), d)).2 r :=
  ⟨by simp [Pr], fun _ _ _ _ _ _ h c => h c.1⟩
end NodeHiding.HidingResults
