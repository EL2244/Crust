import NodeHiding.NodeBounds
import NodeHiding.NodeBoundInstances
import NodeHiding.ReleasesSafe
/-! The prover's own stops in the node bounds; sim_branch on seeded draws and for Sim′; counts. -/
open Finset Classical
noncomputable section
namespace NodeHiding.HidingResults
open Reproofs Law MaskedHiding NodeHiding
variable {K F Id Rt Pf Dt Z As : Type} [Field K] [Finite K] [Finite Z] [Field F] [CharP F 2] [Finite F] [Algebra K F]
  (S : Setup K F) (hZ : Nat.card Z = 2 ^ 256)

omit [Finite Z] [CharP F 2] in
/-- wire bytes, stops and search times are functions of records -/
theorem record_fixes_wire {e : ℕ} (P : Circ F) (h : Hsh _ _ _ _ K Z 55 e) (x) :
    ∃ g : _ → _, ∀ W d, wire S P h x W d = g (prec (iop S P) h x W d) := by
  have : Nonempty Z := ⟨h.H ⟨0, by norm_num⟩ 0 0⟩
  have := (Function.factorsThrough_iff (f := fun p : _ × _ => prec (iop S P) h x p.1 p.2)
    fun p => wire S P h x p.1 p.2).mp fun _ _ q => wire_eq S P h x q
  exact this.imp fun g a W d => congrFun a (W, d)

include hZ in
/-- a simulator law D for what the prover with its own stops shows -/
theorem wi_wire_law {N : NodeFormat K F Id Rt Pf Dt Z As 8} (h : N.ZSC S) : ∃ D : Id × Rt → Law _,
    ∀ st inp, N.R.Valid st inp → KLle ((unif (Pads K F 8 × Dr (Mask K F) (Fin n0) K 55 8)).map fun d =>
      (N.R.acc st.1 (N.R.pt st inp d.1),
        wire S (N.circ st.1) (N.h st.1) (N.R.pub st inp d.1) (N.P.table st inp d.1) d.2)) (D st) ((n0 + 1) * δ) := by
  obtain ⟨D, hD⟩ := (wi_node S hZ h).1
  choose g hg using fun i x => record_fixes_wire S (N.circ i) (N.h i) x
  refine ⟨fun st => (D st).map fun r => (r.1, g st.1 (N.R.hdr st.1 st.2 r.1) r.2), fun st inp v => DV.kl ?_⟩
  convert (hD st inp v).dv.map fun r => (r.1, g st.1 (N.R.hdr st.1 st.2 r.1) r.2) using 1
  refine ext_E fun f => ?_
  rw [E_map, E_unif_prod, E_map, Two.one, E_bind]
  refine E_congr _ fun d₁ => ?_
  rw [E_map]
  exact E_congr _ fun d₂ => congrArg f (Prod.ext rfl (hg _ _ _ _))

omit [Finite Z] [CharP F 2] in
include S in
/-- an attempt draws 3,206,903 words, 25.66 MB -/
theorem draws_count : Nat.card (Pads K F 8 × Dr (Mask K F) (Fin n0) K 55 8) = Nat.card K ^ 3206903 ∧
    8 * 3206903 = 25655224 := by
  have c := Nat.card_congr S.col.toEquiv
  simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin] at c ⊢
  have p : 0 < Nat.card K := Nat.card_pos
  generalize Nat.card K = q at *
  rw [show 55 = 52 + 3 by rfl, pow_add] at c
  rw [Nat.eq_of_mul_eq_mul_left (by positivity) c]
  simp only [← pow_mul, ← pow_add, and_true]
  exact congrArg (q ^ ·) (by norm_num)

set_option exponentiation.threshold 6000 in
/-- if an attempt stops with at most the chance of stops_bound, a step stops with chance below 1.001 · 2^-512 -/
theorem step_stops {ρ Ob : Type} (att : Law ρ) (res : ρ → Option Ob)
    (h : (att.Pr fun r => res r = none) ≤ 81 / 2 ^ 192 + (1 / 2 ^ 64 + 44 / 2 ^ 192 + 2 * Real.exp (-256))) :
    ((retry att res 8).Pr fun o => o.2 = none) < 1.001 / 2 ^ 512 := by
  have a : Real.exp (-256) ≤ 1 / 2 ^ 256 := by
    rw [Real.exp_neg, one_div, show (256 : ℝ) = (256 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) (by have := Real.exp_one_gt_d9; linarith) _)
  rw [retry_none]
  refine (pow_le_pow_left₀ (Pr_nonneg _ _) (h.trans (c := 1.0001 / 2 ^ 64) ?_) 8).trans_lt (by norm_num)
  have : (81 / 2 ^ 192 + (1 / 2 ^ 64 + 44 / 2 ^ 192 + 2 * (1 / 2 ^ 256)) : ℝ) ≤ 1.0001 / 2 ^ 64 := by norm_num
  linarith

section
variable {Td Tau : Type} (Fn : Td → Tau) (N : Tau → NodeFormat K F Id Rt Pf (Dt × Option Td) Z As 8) (app : Tau → _)
  (hR : ∀ τ, (N τ).R.app = branch (app τ) Fn τ) (h : ∀ td, (N (Fn td)).ZSC S)
include hZ hR h

omit hR in
/-- Sim′ gets list and anchor l, which fix id and root st l: Sim on the id i₀ (null) and that root, then honest steps
along mid l, the last on the id asked.  The branch and a valid base (sim_valid) matter only for the chance of an
inner failure. -/
theorem sim_branch_variant {Ans La : Type} (td i₀) (base : Id → _) (st : La → Id × Rt) (mid : La → List _) (dt : La → _)
    (hk : ∀ l, ((i₀, dt l) :: mid l ++ [((st l).1, dt l)]).IsChain fun p p' => (N (Fn td)).R.Keeps (st l).2 p.1 p'.1 p'.2)
    (A : Adversary {q : La × _ // (N (Fn td)).R.Valid (st q.1) q.2} Ans) (bad rel) (n Q : ℕ) :
    let T := ((N (Fn td)).node S).two
    let step := fun r i inp => (T.step 8 (i, r) inp).map fun o => o.2.join
    let g := fun inn => releases A inn bad (fun q => T.one (st q.1.1)) (fun q => T.res (st q.1.1)) rel 8 n Q
    let sim := g fun q =>
      (chain (step (st q.1.1).2) (dt q.1.1) (step (st q.1.1).2 i₀ (simIn td (base i₀))) (mid q.1.1)).run
    adv ((g fun q => ret (some q.1.2)).map Prod.fst) (sim.map Prod.fst) ≤ ε Q + sim.Pr fun o => o.2.2 = true := by
  intro T step g sim
  have out : ∀ r i inp o, (step r i inp).w (some o) ≠ 0 → (N (Fn td)).R.Check o ∧ (o.id, o.root) = (i, r) := by
    intro r i inp o e
    obtain ⟨⟨l, p⟩, a, b⟩ := supp_map e
    obtain rfl := Option.join_eq_some_iff.mp b
    exact sim_output_checks 8 ((N (Fn td)).node S) _ _ _ _ a
  have ok : ∀ (st : Id × Rt) dt l i d inp, ((i, d) :: l ++ [(st.1, dt)]).IsChain
      (fun p p' => (N (Fn td)).R.Keeps st.2 p.1 p'.1 p'.2) →
      (chain (step st.2) dt (step st.2 i inp) l).Ok ((N (Fn td)).R.Valid st) := by
    intro st dt l
    induction l with
    | nil =>
      intro i d inp c o e
      obtain ⟨k, e'⟩ := out _ _ _ _ e
      obtain ⟨a, ⟨B, b, m⟩, c'⟩ := (List.isChain_cons_cons.mp c).1
      obtain ⟨rfl, e2⟩ := Prod.mk.inj e'
      exact ⟨a, b ▸ .cons ⟨m, k⟩ .nil, by simpa [e2] using c'⟩
    | cons p l ih => exact fun i d inp c o _ => ih p.1 p.2 _ (List.isChain_cons_cons.mp c).2
  have := unlink_node S hZ (h td) A (fun q => st q.1.1) (fun b q => if b then
      chain (step (st q.1.1).2) (dt q.1.1) (step (st q.1.1).2 i₀ (simIn td (base i₀))) (mid q.1.1) else .last q.1.2)
    (fun b q => by
      cases b
      exacts [q.2, ok _ _ _ _ _ _ (hk _)]) (fun _ => bad) rel n Q
  simp only [Bool.false_eq_true, if_false, if_true, Op.run, releases_safe, add_zero] at this
  exact this

variable {Ω P V Rq Nm X Str Wd Dg Seed Sd Os Tb Key : Type} [Finite Td] [Nonempty Td] [Finite Tau] [Nonempty Tau]
  [Finite Nm] [Finite X] [Finite Str] [Finite Wd] [Nonempty Wd] [Finite Dg] [Finite Seed] [Nonempty Seed]
  [Finite Sd] [Nonempty Sd] [Finite Os] [Finite Tb] [Finite Key] [Nonempty Key]
/-- sim_branch_bases on seeded draws; Sim has true draws that repeat as the patterns say; prf and col are taken under 𝖥(td) -/
theorem sim_branch_bases_seeded (R : Tau → Rows X Str Wd Dg Seed Sd Os Tb Key _ _ 8) (g : Tau → Side Ω P V Rq _ Nm Str Os X 8)
    (dec : X → _ × _) (ids : Set Id) (Q : ℕ) (mk : Td → Law (Option _)) (junk : Td → Law Bool)
    (hb : ∀ td base, (mk td).w (some base) ≠ 0 → Bases (N (Fn td)).R ids base)
    (hv : ∀ τ q, (N τ).R.Valid (dec ((g τ).inp q)).1 (dec ((g τ).inp q)).2 ∧ (dec ((g τ).inp q)).1.1 ∈ ids)
    (hQ : ∀ τ ω, ((g τ).A ω).Reqs Q) :
    let T := fun τ => ((N τ).node S).two
    let att := fun τ x => (T τ).att (dec x).1 (dec x).2
    let B := fun τ => (g τ).real (R τ) (att τ)
    adv ((unif Tau).bind B) ((unif Td).bind fun td => (mk td).bind fun o => o.elim (junk td) fun base =>
        (g (Fn td)).fresh (R (Fn td)) fun x => (T (Fn td)).att (dec x).1 (simIn td (base (dec x).1.1)))
      ≤ prg Fn B + ε Q + ((unif Td).bind mk).w none
        + (unif Td).E fun td => (g (Fn td)).prfs (R (Fn td)) (att (Fn td)) + (g (Fn td)).col (R (Fn td)) (att (Fn td)) := by
  intro T att B
  refine (adv_tr _ ((unif Td).bind fun td => B (Fn td)) _).trans ?_
  rw [add_assoc, add_assoc]
  refine add_le_add le_rfl ((adv_bind _ _ _).trans ?_)
  rw [w_bind, ← E_const (unif Td) (ε Q), ← E_add, ← E_add]
  refine E_mono _ fun td => ?_
  have p := (abs_nonneg _).trans (seeded_draws_side (R (Fn td)) (g (Fn td)) (att (Fn td)))
  generalize hp : (g (Fn td)).prfs (R (Fn td)) (att (Fn td)) + (g (Fn td)).col (R (Fn td)) (att (Fn td)) = c at p
  rw [← bind_const (mk td) (B _), w_eq, ← E_const (mk td) (ε Q), ← E_const (mk td) c, ← E_add, ← E_add]
  refine (adv_bind _ _ _).trans (E_mono' _ fun o ho => ?_)
  have e0 : 0 ≤ ε Q := Real.sqrt_nonneg _
  cases o with
  | none =>
    have l : ∀ p : Law Bool, p.w true ≤ 1 := fun p => by rw [w_eq]; exact E_le _ fun _ => by split_ifs <;> norm_num
    have := l (B (Fn td)); have := l (junk td); have := (B (Fn td)).nonneg true; have := (junk td).nonneg true
    simp only [Option.elim_none, if_true, adv, abs_le]
    constructor <;> linarith
  | some base =>
    obtain ⟨L, ok⟩ := wi_two_levels (words_card S) hZ (Nat.card_fin _) _ (node_premises S (h td))
    have := seeded_draws_base (R (Fn td)) (g (Fn td)) _ ok (by unfold δ; positivity) (by unfold δ; positivity)
      (fun st => (N (Fn td)).R.slots st.1 ≠ []) (fun st i d _ c => (if_pos (not_not.mp c)).trans
        (congrArg ret (if_pos (not_not.mp c)).symm)) dec (fun st => simIn td (base st.1)) Q
      (fun q => ⟨(hv _ q).1, sim_valid Fn (hR _) (hb td base ho) (hv _ q).2 _⟩) (hQ _)
    rw [if_neg (Option.some_ne_none _), zero_add, ← hp, show ε Q = √(2 * (Q * (δ + n0 * δ))) by unfold ε; ring_nf]
    exact this
end

omit [Finite Z] in
/-- the premises of sim_branch hold for the toy family: both ids have bases, and id true keeps roots -/
theorem toy_branch {Td Tau : Type} {e : ℕ} (b) (R₀ : Reg K F Bool K F ((K × K) × Option Td) Z e) (hn h) (Fn : Td → Tau) (τ) :
    let N := Toy.nodeB b R₀ hn h Fn τ
    N.R.app = branch Toy.app Fn τ ∧ N.ZSC S ∧ (∃ base, Bases N.R Set.univ base) ∧ ∀ r i d, N.R.Keeps r i true (d, none) := by
  intro N
  refine ⟨rfl, ⟨fun _ _ s r u j c => if_neg (by omega), ?_, fun st inp d _ c => (Toy.sat_iff S b (N.R.pub st inp d) fun s =>
      [ext (N.R.n st.1) (N.R.fold st inp d).2.1 (N.R.fold st inp d).1 0, ext (N.R.n st.1) (N.R.fold st inp d).2.1 (N.R.tab (N.R.n st.1)) 0,
        (N.R.fold st inp d).2.2.2].getD s 0).mpr (c true)⟩,
    ⟨fun i => (if i then [⟨false, 0, N.R.acc false 0, N.R.val (N.R.n false) fun _ => 1⟩] else [], 0, none), ?_⟩,
    fun r i d => ⟨trivial, ⟨_, rfl, trivial⟩, rfl⟩⟩
  · rintro st inp d (_ | _) - - c
    exacts [c, c]
  · rintro (_ | _) -
    exacts [⟨_, trivial, .nil, rfl⟩, ⟨0, trivial, .cons ⟨trivial, rfl, acc_true N.R false 0⟩ .nil, rfl⟩]
end NodeHiding.HidingResults
