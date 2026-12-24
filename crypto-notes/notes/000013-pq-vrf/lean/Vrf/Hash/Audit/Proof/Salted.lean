import Vrf.Hash.Audit.Proof.Stray
import Vrf.Hash.Audit.Proof.Heads
import Vrf.Hash.Audit.Statement.Salted
import Vrf.Hash.Bias.Main
/-! Bias under the hashed salt. A proof ends at a head, or it opens the narrow tree a second time. -/
noncomputable section
namespace Vrf.Hash.Audit.Salted
open Classical Common Vrf.Core Function
open Quantum.Textbook (Program pr random)
open Vrf.Hash.Bias (run)
variable {X Msg : Type} {k : Kind} {n : ℕ} (e : Pt k Node Msg ↪ X)
abbrev Place (k : Kind) (Msg : Type) := k.Key Node × k.Pos × Msg
def out (a : Place k Msg) (x : Str k.size) : Pt k Node Msg := .wide (.output a.1 (ix a.2.1.1) (ix (a.2.1.2 + 1)) x a.2.2)
theorem out_inj : Injective (out (k := k) (Msg := Msg)).uncurry := by
  rintro ⟨⟨pk, ⟨c, j⟩, m⟩, x⟩ ⟨⟨pk', ⟨c', j'⟩, m'⟩, x'⟩ h
  injection h with h; injection h with h1 h2 h3 h4 h5
  have : k.L < 2 ^ 32 := by cases k with | table => exact Nat.one_lt_two_pow (by decide) | chains s => exact s.hL.2
  have hh : k.h ≤ 32 := (h_le k).trans (by decide)
  have := j.2; have := j'.2
  cases h1; cases h4; cases h5; cases Fin.ext (Bias.ix_inj (Bias.fin_lt hh c) (Bias.fin_lt hh c') h2)
  cases Fin.ext (Nat.add_right_cancel (Bias.ix_inj (by omega) (by omega) h3)); rfl
def holds : Pt k Node Msg → Node → Prop | .wide (.step a), y => y = a | .heads v, y => ∃ c, y = v c | _, _ => False
def inner : Pt k Node Msg → Prop | .wide (.output ..) => False | _ => True
/-- The secret leads to its head among v, and v hashes to the salt. -/
def reaches (a : Place k Msg) (x : Str k.size) (v : k.Heads) : Program X Node Bool := do
  let y ← head (oracle e) a.1.1 a.2.1 x; let t ← oracle e (.heads v); pure (decide (y = v a.2.1.1 ∧ t = a.1.2.1))
@[reducible] def paths : Bias.Paths X Node (k.Key Node) (k.Pos × Msg) where
  Dg := Empty
  Sec := Str k.size
  Pf := k.Heads
  keyed := ⟨fun u => u.2.elim Empty.elim fun s => e (out u.1 s), by
    rintro ⟨a, ⟨⟨⟩⟩ | s⟩ ⟨a', ⟨⟨⟩⟩ | s'⟩ h
    cases out_inj (a₁ := (a, s)) (a₂ := (a', s')) (e.injective h); rfl⟩
  opens := reaches e
  feeds _ y := Sum.elim (fun x => ∃ p, x = e p ∧ holds p y) fun pk => y = pk.2.1
theorem runs {H a x v T} (r : run H (reaches e a x v) = some (true, T)) : let u := head (noted (H ∘ e)) a.1.1 a.2.1 x
    u.1 = v a.2.1.1 ∧ H (e (.heads v)) = a.1.2.1 ∧ T = u.2.map e ++ [e (.heads v)] := by
  have : run H _ = _ := sim_head (Bias.logged e H) (H := oracle e) (H' := noted (H ∘ e)) (fun _ => rfl) a.1.1 a.2.1 x
  rw [reaches, Bias.run_bind, this] at r
  obtain ⟨a, b⟩ := Prod.mk.inj (Option.some.inj r)
  exact ⟨(of_decide_eq_true a).1, (of_decide_eq_true a).2, b.symm⟩
theorem leads (g : Pt k Node Msg → Node) (ρ p x) : Bias.Leads g inner holds (head (noted g) ρ p x) := by
  cases k
  · exact Bias.Leads.noted (x := Pt.wide (Point.leaf ..)) trivial
  · exact (Bias.leads_walk (pt := fun _ y => Pt.wide (.step y)) (fun _ _ => ⟨trivial, rfl⟩) ..).1
theorem paths_ok : (paths e).Ok (2 ^ k.h / 2 ^ 256) := by
  have pl p (hp : inner p) : (paths e).Plain (e p) := by
    rintro ⟨⟨a, ⟨⟨⟩⟩ | s⟩, t⟩; exact (show inner (out a s) from e.injective t ▸ hp)
  have one (y : Node) : pr (unif Node) (· = y) = 1 / 2 ^ 256 := by rw [Bias.pr_eq_value, Bias.card_node]
  have up : (1 / 2 ^ 256 : ℝ) ≤ 2 ^ k.h / 2 ^ 256 := by gcongr; exact one_le_pow₀ one_le_two
  refine ⟨⟨inferInstance, inferInstance, inferInstance⟩, ?_, ?_, ?_, by positivity, ?_⟩
  · rintro H a s T ⟨v, r⟩ x hx
    obtain ⟨-, -, rfl⟩ := runs e r
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      exact .inl (pl p (leads _ _ _ _ p hp).1)
    · cases List.mem_singleton.1 hx; exact .inl (pl _ trivial)
  · rintro H a s T ⟨v, r⟩ x hx -
    obtain ⟨t, u, rfl⟩ := runs e r
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      rcases (leads _ _ _ _ p hp).2 with c | ⟨p', c, d⟩
      · exact .inr ⟨_, List.mem_append_right _ List.mem_cons_self, pl _ trivial, _, rfl, _, c.trans t⟩
      · exact .inr ⟨_, List.mem_append_left _ (List.mem_map_of_mem c), pl p' (leads _ _ _ _ p' c).1, p', rfl, d⟩
    · cases List.mem_singleton.1 hx; exact .inl u
  · rintro H a s T s' T' ⟨v, r⟩ ⟨v', r'⟩
    obtain ⟨t, u, rfl⟩ := runs e r
    obtain ⟨t', u', rfl⟩ := runs e r'
    refine or_iff_not_imp_left.2 fun d => ?_
    by_cases c : v = v'
    · subst c
      obtain ⟨w, -, c, y, z⟩ := (meet_head (H ∘ e) a.1.1 a.2.1 s s').collides (t.trans t'.symm) d
      exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem y)), _,
        List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem z)),
        pl _ (leads _ _ _ _ _ y).1, pl _ (leads _ _ _ _ _ z).1, e.injective.ne c.1, c.2⟩
    · exact ⟨e (.heads v), by simp, e (.heads v'), by simp, pl _ trivial, pl _ trivial,
        fun q => c (Pt.heads.inj (e.injective q)), u.trans u'.symm⟩
  · rintro x (t | pk); swap; · exact (one _).trans_le up
    by_cases c : ∃ p, t = e p
    swap; · exact (Bias.pr_false _ fun y ⟨p, u, _⟩ => c ⟨p, u⟩).trans_le (by positivity)
    obtain ⟨p, rfl⟩ := c
    obtain ⟨v, b⟩ : ∃ v : k.Heads, ∀ y, holds p y → ∃ c ∈ Finset.univ, y = v c := by
      rcases p with (_ | _ | a | _ | _ | _) | _ | v
      any_goals exact ⟨0, fun _ => False.elim⟩
      exacts [⟨fun _ => a, fun _ t => ⟨0, Finset.mem_univ _, t⟩⟩, ⟨v, fun _ ⟨c, t⟩ => ⟨c, Finset.mem_univ _, t⟩⟩]
    refine (Bias.pr_mono _ fun y ⟨p', u, w⟩ => b y (e.injective u ▸ w)).trans
      ((Bias.pr_exists _ _ _ fun c _ => (one (v c)).le).trans_eq ?_)
    simp; ring
def direct (v : k.Heads) (a : Place k Msg) (x : Str k.size) : Program X Node (Option Node) := do
  if ← reaches e a x v then some <$> oracle e (out a x) else pure none
abbrev Word (k : Kind) (Msg : Type) (n : ℕ) := k.Key Node × k.Heads × Claims k Msg n
/-- The verifier that compares with the heads. -/
def near (σ : Word k Msg n) : Program X Node (List (Place k Msg × Node)) := (fun v => (List.ofFn v).flatten) <$> each n fun j =>
  (fun y => (y.map ((σ.1, (σ.2.2 j).1), ·)).toList) <$> direct e σ.2.1 (σ.1, (σ.2.2 j).1) (σ.2.2 j).2.1
def plain (X : Type) : Cost (Prog X (Nodes X)) :=
  ⟨fun p n => Law.Plain (fun _ => true) p n, fun _ => trivial, Law.Plain.bind, Law.Plain.mono⟩
theorem checks (σ : Word k Msg n) : (paths e).Checks (n * (k.L + 2)) some (near e σ) := Bias.Paths.Checks.each fun j => by
  have h : Law.Plain (fun _ => true) (reaches e (σ.1, (σ.2.2 j).1) (σ.2.2 j).2.1 σ.2.1) (k.L + 1) :=
    Law.Plain.bind (cost_head (plain X) (H := oracle e) (Bias.plain_oracle e) ..) fun _ => (Bias.plain_oracle e (.heads σ.2.1)).bind (b := 0) fun _ => trivial
  refine ⟨_, fun _ => rfl, (h.bind (b := 1) fun b => ?_).bind (b := 0) fun _ => trivial, fun H L T r z hz => ?_⟩
  · cases b; exacts [trivial, ⟨rfl, one_pos, fun _ => trivial⟩]
  obtain ⟨⟨b, U⟩, hw⟩ := Bias.run_some H h
  rw [Bias.run_map, direct, Bias.run_bind, hw] at r
  cases b <;> cases r
  · cases hz
  · cases List.mem_singleton.1 hz
    exact ⟨_, rfl, _, U, List.mem_append_right _ List.mem_cons_self, rfl, ⟨_, hw⟩, fun x hx _ => List.mem_append_left _ hx⟩
variable (A : Prog X (Nodes X) (Str k.own × k.Heads × Claims k Msg n))
def audited : Prog X (Nodes X) (Word k Msg n) := do
  let a ← A; let pk ← oracle e (.heads a.2.1) >>= audit (oracle e) a.1 a.2.1; pure (pk, a.2)
/-- A proof that opens and does not end at its head. -/
def stray (σ : Word k Msg n) (y : Fin n → Node × Bool) : Fin (2 ^ k.h) × Node × List Half :=
  if t : ∃ j, (y j).2 ∧ (y j).1 ≠ σ.2.1 (σ.2.2 j).1.1.1 then ((σ.2.2 t.choose).1.1.1, (y t.choose).1, (σ.2.2 t.choose).2.2) else (0, 0, [])
def second (σ : Word k Msg n) : Prog X (Nodes X) (Two' k) := do
  let y ← each n fun j => do
    let y ← head (oracle e) σ.1.1 (σ.2.2 j).1.1 (σ.2.2 j).2.1
    (y, ·) <$> accepts (th (oracle e) σ.1.2.1) join k.h σ.1.2.2 (σ.2.2 j).1.1.1 (y, (σ.2.2 j).2.2)
  (fun p => (σ.2.1, (stray σ y).1, (stray σ y).2, σ.2.1 (stray σ y).1, p)) <$> path (th (oracle e) σ.1.2.1) join k.h σ.2.1 (stray σ y).1
theorem shows_le [Fintype Msg] (W) : shows e (hashed e).verify W (rom X) A ≤
    Bias.shows (near e) W (audited e A) + (rom X).Pr (twice e (audited e A >>= second e)) := by
  have : Bias.shows (near e) W (audited e A) = (rom X).Pr ((fun L => ∃ pk w, W pk w ∧ ∀ z ∈ w, ((pk, z.1), z.2) ∈ L) <$>
      (audited e A >>= near e)) := by
    rw [rom, Bias.env_pr, Bias.shows]
    exact le_antisymm (Bias.pr_le_of (Bias.random_le fun g => by rw [fixed_map, mean_map]; rfl))
      (Bias.pr_le_of (Bias.random_le fun g => by rw [fixed_map, mean_map]; rfl))
  rw [this]
  refine tabled_le₂ (tabled_rom X) fun g => ?_
  have H := sim_oracle e g
  let G p := g (e p)
  simp only [twice, audited, fixed_map, fixed_bind, ← mean_ind_true, mean_bind, mean_map]
  refine le_trans (mean_mono _ fun a _ => ?_) (mean_add ..).le
  obtain ⟨ρ, v, l⟩ := a
  let pk := audit (M := Id) G ρ v (G (.heads v))
  let y j := (head (M := Id) G ρ (l j).1.1 (l j).2.1, opens (M := Id) G pk (l j).1.1 (l j).2)
  let val j := if opens (M := Id) G pk (l j).1.1 (l j).2 = true then some (output (M := Id) G pk (l j).1.1 (l j).2.1 (l j).1.2) else none
  let val' j := if (y j).1 = v (l j).1.1.1 then some (output (M := Id) G pk (l j).1.1 (l j).2.1 (l j).1.2) else none
  have h₁ : fixed g (Bias.accepted ⟨_, _, Node, _, (hashed e).verify⟩ (fun _ => some pk) l) =
      .pure ((List.ofFn fun j => (val j).map ((l j).1, ·)).filterMap id) := by
    have := sim_each (Sim.fixed g) (n := n) fun j => (Sim.fixed g).map (Option.map ((l j).1, ·))
      (fixed_verify e (fun v => oracle e (.heads v)) g pk (l j).1 (l j).2)
    simp only [Bias.accepted, fixed_map, Option.elim, show fixed g _ = _ from this, each_pure', PMF.pure_map]
    rfl
  have h₂ : fixed g (near e (pk, v, l)) = .pure (List.ofFn fun j => ((val' j).map ((pk, (l j).1), ·)).toList).flatten := by
    have d j : (Sim.fixed g).rel (direct e v (pk, (l j).1) (l j).2.1) (val' j) := by
      show fixed g _ = _
      simp only [direct, reaches, fixed_bind, show ∀ a b c, fixed g _ = _ from sim_head _ H, show ∀ a, fixed g _ = _ from H,
        PMF.pure_bind, fixed_pure, decide_eq_true_eq]
      by_cases c : (y j).1 = v (l j).1.1.1
      · erw [if_pos ⟨c, rfl⟩]; simp only [val', c]; rfl
      · erw [if_neg fun t => c t.1]; simp only [val', c]; rfl
    have := sim_each (Sim.fixed g) (n := n) fun j => (Sim.fixed g).map (fun y => (y.map ((pk, (l j).1), ·)).toList) (d j)
    rw [near, fixed_map, show fixed g _ = _ from this, each_pure', PMF.pure_map]; rfl
  let s := stray (pk, v, l) y
  have h₃ : fixed g (second e (pk, v, l)) = .pure (v, s.1, s.2, v s.1, path (M := Id) (nar G pk.2.1) join k.h v s.1) := by
    have := sim_each (Sim.fixed g) (n := n) (f' := y) fun j => by
      refine ((Sim.fixed g).bind (sim_head _ H ρ (l j).1.1 (l j).2.1) fun y => (Sim.fixed g).map (y, ·)
        (sim_accepts _ (sim_th _ H pk.2.1) join k.h pk.2.2 (l j).1.1.1 (y, (l j).2.2))).trans (congrArg PMF.pure (Prod.ext rfl ?_))
      exact Bool.eq_iff_iff.2 ((accepts_iff ..).trans (opens_iff G pk (l j).1.1 (l j).2).symm)
    rw [second, fixed_bind]
    erw [show fixed g _ = _ from this, each_pure', PMF.pure_bind, fixed_map, sim_path _ (sim_th _ H _), PMF.pure_map]; rfl
  simp only [show ∀ a, fixed g _ = _ from H, show ∀ a b c, fixed g _ = _ from sim_audit _ H, mean_pure, fixed_pure]
  erw [h₁, h₂, h₃]
  simp only [mean_pure, both, fixed_bind, show ∀ s a, fixed g _ = _ from fun s => sim_root _ (sim_th _ H s) join k.h, PMF.pure_bind,
    show ∀ s a b c, fixed g _ = _ from fun s => sim_accepts _ (sim_th _ H s) join k.h, fixed_pure]
  refine (ind_mono fun ⟨w, a, b⟩ => or_iff_not_imp_right.2 fun c => ⟨pk, w, a, fun z hz => ?_⟩).trans (ind_or_le ..)
  obtain ⟨_, i, t⟩ := List.mem_filterMap.1 (b hz)
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 i
  obtain ⟨o, u, rfl⟩ := Option.map_eq_some_iff.1 t
  have op : (y j).2 = true := by_contra fun d => by cases (if_neg d).symm.trans u
  have : (y j).1 = v (l j).1.1.1 := by_contra fun d => by
    have t : ∃ j, (y j).2 = true ∧ (y j).1 ≠ v (l j).1.1.1 := ⟨j, op, d⟩
    have q : s = ((l t.choose).1.1.1, (y t.choose).1, (l t.choose).2.2) := dif_pos t
    rw [q] at c
    exact c ⟨(accepts_iff ..).2 ((opens_iff ..).1 t.choose_spec.1), (accepts_iff ..).2 ⟨path_length .., implied_path ..⟩,
      fun x => t.choose_spec.2 (Prod.mk.inj x).1⟩
  refine List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨j, rfl⟩, ?_⟩
  have : val' j = some o := (if_pos this).trans ((if_pos op).symm.trans u)
  simp [this]
theorem unbiased : Unbiased := fun X Msg _ k e n W ε A q h0 hW hA => by
  intro N
  let C := Cost.calls (Nodes X) All
  have o x : C.le (oracle e x) 1 := calls_call (R := Nodes X) All (e x)
  have t s a x : C.le (th (oracle e) s a x) 1 := C.map _ (o _)
  have p : 2 ^ k.h - 1 ≤ 2 ^ k.h := Nat.sub_le ..
  have c₁ : Law.Calls All (audited e A) (q + (1 + 2 * 2 ^ k.h)) := calls_seq hA fun a => C.bind_pure (C.bind (o _) fun s => C.map _
    (C.mono (C.node (par := par (th (oracle e) s) join k.h) (leaf := leaf (th (oracle e) s) k.h a.2.1) (a := 1) (b := 1)
      (fun _ _ _ _ => t ..) (fun _ => t ..) k.h 0) (by omega)))
  have c₂ : Law.Calls All (audited e A >>= second e) (q + (1 + 2 * 2 ^ k.h) + (n * (k.L + (k.h + 1)) + 2 * 2 ^ k.h)) :=
    calls_seq c₁ fun σ => calls_seq (cost_each C fun j => C.bind (cost_head C o ..) fun _ => C.map _ (calls_accepts (at' e _) _ ..))
      fun y => C.map _ (C.mono (C.siblings (par := par (th (oracle e) σ.1.2.1) join k.h) (leaf := leaf (th (oracle e) σ.1.2.1) k.h σ.2.1)
        (a := 1) (b := 1) (fun _ _ _ _ => t ..) (fun _ => t ..) k.h _) (by omega))
  have a := (Bias.main.1 X Node _ _ _ (paths e) (near e) W _ _ ε (paths_ok e) (checks e) h0
    fun pk => ⟨(hW pk).1, by convert (hW pk).2⟩).1 _ _ c₁
  refine (shows_le e A W).trans ((add_le_add a (twice_rom e c₂)).trans ?_)
  rw [Bias.card_node]
  have b : (0 : ℝ) ≤ n * k.h := by positivity
  have b' : (0 : ℝ) ≤ n * k.L := by positivity
  have b'' : (0 : ℝ) ≤ n := by positivity
  have d : (0 : ℝ) ≤ 2 ^ k.h := by positivity
  have d' : (0 : ℝ) ≤ k.h := by positivity
  set N₁ : ℝ := ((q + (1 + 2 * 2 ^ k.h) : ℕ) : ℝ) + (n * (k.L + 2) : ℕ) with e₁
  set N₂ : ℝ := ((q + (1 + 2 * 2 ^ k.h) + (n * (k.L + (k.h + 1)) + 2 * 2 ^ k.h) : ℕ) : ℝ) + 1 with e₂
  have l₁ : N₁ ≤ N := by simp only [e₁, N, pow_add]; push_cast; nlinarith
  have l₂ : N₂ + 2 * (k.h + 1) ≤ N := by simp only [e₂, N, pow_add]; push_cast; nlinarith
  have s₁ : N₁ ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ (by positivity) l₁ 2
  have s₂ : N₂ ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  calc _ = N₁ * ε + (N₂ + 2 * (k.h + 1)) / 2 ^ 128 + ((2 ^ k.h + 1) * N₁ ^ 2 + N₂ ^ 2) / 2 ^ 256 := by ring
    _ ≤ N * ε + N / 2 ^ 128 + ((2 ^ k.h + 1) * N ^ 2 + N ^ 2) / 2 ^ 256 := by gcongr
    _ = _ := by ring
end Vrf.Hash.Audit.Salted
