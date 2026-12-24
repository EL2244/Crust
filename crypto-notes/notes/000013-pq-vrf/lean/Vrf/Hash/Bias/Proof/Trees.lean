import Vrf.Hash.Bias.Proof.OfPaths
import Vrf.Hash.Proof.Schemes
/-! The chain tree and the Merkle table are in the class. -/
noncomputable section
namespace Vrf.Hash.Bias
open Classical Common Quantum Quantum.Textbook Vrf.Core
variable {X Y P N Pk Ky Sc Msg In α : Type}

/-- A program on X runs as the log of its points, which e places in X. -/
def logged (e : P → X) (H : X → Y) : Sim (Program X Y) (Log P) where
  rel p u := run H p = some (u.1, u.2.map e)
  pure _ := rfl
  bind := fun {_ _ _ u _ _} h k => by rw [run_bind, h, Option.bind_some, k u.1]; simp
section Leads
variable (g : P → N) (ok : P → Prop) (holds : P → N → Prop)
/-- The node z is the result, or lies in a point of the log. -/
def Carries (z : N) (u : Log P N) : Prop := z = u.1 ∨ ∃ x ∈ u.2, holds x z
/-- Each point of the log meets ok, and its hash is carried. -/
def Leads (u : Log P N) : Prop := ∀ x ∈ u.2, ok x ∧ Carries holds (g x) u
variable {g ok holds}
theorem Leads.noted {x} (h : ok x) : Leads g ok holds (noted g x) := by rintro _ (_ | ⟨_, ⟨⟩⟩); exact ⟨h, .inl rfl⟩
theorem Carries.bind {z} {u : Log P N} {f : N → Log P N} (h : Carries holds z u) (k : Carries holds u.1 (f u.1)) :
    Carries holds z (u >>= f) := by
  rcases h with rfl | ⟨x, a, b⟩
  · exact k.imp_right fun ⟨x, a, b⟩ => ⟨x, List.mem_append_right _ a, b⟩
  · exact .inr ⟨x, List.mem_append_left _ a, b⟩
theorem Leads.bind {u : Log P N} {f : N → Log P N} (h : Leads g ok holds u) (h' : Leads g ok holds (f u.1))
    (k : Carries holds u.1 (f u.1)) : Leads g ok holds (u >>= f) := fun x hx => (List.mem_append.1 hx).elim
  (fun a => ⟨(h x a).1, (h x a).2.bind k⟩) fun a =>
    ⟨(h' x a).1, (h' x a).2.imp_right fun ⟨y, a, b⟩ => ⟨y, List.mem_append_right _ a, b⟩⟩
theorem leads_walk {pt : ℕ → N → P} (h : ∀ i x, ok (pt i x) ∧ holds (pt i x) x) (j x) :
    let u := walk (fun i x => noted g (pt i x)) j x; Leads g ok holds u ∧ Carries holds x u := by
  induction j generalizing x with
  | zero => exact ⟨fun _ h => (nomatch h), .inl rfl⟩
  | succ j ih => exact ⟨(Leads.noted (h ..).1).bind (ih _).1 (ih _).2, .inr ⟨_, List.mem_cons_self, (h ..).2⟩⟩
theorem leads_climb {pt : ℕ → ℕ → N → N → P} (h : ∀ l i x y, ok (pt l i x y) ∧ holds (pt l i x y) x ∧ holds (pt l i x y) y)
    (l c x p) : let u := climb (fun l i a b => noted g (pt l i a b)) l c x p; Leads g ok holds u ∧ Carries holds x u := by
  induction p generalizing l c x with
  | nil => exact ⟨fun _ h => (nomatch h), .inl rfl⟩
  | cons s p ih =>
    simp only [climb]; split
    · exact ⟨(Leads.noted (h ..).1).bind (ih ..).1 (ih ..).2, .inr ⟨_, List.mem_cons_self, (h ..).2.1⟩⟩
    · exact ⟨(Leads.noted (h ..).1).bind (ih ..).1 (ih ..).2, .inr ⟨_, List.mem_cons_self, (h ..).2.2⟩⟩
end Leads
theorem plain_walk {o} {st : ℕ → N → Program X Y N} (h : ∀ i x, Law.Plain o (st i x) 1) (j x) : Law.Plain o (walk st j x) j := by
  induction j generalizing x with
  | zero => trivial
  | succ j ih => exact ((h ..).bind ih).mono (by omega)
theorem plain_climb {o} {par : ℕ → ℕ → N → N → Program X Y N} (h : ∀ l i x y, Law.Plain o (par l i x y) 1) (l c x p) :
    Law.Plain o (climb par l c x p) p.length := by
  induction p generalizing l c x with
  | nil => trivial
  | cons s p ih => exact (Law.Plain.bind (a := 1) (by split <;> exact h ..) fun _ => ih ..).mono (by simp [add_comm])
theorem plain_oracle (e : P ↪ X) (p : P) : Law.Plain (fun _ => true) (oracle e p) 1 := ⟨rfl, one_pos, fun _ => trivial⟩

/-- The nodes in a point. -/
def holds : Point Pk Sc Msg → Node → Prop
  | .step a, y => y = a
  | .parent l r, y => y = l ∨ y = r
  | _, _ => False
def inner : Point Pk Sc Msg → Prop | .output .. => False | _ => True
variable (e : Point Pk Sc Msg ↪ X) (out : Ky × In → Sc → Point Pk Sc Msg) (inj : Function.Injective out.uncurry) (root : Ky → Node)
  (opens : Ky × In → Sc → List Node → Program X Node Bool)
/-- Trees over chains or leaves, with no digests. -/
@[reducible] def treePaths : Paths X Node Ky In where
  Dg := Empty
  Sec := Sc
  Pf := List Node
  keyed := ⟨fun u => u.2.elim Empty.elim fun s => e (out u.1 s), by
    rintro ⟨a, ⟨⟨⟩⟩ | s⟩ ⟨a', ⟨⟨⟩⟩ | s'⟩ h
    cases inj (a₁ := (a, s)) (a₂ := (a', s')) (e.injective h); rfl⟩
  opens := opens
  feeds _ y := Sum.elim (fun x => ∃ p, x = e p ∧ holds p y) fun pk => y = root pk
theorem treePaths_ok [Finite Sc] [Nonempty Sc] [DecidableEq (Point Pk Sc Msg)] (outer : ∀ a s, ¬ inner (out a s)) (h : ℕ)
    (path : (Point Pk Sc Msg → Node) → Ky × In → Sc → List Node → Log (Point Pk Sc Msg) Node)
    (runs : ∀ H a s π T, run H (opens a s π) = some (true, T) →
      π.length = h ∧ (path (H ∘ e) a s π).1 = root a.1 ∧ T = (path (H ∘ e) a s π).2.map e)
    (leads : ∀ g a s π, Leads g inner holds (path g a s π))
    (meet : ∀ g a s π s' π', π.length = π'.length → Meet g (path g a s π) (path g a s' π') (s = s')) :
    (treePaths e out inj root opens).Ok (2 / 2 ^ 256) := by
  have pl p (hp : inner p) : (treePaths e out inj root opens).Plain (e p) := by
    rintro ⟨⟨a, ⟨⟨⟩⟩ | s⟩, k⟩; exact outer a s (e.injective k ▸ hp)
  have one (y : Node) : pr (unif Node) (· = y) = 1 / 2 ^ 256 := by rw [pr_eq_value, card_node]
  refine ⟨⟨inferInstance, inferInstance, inferInstance⟩, ?_, ?_, ?_, by positivity, ?_⟩
  · rintro H a s T ⟨π, r⟩ x hx
    obtain ⟨-, -, rfl⟩ := runs _ _ _ _ _ r
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact .inl (pl p (leads _ _ _ _ p hp).1)
  · rintro H a s T ⟨π, r⟩ x hx -
    obtain ⟨-, k, rfl⟩ := runs _ _ _ _ _ r
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact (leads _ _ _ _ p hp).2.imp (·.trans k) fun ⟨p', a, b⟩ =>
      ⟨_, List.mem_map_of_mem a, pl p' (leads _ _ _ _ p' a).1, p', rfl, b⟩
  · rintro H a s T s' T' ⟨π, r⟩ ⟨π', r'⟩
    obtain ⟨l, k, rfl⟩ := runs _ _ _ _ _ r
    obtain ⟨l', k', rfl⟩ := runs _ _ _ _ _ r'
    refine or_iff_not_imp_left.2 fun n => ?_
    obtain ⟨w, -, c, u, v⟩ := (meet _ a s π s' π' (l.trans l'.symm)).collides (k.trans k'.symm) n
    exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem u), _, List.mem_append_right _ (List.mem_map_of_mem v),
      pl _ (leads _ _ _ _ _ u).1, pl _ (leads _ _ _ _ _ v).1, e.injective.ne c.1, c.2⟩
  · rintro x (t | pk)
    · by_cases k : ∃ p, t = e p
      · obtain ⟨p, rfl⟩ := k
        obtain ⟨l, r, b⟩ : ∃ l r, ∀ y, holds p y → y = l ∨ y = r := by
          cases p with
          | step a => exact ⟨a, a, fun _ => .inl⟩
          | parent l r => exact ⟨l, r, fun _ => id⟩
          | _ => exact ⟨default, default, fun _ => False.elim⟩
        refine (pr_mono _ fun y ⟨p', u, v⟩ => b y (e.injective u ▸ v)).trans ((pr_or ..).trans ?_)
        rw [one, one]; norm_num
      · exact (pr_false _ fun y ⟨p, u, _⟩ => k ⟨p, u⟩).trans_le (by positivity)
    · exact (one _).trans_le (by norm_num)
/-- A verifier that opens and then hashes the output point. -/
theorem treePaths_checks {a s π n} (h : Law.Plain (fun _ => true) (opens a s π) n) :
    (treePaths e out inj root opens).Checks (n + 1) (fun _ : Unit => some a) ((fun y => (y.map ((), ·)).toList) <$> do
      if ← opens a s π then some <$> oracle e (out a s) else pure none) := by
  refine ⟨_, fun _ => rfl, (h.bind fun b => ?_).bind (b := 0) fun _ => trivial, fun H L T r z hz => ?_⟩
  · cases b
    · trivial
    · exact plain_oracle e (out a s)
  obtain ⟨⟨b, U⟩, hw⟩ := run_some H h
  rw [run_map, run_bind, hw] at r
  cases b <;> cases r
  · cases hz
  · cases List.mem_singleton.1 hz
    exact ⟨a, rfl, s, U, List.mem_append_right _ List.mem_cons_self, rfl, ⟨π, hw⟩, fun x hx _ => List.mem_append_left _ hx⟩
theorem ix_inj {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h : ix a = ix b) : a = b := by
  have : a % 2 ^ 32 = b % 2 ^ 32 := congrArg Fin.val h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
theorem fin_lt {h : ℕ} (hh : h ≤ 32) (c : Fin (2 ^ h)) : c.1 < 2 ^ 32 := c.2.trans_le (Nat.pow_le_pow_right two_pos hh)
omit out inj root opens e
theorem guarded {H : X → Node} {c : Prop} [Decidable c] {p : Program X Node Node} {u z T} (r : run H p = some u)
    (h : run H (if c then p >>= fun r => pure (decide (r = z)) else pure false) = some (true, T)) : c ∧ u.1 = z ∧ T = u.2 := by
  split at h
  · rw [run_bind, r] at h
    simp only [Option.bind_some, Prog.pure_eq, run, Option.map_some, Option.some.injEq, Prod.mk.injEq, decide_eq_true_eq] at h
    exact ⟨‹_›, h.1, by simpa using h.2.symm⟩
  · cases h
theorem three : (3 / 2 ^ 256 : ℝ) = 1 / Fintype.card Node + 2 / 2 ^ 256 := by rw [card_node]; ring

def chainPaths (e : Point Node Node Msg ↪ X) (s : ChainTree.Shape) : Paths X Node Node (s.Pos × Msg) :=
  treePaths e (fun a x => .output a.1 (ix a.2.1.1) (ix (a.2.1.2 + 1)) x a.2.2) (by
    rintro ⟨⟨pk, ⟨c, j⟩, m⟩, x⟩ ⟨⟨pk', ⟨c', j'⟩, m'⟩, x'⟩ h
    injection h with h1 h2 h3 h4 h5
    have := j.2; have := j'.2; have := s.hL.2
    cases h1; cases h4; cases h5; cases Fin.ext (ix_inj (fin_lt s.hh c) (fin_lt s.hh c') h2)
    cases Fin.ext (Nat.add_right_cancel (ix_inj (by omega) (by omega) h3)); rfl)
    id fun a x π => ChainTree.opens (oracle e) s a.1 a.2.1 (x, π)
theorem leads_parents (g : Point Pk Sc Msg → Node) (c x p) :
    let u := climb (fun _ _ a b => noted g (.parent a b)) 0 c x p; Leads g inner holds u ∧ Carries holds x u :=
  leads_climb (pt := fun _ _ => Point.parent) (fun _ _ _ _ => ⟨trivial, Or.inl rfl, Or.inr rfl⟩) ..
theorem chainPaths_ok (e : Point Node Node Msg ↪ X) (s) : (chainPaths e s).Ok (2 / 2 ^ 256) := by
  unfold chainPaths
  refine treePaths_ok e _ _ _ _ (fun _ _ => id) s.h (fun g (a : Node × s.Pos × Msg) x π => ChainTree.root (noted g) s a.2.1 (x, π))
    (fun H a x π _ => guarded (ChainTree.sim_root (logged e H) (H := oracle e) (H' := noted (H ∘ e)) (fun _ => rfl) s a.2.1 (x, π)))
    (fun g _ _ _ => ?_) fun g a _ _ _ _ l => (ChainTree.meet_root g s a.2.1 l).mono (congrArg Prod.fst)
  exact (leads_walk (pt := fun _ => Point.step) (fun _ _ => ⟨trivial, rfl⟩) ..).1.bind (leads_parents ..).1 (leads_parents ..).2
theorem chain_plain (e : Point Node Node Msg ↪ X) (s pk p π) :
    Law.Plain (fun _ => true) (ChainTree.opens (oracle e) s pk p π) (s.L + s.h) := by
  unfold ChainTree.opens; split
  · have := p.2.2
    refine Law.Plain.mono (Law.Plain.bind (a := p.2 + 1 + π.2.length) (b := 0) ?_ fun _ => ?_) (by omega); swap; trivial
    exact (plain_walk (fun _ _ => plain_oracle e _) ..).bind fun _ => plain_climb (fun _ _ _ _ => plain_oracle e _) ..
  · trivial
theorem chainTree (h : OfPaths) : ChainTree := fun X Msg _ e s => three ▸
  h X Node _ _ _ _ (chainPaths e s) _ _ (chainPaths_ok e s) fun pk i π => by
    unfold chainPaths; exact treePaths_checks (a := (pk, i)) (s := π.1) (π := π.2) _ _ _ _ _ (chain_plain ..)

def tablePaths (e : Point Table.Key Half Msg ↪ X) {h : ℕ} (hh : h ≤ 32) : Paths X Node Table.Key (Fin (2 ^ h) × Msg) :=
  treePaths e (fun a x => .output a.1 (ix a.2.1) (ix 1) x a.2.2) (by
    rintro ⟨⟨pk, c, m⟩, x⟩ ⟨⟨pk', c', m'⟩, x'⟩ h
    injection h with h1 h2 h3 h4 h5
    cases h1; cases h4; cases h5; cases Fin.ext (ix_inj (fin_lt hh c) (fin_lt hh c') h2); rfl)
    Table.Key.root fun a x π => Table.opens (oracle e) h a.1 a.2.1 (x, π)
theorem tablePaths_ok (e : Point Table.Key Half Msg ↪ X) {h : ℕ} (hh : h ≤ 32) : (tablePaths e hh).Ok (2 / 2 ^ 256) := by
  unfold tablePaths
  refine treePaths_ok e _ _ _ _ (fun _ _ => id) h
    (fun g (a : Table.Key × Fin (2 ^ h) × Msg) x π => Table.root (noted g) h a.1 a.2.1 (x, π))
    (fun H a x π _ => guarded (Table.sim_root (logged e H) (H := oracle e) (H' := noted (H ∘ e)) (fun _ => rfl) h a.1 a.2.1 (x, π)))
    (fun g _ _ _ => ?_) fun g a _ _ _ _ l => (Table.meet_root g h a.1 a.2.1 l).mono (congrArg Prod.fst)
  exact (Leads.noted (x := Point.leaf ..) trivial).bind (leads_parents ..).1 (leads_parents ..).2
theorem table_plain (e : Point Table.Key Half Msg ↪ X) (h pk c π) :
    Law.Plain (fun _ => true) (Table.opens (oracle e) h pk c π) (h + 1) := by
  unfold Table.opens; split
  · refine Law.Plain.mono (Law.Plain.bind (a := 1 + π.2.length) (b := 0) ?_ fun _ => ?_) (by omega); swap; trivial
    exact (plain_oracle e _).bind fun _ => plain_climb (fun _ _ _ _ => plain_oracle e _) ..
  · trivial
theorem table (o : OfPaths) : Table := fun X Msg _ e h hh => three ▸
  o X Node _ _ _ _ (tablePaths e hh) _ _ (tablePaths_ok e hh) fun pk i π => by
    unfold tablePaths; exact treePaths_checks (a := (pk, i)) (s := π.1) (π := π.2) _ _ _ _ _ (table_plain ..)
end Vrf.Hash.Bias
