import Vrf.Hash.Secrecy.Main
import Vrf.Core.Proof.Hidden
import Vrf.Hash.ChainTree.Proof.Bytes
/-! # Controls: what an opening and a theft give away is needed in the ideal, and a broken scheme loses -/
noncomputable section
namespace Vrf.Hash.Secrecy.Witness
open Classical Common Quantum Quantum.Textbook Vrf.Core Vrf.Hash.Delay
variable {X : Type}
/-- One chain of length 2. -/
def line : ChainTree.Shape := ⟨0, 2, by decide, by decide⟩
def pos (j : Fin 2) : line.Pos := (0, j)
/-- With q calls some attacker predicts a fresh output for sure, and so tells outputs from random ones and the system from each
ideal game. -/
def Loses (S : System X fun _ => Node) [Fintype S.Out] [Nonempty S.Out] (q : ℕ) : Prop :=
  (∃ A, (∀ k, Law.Calls Sum.isLeft (A k) q) ∧ S.chance (rom X) (S.predicts 1) A = 1) ∧
  (∃ T, (∀ k, Law.Calls Sum.isLeft (T k) q) ∧ 1 - 1 / 2 ^ 256 ≤ S.pseudorandom (rom X) (fun _ => unif S.Out) T) ∧
  ∀ M : S.Sim, ∃ A, Plays Sum.isLeft 0 0 q A ∧ (1 - 1 / 2 ^ 256) / 2 ≤ M.delta (rom X) (fun _ => unif S.Out) A
variable (e : Point Node Node Bool ↪ X)
abbrev tree := ChainTree.scheme e line
/-- A proof opens the other messages of its position. -/
def OtherMessages : Prop := Loses ((tree e).system ((tree e).lasting 1)) 1
/-- A proof opens the earlier positions of its chain. -/
def EarlierPositions : Prop := Loses ((tree e).system { n := 1, shows := fun x y => y.1 = x.1, corrupt := false }) 2
/-- With one seed a key, a theft opens all. -/
def OneSeed : Prop := Loses ((tree e).system { ChainTree.users e line 1 true with theft := fun _ => ∅ }) 2
/-- A theft opens the chains that are not erased. -/
def Theft : Prop := Loses { Forward.system line e 1 with opens := fun _ _ => False } 2
/-- An output that omits the secret. -/
@[reducible] def bare : Scheme X fun _ => Node :=
  { tree e with eval := fun pk _ x => some <$> ChainTree.output (oracle e) line pk x.1 0 x.2 }
def Broken : Prop := Loses ((bare e).system ((bare e).lasting 1)) 1
/-- The seeds that an owner of four chains keeps, by their numbers. -/
def Keeps : Prop := let s : ChainTree.Shape := ⟨2, 1, by decide, by decide⟩
  (List.range 5).map (fun t => (Forward.depths s t).map (Forward.first s t)) = [[1, 2, 4], [3, 5], [3, 6], [7], []]
/-- The types in the claims have members, the premises hold at the page's sizes, and quantum attackers are covered. -/
def Met : Prop := Nonempty (Point Node Node Bytes ↪ Bytes) ∧ Nonempty (Point Table.Key Half Bytes ↪ Bytes) ∧
  (∃ s : ChainTree.Shape, s.h = 10 ∧ s.L = 2 ^ 10 ∧ ((2 ^ 40 : ℕ) : ℝ) * 2 ^ s.h * (s.L + 1) / 2 ^ 256 ≤ 1 / 2 ^ 195) ∧
  ∀ (S : System X fun _ => Node) q d h, ∃ A : Attacker S.Pub _ (Two (fun _ : X => Node) S.Reply) Prop,
    A.Caps Sum.isLeft 1 q d h ∧ Plays Sum.isLeft q d h A.shadow

theorem loses_of {S : System X fun _ => Node} [Fintype S.Out] [Nonempty S.Out] (c : Nat.card S.Out = 2 ^ 256) {q}
    (A : S.Player (List (S.Entry × S.Out))) (u : ∀ k, Law.Calls Sum.isLeft (A k) q)
    (h : ∀ g, fixed g ((S.game (S.predicts 1)).run A ()) = .pure True) : Loses S q := by
  have w : S.chance (rom X) (S.predicts 1) A = 1 := by
    rw [System.chance, Env.Pr, rom, Env.law_random, lazy_of_fixed _ (p' := pure True) h]; simp [lazy_pure]
  obtain ⟨a, -, b⟩ := Core.Proof.hiddenIsUnpredictable _ _ S 1
  suffices t : ∃ T, (∀ k, Law.Calls Sum.isLeft (T k) q) ∧ 1 - 1 / 2 ^ 256 ≤ S.pseudorandom (rom X) (fun _ => unif S.Out) T by
    refine ⟨⟨A, u, w⟩, t, fun M => ?_⟩
    obtain ⟨T, c, t⟩ := t
    have p b := plays_answers Core.Proof.deltaHides S (fun _ => unif S.Out) b ((playsAll ..).1 T q c)
    have := (le_abs_self _).trans ((Core.Proof.deltaHides _ _ S fun _ => unif S.Out).1 M (rom X) T)
    by_contra n
    simp only [not_exists, not_and, not_le] at n
    linarith [n _ (p true), n _ (p false)]
  refine ⟨(S.checks 1).run A, fun k => ?_, ?_⟩
  · refine Law.calls_bind.2 (Law.calls_bind.2 ?_)
    generalize ([] : S.Log) = l
    have := u k
    generalize A k = p at this
    clear u
    induction p generalizing l q with
    | ret g =>
      rcases g with _ | ⟨g, _⟩
      · trivial
      · show Law.Calls _ (Prog.bind (ite ..) _) _
        split_ifs <;> exact ⟨Nat.zero_le _, fun _ => trivial⟩
    | draw p k ih => exact fun b hb => ih b l (this b hb)
    | ask x k ih => rcases x with x | x <;> exact ⟨this.1, fun r => ih r _ (this.2 r)⟩
  · have := a (fun _ => unif S.Out) (1 / 2 ^ 256) (rom X) A (by positivity) fun _ _ => by
      rw [unif_apply, ← Nat.card_eq_fintype_card, c]; norm_num
    rw [w] at this; push_cast at this; linarith
theorem card_node : Nat.card Node = 2 ^ 256 := by simp [Node]
/-- A run from any seed. -/
theorem from_seed {S : System X fun _ => Node} {g : X → Node} {f : (Fin 1 → Node) → S.Pub × S.σ} {p : PMF (Fin 1 → Node)}
    (s : fixed g S.start = p.map f)
    {α} {win : S.Goal α} {A : S.Player α} (h : ∀ x,
        fixed g ((A (f x).1).serve S.host ((f x).1, (f x).2, []) >>= fun r => win r.1 r.2) = .pure True) :
    fixed g ((S.game win).run A ()) = .pure True := by
  refine (fixed_bind ..).trans ?_
  rw [show fixed g ((S.game win).first ()) = _ from Hop.fixed_map g (fun y : S.Pub × S.σ => (y.1, y.1, y.2, [])) S.start, s,
    PMF.map_comp]
  exact (PMF.bind_map ..).trans ((congrArg _ (funext h)).trans (PMF.bind_const ..))
/-- A run from any start. -/
theorem from_start {S : System X fun _ => Node} {g : X → Node} {α} {win : S.Goal α} {A : S.Player α}
    (h : ∀ y ∈ (fixed g S.start).support, fixed g ((A y.1).serve S.host (y.1, y.2, []) >>= fun r => win r.1 r.2) = .pure True) :
    fixed g ((S.game win).run A ()) = .pure True := by
  refine (fixed_bind ..).trans ?_
  rw [show fixed g ((S.game win).first ()) = _ from Hop.fixed_map g (fun y : S.Pub × S.σ => (y.1, y.1, y.2, [])) S.start]
  exact (PMF.bind_map ..).trans (ext_mean fun φ => (Common.mean_bind ..).trans
    ((mean_congr _ fun y hy => congrArg (Common.mean · φ) (h y hy)).trans (Common.mean_const ..)))
theorem start_tree (g : X → Node) :
    fixed g ((fun k => (fun i => (k i).1, fun i => ((k i).2, (k i).2))) <$> each 1 fun _ => (tree e).keygen) =
    (unif (Fin 1 → Node)).map fun x => (fun i => ChainTree.key (M := Id) (g ∘ e) line (x i), fun i => (x i, x i)) := by
  rw [Hop.fixed_map, show fixed g (each 1 fun _ => (tree e).keygen) = _ from fixed_each g
    (f := fun x => (ChainTree.key (M := Id) (g ∘ e) line x, x)) (fun x => by
      rw [fixed_bind, ChainTree.sim_key (Sim.fixed g) (fixed_oracle e g), PMF.pure_bind]; rfl) 1, PMF.map_comp]; rfl
theorem win {P : Prop} (h : P) : PMF.pure (P ∨ False) = PMF.pure True := congrArg _ (eq_true (.inl h))
theorem otherMessages : OtherMessages e := loses_of card_node
  (fun k => .ask (.inr (.act (.prove 0 (pos 0, true) ()))) fun π =>
    .ask (.inl (e (.output (k 0) (ix 0) (ix 1) (π.1.elim 0 (·.1)) false))) fun y => .ret [((0, pos 0, false), y)])
  (fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩) fun g => from_seed (start_tree e g) fun x => win
    ⟨⟨by simp [System.Opened, System.acts, List.suffix_cons_iff], by simp⟩, rfl⟩
theorem earlierPositions : EarlierPositions e := loses_of card_node
  (fun k => .ask (.inr (.act (.prove 0 (pos 1, true) ()))) fun π => .ask (.inl (e (.step (π.1.elim 0 (·.1))))) fun x =>
    .ask (.inl (e (.output (k 0) (ix 0) (ix 1) x true))) fun y => .ret [((0, pos 0, true), y)])
  (fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.le_succ 1, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩) fun g => from_seed (start_tree e g) fun x => win
    ⟨⟨by simp [System.Opened, System.acts, List.suffix_cons_iff]; rintro _ _ ⟨⟩; decide, by simp⟩, rfl⟩
theorem oneSeed : OneSeed e := loses_of card_node
  (fun k => .ask (.inr (.act (.corrupt 0))) fun z => .ask (.inl (e (.secret (z.getD 0) (ix 0)))) fun x =>
    .ask (.inl (e (.output (k 0) (ix 0) (ix 2) x true))) fun y => .ret [((0, pos 1, true), y)])
  (fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.le_succ 1, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩) fun g => from_seed (start_tree e g) fun x => win
    ⟨⟨by simp [System.Opened, System.acts, List.suffix_cons_iff], by simp⟩, rfl⟩
theorem theft : Theft e := loses_of card_node
  (fun k => .ask (.inr (.act (.steal 0))) fun z => .ask (.inl (e (.secret ((z.kept.lookup 1).getD 0) (ix 0)))) fun x =>
    .ask (.inl (e (.output (k 0) (ix 0) (ix 2) x true))) fun y => .ret [((0, pos 1, true), y)])
  (fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.le_succ 1, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩) fun g => from_seed
    ((Hop.fixed_map ..).trans ((congrArg _ (fixed_each g (f := fun x => (x, Forward.keygen (M := Id) (g ∘ e) line x)) (fun x => by
      rw [Hop.fixed_map, Forward.sim_keygen (Sim.fixed g) (fixed_oracle e g), PMF.pure_map]) 1)).trans (PMF.map_comp ..)))
    fun x => win ⟨⟨by simp [System.Opened], by simp⟩, rfl⟩
theorem broken : Broken e := loses_of card_node
  (fun k => .ask (.inl (e (.output (k 0) (ix 0) (ix 1) 0 true))) fun y => .ret [((0, pos 0, true), y)])
  (fun _ => ⟨le_rfl, fun _ => trivial⟩) fun g => from_seed (start_tree e g) fun x => win
    ⟨⟨by simp [System.Opened, System.acts], by simp⟩, rfl⟩
theorem met : Met (X := X) := by
  refine ⟨⟨⟨Point.bytes, fun x y => (separated 32 32 x y).1⟩⟩, ⟨⟨Point.bytes, fun x y => (separated 48 16 x y).1⟩⟩,
    ⟨⟨10, 2 ^ 10, by decide, by decide⟩, rfl, rfl, by norm_num⟩,
    fun S q d h => ?_⟩
  obtain ⟨A, c, -⟩ := (playsAll _ _ _ (Two (fun _ : X => Node) S.Reply) Sum.isLeft).1 (fun _ : S.Pub => pure True) 0 fun _ => trivial
  have c' : A.Caps Sum.isLeft 1 q d h := ⟨c.1, fun i => (c.2 i).mono (fun _ u => u) q.zero_le d.zero_le h.zero_le⟩
  exact ⟨A, c', (playsAll ..).2 A q d h c'⟩
theorem witnesses : OtherMessages e ∧ EarlierPositions e ∧ OneSeed e ∧ Theft e ∧ Broken e ∧ Keeps ∧ Met (X := X) :=
  ⟨otherMessages e, earlierPositions e, oneSeed e, theft e, broken e, by unfold Keeps; decide, met⟩
end Vrf.Hash.Secrecy.Witness
