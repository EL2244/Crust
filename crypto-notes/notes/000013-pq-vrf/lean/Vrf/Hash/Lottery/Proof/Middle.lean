import Vrf.Hash.Lottery.Proof.Real
/-! # The ideal chain trees under the layer, as one host on any oracles -/
noncomputable section
namespace Vrf.Hash.Lottery.Terms
open Classical Common Function Common.Prog Quantum Vrf.Core
variable {X : Type} (T : Terms) {n : ℕ} (e : Point Node Node Draw ↪ X) (account : Fin n → Node) (M : (T.trees e n).Sim)
abbrev En := (T.trees e n).Entry
abbrev U : X ⊕ M.Z → Type := Two (fun _ => Node) M.V
abbrev Marks := List (Node × T.Acts e n)
abbrev St := M.τ × T.Acts e n × T.Marks e (n := n)
variable {Z Z' α : Type} {V : Z → Type} {V' : Z' → Type}
/-- How a host reads: M's oracles, the table of outputs, and a slot's candidate. -/
structure Way (Z : Type) (V : Z → Type) where
  (side : (w : X ⊕ M.Z) → Prog Z V (T.U e M w)) (tab : T.Marks e (n := n) → T.En e (n := n) → Prog Z V Node)
  (cand : T.Marks e (n := n) → Fin n → ℕ → Prog Z V (Option Candidate))
variable {T e M} (W : T.Way e M Z V)
def Way.reads (b : T.Marks e (n := n)) (l : T.Acts e n) (p : (T.trees e n).Reads M.V α) : Prog Z V α := p.via fun
  | .inl w => W.side w
  | .inr x => if System.Opened l x then some <$> W.tab b x else pure none
def Way.host : (c : X ⊕ T.Ask n) → T.St e M → Prog Z V (Two (fun _ => Node) (T.Reply n) c × T.St e M)
  | .inl x, s => (fun r => (r.1, r.2, s.2)) <$> W.reads s.2.2 s.2.1 (M.oracle x s.1)
  | .inr (.beacon b), s => pure ((), s.1, s.2.1, s.2.2 ++ [(b, s.2.1)])
  | .inr (.value i t), s => if T.Due (s.2.2.map Prod.fst) t then (fun c => (c.map (·.output), s)) <$> W.cand s.2.2 i t else pure (none, s)
  | .inr (.claim i t r), s => if T.Due (s.2.2.map Prod.fst) t then W.cand s.2.2 i t >>= fun
      | some c => if T.allows r ∧ T.admits r c.output then
          let a := T.opening e account (known (s.2.2.map Prod.fst)) i c
          (fun y => (some (c.output, y.1.1.getD (fun _ => 0, [])), y.2, (a, true) :: s.2.1, s.2.2)) <$>
            W.reads s.2.2 ((a, true) :: s.2.1) (M.act a true s.1) else pure (none, s)
      | none => pure (none, s)
    else pure (none, s)
def Way.whole (A : T.Player n X) : Prog Z V Prop :=
  W.reads [] [] M.start >>= fun y => Prod.fst <$> (A y.1).serve (W.host account) (y.2, [], [])
def Way.via (f : T.Marks e (n := n) → (z : Z) → Prog Z' V' (V z)) (side : (w : X ⊕ M.Z) → Prog Z' V' (T.U e M w)) : T.Way e M Z' V' :=
  ⟨side, fun b x => (W.tab b x).via (f b), fun b i t => (W.cand b i t).via (f b)⟩
variable {f : T.Marks e (n := n) → (z : Z) → Prog Z' V' (V z)} {side : (w : X ⊕ M.Z) → Prog Z' V' (T.U e M w)}
  (hf : ∀ b w, (W.side w).via (f b) = side w)
include hf
theorem Way.reads_via (b l) (p : (T.trees e n).Reads M.V α) : (W.reads b l p).via (f b) = (W.via f side).reads b l p := by
  unfold reads; rw [via_via]
  congr 1; funext z
  rcases z with w | x
  · exact hf b w
  · dsimp only; split_ifs
    · exact via_map ..
    · rfl
theorem Way.host_via (x s) : (W.host account x s).via (f s.2.2) = (W.via f side).host account x s := by
  rcases x with x | b | ⟨i, t⟩ | ⟨i, t, r⟩
  · exact (via_map ..).trans (congrArg _ (W.reads_via hf ..))
  · rfl
  · simp only [host]; split_ifs
    exacts [via_map .., rfl]
  · simp only [host]; split_ifs
    · refine (via_bind ..).trans (congrArg _ (funext fun c => ?_))
      cases c with
      | none => rfl
      | some c =>
        dsimp only; split_ifs
        exacts [(via_map ..).trans (congrArg _ (W.reads_via hf ..)), rfl]
    · rfl
omit hf
theorem Way.whole_via (g : (z : Z) → Prog Z' V' (V z)) (A) :
    (W.whole account A).via g = (W.via (fun _ => g) fun w => (W.side w).via g).whole account A := by
  unfold whole
  rw [via_bind, W.reads_via (f := fun _ => g) fun _ _ => rfl]
  refine congrArg _ (funext fun y => ?_)
  rw [via_map, via_serve]
  exact congrArg (fun h => Prod.fst <$> serve h _ _) (funext₂ fun x s => W.host_via account (f := fun _ => g) (fun _ _ => rfl) x s)
variable (T e M)
/-- The plain way: one table of outputs. -/
def plain : T.Way e M ((X ⊕ M.Z) ⊕ T.En e (n := n)) (Two (T.U e M) fun _ => Node) :=
  ⟨fun w => .ask (.inl w) .ret, fun _ x => .ask (.inr x) .ret, fun b i t =>
    T.candidate (fun x => .ask (.inr (i, x)) .ret) (account i) (known (b.map Prod.fst)) t⟩
def sides : (w : X ⊕ M.Z) → PMF (T.U e M w) := both (fun _ => unif Node) M.ν
abbrev Old := X ⊕ M.Z ⊕ T.En e (n := n)
abbrev OldV : T.Old e M → Type := Two (fun _ => Node) (Two M.V fun _ => Node)
def move : T.Old e M → (X ⊕ M.Z) ⊕ T.En e (n := n) | .inl x => .inl (.inl x) | .inr (.inl z) => .inl (.inr z) | .inr (.inr x) => .inr x
def retype : (z : T.Old e M) → Two (T.U e M) (fun _ => Node) (T.move e M z) → T.OldV e M z
  | .inl _, y => y | .inr (.inl _), y => y | .inr (.inr _), y => y
def renamed (z : T.Old e M) : Prog _ (Two (T.U e M) fun _ : T.En e (n := n) => Node) (T.OldV e M z) :=
  T.retype e M z <$> call (T.move e M z)
theorem under_moved (b l) (p : (T.trees e n).Reads M.V α) : (M.under l p).via (T.renamed e M) = (T.plain e account M).reads b l p := by
  unfold System.Sim.under Way.reads; rw [via_via]
  congr 1; funext z
  rcases z with (x | z) | x
  · rfl
  · rfl
  · dsimp only; split_ifs <;> rfl
theorem ideal_plain (hM : T.Total e M) (A : T.Player n X) : (rom X).law ((M.game fun _ => unif Node).run ((T.layer e account).run A) ()) =
    lazy (both (T.sides e M) fun _ => unif Node) ((T.plain e account M).whole account A) fun _ => none := by
  refine (Env.law_random ..).trans ((Common.moved _ _ _ _ _ _ _ _ _ _).trans ?_)
  refine Eq.trans (congrArg _ (funext fun c => by cases c <;> rfl)) ((Textbook.lazy_rename _
    (both (T.sides e M) fun _ => unif Node) (T.move e M) (T.retype e M) ?_ ?_ _).symm.trans (congrArg (lazy _ · _) ?_))
  · rintro (_ | _ | _) (_ | _ | _) h <;> simp_all [move]
  · rintro (_ | _ | _) <;> exact PMF.map_id _
  refine (via_bind ..).trans ((congrArg (· >>= _) ((via_map ..).trans (congrArg _ (T.under_moved e account M [] [] _)))).trans
    ((bind_map_left ..).trans (congrArg _ (funext fun y => ?_))))
  refine (via_bind ..).trans ((congrArg (· >>= _) (via_serve ..)).trans ((serve_twice ..).trans (Eq.symm ?_)))
  refine serve_inv (fun s : T.St e M => (s.2.2.map Prod.fst, s.1, s.2.1)) (fun _ => True)
    (fun x s _ => ⟨?_, leaves_all (fun _ => trivial) _⟩) _ (y.2, [], []) trivial
  have cand (i) (t : ℕ) := T.sim_candidate
    (Sim.served (fun x u => ((M.game fun _ => unif Node).host x u).via (T.renamed e M)) (s.1, s.2.1))
    (out := fun x => .ask (.inr (.output (i, x))) fun y => .ret (y.getD fun _ => 0)) (out' := fun x => .ask (.inr (i, x)) .ret)
    (fun x => by simp only [Sim.served, Prog.serve, System.Sim.game, hM.1]; rfl) (account i) (known (s.2.2.map Prod.fst)) t
  simp only [Sim.served] at cand
  rcases x with x | b | ⟨i, t⟩ | ⟨i, t, r⟩
  · simp only [Way.host, layer, System.Sim.game, ← T.under_moved e account M, Functor.map_map]
    erw [Common.serve_map, serve_call, via_map]; simp only [Functor.map_map]; rfl
  · simp only [Way.host, layer, map_pure, List.map_append]; rfl
  · simp only [Way.host, layer]; split_ifs
    · erw [Common.serve_map, cand]; simp only [Functor.map_map]; rfl
    · rfl
  · simp only [Way.host, layer]; split_ifs
    · erw [serve_seq, cand]; simp only [bind_map_left, _root_.map_bind]
      refine congrArg _ (funext fun c => ?_)
      cases c with
      | none => rfl
      | some c =>
        dsimp only; split_ifs
        · have ag := hM.2 i (T.input (account i) (known (s.2.2.map Prod.fst)) true ⟨c.slot, c.spent⟩) s.1
          have kp := M.keeps (T.opening e account (known (s.2.2.map Prod.fst)) i c) s.1
          simp only [Prog.serve, System.Sim.game, opening, ag, ← T.under_moved e account M, Functor.map_map, ← Common.bind_eq] at kp ⊢
          rw [show (pure (true, s.1) : Prog _ _ _) = .ret (true, s.1) from rfl, Leaves] at kp
          erw [pure_bind, via_bind, LawfulMonad.bind_assoc, _root_.map_bind, ← bind_pure_comp]
          refine bind_leaves (leaves_via (leaves_via kp _) _) fun y hy => ?_
          obtain ⟨⟨π, u⟩, τ⟩ := y
          cases π with
          | none => cases hy
          | some π => rfl
        · rfl
    · rfl
end Vrf.Hash.Lottery.Terms
