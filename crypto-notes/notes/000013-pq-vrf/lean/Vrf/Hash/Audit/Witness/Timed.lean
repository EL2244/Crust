import Vrf.Hash.Audit.Proof.Timed
import Vrf.Hash.Audit.Witness.Bias
/-! # Bias under a deadline: pins, an honest run, the need for the factor q₀, and verifiers that lose -/
noncomputable section
namespace Vrf.Hash.Audit.Timed
open Classical Common Vrf.Core Vrf.Hash.Bias.Witness
open Quantum.Textbook (pr random)
variable {X Acc B S In N Msg α β : Type} {h : ℕ}

/-- The game has the state and the host of `deadline` and judges one account's key. The verifier outputs the hash of the key,
the input and the secret just if the proof opens. The claims have the stated terms. -/
def Wired : Prop := (∀ (X Y Acc B S In N Msg : Type) h (e : Points Acc B S In N Msg h ↪ X) (π : Y → N) lift join,
    (∀ V W χ q₀ n, let G := game e π lift join V W χ q₀ n; let D := deadline (fun s a x => π <$> call (e (.inl (s, a, x)))) lift join χ h q₀
      G.first = D.first ∧ G.host = D.host ∧ (∀ c r m, G.last c (none, r, m) = pure False) ∧
          (∀ c b m, G.last c (some b, none, m) = pure False) ∧
      ∀ a l b r m, G.last (a, l) (some b, some r, m) = (fun L => m ≤ q₀ ∧ ∃ w, W ((a, b), r a) w ∧ w ⊆ L) <$>
        Bias.accepted ⟨_, _, Y, _, V⟩ (fun _ => some ((a, b), r a)) l) ∧
    ∀ g pk i w, fixed g (verify e π lift join pk i w) = .pure (if w.2.length = h ∧
      implied (M := Id) (fun a x => π (g (e (.inl (pk.1, a, x))))) join h i.1 (lift w.1) w.2 =
          pk.2 then some (g (e (.inr (pk, i, w.1)))) else none)) ∧
  (Unbiased ↔ ∀ (X Y Acc B S In N Msg : Type) [Fintype Y] [Nonempty Y] [Fintype Msg] [Fintype S] [Nonempty S] (h : ℕ)
    (e : Points Acc B S In N Msg h ↪ X) (π : Y → N) lift join, h ≤ 31 → ∀ W χ (q₀ n q : ℕ) (ε μ : ℝ) A, 0 ≤ ε →
    (∀ pk, ¬ W pk [] ∧ pr (unif (Input h Msg → Y)) (fun f => ∃ w, W pk w ∧ ∀ z ∈ w, f z.1 = z.2) ≤ ε) → Spread χ μ →
    Spread ((unif Y).map π) μ → Law.Calls Sum.isLeft (A ()) q →
    (Env.random fun _ : X => unif Y).Pr ((game e π lift join (verify e π lift join) W χ q₀ n).run A ()) ≤
      q₀ * ε + q₀ ^ 2 / 2 * μ + (q + n * (h + 2)) * μ) ∧
  (Unbiased192 ↔ ∀ (X Acc Msg : Type) [Fintype Msg] (e : Points Acc Node Half (Half ⊕ Str 24 × Str 24) (Str 24) Msg 20 ↪ X) W (n q : ℕ)
    (ε : ℝ) A, 0 ≤ ε → (∀ pk, ¬ W pk [] ∧ pr (unif (Input 20 Msg → Node)) (Bias.Meets (W pk)) ≤ ε) → Law.Calls Sum.isLeft (A ()) q →
    (rom X).Pr ((game e (cut 24 ·) .inl .inr (verify e (cut 24 ·) .inl .inr) W (unif Node) (2 ^ 80) n).run A ()) ≤
      2 ^ 80 * ε + 1 / 2 ^ 33 + (q + 22 * n) / 2 ^ 192)
/-- After the beacon b, an owner computes its roots, registers them and goes on. -/
def rest' (pre : Prog X (Nodes X) (Acc → N)) (post : (Acc → N) → Prog X (Nodes X) β) :
    Prog _ (Two (Nodes X) (Step.Reply (Acc := Acc) (N := N) B)) β :=
  left pre >>= fun r => .ask (.inr (.register r)) fun _ => left (post r)
/-- An honest owner builds its tree in 2^(h+1) calls and shows the outputs at any n inputs. -/
def Honest : Prop := ∀ (X Acc B S In N Msg : Type) h (e : Points Acc B S In N Msg h ↪ X) (π : Node → N) lift join χ a
  (x : Fin (2 ^ h) → S) n (i : Fin n → Input h Msg),
  shows e π lift join (verify e π lift join) (fun _ w => w.map (·.1) = .ofFn i) χ (2 ^ (h + 1)) n (fun _ => .ask (.inr .beacon) fun b =>
    rest' ((fun r _ => r) <$> root (th e π (a, b)) join h (lift ∘ x)) fun _ =>
      (a, ·) <$> each n fun j => (i j, x (i j).1, ·) <$> path (th e π (a, b)) join h (lift ∘ x) (i j).1) = 1
abbrev P := Points (Fin 1024) Node Half (Half ⊕ Node × Node) Node Unit 0
abbrev C := Check P Node (Fin 1024) Node Half Node Unit 0
abbrev real : C := verify (.refl P) id .inl .inr
def zero (_ : Key (Fin 1024) Node Node) (w : List (Input 0 Unit × Node)) : Prop := ∃ y : Node, y 0 = 0 ∧ w = [((0, ()), y)]
def leaves (b : Node) : Prog P (Nodes P) (Fin 1024 → Node) := each 1024 fun a => th (.refl P) id (a, b) (addr 0 0 0) (.inl 0)
/-- One leaf for each of 1,024 accounts before the deadline, and their outputs after it. -/
def tries : Owner P Node (Fin 1024) Node Node (Claims (Fin 1024) Half Node Unit 0 1) := fun _ => .ask (.inr .beacon) fun b =>
  rest' (leaves b) fun r =>
    (fun a => (a, fun _ => ((0, ()), 0, []))) <$> grind fun a => .inr (((a, b), r a), (0, ()), 0)
/-- A verifier that does not check the opening, and one that leaves the key out of the output. -/
def unchecked : C := fun pk i w => some <$> call (.inr (pk, i, w.1))
def keyless : C := fun pk i w => do
  if ← accepts (th (.refl P) id pk.1) .inr 0 pk.2 i.1 (.inl w.1, w.2) then some <$> call (.inr (((0, 0), 0), i, w.1)) else pure none
/-- With q₀ = 1,024 an event of chance 1/256 is shown with chance 3/4, so the factor q₀ is needed. Both verifiers lose. -/
def Loses : Prop := (∀ pk, ¬ zero pk [] ∧ pr (unif (Input 0 Unit → Node)) (Bias.Meets (zero pk)) ≤ 1 / 256) ∧
  Law.Calls Sum.isLeft (tries ()) 2048 ∧ 3 / 4 ≤ shows (.refl P) id .inl .inr real zero (unif Node) 1024 1 tries ∧
  ¬ Fair (.refl P) id .inl .inr unchecked ∧ ¬ Fair (.refl P) id .inl .inr keyless
/-- At ε = 2^-128 and 2^128 calls the bound for 192-bit nodes is below 2^-32. -/
def Small : Prop := (2 ^ 80 * (1 / 2 ^ 128) + 1 / 2 ^ 33 + (2 ^ 128 + 22 * 2 ^ 20) / 2 ^ 192 : ℝ) < 1 / 2 ^ 32

theorem fixed_verify {Y : Type} (e : Points Acc B S In N Msg h ↪ X) (π : Y → N) (lift join g pk i w) :
    fixed g (verify e π lift join pk i w) =
    .pure (if w.2.length = h ∧ implied (M := Id) (fun a x => π (g (e (.inl (pk.1, a, x))))) join h i.1 (lift w.1) w.2 = pk.2
      then some (g (e (.inr (pk, i, w.1)))) else none) := by
  rw [verify, fixed_bind, show fixed g _ = _ from sim_accepts (Sim.fixed g) (T := th e π pk.1)
      (T' := fun a x => π (g (e (.inl (pk.1, a, x))))) (fun _ _ => rfl) ..,
    PMF.pure_bind]
  simp only [← accepts_iff (π := (lift w.1, w.2))]
  split <;> rfl
theorem wired : Wired := ⟨fun _ _ _ _ _ _ _ _ _ e π lift join => ⟨fun _ _ _ _ _ => ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
  fun _ _ _ _ _ => rfl⟩, fixed_verify e π lift join⟩, .rfl, .rfl⟩
variable {e : Points Acc B S In N Msg h ↪ X} {π : Node → N} {lift : S ↪ In} {join : N × N ↪ In} {χ : PMF B} {q₀ n : ℕ}
theorem free {s : St Acc B N} (hs : ¬ (s.1.isSome ∧ s.2.1.isNone)) (p : Prog X (Nodes X) α) (f : α → Prog _ _ β) :
    (left p >>= f).serve (deadline (th e π) lift join χ h q₀).host s = p >>= fun a =>
        (f a).serve (deadline (th e π) lift join χ h q₀).host s := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun y => (congrArg (Prog.serve _ _) (if_neg hs)).trans (ih y))
theorem wins {V W} (g : X → Node) (b : B) {pre post r a l} (pl : Law.Plain All pre q₀) (h₁ : fixed g pre = .pure r)
    (h₂ : fixed g (post r) = .pure (a, l)) (h₃ : fixed g (Bias.Holds (W ((a, b), r a)) <$>
      Bias.accepted ⟨_, _, Node, _, V⟩ (fun _ => some ((a, b), r a)) l) = .pure True) : let G := game e π lift join V W χ q₀ n
    fixed g ((rest' pre post).serve G.host (some b, none, 0) >>= fun u => G.last u.1 u.2) = .pure True := by
  obtain ⟨m, hm, k⟩ := counted (Th := th e π) (lift := lift) (j := join) (χ := χ) (h := h)
      (q₀ := q₀) (β := Claims Acc S N Msg h n) g b pl h₁ 0
  have := free (e := e) (π := π) (lift := lift) (join := join) (χ := χ) (q₀ := q₀) (s := (some b, some r, m)) (by simp) (post r) pure
  rw [bind_pure] at this
  intro G
  rw [fixed_bind]
  refine (congrArg (PMF.bind · _) ((k _).trans ((congrArg (fixed g) this).trans ((fixed_bind ..).trans
    ((congrArg (PMF.bind · _) h₂).trans (PMF.pure_bind ..)))))).trans ((PMF.pure_bind ..).trans ?_)
  rw [← h₃]
  exact congrArg (fun f => fixed g (f <$> _)) (funext fun L => propext (and_iff_right (by omega)))
section
variable {V : Check X Node Acc B S N Msg h} {W : Key Acc B N → List (Input h Msg × Node) → Prop}
theorem first [Fintype Msg] (k) : shows e π lift join V W χ q₀ n (fun _ => .ask (.inr .beacon) k) = pr (χ.bind fun b =>
    random ((k b).serve (game e π lift join V W χ q₀ n).host (some b, none, 0) >>= fun u =>
        (game e π lift join V W χ q₀ n).last u.1 u.2)) id :=
  Bias.env_pr _
theorem early (g) (p : Prog X (Nodes X) α)
    (k : α → B → Prog _ (Two (Nodes X) (Step.Reply (Acc := Acc) (N := N) B)) (Claims Acc S N Msg h n)) :
        let G := game e π lift join V W χ q₀ n
    fixed g (G.run (fun _ => left p >>= fun i => .ask (.inr .beacon) (k i)) ()) = (fixed g p).bind fun i => χ.bind fun b =>
      fixed g ((k i b).serve G.host (some b, none, 0) >>= fun u => G.last u.1 u.2) :=
  (congrArg (fun p => fixed g (p >>= _)) (free (e := e) (π := π) (lift := lift) (join := join) (q₀ := q₀)
    (s := (none, none, 0)) (by simp) p _)).trans
    ((congrArg (fixed g) (LawfulMonad.bind_assoc ..)).trans (fixed_bind ..))
theorem calls_rest {pre : B → Prog X (Nodes X) (Acc → N)} {post : B → _ → Prog X (Nodes X) β} {a c} (h₁ : ∀ b, Law.Calls All (pre b) a)
    (h₂ : ∀ b r, Law.Calls All (post b r) c) :
        Law.Calls Sum.isLeft (Prog.ask (.inr .beacon) fun b => rest' (B := B) (pre b) (post b)) (a + c) :=
  ⟨Nat.zero_le _, fun b => calls_seq (Audit.calls_left (h₁ b)) fun r => ⟨Nat.zero_le _, fun _ => Audit.calls_left (h₂ b r)⟩⟩
end
theorem shown {V : Check X Node Acc B S N Msg h} {g : X → Node} {pk} {l : Fin n → Input h Msg × S × List N}
    {y : Fin n → Node} {W : List _ → Prop}
    (h : ∀ i, fixed g (V pk (l i).1 (l i).2) = .pure (some (y i))) (w : W (.ofFn fun i => ((l i).1, y i))) :
    fixed g (Bias.Holds W <$> Bias.accepted ⟨_, _, Node, _, V⟩ (fun _ => some pk) l) = .pure True := by
  rw [Bias.accepted, fixed_map, fixed_map, Witness.each_fixed (v := fun i => some ((l i).1, y i)) fun i => by
    simp only [Option.elim, fixed_map, h, PMF.pure_map, Option.map_some], PMF.pure_map, PMF.pure_map]
  exact congrArg PMF.pure (eq_true ⟨_, w, fun z hz => by simpa using hz⟩)
theorem plain_th (s a x) : Law.Plain All (th e π s a x) 1 := ⟨rfl, Nat.one_pos, fun _ => trivial⟩
theorem honest : Honest := fun X Acc B S In N Msg h e π lift join χ a x n i => Witness.rom_sure fun g => by
  refine (congrArg χ.bind (funext fun b => ?_)).trans (PMF.bind_const ..)
  let T t y := π (g (e (.inl ((a, b), t, y))))
  have H t y : (Sim.fixed g).rel (th e π (a, b) t y) (T t y) := rfl
  refine wins g b (r := fun _ => root (M := Id) T join h (lift ∘ x))
      (l := fun j => (i j, x (i j).1, path (M := Id) T join h (lift ∘ x) (i j).1))
    ?_ ((Sim.fixed g).map _ (sim_root _ H ..)) ((Sim.fixed g).map _ (Witness.each_fixed fun j => (Sim.fixed g).map _ (sim_path _ H ..)))
    (shown (y := fun j => g (e (.inr (_, i j, x (i j).1)))) (fun j => (fixed_verify ..).trans
      (congrArg _ (if_pos ⟨path_length .., implied_path T join h (lift ∘ x) _⟩))) (by simp [List.map_ofFn, Function.comp_def]))
  rw [← bind_pure_comp]
  exact (Cost.plain ..).mono ((Cost.plain ..).bind_pure ((Cost.plain ..).node (par := par (th e π (a, b)) join h) (a := 1) (b := 1)
    (leaf := leaf (th e π (a, b)) h (lift ∘ x)) (fun _ _ _ _ => plain_th ..) (fun _ => plain_th ..) h 0)) (by rw [pow_succ]; omega)
theorem plain_leaves (b) : Law.Plain All (leaves b) 1024 :=
  (Cost.plain ..).mono (cost_each (Cost.plain ..) (f := fun a : Fin 1024 => th (.refl P) id (a, b) (addr 0 0 0) (.inl 0)) (a := 1)
    fun _ => plain_th ..) (by norm_num)
theorem fixed_leaves (g b) : fixed g (leaves b) = .pure fun a => g (.inl ((a, b), addr 0 0 0, .inl 0)) := Witness.each_fixed fun _ => rfl
attribute [irreducible] leaves
theorem rare {_ : DecidableEq (Input 0 Unit)} (pk) : ¬ zero pk [] ∧ pr (unif (Input 0 Unit → Node)) (Bias.Meets (zero pk)) ≤ 1 / 256 := by
  refine ⟨nofun, ?_⟩
  rw [← pr_zero]
  refine le_of_le_of_eq (Bias.pr_mono _ ?_) (pr_point (0, ()) _)
  rintro f ⟨_, ⟨y, a, rfl⟩, k⟩
  exact (congrFun (k _ List.mem_cons_self) 0).trans a
theorem beats {V : C} {A} (c : Law.Calls Sum.isLeft (A ()) 1025) (w : 3 / 4 ≤ shows (.refl P) id .inl .inr V zero (unif Node) 1 1 A) :
    ¬ Fair (.refl P) id .inl .inr V := fun f => by
  have s : Spread (unif Node) (1 / 2 ^ 256) := spread_unif _ (by rw [card_str]; norm_num)
  have := f zero (unif Node) 1 1 1025 (1 / 256) (1 / 2 ^ 256) A (by positivity) rare s (by rw [PMF.map_id]; exact s) c
  exact absurd (w.trans this) (by norm_num)
theorem tries_ge : 3 / 4 ≤ shows (.refl P) id .inl .inr real zero (unif Node) 1024 1 tries := by
  refine le_of_le_of_eq ?_ (first _).symm
  refine le_pr_bind fun b => staged (pt := fun a : Fin 1024 => (.inl ((a, b), addr 0 0 0, .inl 0) : P))
    (fun _ _ t => congrArg (·.1.1) (Sum.inl.inj t)) fun ω F yes no => ?_
  let pt (a : Fin 1024) : P := .inr (((a, b), ω a), (0, ()), 0)
  refine Witness.often.trans (random_ge (pt := pt) (fun _ _ t => congrArg (·.1.1.1) (Sum.inr.inj t))
    fun g t => ⟨True, ?_, trivial⟩)
  let g' x := (F x).getD (g x)
  have k a : g' (.inl ((a, b), addr 0 0 0, .inl 0)) = ω a := congrArg (Option.getD · _) (yes a)
  have o : g' ∘ pt = g ∘ pt := funext fun i => congrArg (Option.getD · _) (no _ fun ⟨_, u⟩ => by cases u)
  rw [fixed_reads]
  refine wins (V := real) (W := zero) (n := 1) g' b (r := ω) (a := pick (g' ∘ pt)) (l := fun _ => ((0, ()), 0, []))
    (plain_leaves b) ((fixed_leaves ..).trans (congrArg PMF.pure (funext k)))
    (by rw [fixed_map, fixed_grind, PMF.pure_map]) (shown (y := fun _ => g' (pt (pick (g' ∘ pt))))
      (fun _ => (fixed_verify ..).trans (congrArg _ (if_pos ⟨rfl, k _⟩))) ⟨_, ?_, rfl⟩)
  rw [← o] at t; exact pick_spec t
theorem unchecked_loses : ¬ Fair (.refl P) id .inl .inr unchecked := by
  let pt (b : Node) (i : Fin 1024) : P := .inr (((0, b), 0), (0, ()), secrets i)
  refine beats (A := fun _ => .ask (.inr .beacon) fun b => rest' (pure 0) fun _ =>
    (fun i => (0, fun _ => ((0, ()), secrets i, []))) <$> grind (pt b))
    (calls_rest (a := 1) (c := 1024) (fun _ => trivial) fun _ _ => (calls_grind ..).map.law) ?_
  rw [first]
  exact le_pr_bind fun b => Witness.often.trans (random_ge (pt := pt b) (fun _ _ t => secrets.injective (congrArg (·.2.2) (Sum.inr.inj t)))
    fun g t => ⟨True, wins (V := unchecked) (W := zero) (n := 1) g b trivial rfl (by rw [fixed_map, fixed_grind, PMF.pure_map])
      (shown (fun _ => rfl) ⟨_, pick_spec t, rfl⟩), trivial⟩)
theorem keyless_loses : ¬ Fair (.refl P) id .inl .inr keyless := by
  let pt (i : Fin 1024) : P := .inr (((0, 0), 0), (0, ()), secrets i)
  refine beats (A := fun _ => left (grind pt) >>= fun i => .ask (.inr .beacon) fun b =>
    rest' ((fun r _ => r) <$> th (.refl P) id (0, b) (addr 0 0 0) (.inl (secrets i))) fun _ => pure (0, fun _ => ((0, ()), secrets i, [])))
    (calls_seq (a := 1024) (b := 1) (Audit.calls_left (calls_grind ..).law) fun _ =>
      calls_rest (a := 1) (c := 0) (fun _ => Law.calls_map.2 (plain_th ..).calls) fun _ _ => trivial) ?_
  rw [shows, Bias.env_pr]
  refine Witness.often.trans (random_ge (pt := pt) (fun _ _ t => secrets.injective (congrArg (·.2.2) (Sum.inr.inj t)))
    fun g t => ⟨True, ?_, trivial⟩)
  rw [early, fixed_grind, PMF.pure_bind]
  refine (congrArg (unif Node).bind (funext fun b => ?_)).trans (PMF.bind_const ..)
  refine wins (V := keyless) (W := zero) (n := 1) g b (show Law.Plain All (Prog.ask _ _) 1 from
      ⟨rfl, Nat.one_pos, fun _ => trivial⟩) rfl rfl
    (shown (y := fun _ => g (pt (pick (g ∘ pt)))) (fun _ => ?_) ⟨_, pick_spec t, rfl⟩)
  rw [keyless, fixed_bind, show fixed g _ = _ from sim_accepts (Sim.fixed g) (T := th (.refl P) id (0, b))
    (T' := fun a x => g (.inl ((0, b), a, x))) (fun _ _ => rfl) .., PMF.pure_bind]
  erw [if_pos ((accepts_iff ..).2 ⟨rfl, rfl⟩)]; rfl
theorem loses : Loses := ⟨rare, calls_rest (a := 1024) (c := 1024) (fun b => (plain_leaves b).calls) fun _ _ => (calls_grind ..).map.law,
  tries_ge, unchecked_loses, keyless_loses⟩
theorem small : Small := by norm_num [Small]
end Vrf.Hash.Audit.Timed
