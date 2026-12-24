import Vrf.Ring.Quantum.Proof.SoundCalls
import Vrf.Select.Main
/-! # One proof for both suites -/
noncomputable section
namespace Vrf.Ring.Setup
open Classical Common Qrom Select Vrf.Vole Vrf.Vole.Count Function Fintype Vrf.Ascon Vrf.Nizk.Digests
open scoped ENNReal
variable {S : Setup} {ℓ : S.Lanes} {X M A B : Type}
open Symmetric.Keys
open Quantum (Tabled)
variable {u : S.Outputs ℓ X M} {G α : Type} {RG : G → Type}

theorem marked_finite : {z : (S.Hash ℓ X M) ⊕ A | marked z}.Finite := by
  refine ((Set.finite_range fun x : S.z.Salt × (Σ i, Idx (S.G.n i)) × S.Seed => (.inl (Hash.leaf x.1 x.2.1.1 x.2.1.2 x.2.2) : (S.Hash ℓ X M) ⊕ A)).union
    (Set.finite_range fun x : S.z.Salt × Option (S.G.Leaves S.Com) × S.G.E × Vole.Bits (Wire S.c) =>
      (.inl (Hash.label x.1 x.2.1 x.2.2.1 x.2.2.2) : (S.Hash ℓ X M) ⊕ A))).subset fun z h => ?_
  simp only [Set.mem_ofPred_eq, marked] at h
  split at h
  exacts [.inl ⟨(_, ⟨_, _⟩, _), rfl⟩, .inr ⟨(_, _, _, _), rfl⟩, nomatch h]
variable (A) in
def markedList : List ((S.Hash ℓ X M) ⊕ A) := marked_finite.toFinset.toList
theorem mem_marked {z : (S.Hash ℓ X M) ⊕ A} : z ∈ markedList A ↔ marked z := by simp [markedList]

variable (u) in
/-- An ideal primitive and further random points, from which the hashes are computed. The chains are named in ι. -/
structure Suite where
  (U Z A B ι : Type) (V : Z → Type) (μ : PMF U) (t : U → Table V) [finB : Fintype B] [neB : Nonempty B] [finι : Fintype ι]
  (key : A → S.z.D) (Y : U → Way (B := B) u key) (run : (y : S.Hash ℓ X M) → Prog _ (Two V (Low A B u)) ((S.digests ℓ X M).Ans y))
  runs : ∀ w g y, val (tabs t id (w, g)) (run y) = (Y w).tab g y
  (st : ι → (S.Hash ℓ X M) ⊕ A → ℕ) (a b : ι) (staged : ∀ w, (Y w).Staged (st a) (st b)) (ε : ι → ℝ) (pos : ∀ i, 0 ≤ ε i)
  ok : ∀ i w e pts, (((Y w).links e pts (st i)).Ok (low u) (fun k => !marked k) (ε i))
attribute [instance] Suite.finB Suite.neB Suite.finι
namespace Suite
variable (Z : Suite u) (pts : Stm (Fin S.N → Block) X M Block → Block × Block)
abbrev Ans := Two Z.V (Low Z.A Z.B u)
def env : Env _ Z.Ans := Core.beside (Core.table Z.μ Z.t) (.random (low u))
def coin : PublicCoin Z.Ans (Stm (Fin S.N → Block) X M Block × Proof (S.whole X M).ops) (S.Trace X M) where
  verify x := (check ((x.1, pts x.1), x.2)).via Z.run
  untrue x := ¬ ∃ w, (S.outer X M).rel (x.1, pts x.1) w
  view g x := trace (fun y => val g (Z.run y)) ((x.1, pts x.1), x.2)
variable {Z} {a b : ℕ} (h : S.Sized) (c : Cost Z.run a b)
include h c
theorem coin_ok (o) : (Z.coin pts).Ok o (a * S.nv X M + b * 4) :=
  ⟨fun _ => (c.check _).1, fun _ => lawCalls_of_all (c.check _).2, fun _ _ _ v s =>
    trace_seen h.loose (opens_of ((val_via ..).symm.trans v)) (seen_via s)⟩
abbrev played (Z : Suite u) (pts) (p : Prog _ (Two Z.Ans RG) _) := Ring.played Z.μ Z.t (low u) (Z.coin pts) (markedList Z.A) p
/-- The chance of an opened commitment with a second seed. -/
def twins (Z : Suite u) (pts : Stm (Fin S.N → Block) X M Block → Block × Block) (E : Env G RG)
    (p : Prog _ (Two Z.Ans RG) (Stm (Fin S.N → Block) X M Block × Proof (S.whole X M).ops)) : ℝ≥0∞ :=
  mean Z.μ fun w => passes (low u) E (Z.played pts p w) fun y => ∃ v, y.1 = some v ∧ v.Twin ((Z.Y w).tab y.2)
theorem cheats_le {who : {Z G α : Type} → {V : Z → Type} → {RG : G → Type} → (G → Bool) → (Z → Bool) → Prog (Z ⊕ G) (Two V RG) α → Prop}
    {bound : (ε M : ℝ) → ℕ → ℝ} (H : OnChains True who bound) {E : Env G RG} {s} (tb : Tabled E s) {p} {b₀ : ℝ} (b0 : 0 ≤ b₀)
    (b1 : ∀ i, 0 ≤ bound (Z.ε i) (2 ^ 256) 13) (w : ∀ w, who s (fun k => !marked k) (Z.played pts p w)) (hard : Z.twins pts E p ≤ .ofReal b₀) :
    (Z.coin pts).cheatsIdeal Z.μ Z.t (low u) E p ≤ b₀ + ∑ i, bound (Z.ε i) (2 ^ 256) 13 := by
  obtain ⟨e⟩ : Nonempty (S.z.Salt ≃ S.z.D) := Fintype.card_eq.1 (h.salt.trans h.digest.symm)
  refine core Z.μ Z.t (low u) _ p (fun i w => (Z.Y w).links e pts (Z.st i)) H tb (coin_ok pts h c Qrom.all) (fun w g v => v.Twin ((Z.Y w).tab g))
    (fun w g r => let P := points ((Z.Y w).tab g) r.x.σ r.x.f
      (if r.x.Line pts P r.m then Z.a else Z.b, fun j => .inl (r.x.point ℓ j), (Z.Y w).pick pts P r))
    Z.pos (by positivity) b0 b1 (by rw [h.digest]; norm_num) (fun i w => ⟨Z.ok i w e pts, Way.apart _ _ _ _⟩) (fun w g g' r k => ?_)
    (fun _ => w) hard fun w g x _ acc no => ?_
  · have k' (z) (m : marked z) := k z (mem_marked.2 m)
    refine ⟨by rw [(Z.Y w).points_near k'], ?_⟩
    simp only [Trace.Twin, fun σ i j s => (Z.Y w).leaf g g' σ i j s (k' _ rfl)]
  · simp only [coin, val_via, funext (Z.runs w g)] at acc no ⊢
    have := Way.pick_hit h e (Z.staged w) (pts := pts) (y := ((x.1, pts x.1), x.2)) rfl acc no
    dsimp only at this
    rwa [← apply_ite Z.st] at this
theorem quantum {E : Env G RG} {s} (tb : Tabled E s) {p q d n} (pl : Select.Player s Qrom.all q d n p) {b₀ : ℝ} (b0 : 0 ≤ b₀)
    (hard : Z.twins pts E p ≤ .ofReal b₀) : (Z.coin pts).cheatsIdeal Z.μ Z.t (low u) E p ≤
      b₀ + ∑ i, chainBound (Core.work q d ((n + (a * S.nv X M + b * 4) : ℕ) + 1)) (Z.ε i) (2 ^ 256) 13 :=
  cheats_le pts h c (Select.digests q d _) tb b0 (fun _ => by have := work_nonneg q d ((n + (a * S.nv X M + b * 4) : ℕ) + 1); unfold chainBound; positivity)
    (played_player _ _ _ (coin_ok pts h c _) (fun _ m => by simp [mem_marked.1 m]) (player_mark (fun _ _ => rfl) pl)) hard
theorem classical (E : Env G RG) {p n} (pl : Law.Calls Sum.isLeft p n) {b₀ : ℝ} (b0 : 0 ≤ b₀)
    (hard : Z.twins pts E p ≤ .ofReal b₀) : let N : ℝ := n + (a * S.nv X M + b * 4) + 14
    (Z.coin pts).cheatsIdeal Z.μ Z.t (low u) E p ≤ b₀ + ∑ i, (N * Z.ε i + 3 * N ^ 2 / (2 * 2 ^ 256)) := by
  intro N
  refine (cheats_le pts h c (digestsClassical (n + (a * S.nv X M + b * 4)) True) (s := fun _ => false)
    ⟨{ Ω := Unit, μ := .dirac (), part := fun _ => E, still := fun _ _ _ => nofun, mean := fun _ _ _ => by simp }⟩ b0
    (fun i => by have := Z.pos i; simp only [if_true]; positivity)
    (played_calls _ _ _ (coin_ok pts h c _) (fun _ m => by simp [mem_marked.1 m]) ?_) hard).trans_eq ?_
  · clear hard
    induction p generalizing n with
    | ret => trivial
    | draw p k ih => exact fun b hb => ih b (pl b hb)
    | ask x k ih =>
      have : (Sum.elim (Sum.elim Qrom.all fun k => !marked k) (fun _ => false) x).toNat ≤ x.isLeft.toNat := by
        rcases x with x | x; exacts [Bool.toNat_le _, le_rfl]
      exact ⟨this.trans pl.1, fun v => lawCalls_mono (ih v (pl.2 v)) (Nat.sub_le_sub_left this _)⟩
  · simp only [if_true, N]; push_cast; congr 2; funext i; ring
end Suite

variable [Fintype X] (W₀ : Ideal.World) {Q : Type} {R : Q → Type} [∀ z, Fintype (R z)] [∀ z, Nonempty (R z)]
  (run : (y : S.Hash ℓ X M) → Prog Q R ((S.digests ℓ X M).Ans y))
abbrev via := (S.coded ℓ X M W₀).routed run (S.tag ℓ X M W₀)
variable {W₀ run} {Z : Suite u} {r : (z : Q) → Prog _ Z.Ans (R z)} {E₀ : Env Q R}
/-- The two hashed points at ω. -/
def ptsAt (ω : (hashed W₀ (Option X) Block).Ω) (s : Stm (Fin S.N → Block) X M Block) : Block × Block := ((S.coded ℓ X M W₀).inst s).val ω
theorem inst_plain (s) : NoDraw ((S.coded ℓ X M W₀).inst s).prog := fun _ _ => trivial
theorem verify_eq (x π) : (S.coded ℓ X M W₀).Γ.verify x π = check (x, π) :=
  congrArg (Prog.via (S.digests ℓ X M).run) (show (S.system X M).verify x π = (S.whole X M).ops.verify x π from if_pos trivial)
theorem lies_le (m : Made E₀ Z.env r) (e : ∀ y, Z.run y = (run y).via r) (E : Env G RG) (B) {b : ℝ} (b0 : 0 ≤ b)
    (h : ∀ ω, (Z.coin (ptsAt (ℓ := ℓ) ω)).cheatsIdeal Z.μ Z.t (low u) E
      ((fun x => (x.1, x.2.1)) <$> B.via ((via W₀ run).down r ω)) ≤ b) : (via W₀ run).lies E E₀ B ≤ b := by
  refine Scheme.routed_le (S := S.coded ℓ X M W₀) inst_plain m E B b0 fun ω => ?_
  refine le_trans (le_of_eq ?_) (h ω)
  simp only [verify_eq]
  unfold PublicCoin.cheatsIdeal Suite.coin
  rw [show Z.run = fun z => (run z).via r from funext e]
  rfl
end Vrf.Ring.Setup
