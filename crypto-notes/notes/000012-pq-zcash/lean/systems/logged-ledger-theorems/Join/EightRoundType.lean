import Join.EightRoundNode
import Join.IopHashLinear
/-! A type that runs the eight rounds: bad sets and the node condition with i° = 2 for the joint word. -/
open Finset Polynomial Classical AllButCoins
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car TapeTheorems.NodeRounds.Sys
section rbr
variable {C : Car} (law : ℕ → Law C.Chal) (ε : ℕ → ℝ) (Goal : C.T → List C.Step → C.Chal → Prop)
/-- With n rounds to go, Goal holds round by round. -/
def Lev : ℕ → C.T → List C.Step → C.Cl → C.Chal → Prop
  | 0 => fun τ l _ => Goal τ l
  | n+1 => fun τ l cl ρ => ∀ d lk m cl',
      (law (l.length + 1)).P (¬ Lev n (.next τ m) (⟨d, cl, lk, ρ⟩ :: l) cl' ·) ≤ ε (l.length + 1)
/-- The challenges that end this. -/
def lbad (n : ℕ) (τ : C.T) (l : List C.Step) (cl : C.Cl) (ρ : C.Chal) : Prop :=
  (law l.length).P (¬ Lev law ε Goal (n - l.length) τ l cl ·) ≤ ε l.length ∧ ¬ Lev law ε Goal (n - l.length) τ l cl ρ
variable {law ε Goal}
theorem lbad_small (ε0 : ∀ i, 0 ≤ ε i) (n τ l cl) : (law l.length).P (lbad law ε Goal n τ l cl) ≤ ε l.length := by
  by_cases h : (law l.length).P (¬ Lev law ε Goal (n - l.length) τ l cl ·) ≤ ε l.length
  exacts [(Law.P_mono _ fun _ a => a.2).trans h, (Law.P_mono _ fun _ a => h a.1).trans ((Law.P_false _).trans_le (ε0 _))]
theorem lev_end {n} {r : C.Rec} {b : C.Body} (h0 : (law 0).P (¬ Lev law ε Goal n (b.τ 0) [] (r.st 0).cl ·) ≤ ε 0)
    (nb : ∀ i ≤ n, ¬ lbad law ε Goal n (b.τ i) (r.past i) (r.st i).cl (r.st i).ρ) : Goal (b.τ n) (r.past n) (r.st n).ρ := by
  have len : ∀ i, (r.past i).length = i := fun i => by induction i <;> simp_all [Rec.past]
  have : ∀ i ≤ n, Lev law ε Goal (n - i) (b.τ i) (r.past i) (r.st i).cl (r.st i).ρ := fun i => by
    induction i with
    | zero => exact fun h => not_not.mp fun x => nb 0 h ⟨h0, x⟩
    | succ i ih =>
      intro h
      have a := ih (by omega)
      have c := nb _ h
      rw [show n - i = n - (i + 1) + 1 by omega] at a
      simp only [lbad, Lev, len] at a c
      exact not_not.mp fun x => c ⟨a _ _ _ _, x⟩
  simpa [Lev] using this n le_rfl
theorem lev_step {n τ l cl ρ} (i : ℕ) (hi : l.length + 1 = i)
    (h : ∀ d lk m cl', (law i).P (¬ Lev law ε Goal n (.next τ m) (⟨d, cl, lk, ρ⟩ :: l) cl' ·) ≤ ε i) :
    Lev law ε Goal (n + 1) τ l cl ρ := by subst hi; exact h
theorem lev_zero {τ l cl ρ} (h : Goal τ l ρ) : Lev law ε Goal 0 τ l cl ρ := h
attribute [irreducible] Lev
theorem carry {α β : Type} [Fintype α] {i i' : Fintype β} {μ : Law α} {c : α → β} (u : @Unif _ _ _ i μ c) {e ε : ℝ}
    {L : β → Prop} (h : @AllBut _ i' e L) (e0 : 0 ≤ e) (le : e ≤ ε) {P : α → Prop} (k : ∀ ρ, L (c ρ) → P ρ) : μ.P (¬ P ·) ≤ ε := by
  obtain rfl := Subsingleton.elim i i'
  exact (μ.P_mono fun ρ n => ⟨h, fun l => n (k ρ l)⟩).trans (u.small e0 le L)
end rbr

variable (C : Car) (F B K' : Type) [Field F] [Field B] [Field K'] [Algebra F B] [Algebra F C.K] [Algebra B K'] [Fintype K']
/-- A node type whose word has k1 + 1 rows and a block of k2 + 1 columns a slot. No ports. -/
structure Eight (k1 k2 : ℕ) where
  (J I I1 I2 A2 E σ Q : Type)
  [fJ : Fintype J] [f1 : Fintype I1] [f2 : Fintype I2] [n1 : Nonempty I1] [n2 : Nonempty I2] [fA : Fintype A2]
  [fI : Fintype I] [fE : Fintype E] [fσ : Fintype σ] [fQ : Fintype Q]
  N0 : TapeTheorems.NodeRounds.Sys F B C.K J I (Fin (k1 + 1)) A2 (Fin (k2 + 1)) E σ Q
  P : Pack F B I J (I1 × I2) N0.k N0.Dom
  [nQ : Nonempty P.Q']
  nf : ℕ
  z : Fin N0.cb → C.K
  Uf : Fin nf → E → Fin (k1 + 1) → A2 → Fin N0.k → C.K
  np : ℕ
  pi : Fin np ↪ A2
  fam : C.Hd → Fin N0.cb → Fin nf
  co : C.Hd → Fin N0.cb → Fin (k1 + 1) → A2 → I × J → C.K
  sl : C.Sl → Fin N0.cb
  ix : N0.Dom → ℕ
  col : C.Sym → I1 × I2 → B
  c1 : C.Chal → Fin (N0.r + 1) → (I1 → K') × (I2 → K')
  c2 : C.Chal → (σ → C.K) × (Fin (k1 + 1) → C.K) × (Fin N0.cb × Fin (k2 + 1) → C.K)
  cK : C.Chal → C.K
  c7 : C.Chal → N0.Th
  c8 : C.Chal → P.Ω
  mg : C.Msg → K'[X]
  /-- the polynomials of rounds 3 to 6, by round from 0: one a slot (J' at round 6, for any slot), and the shared one -/
  mP : Fin 4 → C.Msg → Option (Fin N0.cb) → C.K[X]
  mJ : C.Msg → C.K[X]
  mv : C.Msg → Fin N0.k → C.K
  m8 : C.Msg → B[X]
  ev : C.Cl → C.K
  Γ : C.Hd → C.Sl → List C.Rec → N0.Gam
attribute [instance] Eight.fJ Eight.f1 Eight.f2 Eight.n1 Eight.n2 Eight.fA Eight.fI Eight.fE Eight.fσ Eight.fQ Eight.nQ
namespace Eight
variable {C F B K'} {k1 k2 : ℕ} (Y : Eight C F B K' k1 k2)
abbrev N (hd : C.Hd) := {Y.N0 with co := Y.co hd, U := fun c => Y.Uf (Y.fam hd c)}
abbrev X (hd : C.Hd) : Wide (Y.N hd) Y.nf := ⟨Y.z, Y.fam hd, Y.Uf, Y.np, Y.pi⟩
def orc (f : ℕ → C.Sym) (i : Y.I1 × Y.I2) (p : Y.N0.Dom) : B := Y.col (f (Y.ix p)) i
/-- The verifier at slot c, with a native value that may read the steps. -/
def acc (hd : C.Hd) (f : ℕ → C.Sym) (c : Fin Y.N0.cb) (nv : C.K) : C.T → List C.Step → C.Chal → Prop
  | .next (.next (.next (.next (.next (.next (.next (.first _ _) m1) m2) m3) m4) m5) m6) m7, [e6, e5, e4, e3, e2, e1, e0] => fun ρ =>
    (Y.X hd).Accept Y.P c 0 nv (Y.orc f) (psi (Y.c1 e0.ρ)) (Y.mg m1) (Y.c2 e1.ρ) (Y.cK e2.ρ) (Y.cK e3.ρ) (Y.cK e4.ρ) (Y.cK e5.ρ)
      (Y.c7 e6.ρ) (Y.c8 ρ) ⟨Y.mP 0 m2 c, Y.mP 0 m2 none, Y.mP 1 m3 c, Y.mP 1 m3 none, Y.mP 2 m4 c, Y.mJ m5, Y.mP 3 m5 none,
        Y.ev e2.cl, Y.mv m6, Y.m8 m7⟩
  | _, _ => fun _ => False
/-- The correct native value, from the first seven steps. -/
noncomputable def nat (hd : C.Hd) (c : C.Sl) (R : List C.Rec) : List C.Step → C.K
  | [_, _, e4, e3, e2, e1, _] => (Y.X hd).nv (Y.sl c) (Y.Γ hd c R) (Y.c2 e1.ρ).1 (Y.cK e2.ρ) (Y.cK e3.ρ) (Y.cK e4.ρ)
  | _ => 0
noncomputable def pos (ρ : C.Chal) : Finset ℕ := univ.image fun q => Y.ix (Y.P.op (Y.c8 ρ) q)
theorem acc_local {hd f f' c nv τ l ρ} (h : ∀ p ∈ Y.pos ρ, f p = f' p) (a : Y.acc hd f c nv τ l ρ) : Y.acc hd f' c nv τ l ρ := by
  unfold acc at a ⊢
  split at a
  · refine {a with tail := {a.tail with c6 := fun q => ?_}}
    have := a.tail.c6 q
    simp only [NodeRounds.Sys.Fit, orc] at this ⊢
    rwa [h _ (mem_image_of_mem _ (mem_univ q))] at this
  · exact a.elim
/-- The rows fixed by (f, ρ_1, g). -/
noncomputable def rows (hd : C.Hd) (f : ℕ → C.Sym) (ρ : C.Chal) (m : C.Msg) : (Y.N hd).Rows :=
  Classical.epsilon (Y.P.Folds (Y.N hd) (Y.orc f) (psi (Y.c1 ρ)) (Y.mg m))
noncomputable def named (hd : C.Hd) (f : ℕ → C.Sym) : C.T → List C.Step → (Y.N hd).Rows
  | .next _ m1, [e0] => Y.rows hd f e0.ρ m1
  | _, _ => 0
def joint (hd : C.Hd) (W : (Y.N hd).Rows) (ρ : C.Chal) : C.K :=
  ∑ a, ∑ t : Fin Y.N0.cb × Fin (k2 + 1), (Y.c2 ρ).2.1 a * (Y.N hd).word W t.1 a t.2 * (Y.c2 ρ).2.2 t
def End (hd : C.Hd) (f : ℕ → C.Sym) (c : C.Sl) (R : List C.Rec) : C.T → List C.Step → Prop
  | .next (.next (.next (.next (.next (.next (.next (.first _ _) m1) _) _) _) _) _) _, [_, _, _, _, e2, e1, e0] =>
    (Y.N hd).Eqs (Y.rows hd f e0.ρ m1) (Y.sl c) (Y.Γ hd c R) 0 ∧
      Y.ev e2.cl = Y.joint hd (Y.rows hd f e0.ρ m1) e1.ρ
  | _, _ => True
def Goal (hd : C.Hd) (f : ℕ → C.Sym) (c : C.Sl) (R : List C.Rec) (τ : C.T) (l : List C.Step) (ρ : C.Chal) : Prop :=
  Y.acc hd f (Y.sl c) (Y.nat hd c R l) τ l ρ → Y.End hd f c R τ l
variable (law : ℕ → Law C.Chal) (ε : ℕ → ℝ)
def bad (hd : C.Hd) (f : ℕ → C.Sym) (cl : C.Cl) (c : C.Sl) (R : List C.Rec) (τ : C.T) (l : List C.Step) : C.Chal → Prop :=
  lbad law ε (Y.Goal hd f c R) 7 τ l cl
noncomputable def e1 : ℝ :=
  (2 / Fintype.card K') ^ (Y.N0.r + 1) * (#Y.N0.Dom).choose (Y.P.μ * Y.N0.k + 2 * Y.N0.r + 1) /
    (Y.N0.Θ - Y.N0.r).choose (Y.P.μ * Y.N0.k + Y.N0.r)
/-- Sizes, uniform coins, and the round errors. -/
structure OK : Prop where
  ok : Y.P.OK Y.N0 ∧ 1 ≤ Y.N0.r
  z : Function.Injective Y.z
  pk : ∀ c b, b ∉ Set.range Y.pi → Y.N0.pk c b = 0
  coins : Unif (law 0) Y.c1 ∧ Unif (law 1) Y.c2 ∧ (∀ i, 2 ≤ i → i ≤ 5 → Unif (law i) Y.cK) ∧ Unif (law 6) Y.c7 ∧ Unif (law 7) Y.c8
  eps : Y.e1 ≤ ε 0 ∧ (3 : ℕ) / Fintype.card C.K ≤ ε 1 ∧ Y.N0.e3 ≤ ε 2 ∧ Y.N0.e4 ≤ ε 3 ∧
    (2 * (Y.N0.m + Y.nf) - 2 : ℕ) / Fintype.card C.K ≤ ε 4 ∧ (max Y.N0.d 2 * (Y.N0.cb - 1) : ℕ) / Fintype.card C.K ≤ ε 5 ∧
    e7 Y.N0 ≤ ε 6 ∧ Y.P.e8 ≤ ε 7
  ε0 : ∀ i, 0 ≤ ε i
variable {Y law ε} (h : Y.OK law ε)
include h
theorem OK.wide (hd) : (Y.X hd).OK := ⟨{h.ok.1.ok with}, h.z, fun _ => rfl, h.pk⟩
theorem OK.pack (hd) : Y.P.OK (Y.N hd) := {h.ok.1 with ok := (h.wide hd).ok}
theorem small (hd f cl c R τ l) : (law l.length).P (Y.bad law ε hd f cl c R τ l) ≤ ε l.length := lbad_small h.ε0 _ _ _ _
theorem start (hd f c R q rt cl) : (law 0).P (¬ Lev law ε (Y.Goal hd f c R) 7 (.first q rt) [] cl ·) ≤ ε 0 := by
  obtain ⟨u1, u2, u3, u7, u8⟩ := h.coins
  obtain ⟨e1, e2, e3, e4, e5, e6, e7', e8⟩ := h.eps
  have w := h.wide hd
  have p := pinned (K' := K') (h.pack hd).long h.ok.2 (Y.orc f)
  refine carry u1 p (by positivity) e1 fun ρ1 pin => lev_step (n := 6) 1 rfl fun _ _ m1 _ => ?_
  have fo : Y.P.Folds (Y.N hd) (Y.orc f) (psi (Y.c1 ρ1)) (Y.mg m1) (Y.rows hd f ρ1 m1) :=
    Classical.epsilon_spec (Pack.folds (h.pack hd) pin (Y.mg m1))
  have s := Wide.sound w fo (Y.sl c) (Y.Γ hd c R) 0
  unfold Wide.Sound at s
  refine carry u2 s (by positivity) e2 fun r2 s => lev_step (n := 5) 2 rfl fun _ _ m2 cl2 => ?_
  replace s := s (Y.mP 0 m2 (Y.sl c)) (Y.mP 0 m2 none) (Y.ev cl2)
  refine carry (u3 2 (by omega) (by omega)) s (by unfold NodeRounds.Sys.e3; positivity) e3 fun ρ3 s => lev_step (n := 4) 3 rfl fun _ _ m3 _ => ?_
  replace s := s (Y.mP 1 m3 (Y.sl c)) (Y.mP 1 m3 none)
  refine carry (u3 3 (by omega) (by omega)) s (by unfold NodeRounds.Sys.e4; positivity) e4 fun ρ4 s => lev_step (n := 3) 4 rfl fun _ _ m4 _ => ?_
  replace s := s (Y.mP 2 m4 (Y.sl c))
  refine carry (u3 4 (by omega) (by omega)) s (by unfold Wide.e5; positivity) e5 fun ρ5 s => lev_step (n := 2) 5 rfl fun _ _ m5 _ => ?_
  replace s := s (Y.mJ m5) (Y.mP 3 m5 none)
  refine carry (u3 5 (by omega) (by omega)) s (by unfold Wide.e6; positivity) e6 fun ρ6 s => lev_step (n := 1) 6 rfl fun _ _ m6 _ => ?_
  replace s := s (Y.mv m6)
  refine carry u7 s (by unfold LoggedLedger.e7; positivity) e7' fun ρ7 s => lev_step (n := 0) 7 rfl fun _ _ m7 _ => ?_
  replace s := s (Y.m8 m7)
  refine carry u8 s h.ok.1.e0 e8 fun ρ8 s => lev_zero ?_
  simp only [Goal, Eight.acc, nat, End]
  exact s
/-- The node condition, down to the equations of slot c and the evaluation of the joint word. -/
theorem node {r : C.Rec} {b : C.Body} {f c R} (acc : Y.acc r.hd f (Y.sl c) (Y.nat r.hd c R (r.past 7)) (b.τ 7) (r.past 7) (r.st 7).ρ)
    (nb : ∀ i < 8, ¬ Y.bad law ε r.hd f (r.st i).cl c R (b.τ i) (r.past i) (r.st i).ρ) :
    let W := Y.named r.hd f (b.τ 1) (r.past 1)
    (Y.N r.hd).Eqs W (Y.sl c) (Y.Γ r.hd c R) 0 ∧ Y.ev (r.st 2).cl = Y.joint r.hd W (r.st 1).ρ := by
  have := lev_end (r := r) (b := b) (start h r.hd f c R b.y b.rt (r.st 0).cl) (fun i hi => nb i (by omega)) acc
  simpa only [Body.τ, Rec.past, End, named] using this
end Eight
end LoggedLedger
