import Vrf.Vole.CipherSound.Proof.Keys
import Vrf.Select.Statement.Expand
import Vrf.Vole.Proof.CipherBoth
/-! # The chain of digests: salt, eight lanes, three messages -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Qrom Select Gadget Fintype Equiv
variable {X : Type} {RX : X → Type} (P : Params)

def ctr₁ (x : Fin 4 × P.R.Col) : Blk := num (x.1 * (128 + P.tl + P.dm + 4 + P.nq) + col P x.2)
def ctr₂ (k : Fin P.nh) : Blk := num k
variable {P}
def mat (b : Fin 4 × P.R.Col → Blk) : P.R.Mat := fun r k => P.toK (b (r, k))
abbrev bothOf (a : Blk → Perm Blk) (x : Blk × Bool × Blk) : Blk := Core.both (a x.1) x.2
/-- The lucky strings for the matrix, in a context of constraints, keys and a first message. -/
def lines (a : Blk → Perm Blk) (n : ℝ) (x : Set.range P.quad × (Addr P → Blk) × P.S.First) (_ : Dg) : Set (Fin 4 × P.R.Col → Blk) :=
  {b | (pts (bothOf a) x.2.1 x.2.2).ncard ≤ n ∧ ∃ s, P.quad s = x.1 ∧ P.R.LuckyLine s () (pts (bothOf a) x.2.1 x.2.2) (mat b)}
def dots (v : Fin P.nh → P.G.K) (_ : Dg) : Set (Fin P.nh → Blk) := {b | v ≠ 0 ∧ ∑ k, P.toK (b k) * v k = 0}
variable (P) in
/-- The bound of Vrf.Select.expansion holds for the cipher c. -/
def GoodB (a : Blk → Perm Blk) (n : ℝ) (c : Dg → Perm Blk) : Prop :=
  ¬ Crowded (lines (P := P) a n) (err P n) (counterMode (ctr₁ P) c) ∧ ¬ Crowded (dots (P := P)) (err P n) (counterMode (ctr₂ P) c)

variable (P) in
/-- The inputs of a transcript. -/
structure Ctx where
  (name : P.St) (σ : Dg) (f : P.S.First) (d : Fin 8 → Dg) (y : P.Y) (h₁ : Dg) (α β : Fin 4 → P.G.K) (h₂ : Dg)
  (A : Fin P.dm → P.G.K) (a₀ : P.G.K)
namespace Ctx
variable (x : Ctx P) (a : Blk → Perm Blk) (n : ℝ) (c : Dg → Perm Blk) (s : P.St) (U : List Dg)
def point (j : ℕ) : Pt P := if j = 0 then .salt x.name else if j ≤ 8 then .lane (P.lane x.f.1 (Fin.ofNat 8 (j - 1))) else
  if j = 9 then .first x.σ x.d x.y x.f.2.1 x.f.2.2 else if j = 10 then .second x.h₁ x.α x.β else .third x.h₂ x.A x.a₀
def all : Set (Point P.S) := pts (bothOf a) (fun u => c x.σ (num (addrB u))) x.f
def passed : Set (Point P.S) := P.R.passLine s () (x.all a c) (mat (counterMode (ctr₁ P) c x.h₁)) x.α x.β
def L₁ (v : Dg) : Prop := (x.all a c).ncard ≤ n ∧ P.R.LuckyLine s () (x.all a c) (mat (counterMode (ctr₁ P) c v))
def L₂ (v : Dg) : Prop := P.R.LuckyChi s () (x.passed a c s) [((), ())] fun k => P.toK (counterMode (ctr₂ P) c v k)
/-- The keys of AES-256 before the last digest. With b there is no third hash. -/
def keysB : Bool → List Dg | true => x.σ :: x.h₁ :: U | false => x.σ :: x.h₁ :: x.h₂ :: U
def L₃ (b : Bool) (v : Dg) : Prop := v ∈ x.keysB U b
def L₄ : Bool → P.G.Chal → Prop
  | true => LuckyLast (x.passed a c s) 0 0 0
  | false => LuckyLast (x.passed a c s) (P.R.batch s () [((), ())] fun k => P.toK (counterMode (ctr₂ P) c x.h₂ k)) x.A x.a₀
end Ctx

abbrev Z₂ (P : Params) (X : Type) := (Pt P ⊕ X) ⊕ Dg × Ctr
/-- The keys of AES-256 in a list of calls. -/
def used (l : List (Z P ⊕ X)) : List Dg := l.filterMap fun | .inl (.inr (.inr x)) => some x.1 | _ => none
def cellB : Z₂ P X → Z₂ P X | .inl (.inl (.delta h i)) => .inr (h, i) | z => z
/-- The place of the last digest. -/
def top : Bool → ℕ | true => 10 | false => 11
variable (b : Bool)
def stage : Z₂ P X → ℕ
  | .inl (.inl (.first ..)) => 9 | .inl (.inl (.second ..)) => 10 | .inl (.inl (.third ..)) => 11 | .inr _ => top b + 1 | _ => 0
def pick (m : Fin 12 → Z₂ P X) (k : Z₂ P X) (j : ℕ) : Z₂ P X := if h : j < stage b k ∧ j < 12 then m ⟨j, h.2⟩ else k
def linkAt : Z₂ P X → ℕ → Prop
  | .inl (.inl (.salt _)), i => i = 0 | .inl (.inl (.lane _)), i => 1 ≤ i ∧ i ≤ 8
  | .inl (.inl (.first ..)), i => i = 9 | .inl (.inl (.second ..)), i => i = 10 | .inl (.inl (.third ..)), i => i = 11
  | _, _ => False
def head : (z : Z₂ P X) → V₂ RX P z → Dg
  | .inl (.inl (.salt _)), v | .inl (.inl (.lane _)), v | .inl (.inl (.first ..)), v | .inl (.inl (.second ..)), v
  | .inl (.inl (.third ..)), v => v
  | _, _ => 0
def input (i : ℕ) : Z₂ P X → Dg
  | .inl (.inl (.first σ d ..)) => if i = 0 then σ else d (Fin.ofNat 8 (i - 1))
  | .inl (.inl (.second h ..)) | .inl (.inl (.third h ..)) | .inr (h, _) => h
  | _ => 0
variable (A : Split P RX) (e : Blk ≃ Ctr × RestB) (a : Blk → Perm Blk) (π : Dg → Perm (Ctr × RestB)) (n : ℝ)
/-- The tables of the proof, its cipher, and the run of resolve. -/
def up (g : Table (V₂ RX P)) : Table (V₀ RX P) := fun c => val g (rt e a π c)
def aes (g : Table (V₂ RX P)) : Dg → Perm Blk := cph e π fun u => g (.inr u)
def res (g : Table (V₂ RX P)) (x : Ctx P) := val (up e a π g) (logged (A.resolve (A.join x.name x.y)))
def Luck (g : Table (V₂ RX P)) (x : Ctx P) (k : Z₂ P X) : Prop :=
  let c := aes e π g; let r := res A e a π g x
  match k with
  | .inl (.inl (.first ..)) => GoodB P a n c ∧ x.L₁ a n c r.1 (head k (g k))
  | .inl (.inl (.second ..)) => if b then x.L₃ (used r.2) b (head k (g k)) else GoodB P a n c ∧ x.L₂ a c r.1 (head k (g k))
  | .inl (.inl (.third ..)) => b = false ∧ x.L₃ (used r.2) b (head k (g k))
  | .inr (h, i) => ¬ x.L₃ (used r.2) b h ∧ low (c h (num i)) < P.thr ∧ x.L₄ a c r.1 b (g (.inl (.inl (.delta h i))))
  | _ => False
def Matches (x : Ctx P) (m : Fin 12 → Z₂ P X) (k : Z₂ P X) : Prop :=
  ∀ j ≤ stage b k, j ≤ top b → pick b m k j = .inl (.inl (x.point j))
def links : Select.Chain (V₂ RX P) (Z₂ P X) fun _ : Fin 12 => Dg where
  cell := cellB
  uses k i := i.val < stage b k
  kind z i := linkAt z i
  digest _ := head
  want i m k := input i (pick b m k (if i.val ≤ 8 then 9 else i + 1))
  lucky g m k := ∃ x, Matches b x m k ∧ Luck b A e a π n g x k
def counted : Z₂ P X → Bool | .inl (.inr _) => false | _ => true

theorem cell_eq {z k : Z₂ P X} (h : cellB z = k) : z = k ∨ ∃ u i, z = .inl (.inl (.delta u i)) ∧ k = .inr (u, i) := by
  unfold cellB at h; split at h
  · exact .inr ⟨_, _, rfl, h.symm⟩
  · exact .inl h
instance (k : Z₂ P X) : Fintype ((links b A e a π n).Cell k) :=
  have : Finite ((links b A e a π n).Cell k) := (Set.toFinite (insert k (Set.range fun x : Dg × Ctr =>
    (.inl (.inl (.delta x.1 x.2)) : Z₂ P X)))).subset (t := {z | cellB z = k}) fun _ h =>
      (cell_eq h).imp id fun ⟨u, i, e, _⟩ => ⟨(u, i), e.symm⟩
  .ofFinite _
instance (z : Z₂ P X) [∀ x, Fintype (RX x)] : Fintype (V₂ RX P z) := by rcases z with (z | z) | z <;> infer_instance
variable {b}
theorem pick_congr {m m' : Fin 12 → Z₂ P X} {k j} (h : ∀ l : Fin 12, l.val < stage b k → l.val = j → m l = m' l) :
    pick b m k j = pick b m' k j := by
  unfold pick; split_ifs with u
  · exact h _ u.1 rfl
  · rfl
theorem stage_point (x : Ctx P) (j) : stage (X := X) b (cellB (.inl (.inl (x.point j)))) ≤ j := by
  unfold Ctx.point; split_ifs <;> simp [cellB, stage] <;> omega
theorem top_le : 10 ≤ top b ∧ top b ≤ 11 := by cases b <;> simp [top]
variable {A e a π n}
/-- Two contexts with the same points have the same luck. -/
theorem Luck.congr (lane : Function.Injective P.lane) {g x x' k} (h : ∀ j ≤ stage b k, j ≤ top b → x.point j = x'.point j)
    (l : Luck b A e a π n g x k) : Luck b A e a π n g x' k := by
  have t := top_le (b := b)
  have base (h9 : 9 ≤ stage b k) : x.name = x'.name ∧ x.y = x'.y ∧ x.σ = x'.σ ∧ x.f = x'.f := by
    have h0 := h 0 (by omega) (by omega)
    have h1 := h 9 h9 (by omega)
    simp only [Ctx.point, if_true, Pt.salt.injEq] at h0
    simp only [Ctx.point, Nat.reduceEqDiff, Nat.reduceLeDiff, if_true, if_false, Pt.first.injEq] at h1
    refine ⟨h0, h1.2.2.1, h1.1, Prod.ext (lane (funext fun r => ?_)) (Prod.ext h1.2.2.2.1 h1.2.2.2.2)⟩
    have := h (r + 1) (by omega) (by omega)
    simpa [Ctx.point, show r.val + 1 ≤ 8 by omega] using this
  have two (h9 : 10 ≤ stage b k) : x.h₁ = x'.h₁ ∧ x.α = x'.α ∧ x.β = x'.β := by simpa [Ctx.point] using h 10 h9 (by omega)
  have three (e : b = false) (h9 : 11 ≤ stage b k) : x.h₂ = x'.h₂ ∧ x.A = x'.A ∧ x.a₀ = x'.a₀ := by
    simpa [Ctx.point] using h 11 h9 (by rw [e]; rfl)
  cases x; cases x'
  rcases k with (z | z) | ⟨u, i⟩
  · cases z <;> try exact l
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := base le_rfl; exact l
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := base (by simp [stage]); obtain ⟨rfl, rfl, rfl⟩ := two le_rfl
      cases b <;> exact l
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := base (by simp [stage]); obtain ⟨rfl, rfl, rfl⟩ := two (by simp [stage])
      obtain ⟨rfl, rfl, rfl⟩ := three l.1 le_rfl; exact l
  · exact l
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := base (by simp [stage]; omega); obtain ⟨rfl, rfl, rfl⟩ := two (by simp [stage]; omega)
    cases b
    · obtain ⟨rfl, rfl, rfl⟩ := three rfl (by simp [stage, top]); exact l
    · exact l
/-- All of Chain.Ok, from the shares for one context. -/
theorem links_ok [∀ x, Fintype (RX x)] (lane : Function.Injective P.lane) (ρ) {ε : ℝ}
    (rare : ∀ g x k, mean (tables fun z : (links b A e a π n).Cell k => lawF (H := Dg) (I := Ctr) (R := RestB) (law₁ P ρ) z.1)
      (fun w => ind (Luck b A e a π n ((links b A e a π n).put g k w) x k)) ≤ .ofReal ε) :
    (links b A e a π n).Ok (lawF (law₁ P ρ)) counted ε where
  counts z i h := by
    rcases z with (z | z) | z
    · cases z <;> first | exact h.elim | exact ⟨rfl, PMF.map_id _, fun _ u => (cell_eq u).elim id fun ⟨_, _, _, e⟩ => nomatch e⟩
    all_goals exact h.elim
  later i m m' k h := congrArg (input i) (pick_congr (j := if i.val ≤ 8 then 9 else i + 1) fun l u v =>
    h l u (by change i.val < l.val; split_ifs at v <;> omega))
  used g m m' k h := fun ⟨x, u, l⟩ => ⟨x, fun j b' c => (pick_congr fun l u _ => (h l u).symm).trans (u j b' c), l⟩
  last g m k := fun ⟨x, u, l⟩ => ⟨by rcases k with (z | z) | z <;> first | rfl | exact l.elim, fun i hi e => by
    have top : stage b k ≤ top b + 1 := by
      have := top_le (b := b)
      unfold stage; split <;> first | omega | (rw [l.1]; rfl)
    have := u i hi.le (Nat.le_of_lt_succ (lt_of_lt_of_le hi top))
    rw [pick, dif_pos ⟨hi, i.2⟩] at this
    have t := stage_point (X := X) (b := b) x i
    rw [← this, show cellB (m i) = k from e] at t
    exact absurd hi (not_lt.2 t)⟩
  rare g m k := by
    by_cases h : ∃ x, Matches b x m k
    · obtain ⟨x, hx⟩ := h
      exact (mean_mono _ fun w _ => ind_mono fun ⟨x', u, l⟩ => l.congr lane fun j b' c =>
        Sum.inl_injective (Sum.inl_injective ((u j b' c).symm.trans (hx j b' c)))).trans (rare g x k)
    · exact (mean_le _ fun w _ => (ind_neg fun ⟨x, u, _⟩ => h ⟨x, u⟩).le).trans zero_le
end Vrf.Vole.Cipher
