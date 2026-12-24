import RowLevels.InnerLevelCertificate
import RowLevels.TopLevelChecks
/-! An entry of the seal's list (J, P, lg D, levels of sixteen words), what it must meet, and the checker. -/
namespace Seal
open BlockRowFolds
/-- w rows of k = 2^lm H, n = nco 2^lk columns, t points. Inner: np samples, t3 = τ', gg = D, j. Last: np = p samples,
gg ground bits at γ, j the listed r (not read: the hints have their own). -/
structure Lv where
  (w nco t gq gf np t3 z lk lm H gz gg a A j : ℕ)
structure AdI where
  (j₁ e1 e2 u : ℕ)
structure AdL where
  r : ℕ
  (e₁ e₂ : ℕ × ℕ)
  (m₀ m₁ J₁ J₂ : ℕ)
namespace Lv
variable (v : Lv)
def k : ℕ := 2 ^ v.lm * v.H
def n : ℕ := v.nco * 2 ^ v.lk
/-- ⌈lg w⌉ -/
def R : ℕ := (v.w - 1).log2 + 1
def inner (d : AdI) : LRow :=
  ⟨133, v.lm, v.H, v.lm + ((v.H - 1).log2 + 1), v.n, v.t, v.A, v.a, v.j, v.gg, d.j₁, v.t3, v.gq, v.gf, v.gz, d.e1, d.e2, d.u⟩
def last (d : AdL) : TRow := ⟨133, v.lm, v.H, v.w, v.np, v.t, v.gq, v.gz, ⟨v.n, v.k - 1, 32, 1, v.A, 4, 3, 4, d.r,
  .one v.np v.w (2 ^ 128 - 2 ^ 65), .independent v.n v.t, (1, 123), (63, 129), (1, 133 - v.gq), d.e₁, d.e₂, d.m₀, d.m₁, d.J₁, d.J₂⟩⟩
end Lv
structure Ent where
  (J P g : ℕ)
  ins : List (Lv × AdI)
  top : Lv
  adv : AdL
/-- The lowest of the levels l below top. -/
def low (l : List (Lv × AdI)) (top : Lv) : Lv := (l.head?.map (·.1)).getD top
/-- Inner levels fold four times on seven samples, and the N_1 cells they hand on fit the w rows above. -/
def Chain (top : Lv) : List (Lv × AdI) → Prop
  | [] => True
  | v :: l => (v.1.R = 4 ∧ v.1.w ≤ 16 ∧ v.1.np = 7 ∧ v.1.k + 4 * 2 ^ v.1.lm + 8 ≤ 4 * ((low l top).w * (low l top).k)) ∧ Chain top l
instance (top : Lv) : ∀ l, Decidable (Chain top l)
  | [] => isTrue trivial
  | _ :: l => @instDecidableAnd _ _ _ (instDecidableChain top l)
namespace Ent
variable (x : Ent)
def lv0 : Lv := low x.ins x.top
def Shape : Prop := (16 ∣ x.J ∧ 128 < x.J ∧ x.J ≤ 2 ^ 21) ∧
  (200 * x.P ≤ x.lv0.w * 2 ^ x.g ∧ x.lv0.w * 2 ^ x.g < 200 * x.P + 2 ^ x.g ∧ x.g ≤ x.lv0.lm ∧ x.J / 16 * 2 ^ x.g ≤ x.P * x.lv0.k) ∧
  (x.top.gf = 10 ∧ x.top.gg = 10 ∧ x.top.w ≤ 2 ^ x.top.R ∧ 2 ≤ x.top.k ∧ x.top.k < x.top.n) ∧ Chain x.top x.ins
instance : Decidable x.Shape := by unfold Shape; infer_instance
structure Holds : Prop where
  shape : x.Shape
  inner : ∀ v ∈ x.ins, (v.1.inner v.2).Holds
  last : (x.top.last x.adv).Holds
noncomputable def check : Bool :=
  decide x.Shape && x.ins.all (fun v => decide (BlockRowProofs.chk (v.1.inner v.2) v.2.u)) && BlockRowProofs.tcheck (x.top.last x.adv)
theorem sound {x : Ent} (h : x.check) : x.Holds := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1, fun v hv => BlockRowProofs.chk_sound (h.1.2 v hv), BlockRowProofs.tsound h.2⟩
end Ent
end Seal
