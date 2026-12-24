import Vrf.Qrom.Statement.KeyedSearch
import Vrf.Qrom.Statement.Modes
/-! # Pins for keyed calls, their root form and the modes -/
noncomputable section
namespace Vrf.Qrom.Keyed.Pins
open Classical Common Quantum Vrf.Core Function
variable {K Sec T : Type} {M : K → Type} {U : T → Type}

/-! ## Keyed calls -/
/-- The side world's oracles may be superposed where `a` says so, and they are not counted. -/
def Marks : Prop := ∀ (K Sec T G : Type) (M : K → Type) (a : G → Bool) (x : Call M Sec T G),
  (x.oracle a ↔ ¬ x.batch ∧ ∀ y, x = .side y → a y) ∧ (x.counted ↔ ¬ x.batch ∧ ∀ y, x ≠ .side y) ∧ (x.batch ↔ ∃ n c, x = .keyed n c)
/-- A turn that adds `f s` acts as the mask `f`, on the answer and on the loads. A call backwards inverts the family in both games. -/
def Turns : Prop := ∀ (K Sec T G : Type) (M : K → Type) (U : T → Type) (RG : G → Type) [Fintype K] [∀ k, Fintype (M k)]
  [∀ k, AddCommGroup (M k)] (ν : PMF Sec) (test : Option Sec → (x : T) → U x) k (z f : Sec → M k) P s l y,
  let c : Req M Sec := { key := k, z, lam := fun _ => 0, turn s := .addRight (f s) }
  Prod.fst <$> host (RG := RG) test true P s (.keyed 1 fun _ => c) l = .ret (fun _ => P k (z s) + f s) ∧
    loadOut ν [⟨c, y⟩] = loadOut ν [⟨{ key := k, z, lam := f }, y⟩] ∧ ∀ real, host (RG := RG) test real P s (.inv k (P k y)) l = .ret (y, l)

/-! ## The root form -/
/-- Tests that read no entry and are never muted. -/
def blind (look : Sec → T → Sigma M) (test : Option Sec → (x : T) → U x) : Probes M Sec U :=
  ⟨look, fun _ _ => False, fun o => test (o.map Prod.fst)⟩
/-- For such tests the game is that of keyed calls, `Spoilt` is the failure of its premise on tests, and `Search` gives the root form. -/
def Blind : Prop := ∀ (K Sec T G α : Type) (M : K → Type) (U : T → Type) (RG : G → Type) [Fintype K] [∀ k, Fintype (M k)]
  [∀ k, AddCommGroup (M k)] (ν : PMF Sec) look (test : Option Sec → (x : T) → U x) (E : Env G RG)
  (p : Prog (Call M Sec T G) (Call.Reply U RG) α) V (η : ℝ),
  (∀ real, (blind look test).chance ν E real p (V ·.1) = chance ν test E real p V) ∧
  (∀ P l, (blind look test).Spoilt ν η P l ↔ ∃ x, η < Core.mass ν {s | test (some s) x ≠ test none x}) ∧
  ∀ a (j q d h b Q : ℕ) (ε : ℝ), Tabled E a → 0 ≤ ε → (∀ x, Core.mass ν {s | test (some s) x ≠ test none x} ≤ η) →
    Counted (Call.oracle a) Call.counted j q d h p → Law.Calls Call.batch p b → let μ := max (2 * ε) η
    √(chance ν test E true p V) ≤ √(chance ν test E false p (fun r => V r ∨ Bad ν Q ε r.2.1 r.2.2) + μ * h + 2 * Q * ε) +
      2 * √(μ * (j * q) * d) + √(8 * ε * (j * q) * b)
abbrev Block : Unit → Type := fun _ => ZMod 16
/-- The test at `x` checks that `x` is the value `P(s)`. If `mutes` holds, a keyed call switches it off. -/
def check (mutes : Prop) : Probes Block (ZMod 16) fun _ : ZMod 16 => Prop :=
  ⟨fun s _ => ⟨(), s⟩, fun l _ => mutes ∧ l ≠ [], fun o x => ∃ s, o = some (s, ⟨(), x⟩)⟩
def value : Req Block (ZMod 16) := { key := (), z := id, lam := 0 }
/-- A test reads the entry of the family. After the call for the value, a check of the answer passes unless it is muted. -/
def Reads : Prop := ∀ mutes : Prop, (∀ P s x, (check mutes).at P [] (some s) x ↔ x = P () s) ∧
  let p : Prog (Call Block (ZMod 16) (ZMod 16) Empty) (Call.Reply (fun _ => Prop) fun _ => Unit) Prop :=
    .ask (.keyed 1 fun _ => value) fun y => .ask (.test (y 0)) .ret
  (check mutes).chance (unif _) .closed true p (·.1.1) = (if mutes then 0 else 1) ∧
      (check mutes).chance (unif _) .closed false p (·.1.1) = 0
/-- With no call the share is 1/16. A test that reads the input or the output of a logged call has the share 1, unless it is muted. -/
def Shares : Prop := ∀ (mutes : Prop) (η : ℝ) P y, ((check mutes).Spoilt (unif _) η P [] ↔ η < 1 / 16) ∧ (1 / 16 ≤ η → η < 1 →
  ∀ c ∈ [value, { key := (), z := 0, lam s := y - P () s }], (check mutes).Spoilt (unif _) η P [⟨c, y⟩] ↔ ¬ mutes)
/-- One classical test of a secret among 16 meets the root form exactly, at η = 1/16. -/
def Exact : Prop := let test (o : Option (ZMod 16)) (x : ZMod 16) : Prop := o = some x
  let p : Prog (Call Block (ZMod 16) (ZMod 16) Empty) (Call.Reply (fun _ => Prop) fun _ => Unit) Prop := .ask (.test 0) .ret
  (∀ x, Core.mass (unif _) {s | test (some s) x ≠ test none x} ≤ 1 / 16) ∧ Counted (Call.oracle all) Call.counted 0 0 0 1 p ∧
  Law.Calls Call.batch p 0 ∧ chance (unif _) test .closed true p (·.1) = 1 / 16 ∧
    chance (unif _) test .closed false p (fun r => r.1 ∨ Bad (unif _) 0 0 r.2.1 r.2.2) = 0

/-! ## The modes -/
open Modes
/-- Each call but a request is passed on as it is, keeps the list of requests, and may be superposed. -/
def Relays : Prop := ∀ (K Ky Hv Us T Z G : Type) (M : K → Type) (U : T → Type) (RG : G → Type) (F : Mode M Ky Hv) Q (home : Us → Z) l,
  let f := front (U := U) (RG := RG) F Q home
  (∀ k a, f (.fwd k a) l = .ask (.fwd k a) (fun r => .ret (r, l)) ∧ f (.inv k a) l = .ask (.inv k a) fun r => .ret (r, l)) ∧
  (∀ x, f (.test x) l = .ask (.test x) fun r => .ret (r, l)) ∧ (∀ x, f (.side x) l = .ask (.side x) fun r => .ret (r, l)) ∧
  ∀ x : Ask M Us T Z G, x.oracle ↔ ∀ n c, x ≠ .eval n c
/-- The inputs and masks of the two modes. -/
def Forms : Prop := ∀ (K Ky A : Type) (M : K → Type) [∀ k, AddCommGroup (M k)] [AddCommGroup Ky],
  (∀ k₀ (inn out : Ky →+ M k₀) hi ho u k, let F := ascon k₀ inn out hi ho; F.input u k = ⟨k₀, u + inn k⟩ ∧ F.lam u k = out k) ∧
  ∀ (e : A ↪ K) (j : ∀ a, Ky ≃+ M (e a)) a b k, (aes e j).input (a, b) k = ⟨e a, j a (k + b)⟩ ∧ (aes e j).lam (a, b) k = j a k
/-- The bounds on the two modes at `2^64` keys and evaluations, written out. -/
def Corollary : Prop := ∀ (K Ky A : Type) (M : K → Type) [Fintype K] [∀ k, Fintype (M k)] [∀ k, AddCommGroup (M k)] [Fintype Ky]
  [AddCommGroup Ky] [Fintype A] [Nonempty A], Fintype.card Ky = 2 ^ 128 → let N : ℝ := 2 ^ 128
  let wide (W : ℝ) := √(16 * W / N) + (W / N) ^ 3 + 1 / 2 ^ 60
  (∀ k₀ (inn out : Ky →+ M k₀) hi ho, Fintype.card (M k₀) = 2 ^ 320 → (ascon k₀ inn out hi ho).Secure (2 ^ 64) 3 (2 ^ 128) (4 / N) wide) ∧
  ∀ (e : A ↪ K) (j : ∀ a, Ky ≃+ M (e a)), (Fintype.card A = 2 ^ 192 → (aes e j).Secure (2 ^ 64) 3 (2 ^ 128) (4 / N) wide) ∧
    (Fintype.card A = 2 ^ 128 → ∀ μ : ℕ, 2 ≤ μ → (aes e j).Secure (2 ^ 64) (μ + 1) (2 ^ 128) (2 * μ / N) fun W =>
      √(8 * μ * W / N) + N * (W / N) ^ (μ + 1) + W / N + (W / N) ^ 2 + (3 * μ + 1) / 2 ^ 64)
/-- `Secure` bounds the gap of each quantum player at its work, here for one user. -/
def Means : Prop := ∀ (K Ky Hv T Z G α : Type) (M : K → Type) (U : T → Type) (RG : G → Type) [Fintype K] [∀ k, Fintype (M k)]
  [∀ k, AddCommGroup (M k)] [Fintype Ky] [Nonempty Ky] [Fintype Hv] [Nonempty Hv] [Inhabited Z] (F : Mode M Ky Hv) Q t S η bound
  (Sd : Type) [Fintype Sd] [Nonempty Sd] (pt : Sd ↪ Z) test ρ (A : Attacker Unit (Ask M Unit T Z G) (Ask.Reply Hv U RG) α) (q d h b : ℕ) V,
  F.Secure Q t S η bound → 1 ≤ Q → S ≤ Fintype.card Sd → (∀ x, Core.mass (unif _) {s | test (some s) x ≠ test none x} ≤ η) →
  A.Caps Ask.oracle 1 q d h → Law.Calls (!·.oracle) (A.shadow ()) b →
  let drawn real := (∑ w : Unit → Sd, Modes.chance F test ρ Q (pt ∘ w) real (A.shadow ()) V) / Fintype.card Sd
  |drawn true - drawn false| ≤ bound (work q (max d b) (h + Q + t))
/-- With distinct homes, the bound with densities holds for any users, tests and further oracles, and has no term for shared homes. -/
def Distinct : Prop := ∀ (K Ky Hv Us T Z G α : Type) (M : K → Type) (U : T → Type) (RG : G → Type) [Fintype K] [∀ k, Fintype (M k)]
  [∀ k, AddCommGroup (M k)] [Fintype Ky] [Nonempty Ky] [Fintype Hv] [Nonempty Hv] [Fintype Us] [Inhabited Z] (F : Mode M Ky Hv)
  (Q μ : ℕ) (γ : ℝ) (home : Us ↪ Z) test ρ (A : Attacker Unit (Ask M Us T Z G) (Ask.Reply Hv U RG) α) (q d h b : ℕ) V,
  let N : ℝ := Fintype.card Ky; let W := work q (max d b) (h + Q + (μ + 1 : ℕ))
  2 ≤ μ → 0 ≤ γ → F.Apart γ → (∀ x, Core.mass (unif _) {s | test (some s) x ≠ test none x} ≤ 2 * μ / N) →
  A.Caps Ask.oracle 1 q d h → Law.Calls (!·.oracle) (A.shadow ()) b →
  |Modes.chance F test ρ Q home true (A.shadow ()) V - Modes.chance F test ρ Q home false (A.shadow ()) V| ≤ √(8 * μ * W / N) +
    3 * Q * μ / N + Q ^ 2 * γ + W ^ (μ + 1) * Core.mass (unif _) (F.Crowd (μ + 1)) + W ^ 2 * Core.mass (unif _) F.Twin
/-- One mode with keys of 128 bits and blocks of 320 bits meets the premises on modes and is secure at `2^64` requests. -/
def Met : Prop := ∃ F : Mode (fun _ : Unit => ZMod (2 ^ 128) × ZMod (2 ^ 192)) (ZMod (2 ^ 128)) (ZMod (2 ^ 128) × ZMod (2 ^ 192)),
  F.Apart (1 / 2 ^ 192) ∧ F.Close (1 / 2 ^ 192) ∧ F.Secure (2 ^ 64) 3 (2 ^ 128) (4 / 2 ^ 128) page
def Claim : Prop := Marks ∧ Turns ∧ Blind ∧ Reads ∧ Shares ∧ Exact ∧ Relays ∧ Forms ∧ Corollary ∧ Means ∧ Distinct ∧ Met
end Vrf.Qrom.Keyed.Pins
