import Vrf.Vole.AesHide.Proof.Quantum.Desk
import Vrf.Vole.AesHide.Statement.Quantum
import Vrf.Vole.AesHide.Proof.Held
/-! # The games between the real prover and the simulator -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Gadget Shape Finset Function Moves
open scoped ENNReal
variable {P : Params} {α : Type}

instance (z : Pt P) : AddCommGroup z.Ans := by cases z <;> infer_instance
/-- Values of hashes add, and permutations compose. -/
instance : Group (Ω P) :=
  inferInstanceAs (Group (Multiplicative ((z : Pt P) → z.Ans) × (Blk → Equiv.Perm Blk) × (Dg → Equiv.Perm Blk)))
theorem mul_def (ρ u : Ω P) : ρ * u = (fun z => ρ.1 z + u.1 z, fun k => ρ.2.1 k * u.2.1 k, fun k => ρ.2.2 k * u.2.2 k) := rfl

/-! ## Tables -/
/-- The places of a table: a point of a hash, a key of AES-128, a key of AES-256. -/
abbrev Place (P : Params) := Pt P ⊕ Blk ⊕ Dg
def patch (S : Place P → Prop) (B u : Ω P) : Ω P :=
  (fun z => if S (.inl z) then B.1 z else u.1 z, fun k => if S (.inr (.inl k)) then B.2.1 k else u.2.1 k,
    fun k => if S (.inr (.inr k)) then B.2.2 k else u.2.2 k)
/-- The salt, the key of the coins and the three digests of the chain, in the prover's order. -/
abbrev Five := Fin 5 → Dg
/-- The places that start with digest number i. -/
def region (i : Fin 5) (h : Dg) : Place P → Prop
  | .inl (.coins σ _) => i = 0 ∧ σ = h | .inl (.first σ ..) => i = 0 ∧ σ = h | .inl (.second h' ..) => i = 2 ∧ h' = h
  | .inl (.third h' ..) => i = 3 ∧ h' = h | .inl (.delta h' _) => i = 4 ∧ h' = h
  | .inr (.inr k) => (i = 0 ∨ i = 1 ∨ i = 4) ∧ k = h | _ => False
/-- The table that answers all calls for digest number i by y i. -/
def cover (y : Fin 5 → Option Dg) (u : Ω P) : Ω P := (fun
  | .salt s => (y 0).getD (u.1 (.salt s)) | .coins σ δ => (y 1).getD (u.1 (.coins σ δ))
  | .first a b c d e => (y 2).getD (u.1 (.first a b c d e)) | .second a b c => (y 3).getD (u.1 (.second a b c))
  | .third a b c => (y 4).getD (u.1 (.third a b c)) | z => u.1 z, u.2)
/-- These answers, written at the points of D. -/
def stamp (y : Fin 5 → Option Dg) (D : Log (V P)) (u : Ω P) : Ω P :=
  (fun z => if ∃ e ∈ D, e.1 = .inl z then (cover y u).1 z else u.1 z, u.2)
/-- A run with these answers, which are written where they were asked for. -/
def runW (y : Fin 5 → Option Dg) (p : Prog (Z P) (V P) α) (u : Ω P) : α × Ω P :=
  (val (tab (cover y u)) p, stamp y (trace (tab (cover y u)) p) u)
def setSalt (s : P.St) (σ : Dg) (u : Ω P) : Ω P := (update u.1 (.salt s) σ, u.2)
/-- The blocks f j, written under the key K of AES-256 at the addresses of the coins. -/
def spend (K : Dg) (f : Coin P → Blk) (u : Ω P) : Ω P := (u.1, u.2.1, update u.2.2 K
  (univ.toList.foldr (init := u.2.2 K) fun j π => Equiv.swap (π (num (caddr P j))) (f j) * π))
/-- The entries (key j, arg j, ans j) of AES-128 for j in J. -/
def lay (J : Finset (Slot P)) (key arg ans : Slot P → Blk) (u : Ω P) : Ω P := (u.1, fun k =>
  if h : ∃ j ∈ J, key j = k then Equiv.swap (u.2.1 k (arg h.choose)) (ans h.choose) * u.2.1 k else u.2.1 k, u.2.2)

/-! ## Kernels -/
variable [Fintype (Pt P)]
abbrev Kernel (P : Params) := P.St → Ω P → PMF (Option (Proof (ops P)) × Ω P)
/-- A request without a proof changes the salt alone. -/
def bare (s : P.St) (u : Ω P) : PMF (Option (Proof (ops P)) × Ω P) := (unif Dg).map fun σ => (none, setSalt s σ u)
def serving (wit : P.St → Option (Bits P.S.Wit)) (K : P.St → Bits P.S.Wit → Ω P → PMF (Option (Proof (ops P)) × Ω P)) : Kernel P :=
  fun s u => (wit s).elim (bare s u) fun w => K s w u
/-- The prover, with the first a digests drawn ahead and new tables under the first b. -/
def dig (a b : ℕ) (s : P.St) (w : Bits P.S.Wit) (u : Ω P) : PMF (Option (Proof (ops P)) × Ω P) :=
  (unif Five).bind fun D => (unif (Ω P)).map fun B => runW (fun i => if i.val < a then some (D i) else none)
    ((ops P).prove (say s) w) (patch (fun c => ∃ i : Fin 5, i.val < b ∧ region i (D i) c) B u)
def planOf (h : Dg) (u : Ω P) : Plan P := (u.2.2 h, fun i => u.1 (.delta h i))
/-- The simulated proof on the table u. If no counter serves, the challenge is 0. -/
def madeOn (D : Five) (s : P.St) (w : Bits P.S.Wit) (x : Open P × P.S.Draws) (u : Ω P) : Made P :=
  let y := ((faker P).found (planOf (D 4) u)).getD ((0 : Fin (2 ^ 32)), 0); made (cover (some ∘ D) u) s w (planOf (D 4) u, x) y.1 y.2
/-- The prover on a table with coins and with the hidden entries of J written in. The draws in x.2 do not matter. -/
def slotH (J : Finset (Slot P)) (s : P.St) (w : Bits P.S.Wit) (u : Ω P) : PMF (Option (Proof (ops P)) × Ω P) :=
  (unif Five).bind fun D => (unif (Ω P)).bind fun B => (unif (Open P × P.S.Draws)).bind fun x => (unif (Rest P)).map fun Y =>
    let u₀ := patch (fun c => ∃ i, region i (D i) c) B u; let m := madeOn D s w x u₀
    runW (some ∘ D) ((ops P).prove (say s) w)
      (lay J m.key m.arg (m.ans Y) (if D 0 = D 1 ∨ D 4 = D 1 then u₀ else spend (D 1) (m.coin Y) u₀))

/-- The digests of a lot, with none for the key of the coins, and the places of its new tables. -/
def Links.five (D : Links) : Fin 5 → Option Dg := ![some D.1, none, some D.2.1, some D.2.2.1, some D.2.2.2]
def Links.places (D : Links) (c : Place P) : Prop :=
  region 0 D.1 c ∨ region 2 D.2.1 c ∨ region 3 D.2.2.1 c ∨ region 4 D.2.2.2 c
/-- The table after a simulated proof, for the witness w. -/
def Kept.apply (y : Kept P) (w : Bits P.S.Wit) (u : Ω P) : Ω P :=
  let u₁ := stamp y.D.five y.log (patch y.D.places y.B u); let κ := y.κ (w ∘ .inl)
  lay univ y.m.key (y.told w).arg (y.ans w)
    (update u₁.1 (.coins y.D.1 (w ∘ .inl)) κ, u₁.2.1, update u₁.2.2 κ (y.coins w κ))
/-- The simulator's proof on the table u. -/
def keptOn (s : P.St) (t : Lot P) (x : Open P × P.S.Draws) (u : Ω P) : Option (Kept P) :=
  ((faker P).found t.plan).map fun y => let g := cover t.D.five (patch t.D.places t.B u)
    ⟨t, made g s 0 (t.plan, x) y.1 y.2, trace (tab g) (rest s 0 (t.plan, x) y.1 y.2)⟩
def after (s : P.St) (w : Bits P.S.Wit) (σ : Dg) (y : Option (Kept P)) (u : Ω P) : Ω P := y.elim (setSalt s σ u) (·.apply w u)
/-- The simulator with the witness, which writes all that it plants. -/
def final (s : P.St) (w : Bits P.S.Wit) (u : Ω P) : PMF ((Dg × Option (Kept P)) × Ω P) :=
  (unif Dg).bind fun σ => (lots σ).bind fun t => (unif (Open P × P.S.Draws)).map fun x =>
    ((σ, keptOn s t x u), after s w σ (keptOn s t x u) u)
def final₀ (s : P.St) (w : Bits P.S.Wit) (u : Ω P) : PMF (Option (Proof (ops P)) × Ω P) :=
  (final s w u).map fun r => (r.1.2.map (·.m.π), r.2)

/-! ## The steps -/
/-- A claim on each game: a side table, valid witnesses with offsets other than 0 and 1, and a player. -/
def Each (C : ∀ {P : Params} [Fintype (Pt P)], (gap : (K K' : P.St → Bits P.S.Wit → Ω P → PMF (Option (Proof (ops P)) × Ω P)) → ℝ) →
    (W : ℝ) → (n : ℕ) → Prop) : Prop :=
  ∀ (P : Params) [Fintype (Pt P)] (G : Type) (RG : G → Type) [∀ g, Nonempty (RG g)] (side : Qrom.Table RG)
    (wit : P.St → Option (Bits P.S.Wit)) (p : Asker RG (V P) P.St Unit (Proof (ops P)) Prop) (j q d h n : ℕ), P.Ok → P.G.Exact →
    P.R.Graded (P.dm + 1) → (∀ s, ∀ w ∈ wit s, P.R.Holds (say s) w ∧ w ∘ .inl ≠ 0 ∧ w ∘ .inl ≠ num 1) → Plays j q d h n p →
    C (fun K K' => |wins side tab (serving wit K) p - wins side tab (serving wit K') p|) (Core.work (j * q) d (h + n * npHide P : ℕ)) n
def Digests : Prop := Each fun gap W n => gap (dig 1 0) (dig 5 5) ≤ 5 * √(W * n / 2 ^ 256)
def Slots : Prop := Each fun {P} _ gap W n => gap (dig 5 5) (slotH univ) ≤ 2 * keys P * √(W * n / 2 ^ 256)
def Ends' : Prop := Each fun {P} _ gap _ n =>
  gap (slotH univ) final₀ ≤ n * ((faker P).stuck + 148 ^ 2 / 2 ^ 129 + nvHide P / 2 ^ 128 + 10 / 2 ^ 256)
end Vrf.Vole.Cipher
