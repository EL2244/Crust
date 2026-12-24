import Validator.ValidatorParts.Proto
import Validator.ValidatorParts.Sig
import Validator.ValidatorProofs.Field
import Seal.Steps
/-! Safety of the executable verifier, round by round, and simulation of the protocols. -/
open Finset Module PolyMultLevels
open scoped Classical NNReal
namespace ByteValidator
open SealLevels
/-- A committed tree: the column found at (height, blocks, place). -/
abbrev Orc := ℕ × ℕ × ℕ → Option Str
def colsL (l : List Tree) (Us : List Orc) (i q : ℕ) : Str := (l[i]?.bind fun t => Us[i]?.bind fun U : Orc => U (lg t.n, (16 * t.w + 87) / 88, q)).getD []
namespace XP
variable {α β O O' : Type}
/-- Off coins of chance 2^(b - 133) at rounds with b ground bits, every end meets good. -/
def Safe (good : α → List Orc → Prop) : XP α → List Orc → Prop
  | pure a, Us => good a Us
  | fail, _ => True
  | send n _ k, Us => ∀ w : Array F, w.size = n → Safe good (k w) Us
  | round b n f0 f1 k, Us => Pr (fun c : Fin n → F => offSub (.ofFn c) f0 f1 ∧ ¬ Safe good (k (.ofFn c)) Us) ≤ 2 ^ b / 2 ^ 133
  | root _ _ k, Us => ∀ U, Safe good (k ()) (Us ++ [U])
  | cols j _ nb N qs k, Us => ∀ cs, List.Forall₂ (fun q c => Us[j]?.getD default (lg N, (nb + 87) / 88, q) = some c) qs cs → Safe good (k cs) Us
theorem safe_bind {good} (f : α → XP β) (e : XP α) : ∀ Us, (e.bind f).Safe good Us ↔ e.Safe (fun a Us' => (f a).Safe good Us') Us := by
  induction e <;> simp only [bind, Safe, implies_true, *]
theorem Safe.mono {good good' : α → List Orc → Prop} (h : ∀ a Us, good a Us → good' a Us) {e : XP α} : ∀ {Us}, e.Safe good Us → e.Safe good' Us := by
  induction e with
  | pure => exact h _ _
  | fail => exact id
  | send _ _ _ ih => exact fun x w s => ih w (x w s)
  | round _ _ _ _ _ ih => exact le_trans (Pr_mono fun c x => ⟨x.1, fun y => x.2 (ih _ y)⟩)
  | root _ _ _ ih => exact fun x U => ih _ (x U)
  | cols _ _ _ _ _ _ ih => exact fun x c s => ih c (x c s)
/-- e runs π, on the trees Us: outputs are related by R. -/
def SimAt (Us : List Orc) (e : XP α) (π : Proto O) (R : α → List Orc → O → Prop) : Prop :=
  ∀ good, π.RBR good → e.Safe (fun a Us' => ∃ o, R a Us' o ∧ good o) Us
/-- The same for parts with no root and no column. -/
def Sim (e : XP α) (π : Proto O) (R : α → O → Prop) : Prop := ∀ Us, SimAt Us e π fun a Us' o => Us' = Us ∧ R a o
variable {Us : List Orc} {e : XP α} {π : Proto O}
theorem SimAt.bind {R R'} {f : α → XP β} {k : O → Proto O'} (h : SimAt Us e π R) (t : ∀ a Us' o, R a Us' o → SimAt Us' (f a) (k o) R') :
    SimAt Us (e.bind f) (π.bind k) R' := fun good x => (safe_bind _ _ _).2
  ((h _ ((Proto.rbr_bind _ _).1 x)).mono fun a Us' ⟨o, r, y⟩ => t a Us' o r good y)
theorem SimAt.mono {R R' : α → List Orc → O → Prop} (h : SimAt Us e π R) (t : ∀ a Us' o, R a Us' o → R' a Us' o) : SimAt Us e π R' :=
  fun good x => (h good x).mono fun a Us' ⟨o, r, y⟩ => ⟨o, t a Us' o r, y⟩
/-- Only the executable side goes on, or only the abstract side. -/
theorem SimAt.bindL {R R'} {f : α → XP β} (h : SimAt Us e π R) (t : ∀ a Us' o, R a Us' o → SimAt Us' (f a) (.done o) R') :
    SimAt Us (e.bind f) π R' := fun good x => (safe_bind _ _ _).2 ((h _ x).mono fun a Us' ⟨o, r, y⟩ => t a Us' o r good y)
theorem SimAt.mapR {R : α → List Orc → O' → Prop} {k : O → O'} (h : SimAt Us e π fun a U o => R a U (k o)) :
    SimAt Us e (π.bind fun o => .done (k o)) R := fun _ x => (h _ ((Proto.rbr_bind _ _).1 x)).mono fun _ _ ⟨_, r, y⟩ => ⟨_, r, y⟩
theorem SimAt.pure {R : α → List Orc → O → Prop} {a o} (h : R a Us o) : SimAt Us (.pure a) (.done o) R := fun _ x => ⟨o, h, x⟩
theorem SimAt.fail {R : α → List Orc → O → Prop} : SimAt Us .fail π R := fun _ _ => trivial
theorem SimAt.test {R : α → List Orc → O → Prop} {c : Bool} {k} (h : c → SimAt Us (k ()) π R) : SimAt Us (test c k) π R := by
  unfold XP.test; split; exacts [h ‹_›, .fail]
/-- Words are read; the abstract prover has not moved yet. -/
theorem SimAt.send {R : α → List Orc → O → Prop} {n c k} (h : ∀ w : Array F, w.size = n → SimAt Us (k w) π R) : SimAt Us (.send n c k) π R :=
  fun good x w s => h w s good x
/-- The abstract prover sends m. -/
theorem SimAt.msg {R : α → List Orc → O → Prop} {M} {k : M → Proto O} (m : M) (h : SimAt Us e (k m) R) : SimAt Us e (.send M k) R :=
  fun good x => h good (x m)
/-- A round: admitted coins are read by p as a coin that is no likelier than uniform. -/
theorem SimAt.round {R : α → List Orc → O → Prop} {b n f0 f1 k} {ε : ℝ≥0} {C} [Fintype C] {k' : C → Proto O} (p : (Fin n → F) → C)
    (hε : ε ≤ 2 ^ b / 2 ^ 133) (hp : ∀ E : C → Prop, Pr (fun c => offSub (.ofFn c) f0 f1 ∧ E (p c)) ≤ Pr E)
    (h : ∀ c, offSub (.ofFn c) f0 f1 → SimAt Us (k (.ofFn c)) (k' (p c)) R) : SimAt Us (.round b n f0 f1 k) (.coin ε C k') R := by
  rintro good ⟨bad, x, y⟩
  refine (Pr_mono fun c z => ⟨z.1, by_contra fun nb => z.2 (h c z.1 good (y _ nb))⟩).trans ((hp bad).trans (x.trans ?_))
  exact_mod_cast hε
theorem SimAt.root {R : α → List Orc → O → Prop} {l lN k} (h : ∀ U, SimAt (Us ++ [U]) (k ()) π R) : SimAt Us (.root l lN k) π R :=
  fun good x U => h U good x
theorem SimAt.cols {R : α → List Orc → O → Prop} {j l nb N : ℕ} {qs k}
    (h : ∀ cs, List.Forall₂ (fun q c => Us[j]?.getD default (lg N, (nb + 87) / 88, q) = some c) qs cs → SimAt Us (k cs) π R) : SimAt Us (.cols j l nb N qs k) π R :=
  fun good x cs s => h cs s good x
variable {R : α → O → Prop}
theorem Sim.bind {R'} {f : α → XP β} {k : O → Proto O'} (h : Sim e π R) (t : ∀ a o, R a o → Sim (f a) (k o) R') :
    Sim (e.bind f) (π.bind k) R' := fun Us => (h Us).bind fun a _ o r => r.1 ▸ t a o r.2 Us
theorem Sim.bindL {R'} {f : α → XP β} (h : Sim e π R) (t : ∀ a o, R a o → Sim (f a) (.done o) R') : Sim (e.bind f) π R' :=
  fun Us => (h Us).bindL fun a _ o r => r.1 ▸ t a o r.2 Us
theorem Sim.bindAt {R'} {f : α → XP β} {k : O → Proto O'} (h : Sim e π R) (t : ∀ a o, R a o → SimAt Us (f a) (k o) R') :
    SimAt Us (e.bind f) (π.bind k) R' := (h Us).bind fun a _ o r => r.1 ▸ t a o r.2
theorem Sim.mono {R'} (h : Sim e π R) (t : ∀ a o, R a o → R' a o) : Sim e π R' := fun Us => (h Us).mono fun a _ o r => ⟨r.1, t a o r.2⟩
theorem Sim.mapR {R : α → O' → Prop} {k : O → O'} (h : Sim e π fun a o => R a (k o)) : Sim e (π.bind fun o => .done (k o)) R :=
  fun Us => SimAt.mapR (h Us)
theorem Sim.pure {a o} (h : R a o) : Sim (.pure a) (.done o) R := fun _ => .pure ⟨rfl, h⟩
theorem Sim.fail : Sim .fail π R := fun _ => .fail
theorem Sim.test {c : Bool} {k} (h : c → Sim (k ()) π R) : Sim (test c k) π R := fun Us => .test fun x => h x Us
theorem Sim.send {n c k} (h : ∀ w : Array F, w.size = n → Sim (k w) π R) : Sim (.send n c k) π R := fun Us => .send fun w s => h w s Us
theorem Sim.msg {M} {k : M → Proto O} (m : M) (h : Sim e (k m) R) : Sim e (.send M k) R := fun Us => .msg m (h Us)
/-- A round whose coins are read through a bijection. -/
theorem Sim.round {b n k} {ε : ℝ≥0} {C} [Fintype C] {k' : C → Proto O} (p : (Fin n → F) ≃ C) (hε : ε ≤ 2 ^ b / 2 ^ 133)
    (h : ∀ c, Sim (k (.ofFn c)) (k' (p c)) R) : Sim (.round b n 0 0 k) (.coin ε C k') R := fun Us =>
  .round p hε (fun E => (Pr_mono fun _ x => x.2).trans (Pr_equiv p E).le) fun c _ => h c Us
theorem lab_le {d b : ℕ} (h : 32 * d ≤ 2 ^ b) : (d / Fintype.card F : ℝ≥0) ≤ 2 ^ b / 2 ^ 133 := by
  rw [F.card, div_le_div_iff₀ (by positivity) (by positivity)]
  have : (32 * d : ℝ≥0) ≤ 2 ^ b := by exact_mod_cast h
  calc (d * 2 ^ 133 : ℝ≥0) = 32 * d * 2 ^ 128 := by ring
    _ ≤ _ := by rw [Nat.cast_pow, Nat.cast_ofNat]; gcongr
/-- One coin, read through io. -/
theorem Sim.one {b k} {ε : ℝ≥0} {k' : F → Proto O} {io : F → F} (i : Function.Bijective io) (hε : ε ≤ 2 ^ b / 2 ^ 133)
    (h : ∀ w : Array F, Sim (k w) (k' (io w[0]!)) R) : Sim (.round b 1 0 0 k) (.coin ε F k') R :=
  .round ((Equiv.funUnique _ _).trans (.ofBijective io i)) hε fun c => by simpa using h (.ofFn c)
variable {io : F → F} (i : Function.Bijective io)
include i
theorem sim_sumr (v : F) : Sim (sumr io v) (Seal.sum1 v) Eq := .send fun m _ => .msg (io m[0]!, io m[1]!) <|
  .one i (lab_le (by decide)) fun c => .pure (Prod.ext rfl (by
    simp only [Seal.ev, id, CharTwo.sub_eq_add, CharTwo.two_eq_zero]; ring))
theorem sim_eqr (r v : F) : Sim (eqr io r v) (Seal.eq1 r v) Eq := .send fun m _ => .msg (io m[0]!, io m[1]!) <|
  .one i (lab_le (by decide)) fun c => .pure (Prod.ext rfl (by simp only [Seal.ev, id, CharTwo.sub_eq_add]; ring))
omit i
theorem sim_rounds {f : ℕ → F → XP (F × F)} : ∀ n i (π : Fin n → F → Proto (F × F)), (∀ (j : Fin n) v, Sim (f (i + j) v) (π j v) Eq) → ∀ v,
    Sim (rounds f n i v) (Seal.rounds n π v) fun a o => a = (List.ofFn o.1, o.2)
  | 0, _, _, _, _ => .pure rfl
  | n + 1, i, π, h, v => (h 0 v).bind fun _ _ e => e ▸ (sim_rounds n (i + 1) (Fin.tail π)
      (fun j v => by have := h j.succ v; rwa [Fin.val_succ, ← Nat.add_assoc, Nat.add_right_comm] at this) _).bind
      fun _ _ e => .pure (by simp [e])
end XP
/-- The place of a state bit (x, y, z) in arrays of 1,600. -/
def six (n : Fin 5 × Fin 5 × Fin 64) : ℕ := 64 * (n.1 + 5 * n.2.1) + n.2.2
/-- The executable state after the first three steps is the abstract one: inl is Out, inr is In. -/
def Front.Is {l : ℕ} (a : Front) (o : ((Fin l → F) × Dual F ((Fin 5 × Fin 5 × Fin 64) ⊕ (Fin 5 × Fin 5 × Fin 64) → F)) × F) : Prop :=
  a.v = o.2 ∧ a.r = .ofFn o.1.1 ∧ ∀ n, a.UF[six n]! = o.1.2 (Pi.single (.inl n) 1) ∧ a.UB[six n]! = o.1.2 (Pi.single (.inr n) 1)
end ByteValidator
