import Verifier.ProofLayers.VerifierPathEvents
import LayeredJoinShapes
import TerminalRounds
/-! Verifier trees over byte messages and cells; from Pt trees with decoders and thresholds. -/
set_option linter.deprecated false
namespace TerminalVerifier
open SampledLists SampledLists.Pt
open UniformProbability (Pr Pr_mono Pr_false)
def e64 : UInt64 ≃ Fin (2 ^ 64) := ⟨(·.toFin), .ofFin, fun _ => rfl, fun _ => rfl⟩
def e8 : UInt8 ≃ Fin 256 := ⟨(·.toFin), .ofFin, fun _ => rfl, fun _ => rfl⟩
def eV (α n) : Vector α n ≃ (Fin n → α) := ⟨fun v i => v[i], .ofFn, fun v => by ext; simp, fun f => by ext; simp⟩
instance : Finite UInt64 := .of_equiv _ e64.symm
instance : Finite UInt8 := .of_equiv _ e8.symm
instance {α n} [Finite α] : Finite (Vector α n) := .of_equiv _ (eV α n).symm
def eD : D4 ≃ UInt64 × UInt64 × UInt64 × UInt64 := ⟨fun x => (x.a, x.b, x.c, x.d), fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩, fun _ => rfl, fun _ => rfl⟩
instance : Finite D4 := .of_equiv _ eD.symm
instance : Finite Dat := .of_injective (fun x => (x.l, x.r, x.x, x.y, x.z)) fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h => by cases h; rfl
instance : Finite In := .of_injective (fun x => (x.tag, x.cv, x.dat)) fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by cases h; rfl
instance : Finite Co := .of_injective (fun x => (x.pad, x.one, x.more)) fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by cases h; rfl
def eC : Cell ≃ (Co × D4) × Fin (2 ^ 64) := ⟨fun x => ((x.co, x.d), e64 x.test), fun x => ⟨x.1.2, e64.symm x.2, x.1.1⟩, fun _ => rfl, fun _ => rfl⟩
instance : Finite Cell := .of_equiv _ eC.symm
noncomputable instance : Fintype D4 := .ofFinite _
noncomputable instance : Fintype In := .ofFinite _
noncomputable instance : Fintype Co := .ofFinite _
noncomputable instance : Fintype Cell := .ofFinite _
theorem Pr_pass (thr) (p : Co → Prop) : Pr (fun c : Cell => pass thr c ∧ p c.co) ≤ Pr p * (if thr = 0 then 2 ^ 64 else thr : ℕ) / 2 ^ 64 := by
  have := Pr_thr (fun c : Co × D4 => p c.1) (2 ^ 64) (if thr = 0 then 2 ^ 64 else thr)
  rw [← Pr_equiv eC] at this
  refine le_trans (le_trans (Pr_mono fun (c : Cell) h => ⟨h.2, ?_⟩) this) (by have := TerminalLayers.Pr_fst (B := D4) p; rw [Nat.cast_pow, Nat.cast_ofNat]; gcongr)
  split
  exacts [Fin.is_lt _, h.1.resolve_left ‹_›]
inductive CT (α : Type) : Type | ret (a : α) | rej | draw (thr : ℕ) (k : ByteArray → Co → CT α)
namespace CT
variable {α : Type}
def Safe (ε : ℚ) (P : α → Prop) : CT α → Prop
  | ret a => P a | rej => True
  | draw thr k => ∀ m, Pr (fun c : Cell => pass thr c ∧ ¬ Safe ε P (k m c.co)) ≤ ε
open Classical in
noncomputable def step : CT α → ByteArray → Cell → CT α
  | draw thr k, m, c => if pass thr c then k m c.co else rej
  | t, _, _ => t
theorem Safe.step {ε P} (e : 0 ≤ ε) {t : CT α} (h : t.Safe ε P) (m) : Pr (fun c => ¬ (t.step m c).Safe ε P) ≤ ε := by
  cases t with
  | draw => refine (Pr_mono fun c n => ?_).trans (h m); rw [CT.step] at n; split at n; exacts [⟨‹_›, n⟩, (n trivial).elim]
  | _ => rwa [Pr_false fun c n => n h]
/-- the tree along events; m = the message since the last draw -/
noncomputable def walk : CT α → ByteArray → List Ev → CT α
  | t, _, [] => t
  | t, _, .abs p :: l => walk t p l
  | t, m, .draw c :: l => walk (t.step m c) .empty l
  | _, _, _ => rej
theorem walk_draw {thr k m c l} (h : pass thr c) : walk (draw thr k : CT α) m (.draw c :: l) = walk (k m c.co) .empty l := by rw [walk, step, if_pos h]
/-- e reads the message, d the coin; lag: a draw that t does not have; free: a round of error 0 that is not drawn -/
inductive Sim (e0 : ℚ) : Pt α → CT α → Prop
  | ret {a} : Sim e0 (.ret a) (ret a)
  | rej {t} : Sim e0 t rej
  | round {ε M C fin k thr k'} (e : ByteArray → M) (d : ByteArray → Co → Option C) : ε * (if thr = 0 then 2 ^ 64 else thr : ℕ) / 2 ^ 64 ≤ e0 →
      (∀ m p, Pr (fun c' => ∃ c, d m c' = some c ∧ p c) ≤ @Pr C fin p) → (∀ m c' c, d m c' = some c → Sim e0 (k (e m) c) (k' m c')) →
      (∀ m c', d m c' = none → k' m c' = rej) → Sim e0 (.round ε M C fin k) (draw thr k')
  | lag {t thr k'} : (∀ m c, Sim e0 t (k' m c)) → Sim e0 t (draw thr k')
  | free {M C fin k t'} (m c) : Sim e0 (k m c) t' → Sim e0 (.round 0 M C fin k) t'
theorem Sim.safe {e0 : ℚ} (e : 0 ≤ e0) {P} {t : Pt α} {t'} (s : Sim e0 t t') (h : Holds P t) : t'.Safe e0 P := by
  induction s with
  | ret => cases h; assumption
  | rej => trivial
  | @round _ _ _ _ _ thr k' e d g b _ n ih =>
    obtain _ | ⟨bad, h1, h2⟩ := h
    refine fun m => (Pr_pass thr fun c => ¬ (k' m c).Safe e0 P).trans (le_trans ?_ g); gcongr
    refine (Pr_mono fun c' x => ?_).trans ((b m _).trans (h1 (e m)))
    rcases y : d m c' with _ | c
    · exact (x (n m c' y ▸ trivial)).elim
    · exact ⟨c, rfl, by_contra fun z => x (ih m c' c y (h2 _ _ z))⟩
  | lag _ ih => intro m; rwa [Pr_false fun c x => x.2 (ih _ _ h)]
  | free m c _ ih =>
    obtain _ | ⟨bad, h1, h2⟩ := h
    refine ih (h2 m c fun x => (h1 m).not_gt ?_)
    have : Nonempty _ := ⟨c⟩
    exact div_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨c, by simpa using x⟩)) (Nat.cast_pos.2 Fintype.card_pos)
end CT
end TerminalVerifier
#print axioms TerminalVerifier.CT.Sim.safe
