import Vrf.Select.Proof.Plan
/-! # The run with a new answer at x, as a sum of runs that name x first -/
noncomputable section
namespace Vrf.Select
open Classical Common Function Vrf.Qrom
open scoped ENNReal
variable {X B α : Type} {V : X → Type}

/-- The point is named at a classical call, or at a layer, which is then answered by the old table or the new one. -/
inductive Mode | ask | old | new
namespace Mode
def now (m : Mode) (κ : Kind X) (seen : Finset X) (x : X) : Prop := x ∉ seen ∧ match m, κ with
  | .ask, .ask y => x = y | .old, .layer _ => True | .new, .layer _ => True | _, _ => False
def clock : Mode → ℕ → ℕ | .ask, _ => 0 | _, d => d
def tab (m : Mode) (g : Table V) (x : X) (v : V x) : Table V := match m with | .old => g | _ => update g x v
def cost : Mode → Kind X → ℕ | .ask, .ask _ => 1 | .old, .layer k => k | .new, .layer k => k | _, _ => 0
def budget : Mode → ℕ → ℕ → ℕ | .ask, _, h => h | _, q, _ => q
end Mode
def Kind.see : Kind X → Finset X → Finset X | .ask x, s => insert x s | _, s => s
def Kind.down : Kind X → ℕ → ℕ | .layer _, d => d - 1 | _, d => d
/-- The part of a vector on the basis states that read x. -/
def sel (κ : Kind X) (touch : B → Finset X) (x : X) : Vec B →ₗ[ℂ] Vec B where
  toFun ψ b := if κ = .ask x ∨ x ∈ touch b then ψ b else 0
  map_add' _ _ := by funext b; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' _ _ := by funext b; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp
theorem Kind.see_mono (κ : Kind X) {s : Finset X} {x} (h : x ∈ s) : x ∈ κ.see s := by
  cases κ <;> simp [see, h]
theorem Kind.down_le (κ : Kind X) (d : ℕ) : κ.down d ≤ d := by cases κ <;> simp [down]

namespace Skel
theorem tsum_ret {a : α} (f : (ret a : Skel X α).Path → ℝ≥0∞) : ∑' π, f π = f () :=
  show ∑' π : Unit, f π = f () from tsum_eq_single () (by simp)
theorem tsum_node {ι κ} {k : ι → Skel X α} (f : (node ι κ k).Path → ℝ≥0∞) : ∑' π, f π = ∑' i, ∑' π, f ⟨i, π⟩ :=
  ENNReal.tsum_sigma' (β := fun i => (k i).Path) f
def asks : (T : Skel X α) → T.Path → X → Prop
  | ret _, _, _ => False
  | node _ κ k, π, x => κ = .ask x ∨ (k π.1).asks π.2 x
/-- The run that uses g until it names x at time s, and the new answer v from then on. -/
def term (m : Mode) (g : Table V) (x : X) (v : V x) (s : ℕ) :
    (T : Skel X α) → T.Ops V B → Finset X → ℕ → T.Path → Vec B →ₗ[ℂ] Vec B
  | ret _, _, _, _, _ => 0
  | node _ κ k, P, seen, d, π => if s = m.clock d ∧ m.now κ seen x then
      ((k π.1).fin (P.2 π.1) (update g x v) π.2).comp ((P.1.op π.1 (m.tab g x v)).comp (sel κ P.1.touch x))
    else ((k π.1).term m g x v s (P.2 π.1) (κ.see seen) (κ.down d) π.2).comp (P.1.op π.1 g)
variable {g : Table V} {x : X} {v : V x}
theorem term_seen (m : Mode) (s : ℕ) (T : Skel X α) (P : T.Ops V B) {seen} (d π) (h : x ∈ seen) :
    T.term m g x v s P seen d π = 0 := by
  induction T generalizing seen d with
  | ret a => rfl
  | node ι κ k ih => rw [term, if_neg fun c => c.2.1 h, ih _ _ _ _ (κ.see_mono h), LinearMap.zero_comp]
theorem term_unasked (s : ℕ) (T : Skel X α) (P : T.Ops V B) (seen d π) (h : ¬ T.asks π x) :
    T.term .ask g x v s P seen d π = 0 := by
  induction T generalizing seen d with
  | ret a => rfl
  | node ι κ k ih =>
    rw [asks, not_or] at h
    rw [term, if_neg, ih _ _ _ _ _ h.2, LinearMap.zero_comp]
    rintro ⟨-, -, c⟩
    cases κ <;> simp_all
theorem asks_le (T : Skel X α) {q d h} (c : T.Caps q d h) (π) [Fintype X] : ∑ x, ind (T.asks π x) ≤ h := by
  induction T generalizing q d h with
  | ret a => simp [asks, ind]
  | node ι κ k ih =>
    cases κ with
    | free => simpa [asks] using ih _ (c π.1) π.2
    | layer w => simpa [asks] using ih _ (c.2.2 π.1) π.2
    | ask y =>
      calc _ ≤ ∑ x, (ind (y = x) + ind ((k π.1).asks π.2 x)) := Finset.sum_le_sum fun x _ => by
              simp only [asks, Kind.ask.injEq, ind]; split_ifs <;> simp_all
        _ ≤ 1 + ((h - 1 : ℕ) : ℝ≥0∞) := by
              rw [Finset.sum_add_distrib]; exact add_le_add (by simp [ind]) (ih _ (c.2 π.1) π.2)
        _ = h := by rw [← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_cancel' c.1]

variable [Fintype B]
/-- The telescoping identity. -/
theorem telescope (T : Skel X α) (P : T.Ops V B) {q d h seen} (c : T.Caps q d h) (ok : T.Ok P) (hx : x ∉ seen) (π ψ) :
    T.fin P (update g x v) π ψ = (if T.asks π x then 0 else T.fin P g π ψ) + T.term .ask g x v 0 P seen d π ψ +
      ∑ s ∈ Finset.range d, (T.term .new g x v (s + 1) P seen d π ψ - T.term .old g x v (s + 1) P seen d π ψ) := by
  induction T generalizing q d h seen ψ with
  | ret a => simp [asks, fin, term]
  | node ι κ k ih =>
    obtain ⟨i, π⟩ := π
    cases κ with
    | free =>
      have e := ok.1.near i g x v ψ fun b hb => by have := ok.1.allows b; simp_all [Kind.Allows]
      simpa [fin, term, asks, Mode.now, e, Kind.see, Kind.down] using ih i (P.2 i) (c i) (ok.2 i) hx π (P.1.op i g ψ)
    | ask y =>
      by_cases e : x = y
      · subst e
        have s : sel (.ask x) P.1.touch x ψ = ψ := by funext b; simp [sel]
        simp [fin, term, asks, Mode.now, Mode.clock, Mode.tab, hx, s, Kind.see, term_seen]
      · have e' := ok.1.near i g x v ψ fun b hb => by have := ok.1.allows b hb; simp_all
        have := ih i (P.2 i) (seen := insert y seen) (c.2 i) (ok.2 i) (by simp [e, hx]) π (P.1.op i g ψ)
        simpa [fin, term, asks, Mode.now, e', e, Ne.symm e, Kind.see, Kind.down] using this
    | layer w =>
      obtain ⟨d, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, (Nat.sub_add_cancel c.2.1).symm⟩
      have e := ok.1.near i g x v (ψ - sel (.layer w) P.1.touch x ψ) fun b hb => by simp [sel, hb]
      rw [map_sub, map_sub, sub_eq_iff_eq_add] at e
      have := ih i (P.2 i) (c.2.2 i) (ok.2 i) hx π (P.1.op i g ψ)
      have n : ∀ s ∈ Finset.range d, s ≠ d := fun s hs => (Finset.mem_range.1 hs).ne
      rw [Finset.sum_range_succ, Finset.sum_congr rfl (g := fun s =>
        (k i).term .new g x v (s + 1) (P.2 i) seen d π (P.1.op i g ψ) - (k i).term .old g x v (s + 1) (P.2 i) seen d π (P.1.op i g ψ))
        fun s hs => by simp [term, Mode.clock, n s hs, Kind.see, Kind.down]]
      simp only [fin, LinearMap.comp_apply, e, map_add, map_sub]
      simp only [Nat.add_sub_cancel] at this
      rw [this]
      simp [term, asks, Mode.now, Mode.clock, Mode.tab, hx, Kind.see, Kind.down]
      abel
/-- A process does not raise the norm. -/
theorem fin_le (T : Skel X α) (P : T.Ops V B) (ok : T.Ok P) (g ψ) : ∑' π, nsq (T.fin P g π ψ) ≤ nsq ψ := by
  induction T generalizing ψ with
  | ret a => exact (tsum_ret _).le
  | node ι κ k ih =>
    rw [tsum_node]
    refine le_trans (ENNReal.tsum_le_tsum fun i => ?_) (ok.1.norm g ψ)
    simpa only [fin, LinearMap.comp_apply] using ih i (P.2 i) (ok.2 i) (P.1.op i g ψ)
end Skel
end Vrf.Select
