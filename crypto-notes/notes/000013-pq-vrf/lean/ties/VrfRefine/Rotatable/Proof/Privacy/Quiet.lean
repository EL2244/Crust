import VrfRefine.Rotatable.Proof.Games.Hide
import VrfRefine.Rotatable.Statement.Privacy
import Common.Tools.StatDist
/-! # The prover hashes no key and no name -/
noncomputable section
namespace VrfRefine.Rotatable.Play
open Classical Aeneas Aeneas.Std Result Aeneas.Std.WP rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math Common
open Rust (bytes unbytes)
open Vrf.Vole.Sound
open scoped ENNReal
variable {cap : ℕ} {Z α : Type} {V : Z → Type}

def isKey : Pt → Bool | .alpha _ | .beta _ | .input _ | .seed _ => true | _ => false
theorem none_reveal {P ι S : Type} {o : Z → Bool} {X : P → S → Prog Z V (S × S)} (hX : ∀ p s, (X p s).Calls o 0) (hid) (t : Tr P ι) (s) :
    (t.reveal X hid s).Calls o 0 := by
  induction t generalizing s with
  | leaf x => trivial
  | node p l r a b => exact .ite trivial (zero_bind (hX ..) fun _ => zero_bind (a _) fun _ => zero_bind (b _) fun _ => trivial)
theorem quiet_proveTo {x : Bytes.Item cap} (pl : x.Plain) (c coins w) : (x.F.proveTo c coins x.s w).Calls isKey 0 := by
  have ch σ p s : (Form.children (cap := cap) σ p s).Calls isKey 0 := (zero_H rfl _).map
  have st (k h m) : (Form.step (cap := cap) (z := x.z) k h m).Calls isKey 0 := .ite trivial (zero_H rfl _).map
  have H : Avoids x.O x.s isKey :=
    { regrow := x.zero_regrow fun _ _ _ => rfl
      leaf _ _ _ _ := (zero_H rfl _).map
      hash _ _ _ _ := (zero_H rfl _).map
      first _ _ _ := zero_bind (pl.2 _ (fun _ _ => rfl) fun _ => rfl) fun _ => (zero_H rfl _).map
      one _ := (calls_zero_all fun _ => (zero_H rfl _).map).map
      second _ _ _ _ := zero_bind (zero_H rfl _) fun _ => st ..
      ask _ _ := trivial
      next _ _ _ := st ..
      chi h := calls_zero_all (f := fun k : x.L.rel.NH => (Gf.ofWord : ℕ → K) <$> H 128 (.weight h.1 (x.F.con k))) fun _ => (zero_H rfl _).map
      third _ _ _ := (zero_H rfl _).map }
  have find σ a h l : (x.F.find σ a h l).Calls isKey 0 := by
    induction l with
    | nil => trivial
    | cons i l ih =>
      refine zero_bind (zero_H rfl _) fun v => ?_
      rcases Form.pass i v with _ | y
      · exact ih
      refine zero_bind (.ite trivial (zero_bind (none_reveal (ch σ) ..) fun _ => zero_bind (none_reveal (ch σ) ..) fun _ => trivial)) fun o => ?_
      rcases o with _ | o
      exacts [ih, trivial]
  refine zero_bind (ch ..).map fun _ => zero_bind (zero_bind (Tr.none_grow (ch _) ..) fun _ => zero_bind (Tr.none_grow (ch _) ..) fun _ => trivial)
    fun _ => zero_bind ?_ fun _ => (find ..).map
  exact zero_bind (calls_zero_allD fun _ => H.leaf ..) fun _ => zero_bind (calls_zero_all fun _ => H.hash ..) fun _ =>
    zero_bind (calls_zero_all fun _ => H.hash ..) fun _ => zero_bind (H.first ..) fun _ => zero_bind (H.one _) fun _ =>
    zero_bind (H.second ..) fun _ => zero_bind (H.rounds ..) fun _ => zero_bind (H.chi _) fun _ => zero_bind (H.third ..) fun _ => trivial
theorem quiet (h D t c s w) : ((system (cap := cap) h D t c).prove s w).Calls isKey 0 := by
  by_cases k : (jobOf (cap := cap) h D s).ok ∧ Live s
  · rw [show (system (cap := cap) h D t c).prove s w = _ from if_pos k]
    rcases Vrf.Nizk.pick s.1 w with _ | w
    exacts [trivial, .sample_bind fun _ => quiet_proveTo (kind s k.1).plain ..]
  · rw [show (system (cap := cap) h D t c).prove s w = _ from if_neg k]; trivial
/-- A program reads the table at the points that it calls. -/
theorem fixed_off {o : Z → Bool} {g g' : (z : Z) → V z} (e : ∀ z, o z = false → g z = g' z) {p : Prog Z V α} (c : p.Calls o 0) :
    fixed g p = fixed g' p := by
  induction p with
  | ret => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b (c b))
  | ask z k ih =>
    rw [fixed, fixed, e z (by have := c.1; revert this; cases o z <;> simp)]
    exact ih _ (by simpa using c.2 _)
/-- Laws that differ by ε at the marked points alone give chances that differ by ε for each marked call. -/
theorem lazy_near {o : Z → Bool} (ν ν' : (z : Z) → PMF (V z)) {ε : ℝ≥0∞} (h : ∀ z, excess (ν' z) (ν z) ≤ (o z).toNat * ε) (p : Prog Z V α) (a : α)
    {n : ℕ} (hp : Law.Calls o p n) (T) : lazy ν' p T a ≤ lazy ν p T a + n * ε := by
  induction p generalizing n T with
  | ret b => exact le_self_add
  | draw q k ih =>
    simp only [lazy, PMF.bind_apply]
    exact (mean_mono q fun b hb => ih b (hp b hb) T).trans_eq (by rw [mean_add, mean_const]; rfl)
  | ask z k ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = (o z).toNat + m := ⟨_, (Nat.add_sub_cancel' hp.1).symm⟩
    have hp := hp.2
    rw [Nat.add_sub_cancel_left] at hp
    simp only [lazy]
    cases T z with
    | some v => exact (ih v (hp v) T).trans (by gcongr; simp)
    | none =>
      simp only [PMF.bind_apply]
      calc mean (ν' z) _ ≤ mean (ν' z) fun v => lazy ν (k v) (Function.update T z (some v)) a + m * ε := mean_mono _ fun v _ => ih v (hp v) _
        _ ≤ _ := by
          rw [mean_add, mean_const, Nat.cast_add, add_mul, ← add_assoc]
          exact add_le_add ((mean_le_add_excess _ (ν z) fun v => PMF.coe_le_one _ _).trans (add_le_add le_rfl (h z))) le_rfl
theorem pr_near {o : Z → Bool} (ν ν' : (z : Z) → PMF (V z)) {ε : ℝ} (h0 : 0 ≤ ε) (h : ∀ z, excess (ν' z) (ν z) ≤ (o z).toNat * .ofReal ε)
    {p : Prog Z V Prop} {n : ℕ} (hp : Law.Calls o p n) : |(Env.random ν).Pr p - (Env.random ν').Pr p| ≤ n * ε := by
  have one (ν ν' : (z : Z) → PMF (V z)) (h : ∀ z, excess (ν' z) (ν z) ≤ (o z).toNat * .ofReal ε) : (Env.random ν').Pr p ≤ (Env.random ν).Pr p + n * ε := by
    have f : (n : ℝ≥0∞) * .ofReal ε ≠ ⊤ := ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, f⟩) (lazy_near ν ν' h p True hp fun _ => none)
    rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) f, ENNReal.toReal_mul, ENNReal.toReal_ofReal h0, ENNReal.toReal_natCast] at this
    rwa [Env.Pr, Env.Pr, Env.law_random, Env.law_random]
  exact abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 (one _ _ fun z => excess_comm .. ▸ h z), sub_le_iff_le_add'.2 (one _ _ h)⟩
end VrfRefine.Rotatable.Play
