import StatisticalDifference.Oracle.Completeness
import StatisticalDifference.UpperBound.Logarithmic

/-!
# Corollary 5.3 relativizes

The reduction uses the two circuits only to draw samples, and a machine with the oracle can evaluate a circuit with oracle gates.
-/

noncomputable section
namespace StatisticalDifference
open Complexity Cryptography

variable {ι : Type} {e : ι → Tree} {O : Oracle}

theorem OracleGate.otime_value {g : ι → OracleGate} {earlier : ι → List Bool} (hg : PTime e g) (hv : PTime e earlier) :
    OTime e (fun a => (g a).value O (earlier a)) fun _ => O :=
  let bits (a : ι) := (g a).wires.map fun i => (earlier a).getD i false
  have hbits : PTime e bits := by polytime
  (OTime.ask (O := fun _ => O) hbits).apply (fun a answer => if (g a).asks then answer else !(bits a).all id) (by polytime)

/-- The gates are evaluated one after another. -/
theorem otime_wires {gates : ι → List OracleGate} {x : ι → List Bool} (hgates : PTime e gates) (hx : PTime e x) :
    OTime e (fun a => (gates a).foldl (fun earlier g => earlier ++ [g.value O earlier]) (x a)) fun _ => O := by
  let step (earlier : List Bool) (g : OracleGate) := earlier ++ [g.value O earlier]
  have length (l : List OracleGate) (v : List Bool) : (l.foldl step v).length = v.length + l.length := by
    induction l generalizing v with
    | nil => rfl
    | cons g l ih => simp only [List.foldl_cons, ih, step, List.length_append, List.length_cons, List.length_nil]; omega
  obtain ⟨b, hb, le⟩ := (Bounded.const (e := e) Bool).list (hx.length.addNat hgates.length).pbound
  refine (OTime.recurrence_of_small (σ := fun a i => ((gates a).take i).foldl step (x a))
    (fun a i v => step v ((gates a).getD i ⟨false, []⟩)) (fun a i lt => ?_) hgates.length hx ?_ hb
    fun a i _ => le a ⟨_, by simp [length]⟩).congr fun a => by rw [List.take_length]
  · rw [List.take_succ_eq_append_getElem lt, List.foldl_append]
    simp [lt]
  · exact (OracleGate.otime_value (e := ext (ext e fun _ => ℕ) fun _ => List Bool)
      (g := fun p => (gates p.1.1).getD p.1.2 ⟨false, []⟩) (by polytime) .var).apply fun p bit => p.2 ++ [bit]

theorem OracleCircuitPair.osample_run {C : ι → OracleCircuitPair} {b : ι → F2} (hC : PTime e C) (hb : PTime e b) :
    OSample e (fun a => law ((C a).run O (b a))) fun _ => O := by
  have coin : PSample e fun _ => unif Bool :=
    (PSample.law (f := fun _ (c : F2) => decide (c = 1)) (.const F2) (by ptime)).congr fun _ =>
      (law_bijective ⟨by decide, by decide⟩).symm
  have input : PSample e fun a => unif (Fin (C a).inputs → Bool) := (coin.iid (by polytime)).congr fun _ => by rw [unif_fun]
  exact (OSample.of_psample input).map_otime _ <|
    (otime_wires (e := ext e fun a => Fin (C a).inputs → Bool) (gates := fun p => (C p.1).gates (b p.1))
      (x := fun p => List.ofFn p.2) (by polytime) (by polytime)).apply
      (fun p values k => values.getD ((C p.1).out (b p.1) k) false) (by polytime)

/-- If a separating combination can be found in polynomial time, the problem is in SZK relative to every oracle. -/
theorem EfficientlySeparated.inSZKWith {α β : ℕ → ℝ} (h : EfficientlySeparated α β) (O : Oracle) (gap : ∀ n, β n < α n) :
    InSZKWith O (statisticalDifferenceRelativeTo O α β gap) := by
  obtain ⟨c, hc, separates⟩ := h
  let P (x : OracleCircuitPair × ℕ) (b : F2) := law (x.1.run O b)
  have value : OEntropy enc (fun x => (c (codeLength x.1 + x.2)).value (P x)) fun _ => O :=
    Combination.oentropy_value (P := P) (O := fun _ => O)
      (OracleCircuitPair.osample_run (C := fun p : Σ _ : OracleCircuitPair × ℕ, F2 => p.1.1) (by ptime) .var) (by polytime)
  exact HasEntropyGap.inSZKWith ⟨_, value, fun x => (separates _ _ (P x)).1, fun x => (separates _ _ (P x)).2⟩

end StatisticalDifference
