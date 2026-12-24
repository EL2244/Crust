import Vrf.Transparency.Proof.Hidden.Ends
import Vrf.Transparency.Main.Fresh
/-! # Privacy of the anchored directory -/
noncomputable section
namespace Vrf.Transparency.Anchored
open Classical Common Vrf.Nizk Vrf.Core

theorem theorem4 : Theorem4 := by
  intro X Key S F Sh C Sd Z P K _ _ _ _ _ _ _ _ _ _ V N _ c Γ read dig le cutA cut first hidden ν ε g np nv ns q n m a q' A T
    set hc h1 law hid hr hA hC fit hm hq
  have one b := (labelling c.E).first_round Γ (.random oraLaw) argLaw ν h1 law hid hr sup_law (fresh_anchored X Key S F C Sd Z P V c.E ν).1
    (run_true c dig le cutA cut first hidden (b := b) set hA hC A) (fit b)
  have two b := (abs_sub_ends c Γ ν dig le cutA cut first hidden b A law.start (hm b)).trans_le
    ((dist_le_range_sum_dist _ m).trans_eq (Finset.sum_congr rfl fun i _ => step_eq c Γ ν dig le cutA cut first hidden b A law.start hc i))
  have three := last_step c Γ ν dig le cutA cut first hidden A set hq
  rw [← world_eq] at one
  have a := abs_le.1 (one false); have b := abs_le.1 (one true); have d := abs_le.1 (two false); have e := abs_le.1 (two true)
  rw [abs_le] at three ⊢
  simp only [Fintype.sum_bool, T] at a b d e ⊢
  constructor <;> linarith [a.1, a.2, b.1, b.2, d.1, d.2, e.1, e.2, three.1, three.2]
theorem theorem4Many : Theorem4Many := by
  intro X Key S F Sh C Sd Z P K _ _ _ _ _ _ _ _ _ _ V N _ c Γ read dig le cutA cut first hidden ν ε g np nv ns q n m a q' A T
    set hc h1 law hid hr hA hC fit hm hq
  have one b := (labelling c.E).first_round Γ (.random oraLaw) argLaw ν h1 law hid hr sup_law (fresh_anchored X Key S F C Sd Z P V c.E ν).1
    (run_true c dig le cutA cut first hidden (b := b) set hA hC A) (fit b)
  have two b := (abs_sub_ends c Γ ν dig le cutA cut first hidden b A law.start (hm b)).trans_le
    (many_eq c Γ ν dig le cutA cut first hidden b A law.start hc m).le
  have three := last_step c Γ ν dig le cutA cut first hidden A set hq
  rw [← world_eq] at one
  have a := abs_le.1 (one false); have b := abs_le.1 (one true); have d := abs_le.1 (two false); have e := abs_le.1 (two true)
  rw [abs_le] at three ⊢
  simp only [Fintype.sum_bool, T] at a b d e ⊢
  constructor <;> linarith [a.1, a.2, b.1, b.2, d.1, d.2, e.1, e.2, three.1, three.2]
theorem sealerCalls : SealerCalls := by
  intro X Key S F Sh C Sd Z P K _ _ _ _ _ _ _ V N c Γ m T
  refine ⟨Hop.calls_add (m := 0) (Hop.calls_each (n := 1) fun _ => Hop.calls_one _) fun _ => calls_via_zero (fun _ => Hop.calls_call _ le_rfl) _,
    Hop.calls_le (calls_mapM (n := 1) (fun _ => Hop.calls_one _) _) (m := 0)
      (fun _ => calls_via_zero (fun _ => Hop.calls_call _ le_rfl) _) (by simp)⟩
end Vrf.Transparency.Anchored
