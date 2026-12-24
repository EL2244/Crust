import SailArm.Env
/-! # Vector lengths -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

def isVL (v : Int) : Prop := v = 128 ∨ v = 256 ∨ v = 512 ∨ v = 1024 ∨ v = 2048
@[sail_spec] theorem pow2_1 : IsPow2 128 σ = .ok true σ := WP.eq (by sail_run; sail_rfl)
@[sail_spec] theorem pow2_2 : IsPow2 256 σ = .ok true σ := WP.eq (by sail_run; sail_rfl)
@[sail_spec] theorem pow2_3 : IsPow2 384 σ = .ok false σ := WP.eq (by sail_run; sail_rfl)
@[sail_spec] theorem pow2_4 : IsPow2 512 σ = .ok true σ := WP.eq (by sail_run; sail_rfl)
@[sail_spec] theorem pow2_5 : IsPow2 640 σ = .ok false σ := WP.eq (by sail_run; sail_rfl)
@[sail_spec] theorem pow2_6 : IsPow2 768 σ = .ok false σ := WP.eq (by sail_run; sail_rfl)
@[sail_spec] theorem pow2_7 : IsPow2 896 σ = .ok false σ := WP.eq (by sail_run; sail_rfl)
@[sail_spec] theorem pow2_8 : IsPow2 1024 σ = .ok true σ := WP.eq (by sail_run; sail_rfl)
@[sail_spec] theorem pow2_9 : IsPow2 1152 σ = .ok false σ := WP.eq (by sail_run; sail_rfl)
@[sail_spec] theorem pow2_10 : IsPow2 1280 σ = .ok false σ := WP.eq (by sail_run; sail_rfl)
@[sail_spec] theorem pow2_11 : IsPow2 1408 σ = .ok false σ := WP.eq (by sail_run; sail_rfl)
@[sail_spec] theorem pow2_12 : IsPow2 1536 σ = .ok false σ := WP.eq (by sail_run; sail_rfl)
@[sail_spec] theorem pow2_13 : IsPow2 1664 σ = .ok false σ := WP.eq (by sail_run; sail_rfl)
@[sail_spec] theorem pow2_14 : IsPow2 1792 σ = .ok false σ := WP.eq (by sail_run; sail_rfl)
@[sail_spec] theorem pow2_15 : IsPow2 1920 σ = .ok false σ := WP.eq (by sail_run; sail_rfl)
@[sail_spec] theorem pow2_16 : IsPow2 2048 σ = .ok true σ := WP.eq (by sail_run; sail_rfl)

theorem len_cases (k : Int) (h0 : 0 ≤ k) (h : k < 16) (p : Int → Prop) (hp : p 0 ∧ p 1 ∧ p 2 ∧ p 3 ∧ p 4 ∧ p 5 ∧ p 6 ∧ p 7 ∧ p 8 ∧ p 9 ∧ p 10 ∧ p 11 ∧ p 12 ∧ p 13 ∧ p 14 ∧ p 15) : p k := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [hp]
theorem sveLen_spec (k : Int) (h0 : 0 ≤ k) (h : k < 16) (q : ∀ v, isVL v → Q v σ) : WP (ImplementedSVEVectorLength ((k + 1) * 128)) σ Q F := by
  refine len_cases k h0 h (fun k => WP (ImplementedSVEVectorLength ((k + 1) * 128)) σ Q F) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  sail_run <;>
  exact q _ (by simp [isVL])

theorem smeLen_spec (h : Cfg σ) (k : Int) (h0 : 0 ≤ k) (hk : k < 16) (q : ∀ v, Q v σ) : WP (ImplementedSMEVectorLength ((k + 1) * 128)) σ Q F := by
  have := h.svl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with e | e | e | e | e <;>
  refine len_cases k h0 hk (fun k => WP (ImplementedSMEVectorLength ((k + 1) * 128)) σ Q F) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  sail_run [e, SupportedPowerTwoSVL] <;> apply q
@[sail_spec] theorem svl_spec (h : Cfg σ) (q : ∀ v, Q v σ) : WP (CurrentSVL_read ()) σ Q F := by
  cases e : inHost σ <;> sail_run [h.el, e] until [ImplementedSMEVectorLength] <;> refine smeLen_spec h _ (by omega) (by omega) fun v => ?_ <;> sail_run <;> apply q
@[sail_spec] theorem nsvl_spec (h : Cfg σ) (q : ∀ v, isVL v → Q v σ) : WP (CurrentNSVL_read ()) σ Q F := by
  cases e : inHost σ <;> sail_run [h.el, e] until [ImplementedSVEVectorLength] <;> refine sveLen_spec _ (by omega) (by omega) fun v hv => ?_ <;> sail_run <;> exact q v hv
@[sail_spec] theorem vl_spec (h : Cfg σ) (q : ∀ v, isVL v → Q v σ) : WP (CurrentVL_read ()) σ Q F := by
  sail_run! [h.sm] <;> first | exact q | exact q _ ‹_›
@[sail_spec] theorem sve_spec (h : Cfg σ) (q : ∀ b, Q b σ) : WP (IsSVEEnabled 0#2) σ Q F := by
  cases e : inHost σ <;> sail_run! [h.sm, e] <;> first | apply q | skip

end SailArm
