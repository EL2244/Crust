import Vrf.Qrom.Proof.Keyed.Plan
import Vrf.Qrom.Proof.Keyed.Signed
/-! # Families as permutations of points, swaps and planting -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Vrf.Qrom.Keyed
open Classical Common Matrix
open Quantum hiding mean mean_add mean_bind mean_map mean_mono mean_const mean_le mean_mul
open scoped ENNReal
variable {K Sec T G α σ : Type} {M : K → Type} {U : T → Type} {RG : G → Type} {S : Regs}
variable [Fintype K] [∀ k, Fintype (M k)] [∀ k, AddCommGroup (M k)]

/-- A family acts on pairs of a key and a block. -/
def pt (P : Fam M) (a : Sigma M) : Sigma M := ⟨a.1, P a.1 a.2⟩
theorem pt_mul (P ρ : Fam M) (a) : pt (P * ρ) a = pt P (pt ρ a) := rfl
@[simp] theorem pt_one (a : Sigma M) : pt 1 a = a := rfl
theorem pt_inv (P : Fam M) (a) : pt P (pt P⁻¹ a) = a := by rw [← pt_mul, mul_inv_cancel, pt_one]
theorem inv_pt (P : Fam M) (a) : pt P⁻¹ (pt P a) = a := by rw [← pt_mul, inv_mul_cancel, pt_one]
theorem pt_inj (P : Fam M) : Function.Injective (pt P) := fun a b h => by rw [← inv_pt P a, h, inv_pt]
theorem pt_ext {P P' : Fam M} (h : ∀ a, pt P a = pt P' a) : P = P' :=
  funext fun k => Equiv.ext fun a => eq_of_heq (Sigma.mk.inj (h ⟨k, a⟩)).2
theorem pt_mk {P : Fam M} {k} {a b : M k} : pt P ⟨k, a⟩ = ⟨k, b⟩ ↔ P k a = b := by simp [pt]
theorem fix_inv {ρ : Fam M} {a} (h : pt ρ a = a) : pt ρ⁻¹ a = a := by conv_lhs => rw [← h, inv_pt]
/-- The swap of two blocks under one key. -/
def sw (k : K) (a t : M k) : Fam M := Pi.mulSingle k (Equiv.swap a t)
theorem pt_sw (k : K) (a t : M k) (x) : pt (sw k a t) x = Equiv.swap ⟨k, a⟩ ⟨k, t⟩ x := by
  obtain ⟨j, x⟩ := x
  by_cases e : j = k
  · subst e
    simp only [pt, sw, Pi.mulSingle_eq_same]
    exact (Function.Injective.swap_apply (f := Sigma.mk j) sigma_mk_injective a t x).symm
  · rw [Equiv.swap_apply_of_ne_of_ne (fun h => e (Sigma.mk.inj h).1) (fun h => e (Sigma.mk.inj h).1)]
    simp [pt, sw, Pi.mulSingle_eq_of_ne e]
theorem sw_fix {k : K} {a t : M k} {x} (h : x ≠ ⟨k, a⟩) (h' : x ≠ ⟨k, t⟩) : pt (sw k a t) x = x := by
  rw [pt_sw, Equiv.swap_apply_of_ne_of_ne h h']
theorem sw_sw (k : K) (a t : M k) : sw k a t * sw k a t = 1 := pt_ext fun x => by simp [pt_mul, pt_sw]
/-- A family that fixes both blocks commutes with their swap. -/
theorem sw_comm {k : K} {a t : M k} {ρ : Fam M} (h : pt ρ ⟨k, a⟩ = ⟨k, a⟩) (h' : pt ρ ⟨k, t⟩ = ⟨k, t⟩) :
    ρ * sw k a t = sw k a t * ρ := pt_ext fun x => by
  rw [pt_mul, pt_mul, pt_sw, pt_sw, ← Function.Injective.swap_apply (pt_inj ρ), h, h']
theorem mean_shift (ρ : Fam M) (F : Fam M → ℝ≥0∞) : mean (unif (Fam M)) (fun P => F (P * ρ)) = mean (unif (Fam M)) F :=
  mean_unif_equiv (Equiv.mulRight ρ) F

/-- A logged call. -/
abbrev Done (M : K → Type) (Sec : Type) := (c : Req M Sec) × M c.key
/-- Its input, and the output that its answer implies. -/
def zin (s : Sec) (r : Done M Sec) : Sigma M := ⟨r.1.key, r.1.z s⟩
def yout (s : Sec) (r : Done M Sec) : Sigma M := ⟨r.1.key, (r.1.turn s).symm (r.2 - r.1.lam s)⟩
/-- Plants the logged calls, the oldest last. -/
def planted (s : Sec) : Log M Sec → Fam M → Fam M
  | [], P => P
  | r :: l, P => planted s l P * sw r.1.key (r.1.z s) ((planted s l P _).symm ((r.1.turn s).symm (r.2 - r.1.lam s)))
theorem planted_append (s : Sec) (l l' : Log M Sec) (P) : planted s (l ++ l') P = planted s l (planted s l' P) := by
  induction l with
  | nil => rfl
  | cons r l ih => simp only [List.cons_append, planted, ih]
/-- Planting keeps each pair that no call touches. -/
theorem planted_keeps (s : Sec) (l : Log M Sec) (P : Fam M) (a) (h : ∀ r ∈ l, zin s r ≠ a) (h' : ∀ r ∈ l, yout s r ≠ pt P a) :
    pt (planted s l P) a = pt P a := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    have e := ih (fun r m => h r (.tail _ m)) fun r m => h' r (.tail _ m)
    rw [planted, pt_mul, sw_fix (h r (.head _)).symm, e]
    rintro rfl
    refine h' r (.head _) ?_
    rw [← e]; simp [pt, yout]

/-- The influence of `ρ` on a vector that depends on the family. -/
def infl (R : Fam M → S.Basis → ℂ) (ρ : Fam M) : ℝ≥0∞ := mean (unif (Fam M)) fun P => nm (R (P * ρ) - R P)
/-- Commuting involutions add their influences at most. -/
theorem infl_mul (R : Fam M → S.Basis → ℂ) {ρ τ : Fam M} (c : ρ * τ = τ * ρ) (i : ρ * ρ = 1) :
    infl R (ρ * τ) ≤ infl R ρ + infl R τ := by
  have k := mean_mono (unif (Fam M)) fun P _ => nm_four (R P) (R (P * ρ)) (R (P * τ)) (R (P * (ρ * τ)))
  simp only [mean_add] at k
  have e1 : (mean (unif (Fam M)) fun P => nm (R (P * τ) - R (P * ρ))) = infl R (ρ * τ) := by
    rw [← mean_shift ρ]; simp only [mul_assoc, i, mul_one]; rfl
  have e2 : (mean (unif (Fam M)) fun P => nm (R (P * (ρ * τ)) - R (P * ρ))) = infl R τ := by
    rw [infl, ← mean_shift ρ fun P => nm (R (P * τ) - R P)]; simp only [mul_assoc]
  have e3 : (mean (unif (Fam M)) fun P => nm (R (P * (ρ * τ)) - R (P * τ))) = infl R ρ := by
    rw [infl, ← mean_shift τ fun P => nm (R (P * ρ) - R P)]; simp only [mul_assoc, c]
  rw [e1, e2, e3] at k
  refine (ENNReal.mul_le_mul_iff_right (a := 2) (by norm_num) (by norm_num)).1 ?_
  rw [two_mul, two_mul, add_comm (infl R ρ)]
  exact k.trans_eq (by unfold infl; ring)

/-- The swaps of a list of calls, whose second points are given. -/
def swaps (s : Sec) : Log M Sec → Fam M | [] => 1 | r :: l => swaps s l * sw r.1.key (r.1.z s) r.2
/-- The second point of an entry. -/
def snd (r : Done M Sec) : Sigma M := ⟨r.1.key, r.2⟩
theorem swaps_fix (s : Sec) (l : Log M Sec) (a) (h : ∀ r ∈ l, zin s r ≠ a ∧ snd r ≠ a) : pt (swaps s l) a = a := by
  induction l with
  | nil => rfl
  | cons r l ih => rw [swaps, pt_mul, sw_fix (h r (.head _)).1.symm (h r (.head _)).2.symm, ih fun r m => h r (.tail _ m)]
/-- No two entries share a point. -/
def Apart (s : Sec) (l : Log M Sec) : Prop :=
  l.Pairwise fun r r' => (zin s r' ≠ zin s r ∧ snd r' ≠ zin s r) ∧ zin s r' ≠ snd r ∧ snd r' ≠ snd r
theorem infl_swaps (R : Fam M → S.Basis → ℂ) (s : Sec) (l : Log M Sec) (h : Apart s l) :
    infl R (swaps s l) ≤ (l.map fun r => infl R (sw r.1.key (r.1.z s) r.2)).sum := by
  induction l with
  | nil => simp [infl, swaps]
  | cons r l ih =>
    have h' := List.pairwise_cons.1 h
    have c := sw_comm (swaps_fix s l (zin s r) fun x m => (h'.1 x m).1) (swaps_fix s l (snd r) fun x m => (h'.1 x m).2)
    rw [swaps, c, List.map_cons, List.sum_cons]
    exact (infl_mul R c.symm (sw_sw ..)).trans (add_le_add_right (ih h'.2) _)
/-- The answer that an entry's second point gives under `P`. -/
def told (s : Sec) (P : Fam M) (r : Done M Sec) : Done M Sec := ⟨r.1, r.1.turn s (P _ r.2) + r.1.lam s⟩
theorem planted_told (s : Sec) (P : Fam M) (l : Log M Sec) (h : Apart s l) : planted s (l.map (told s P)) P = P * swaps s l := by
  induction l with
  | nil => simp [planted, swaps]
  | cons r l ih =>
    have h' := List.pairwise_cons.1 h
    have f := pt_mk.1 (swaps_fix s l (snd r) fun x m => (h'.1 x m).2)
    rw [List.map_cons, planted, ih h'.2, swaps, mul_assoc]
    congr 3
    refine (Equiv.symm_apply_eq _).2 ?_
    show (r.1.turn s).symm (r.1.turn s (P _ r.2) + r.1.lam s - r.1.lam s) = P _ (swaps s l _ r.2)
    rw [f, add_sub_cancel_right, Equiv.symm_apply_apply]
theorem swaps_zin (s : Sec) (l : Log M Sec) (h : Apart s l) : ∀ r ∈ l, pt (swaps s l) (zin s r) = snd r := by
  induction l with
  | nil => nofun
  | cons r l ih =>
    have h' := List.pairwise_cons.1 h
    intro x m
    rw [swaps, pt_mul]
    rcases List.mem_cons.1 m with rfl | m
    · rw [pt_sw, zin, Equiv.swap_apply_left]; exact swaps_fix s l _ fun y m => (h'.1 y m).2
    · rw [sw_fix (h'.1 x m).1.1 (h'.1 x m).2.1, ih h'.2 x m]
end Vrf.Qrom.Keyed
