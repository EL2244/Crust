import VrfRefine.Rotatable.Proof.Privacy.Fronts
/-! # Theorem 2, from the model to the crate -/
noncomputable section
namespace VrfRefine.Rotatable.Play
open Classical Aeneas Aeneas.Std Result Aeneas.Std.WP rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Common
open Vrf.Math (F320)
open Rust (bytes unbytes)
open Vrf.Nizk MeasureTheory
open Vrf.Core (anyOf)
open Vrf.Math (frac frac_mono frac_pi frac_nonneg frac_not)
variable {cap c : ℕ}

theorem stuck_fewer (hc : 137 ≤ cap) (h2 : c ≤ 2 ^ 32) : ((lookup (cap := cap) false 0 true).faker c).stuck ≤ (1 - 7 / 2 ^ 16) ^ c := by
  let E (i : ℕ) (v : Fin (2 ^ cap)) := (Form.pass i (v.val % 2 ^ 137)).filter (Form.seeds ·.2 ≤ 106) = none
  rw [show (7 / 2 ^ 16 : ℝ) = 1 / 2 ^ 9 * (7 * 2 ^ 114 / 2 ^ 121) by norm_num]
  refine (chance_frac fun p : Fin (2 ^ 32) → Fin (2 ^ cap) => ((lookup (cap := cap) false 0 true).faker c).found p = none).trans_le
    ((frac_mono fun p a (i : Fin c) => ?_).trans ((Even.pick (e := Fin.castLE h2) (Fin.castLE_injective h2) fun y => ∀ i : Fin c, E i (y i)).trans_le ?_))
  · have := List.findSome?_eq_none_iff.1 a i (List.mem_range.2 i.2)
    rwa [show Fin.ofNat _ i.val = Fin.castLE h2 i from Fin.ext (Nat.mod_eq_of_lt (i.2.trans_le h2))] at this
  rw [frac_pi fun (i : Fin c) v => E i v]
  refine (Finset.prod_le_prod₀ (fun _ _ => frac_nonneg _) fun (i : Fin c) _ => le_sub_comm.1 ((Back.share hc i).trans_eq (frac_not (E i)))).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
theorem pr_either {p p' : Run cap Prop} (n : NoDraw p) (n' : NoDraw p') :
    (Env.random (law cap)).Pr (p >>= fun a => (a ∨ ·) <$> p') ≤ (Env.random (law cap)).Pr p + (Env.random (law cap)).Pr p' := by
  refine (Vrf.Core.Proof.pr_le_sum (Vrf.Core.Proof.whole_tabled (Vrf.Core.Proof.whole_random _) _) _ (fun b : Bool => cond b p p') fun g => ?_).trans_eq
    (Fintype.sum_bool _)
  rw [Fintype.sum_bool, fixed_eq_val g (noDraw_bind n fun _ => noDraw_map _ n'), cond_true, cond_false, fixed_eq_val g n, fixed_eq_val g n', val_bind, val_map]
  by_cases a : val g p <;> by_cases b : val g p' <;> simp [a, b]
theorem private_of (th : Theorem2) (V : ForAll Verifies) (E : ForAll Evaluates) (P : ForAll Proves) (Ro : ForAll Rotates) : InRom Private := by
  intro cap F hc hF h long N _ D t c q n cut A hD ht h2 cu fit b B
  obtain ⟨M, hM⟩ : ∃ M, M = 2 ^ 128 := ⟨_, rfl⟩
  obtain ⟨M', hM'⟩ : ∃ M, M = 2 ^ 256 := ⟨_, rfl⟩
  refine ⟨(counts_kept (fit b)).1, (counts_kept (fit b)).2.1, (counts_kept (fit b)).2.2, ?_⟩
  have z := th Octets cap h long N D t c q n (recut cut) (lift long A) (by omega) ht h2 (fun l s m => by
    obtain ⟨r, a, rfl⟩ := List.mem_map.1 m
    have := List.map_subset (Prod.map lab lab) (cu _ _ a)
    rwa [List.map_map, show List.map (Prod.map lab lab ∘ Prod.map unlab unlab) l = l from
      (List.map_congr_left fun x _ => Prod.ext (lab_unlab _) (lab_unlab _)).trans (List.map_id _)] at this) fun b => (counts_kept (fit b)).1
  have st := mul_le_mul_of_nonneg_left (stuck_fewer (cap := cap) (by omega) h2) (Nat.cast_nonneg n)
  have r₁ : (Env.random (law cap)).Pr (anyOf (.range M) barred) ≤ 1 / 2 ^ 192 := (pr_anyOf _ noDraw_barred (pr_barred (by omega))).trans_eq (by
      rw [List.length_range, hM, show 320 = 128 + 192 from rfl, pow_add, Nat.cast_pow, Nat.cast_ofNat]; field_simp)
  have rare := (pr_either (noDraw_anyOf noDraw_barred (.range M)) noDraw_slow).trans (add_le_add r₁ (pr_slow (cap := cap) (c := c) (by omega) M'))
  have near (b) := mean_near (f := fun g => (Env.fixed g).Pr (directory long D cut (F g) b A)) (p' := played (byModel (long := long) h D t c) cut b A)
    (fun g => by rw [Env.Pr, Env.Pr, Env.law_fixed, Env.law_fixed, code_eq (X := F g) h (V cap g _ long hc (hF g)) (E cap g _ · hc (hF g))
      (P cap g _ · hc (hF g)) (Ro cap g _ · hc (hF g))])
    (noDraw_bind (noDraw_anyOf noDraw_barred _) fun _ => noDraw_map _ noDraw_slow) (fun g a => by
      rw [val_bind, val_map, not_or] at a
      exact model_eq h (fun s l k => a.1 ((val_anyOf ..).2 ⟨s, List.mem_range.2 (hM ▸ l), k⟩)) (hM' ▸ a.2) hD h2 cut b A) le_rfl le_rfl rare
  have far (b) := abs_sub_le_iff.1 (to_world (cap := cap) (by omega) (fun w => fronts (D := D) (t := t) (c := c) (long := long) h w (by omega) cu b A)
    (lawCalls_map _ (calls_alpha (q := q) h (by
      convert (fit b).1 using 1; funext x; rcases x with ((_ | _) | _) | _ | _ | _ | _ <;> rfl) fun _ => none)))
  simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin, Nat.cast_add] at far
  rw [hM', Nat.cast_pow, Nat.cast_ofNat] at near
  have i := (near (!b)).2.1
  refine ⟨(near b).1.1.add i, (integral_add (near b).1.1 i).trans_le ?_⟩
  have N0 : (0 : ℝ) ≤ 2 * (N + 1) := by positivity
  have := mul_le_mul_of_nonneg_left st N0
  have a₁ := (near b).1.2; have a₂ := (near (!b)).2.2; have a₃ := far b; have a₄ := far (!b)
  rw [abs_sub_le_iff] at z
  simp only [Bytes.hiding2] at z
  simp only [blur, tells, keyBits]
  cases b <;> simp only [Bool.not_true, Bool.not_false] at * <;> linarith [z.1, z.2, a₃.1, a₄.2]
end VrfRefine.Rotatable.Play
