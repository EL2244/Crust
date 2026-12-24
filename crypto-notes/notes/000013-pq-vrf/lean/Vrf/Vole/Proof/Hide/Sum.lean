import Vrf.Vole.Proof.Hide.Top
import Vrf.Vole.Proof.Hide.Once
import Vrf.Vole.Proof.Hide.CountClash
import Vrf.Vole.Proof.Hide.CountCrowd
/-! # The sum of the rare events -/
noncomputable section
namespace Vrf.Vole.Setup
open Classical Common Fintype
open scoped ENNReal
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {ζ : Ending X} {A : Setup R X ζ}
theorem Rare.add {f g a b} (h : A.Rare f a) (h' : A.Rare g b) : A.Rare (fun n r => f n r + g n r) fun q n => a q n + b q n :=
  fun G α RG E B q n hB => (mean_add ..).trans_le (add_le_add (h G α RG E B q n hB) (h' G α RG E B q n hB))
theorem Rare.mono {f a b} (h : A.Rare f a) (e : ∀ q n, a q n ≤ b q n) : A.Rare f b :=
  fun G α RG E B q n hB => (h G α RG E B q n hB).trans (e q n)
theorem rare_zero {f} (e : ∀ n r, f n r = 0) : A.Rare f fun _ _ => 0 := fun _ _ _ _ _ _ _ _ => mean_le _ fun _ _ => (e ..).le
variable [ζ.Fine] (hS : S.Exact) (hR : R.Graded (S.dm + 1)) (hU : A.U.Direct A.x A.a) (hc : A.co.Unkeyed) {γ : ℝ≥0∞} (hG : A.Y.Guards A.path γ)
include hS hR hU hc hG
/-- Off an event lost, at most t proofs share a salt. Then the slack is at most the chances of lost, of a stall, of a used digest,
of a meeting of proofs, and t q γ. -/
theorem hides_of {lost : A.End → Prop} {a b c d : ℕ → ℕ → ℝ≥0∞} {ε : ℕ → ℕ → ℝ}
    (few : ∀ q n r, Tidy q n 0 0 r → ¬ lost r → Few r.sim) (ha : A.Rare (fun _ r => ind (lost r)) a)
    (hb : A.Rare (fun _ r => ind (stuck r)) b) (hc' : A.Rare (fun _ r => ind (clash r)) c)
    (hd : A.Rare (fun n r => mean (unif (A.Ω n)) fun ω => ind (meet r ω ∧ ¬ lost r ∧ ¬ stuck r)) d)
    (pos : ∀ q n, 0 ≤ ε q n) (sum : ∀ q n, a q n + b q n + c q n + d q n + q * (A.t * γ) ≤ .ofReal (ε q n)) : A.Γ.Hides Pt.law ε := by
  intro G RG E B q n hB
  refine (veiling A hS hR hU hc n).slack E B hB.2 inv_start (pos q n) (le_trans ?_ (sum q n))
  refine le_trans ?_ (add_le_add_left ((((ha.add hb).add hc').add hd) G _ RG E B q n hB) _)
  rw [← mean_add_const]
  refine mean_mono _ fun r hr => ?_
  have T := tidy hU E B hB r hr
  by_cases l : lost (r.1.2, r.2)
  · exact (mean_ind_le_one ..).trans ((ind_pos l).ge.trans (by simp only [add_assoc]; exact le_self_add))
  by_cases s : stuck (r.1.2, r.2)
  · exact (mean_ind_le_one ..).trans ((ind_pos s).ge.trans (le_add_self.trans (le_self_add.trans (le_self_add.trans le_self_add))))
  by_cases k : clash (r.1.2, r.2)
  · exact (mean_ind_le_one ..).trans ((ind_pos k).ge.trans (le_add_self.trans (le_self_add.trans le_self_add)))
  refine le_trans ?_ (add_le_add le_add_self ((ghost_le hG (r.1.2, r.2) (few _ _ _ T l) T.made).trans (by gcongr; exact T.asked)))
  refine le_trans (mean_ind_mono _ fun ω _ h => ?_) (mean_ind_or_le ..)
  exact (((bad_parts hG hU hc (r.1.2, r.2) ω (few _ _ _ T l) T.align T.rel h.1 h.2).resolve_left s).resolve_left k).imp_left
    fun m => ⟨m, l, s⟩
omit hS hR hU hc hG
omit [ζ.Fine]
theorem inv_le {k : ℕ} {M : ℝ} (h0 : 0 < M) (h : M ≤ k) : (k : ℝ≥0∞)⁻¹ ≤ .ofReal (1 / M) := by
  rw [one_div, ENNReal.ofReal_inv_of_pos h0, ENNReal.inv_le_inv, ← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal h
theorem share_le {L M : ℝ} {ε : ℝ≥0∞} (h0 : 0 < M) (hL : 1 ≤ L) (hε : ε ≤ .ofReal (2 / L)) (f : A.co = .fresh)
    (h : Apart A.sa A.co L M) : A.saltShare * ε ≤ 4 * .ofReal (1 / M) := by
  have p : (0 : ℝ) < card X.Sent := by exact_mod_cast card_pos
  have one (h : M ≤ card X.Sent * L) : (card X.Sent : ℝ≥0∞)⁻¹ * ε ≤ 2 * .ofReal (1 / M) := by
    refine (mul_le_mul' (inv_le p le_rfl) hε).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_mul_div_comm, one_mul, mul_one_div]; gcongr
  have two : ε ≤ 2 := hε.trans (by rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal (div_le_self (by norm_num) hL))
  rw [saltShare, add_mul, show (4 : ℝ≥0∞) = 2 + 2 by norm_num, add_mul]
  rw [f] at h
  rcases e : A.sa with _ | e' | e' <;> rw [e] at h
  · exact add_le_add (one h.2) (by rw [mul_comm 2]; exact mul_le_mul' (inv_le h0 h.1) two)
  · exact add_le_add (one h.2) (by simp)
  · exact add_le_add (one h) (by simp)
theorem counts (q n v m : ℕ) (h : 2 * m + 16 ≤ v) :
    (q + n * v) ^ 2 + n * ((m + 4) * (q + n * v) + n) + n * (q + n * v + n * v) * 4 ≤ 4 * (q + 2 * n * v) ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  ring_nf; omega
theorem nv_ge : 2 * R.more + 16 ≤ nv S R := by unfold nv; omega
theorem collide_le {M : ℝ} (h0 : 0 < M) (hs : A.Short (nv S R)) (h : A.sa = .hashed → M ≤ card X.Salt) :
    A.Rare (fun _ r => ind (collide r)) fun q n => (q + n * nv S R) ^ 2 * .ofReal (1 / M) := by
  by_cases e : A.sa = .hashed
  · exact (collide_rare A _ hs).mono fun q n => mul_le_mul_right (inv_le h0 (h e)) _
  · exact (rare_zero fun _ _ => ind_neg fun c => e c.1).mono fun _ _ => zero_le
theorem total {a b g M : ℝ} {q n t v m : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : 0 ≤ g) (h0 : 0 < M) (h : 2 * m + 16 ≤ v) :
    ((q + n * v : ℝ≥0∞) ^ 2 * .ofReal (1 / M) + .ofReal a) + n * .ofReal b + n * ((m + 4) * (q + n * v) + n) * .ofReal (1 / M) +
      n * (q + n * v + n * v) * (4 * .ofReal (1 / M)) + q * (t * .ofReal g) ≤
    .ofReal (t * q * g + a + n * b + 4 * (q + 2 * n * v) ^ 2 / M) := by
  have := mul_le_mul_left (Nat.cast_le (α := ℝ≥0∞).2 (counts q n v m h)) (.ofReal (1 / M))
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) ha, div_eq_mul_one_div (4 * _), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (p := 4 * _) (by positivity),
    show (4 * (q + 2 * n * v) ^ 2 : ℝ) = (4 * (q + 2 * n * v) ^ 2 : ℕ) by push_cast; rfl]
  simp only [ENNReal.ofReal_natCast]
  refine le_trans (le_of_eq ?_) (add_le_add_right this _)
  push_cast; ring
include hS hR hU hc in
theorem hides [ζ.Fine] {g L M : ℝ} {ε : ℝ≥0∞} (hg : 0 ≤ g) (hG : A.Y.Guards A.path (.ofReal g)) (meet : A.Meet) (ht : 0 < A.t) (h0 : 0 < M)
    (hs : A.Short (nv S R)) (hL : 1 ≤ L) (hε : ε ≤ .ofReal (2 / L)) (sp : A.Y.Spread ε) (ap : Apart A.sa A.co L M)
    (hD : M ≤ card X.D) (hC : M ≤ card S.Com ^ S.τ) : A.Γ.Hides Pt.law fun q n =>
      A.t * q * g + shared A.co n A.t + n * A.F.stuck + 4 * (q + 2 * n * nv S R) ^ 2 / M := by
  have st : 0 ≤ A.F.stuck := ENNReal.toReal_nonneg
  have sh (n) : 0 ≤ shared A.co n A.t := by unfold shared; split <;> positivity
  have cl := clash_rare A _ _ hU hs (inv_le h0 hD) (by exact_mod_cast inv_le (k := card S.Com ^ S.τ) h0 (by exact_mod_cast hC))
  have room : A.sa = .hashed → M ≤ card X.Salt := fun e => by
    rw [e] at ap
    rcases e' : A.co with _ | _ | _ <;> rw [e'] at ap
    exacts [ap, ap, ap.1]
  have co := collide_le h0 hs room
  by_cases f : A.co = .fresh
  · refine hides_of hS hR hU hc hG (lost := fun r => collide r ∨ crowd r) (fun q n r T l => T.under_fresh (l ∘ .inl) (l ∘ .inr))
      (fun G α RG E B q n hB => (mean_mono _ fun _ _ => ind_or_le ..).trans ((co.add (crowd_rare A hU f)) G α RG E B q n hB))
      (stuck_rare A hU) cl (fun G α RG E B q n hB => (mean_mono _ fun _ _ => mean_ind_mono _ fun _ _ h => ⟨h.1, h.2.1 ∘ .inl⟩).trans
        (meet _ _ hU hs f sp G α RG E B q n hB)) (fun q n => by have := sh n; positivity) fun q n => ?_
    refine le_trans ?_ (total (sh n) st hg h0 nv_ge)
    rw [mul_assoc _ A.saltShare]
    refine add_le_add_left (add_le_add (add_le_add_left (add_le_add_left (add_le_add_right ?_ _) _) _)
      (mul_le_mul_right (share_le h0 hL hε f ap) _)) _
    · rw [f, shared, ENNReal.ofReal_div_of_pos (by have := card_pos (α := X.Sent); positivity), ENNReal.ofReal_natCast,
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
  · have o : A.co.once := by cases e : A.co <;> simp_all [Coins.once]
    have nm : A.Named := fun e h => by
      rw [h] at ap
      rcases e' : A.co with _ | _ | _ <;> rw [e'] at ap
      exacts [ap, ap, f e']
    refine hides_of hS hR hU hc hG (lost := collide) (fun q n r T l => T.under_once o nm l ht) co (stuck_rare A hU) cl
      (meet_once hU o nm) (fun q n => by have := sh n; positivity) fun q n => ?_
    refine le_trans ?_ (total (sh n) st hg h0 nv_ge)
    gcongr
    exacts [le_self_add, zero_le]
end Vrf.Vole.Setup
