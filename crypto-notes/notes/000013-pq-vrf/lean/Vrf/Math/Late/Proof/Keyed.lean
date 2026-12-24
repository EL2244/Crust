import Vrf.Math.Late.Proof.Desk
import Vrf.Math.Late.Proof.Overwrite
/-! # Coins under a key -/
noncomputable section
namespace Vrf.Late
open Classical Common Common.Subgaussian Vrf.Nizk Vrf.Qrom Function
open scoped ENNReal
open Vrf.Math (fixed_pure fixed_seq fixed_call fixed_sample)
variable {G Z St P K A α : Type} {RG : G → Type} {V : Z → Type}

def answer (side : Table RG) (g : Table V) : (c : Ask G Z St Unit) → c.Reply RG V P
  | .other x => side x | .hash z => g z | .prove .. => none
theorem host_counter (side : Table RG) (once : Prop) (rep : A → Option P) (look look' : Notes St A → Table V) (sv) :
    host oracles (fun x l => answer side (look l) x) (counter side once rep look' sv) = counter side once rep look sv := by
  funext x l; cases x <;> rfl
theorem one_key_of {U Key : Type} [Fintype U] [Fintype Key] [Nonempty Key] (u : U) (k : Key) :
    mean (unif (U → Key)) (fun κ => ind (κ u = k)) = .ofReal (1 / Fintype.card Key) := by
  have : unif (U → Key) = pi fun _ => unif Key := by
    ext κ; simp [pi_apply, ENNReal.inv_pow]
  rw [this, Tape.pi_update _ u]
  simp only [update_self, mean_const, mean_ind_eq, unif_apply]
  rw [one_div, ENNReal.ofReal_inv_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast]

theorem keyedCost {U Key X : Type} [Fintype Z] [Fintype U] [Fintype Key] [Nonempty Key] (side : Table RG) (ν : (z : Z) → PMF (V z)) (ξ : PMF X)
    (kp : Key → St → Z) (rd : (κ : Key) → (s : St) → V (kp κ s) → X) (owner : St → U) (f : Table V → St → X → PMF (Out V P K))
    (p : Asker RG V St Unit P Prop) {j q d h : ℕ} (cnt : Plays j q d h p) (inj : ∀ κ s κ' s', kp κ s = kp κ' s' → κ = κ' ∧ s = s')
    (law : ∀ κ s, (ν (kp κ s)).map (rd κ s) = ξ) (apart : ∀ g g' s x, (∀ z, (∀ κ s, z ≠ kp κ s) → g z = g' z) → f g s x = f g' s x) :
    |won ((unif (U → Key)).bind fun κ => play side True (pi ν) (fun g s => f g s (rd _ s (g (kp (κ (owner s)) s)))) p) -
      won (play side True (pi ν) (fun g s => ξ.bind (f g s)) p)| ≤ cost j q d h (1 / Fintype.card Key) := by
  let pos (κ : U → Key) (s : St) := kp (κ (owner s)) s
  let sv (ω : (U → Key) × Table V × Table V) (s : St) (_ : Book V St P K) := f ω.2.1 s (rd _ s (ω.2.2 (pos ω.1 s)))
  have fresh (κ g) {β : Type} (p : Asker RG V St Unit P β) (φ : β × Book V St P K → ℝ≥0∞) :
      mean (pi ν) (fun B => mean (lawWith (counter side True (·.reply) (view · g) (sv (κ, g, B))) p []) φ) =
        mean (lawWith (desk side True g fun s => ξ.bind (f g s)) p []) φ := by
    rw [desk_eq, ← tape_fresh ν (sv := fun s _ => take ν False (pos κ s) >>= fun v => sample (f g s (rd _ s v)))
      (Inv := fun l T => ∀ s, New True s l → T (pos κ s) = none) (fun _ _ => rfl) (fun s l T n i r hr s' n' => ?_)
      fun s l T n i ψ => ?_]
    · simp only [take, if_false, fixed_seq, fixed_call, fixed_sample, PMF.pure_bind]; rfl
    · rw [take_law _ fun _ => i s n] at hr
      obtain ⟨v, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
      rw [(mem_lawWith_sample.1 hr).2, if_neg id, update_of_ne fun e => n' trivial _ List.mem_cons_self (inj _ _ _ _ e).2.symm]
      exact i s' fun o y hy => n' o y (List.mem_cons_of_mem _ hy)
    · simp only [take_law _ fun _ => i s n, mean_bind, mean_lawWith_sample, ← law (κ (owner s)) s, mean_map]; rfl
  have := coreCost ((unif (U → Key)).bind fun κ => (pi ν).bind fun g => (pi ν).map (κ, g, ·)) []
    (fun ω x l => answer side (view l (patch (Placed (pos ω.1)) ω.2.2 ω.2.1)) x) (fun ω x l => answer side (view l ω.2.1) x)
    (fun ω => counter side True (·.reply) (view · ω.2.1) (sv ω)) p (fun _ y _ => y) (ε := 1 / Fintype.card Key) (by positivity)
    (fun ω x l _ ho => by cases x <;> first | rfl | exact (ho rfl).elim) (fun p => ?_) cnt.counted
  · simp only [host_counter, mean_bind, mean_map, fresh, mean_const] at this
    convert this using 4
    · simp only [won, play, mean_bind]
      refine congrArg _ (congrArg _ (funext fun κ => (mean_patch ν (Placed (pos κ)) _).symm.trans ?_))
      refine congrArg _ (funext fun g => congrArg _ (funext fun B => ?_))
      rw [desk_eq]
      congr 3; funext s _
      rw [apart (patch (Placed (pos κ)) B g) g s _ fun z hz => if_neg fun ⟨s, e⟩ => hz _ s e.symm,
        show patch (Placed (pos κ)) B g (kp (κ (owner s)) s) = _ from if_pos ⟨s, rfl⟩]
    · simp only [won, play, mean_bind]
  · simp only [host_counter, mean_bind, mean_map]
    refine le_trans (b := mean (unif (U → Key)) fun κ => mean (pi ν) fun g => mean (lawWith (desk side True g fun s => ξ.bind (f g s)) p [])
      fun r => ind (∃ s, r.1 = .hash (pos κ s))) (mean_mono _ fun κ _ => mean_mono _ fun g _ => ?_) ?_
    · rw [← fresh κ g]
      refine mean_mono _ fun B _ => mean_ind_mono _ fun ⟨x, l⟩ _ e => ?_
      cases x with
      | hash z =>
        by_contra n
        exact e.2.2 (congrArg (Option.getD _) (if_neg fun ⟨s, h⟩ => n ⟨s, congrArg _ h.symm⟩))
      | _ => exact (e.2.2 rfl).elim
    · rw [mean_comm]
      refine mean_le _ fun g _ => ?_
      rw [mean_comm]
      refine mean_le _ fun r _ => ?_
      by_cases e : ∃ k s, r.1 = .hash (kp k s)
      · obtain ⟨k, s, e⟩ := e
        refine (mean_ind_mono _ fun κ _ ⟨s', e'⟩ => ?_).trans (one_key_of (owner s) k).le
        obtain ⟨h, rfl⟩ := inj _ _ _ _ (Ask.hash.inj (e.symm.trans e'))
        exact h.symm
      · exact (mean_le _ fun κ _ => (ind_neg fun ⟨s, e'⟩ => e ⟨_, s, e'⟩).le).trans zero_le
theorem Proof.keyed : Keyed := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ side ν ξ kp rd owner f p _ _ _ _ cnt inj law apart =>
  (keyedCost side ν ξ kp rd owner f p cnt inj law apart).trans cost_le
end Vrf.Late
