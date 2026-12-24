import Vrf.Vole.Proof.Hide.Once
import Vrf.Vole.Proof.Hide.CountCrowd
import Vrf.Vole.Proof.Hide.CountClash
/-! # More than t statements share a hashed salt -/
noncomputable section
namespace Vrf.Vole
open Classical Common Fintype Gadget Shape Function
open scoped ENNReal
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)}
def Pt.isSalt : Pt R X → Bool | .salt .. => true | _ => false
theorem Only.calls {Z α : Type} {V : Z → Type} {o : Z → Bool} {p : Prog Z V α} (h : Only (o · = false) p) : Law.Calls o p 0 := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b (h b)
  | ask z k ih => exact ⟨by simp [h.1], fun v => by simpa using ih v (h.2 v)⟩
theorem sets_mono (ρ c n k m) : sets ρ c n (k + 1) ≤ sets ρ c (n + m) (k + 1) := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih.trans le_self_add
namespace Setup
/-- The arguments of the salt that the log maps to σ. -/
def roots (L : Lg R X) (σ : X.Salt) : Finset (R.St × X.Sent) :=
  (L.filterMap fun | ⟨.salt s a, v⟩ => if v = σ then some (s, a) else none | _ => none).toFinset
theorem mem_roots {L : Lg R X} {σ s a} : (s, a) ∈ roots L σ ↔ ⟨.salt s a, σ⟩ ∈ L := by
  simp only [roots, List.mem_toFinset, List.mem_filterMap]
  refine ⟨fun ⟨⟨z, v⟩, h, e⟩ => ?_, fun h => ⟨_, h, by simp⟩⟩
  cases z with
  | salt s' a' =>
    by_cases c : v = σ
    · simp only [if_pos c, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact c ▸ h
    · simp [c] at e
  | _ => cases e
def load (t : ℕ) (L : Lg R X) (m : ℕ) : ℝ≥0∞ := ∑ σ, sets (card X.Salt : ℝ≥0∞)⁻¹ (roots L σ).card m (t + 1)
theorem load_mono (t) (L : Lg R X) (n m) : load t L n ≤ load t L (n + m) := Finset.sum_le_sum fun _ _ => sets_mono ..
theorem load_step (t m) {L : Lg R X} {T} (h : Nizk.Mirror L T) (z) :
    mean (ro Pt.law z T) (fun r => load t (⟨z, r.1⟩ :: L) m) ≤ load t L (m + z.isSalt.toNat) := by
  have same {v} (e : (∀ s a, z ≠ .salt s a) ∨ ⟨z, v⟩ ∈ L) : load t (⟨z, v⟩ :: L) m = load t L m := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 2; ext ⟨s, a⟩
    rw [mem_roots, mem_roots, List.mem_cons, or_iff_right_iff_imp]
    intro c; rcases e with e | e
    · exact (e s a (congrArg Sigma.fst c).symm).elim
    · exact c ▸ e
  by_cases c : ∀ s a, z ≠ .salt s a
  · exact mean_le _ fun r _ => (same (.inl c)).trans_le (load_mono ..)
  obtain ⟨s, a, rfl⟩ : ∃ s a, z = .salt s a := by simpa using c
  rcases e : T (.salt s a) with _ | v
  · rw [ro_none _ e, mean_map]
    refine (mean_mono _ (g' := fun v => ∑ σ, (sets (card X.Salt : ℝ≥0∞)⁻¹ (roots L σ).card m (t + 1) +
      ind (v = σ) * sets (card X.Salt : ℝ≥0∞)⁻¹ (roots L σ).card m t)) fun v _ => Finset.sum_le_sum fun σ _ => ?_).trans ?_
    · by_cases b : v = σ
      · subst b
        have : roots (⟨.salt s a, v⟩ :: L) v = insert (s, a) (roots L v) := by
          ext ⟨s', a'⟩; simp [mem_roots]
        rw [this, ind_pos rfl, one_mul, ← sets_succ, Finset.card_insert_of_notMem]
        rw [mem_roots]; intro c; have := h.1 _ c; rw [e] at this; cases this
      · have : roots (⟨.salt s a, v⟩ :: L) σ = roots L σ := by
          ext ⟨s', a'⟩; rw [mem_roots, mem_roots, List.mem_cons, or_iff_right]
          intro c; cases c; exact b rfl
        rw [this]; exact le_self_add
    · rw [mean_sum]
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [mean_add, mean_const, mean_mul_const, mean_ind_eq]
      exact le_of_eq (congrArg (_ + · * _) (unif_apply _))
  · rw [ro_some _ e, mean_pure]
    obtain ⟨⟨z, v'⟩, hy, rfl⟩ := h.2 (.salt s a) (by rw [e]; simp)
    obtain rfl : v' = v := Option.some.inj ((h.1 _ hy).symm.trans e)
    exact (same (.inr hy)).trans_le (load_mono ..)
theorem load_run (t m) {β : Type} {p : Run X R β} {k} (hp : Law.Calls Pt.isSalt p k) {L : Lg R X} {T} (h : Nizk.Mirror L T) :
    mean (lawWith (ro Pt.law) (Nizk.record p L) T) (fun r => load t r.1.2 m) ≤ load t L (m + k) := by
  induction p generalizing k L T with
  | ret a => exact (mean_pure ..).trans_le (load_mono ..)
  | draw l f ih => exact (mean_bind ..).trans_le (mean_le _ fun b hb => ih b (hp b hb) h)
  | ask z f ih =>
    refine (mean_bind ..).trans_le ((mean_mono _ fun r hr => ih r.1 (hp.2 _) (h.step _ hr)).trans ((load_step t _ h z).trans ?_))
    have := hp.1
    rw [show m + (k - z.isSalt.toNat) + z.isSalt.toNat = m + k by omega]
variable {ζ : Ending X} {A : Setup R X ζ}
theorem fresh_salts (s) : Law.Calls Pt.isSalt (A.fresh s) 1 := by
  refine lawCalls_bind (a := 0) (only_nonce (D := (·.isSalt = false))).calls fun sent => lawCalls_bind (a := 1) (b := 0) ?_ fun σ => Only.calls fun p => ?_
  · unfold Setup.O hashed; dsimp only; split <;> first | trivial | exact ⟨le_rfl, fun _ => trivial⟩
  show Only _ (match A.F.found p with | some (i, c) => _ | _ => _)
  split
  · refine only_bind (only_sample _) fun o => only_bind (only_sample _) fun d =>
      only_bind ((A.Y.regrow_only ..).mono fun _ ⟨_, _, e, _⟩ => e ▸ rfl) fun y => ?_
    rcases y with _ | y
    · trivial
    refine only_bind ?_ fun _ => only_bind (A.only_labels (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) ..) fun _ => trivial
    exact only_bind (only_allD fun _ => only_ite (fun _ => trivial) fun _ => only_call rfl) fun _ =>
      only_bind (only_all fun _ => only_call rfl) fun _ => only_bind (only_call rfl) fun _ =>
      only_bind (only_call rfl) fun _ => only_bind (only_call rfl) fun _ =>
      only_bind (ζ.only_rounds (fun _ _ => rfl) (fun _ _ _ => rfl) ..) fun _ => only_bind (ζ.only_chi rfl) fun _ =>
      only_bind (ζ.only_third rfl) fun _ => trivial
  · trivial
/-- More than t arguments of the salt have one answer. -/
def crowdSalt (r : A.End) : Prop := ∃ σ, A.t < (roots r.2.log σ).card
theorem crowdSalt_rare (hU : A.U.Direct A.x A.a) :
    A.Rare (fun _ r => ind (crowdSalt r)) fun q n => (q + n).choose (A.t + 1) / card X.Salt ^ A.t := fun G α RG E B q n hB => by
  refine (A.Γ.potential Pt.law 0 q (Inv := fun _ _ _ => True) (f := fun L t => ind (crowdSalt (L, t)))
    (Ψ := fun q n _ t _ => load A.t t.log (q + n)) (fun q n L t T z h _ => ?_) (fun q n L t T s w h _ _ => ?_)
    (fun _ _ _ _ _ _ _ => Hop.leaves_true _) (fun _ _ _ _ => trivial) (fun _ _ _ _ _ => load_mono _ _ _ 1)
    (fun q n L t _ _ _ => ?_) E B hB (by simp) trivial).trans ?_
  · rw [show q + 1 + n = q + n + 1 by omega]
    unfold Nizk.System.query
    rcases A.Γ.set t.sim z with _ | v
    · simp only [mean_lawWith_map, lawWith_call, if_true]
      refine (load_step A.t _ h.1 z).trans ?_
      cases z.isSalt
      exacts [load_mono _ _ _ 1, le_rfl]
    · exact (mean_pure ..).trans_le (load_mono _ _ _ 1)
  · rcases simulate_same hU s t.sim with ⟨y, hy, o, e⟩ | ⟨no, e⟩
    · rw [show A.Γ.simulate s t.sim = _ from e]
      exact (mean_pure ..).trans_le (load_mono _ _ _ 1)
    · have := e.serve (fun z L => (fun v => (v, (⟨z, v⟩ :: L : Lg R X))) <$> call z) t.log _ (ro Pt.law) T
      erw [this, serve_map, mean_lawWith_map]
      exact load_run A.t (q + n) (fresh_salts s) h.1
  · by_cases h : crowdSalt (L, t)
    · obtain ⟨a, ha⟩ := h
      refine (ind_le_one _).trans (le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ a)))
      exact le_trans (by exact_mod_cast Nat.choose_pos ha) (choose_le_sets ..)
    · rw [ind_neg h]; exact zero_le
  · show ∑ _a : X.Salt, sets _ 0 (q + n) (A.t + 1) ≤ _
    have h0 : (card X.Salt : ℝ≥0∞) ≠ 0 := by simp
    rw [sets_start, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, pow_succ, mul_left_comm, mul_left_comm (card X.Salt : ℝ≥0∞),
      ENNReal.mul_inv_cancel h0 (by simp), mul_one, ← ENNReal.inv_pow, ← div_eq_mul_inv]
/-- With one proof for each statement and a hashed salt, the proofs under σ have distinct arguments of the salt. -/
theorem Tidy.under_salt {Q N q n} {r : A.End} (T : Tidy Q N q n r) (o : A.co.once) (h : A.sa = .hashed) (c : ¬ crowdSalt r) (σ) :
    under r σ ≤ A.t := by
  refine le_trans ?_ (not_lt.1 fun e => c ⟨σ, e⟩)
  let l := r.sim.filter fun y => ∃ m ∈ y.2, m.σ = σ
  have nd : (l.map fun y => A.U.st y.1).Nodup := List.pairwise_map.2 ((T.apart o).sublist List.filter_sublist)
  rw [under, List.countP_eq_length_filter, ← List.length_map (fun y => A.U.st y.1), ← List.toFinset_card_of_nodup nd]
  refine le_trans (Finset.card_le_card fun s hs => ?_) (Finset.card_image_le (f := Prod.fst))
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hs)
  obtain ⟨hy', e⟩ := List.mem_filter.1 hy
  obtain ⟨m, hm, rfl⟩ := of_decide_eq_true e
  have := (T.salted y hy' m hm).1
  simp only [Salted, h] at this
  exact Finset.mem_image.2 ⟨_, mem_roots.2 this, rfl⟩
end Setup
end Vrf.Vole
