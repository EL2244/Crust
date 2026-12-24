import Vrf.Symmetric.Sharp.Proof.Mask
import Vrf.Symmetric.Proof.Ends
/-! # The chance that a call meets an entry of the owner -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Vrf.Symmetric.Sharp
open Classical Common Vrf.Core Function Fintype Vrf.Symmetric.Ideal Vole Qrom
open scoped ENNReal
variable {Z G K α : Type} {V : Z → Type} {RG : G → Type} {M : Mode V RG K} {Act Peek : Type} {Ans : Act → Type} {Seen : Peek → Type}
  {ν : (z : Z) → PMF (V z)} {E : Env G RG}

theorem share' {β : Type} (f : M.Key → β) (a : β) {m : ℕ} (h : {k | f k = a}.ncard ≤ m) :
    mean (unif M.Key) (fun k => ind (f k = a)) ≤ m / card M.Key :=
  mean_unif_set {k | f k = a} _ (by rw [← Set.Finite.cast_ncard_eq (Set.toFinite _)]; exact_mod_cast h)
theorem in_le (ok : M.Ok ν) {μ : ℕ} {l : List (Z × M.X)} (nd : (l.map (·.1)).Nodup) (h : ¬ Has (Crowd M (μ + 1)) l) (a : M.X) :
    mean (unif M.Key) (fun k => ind (∃ x ∈ l, x.2 + M.inn k = a)) ≤ μ / card M.Key := by
  have len : (l.filter fun x => ∃ k, x.2 + M.inn k = a).length ≤ μ := not_lt.1 fun c => by
    obtain ⟨r, hr, inj⟩ := pick nd (fun x => ∃ k, x.2 + M.inn k = a) (t := μ + 1) (by convert Nat.succ_le_of_lt c)
    exact h ⟨r, fun i => (hr i).1, inj, a, fun i => (hr i).2⟩
  refine (mean_mono _ fun k _ => (ind_mono fun ⟨x, m, e⟩ => ⟨x, List.mem_filter.2 ⟨m, decide_eq_true ⟨k, e⟩⟩, e⟩).trans
    (Modes.ind_list (l.filter fun x => ∃ k, x.2 + M.inn k = a) fun x => x.2 + M.inn k = a)).trans ?_
  rw [Modes.mean_list _ _ fun (x : Z × M.X) k => ind (x.2 + M.inn k = a), div_eq_mul_inv]
  refine (Modes.list_le _ (c := (card M.Key : ℝ≥0∞)⁻¹) fun x _ => (share' (m := 1) _ _ ((Set.ncard_le_one (Set.toFinite _)).2
    fun _ u _ v => ok.inn (add_left_cancel (u.trans v.symm)))).trans (by simp)).trans (by gcongr)
theorem out_le {m : ℕ} {e : List (M.In × M.X × M.X)} {t : M.Key → M.X} (h : ¬ Shared M e) (h' : ¬ Fat M m t) (b : M.X) :
    mean (unif M.Key) (fun k => ind (t k = b ∨ ∃ x ∈ e, x.2.2 - M.out k = b)) ≤ (Nat.card M.out.ker + m : ℕ) / card M.Key := by
  rw [Nat.cast_add, ENNReal.add_div, add_comm]
  refine (mean_ind_or_le ..).trans (add_le_add (share' _ _ (not_lt.1 fun c => h' ⟨b, c⟩)) ?_)
  by_cases c : ∃ x ∈ e, x.2.2 - b ∈ M.out.range
  · obtain ⟨x, hx, r⟩ := c
    refine (mean_mono _ fun k _ => ind_mono fun ⟨y, hy, q⟩ => ?_).trans (share' M.out (x.2.2 - b) ((fibre _).trans (by rw [if_pos r])))
    have : x.2.2 = y.2.2 := by_contra fun n => by
      have s : Std.Symm fun a b : M.In × M.X × M.X => a ≠ b → a.2.2 - b.2.2 ∉ M.out.range := ⟨fun _ _ u n v => u n.symm (by simpa using neg_mem v)⟩
      exact List.Pairwise.forall_of_forall (R := fun a b : M.In × M.X × M.X => a ≠ b → a.2.2 - b.2.2 ∉ M.out.range) (fun _ _ _ => absurd rfl ‹_›) ((not_not.1 h).imp fun {a b} u (_ : a ≠ b) => u) hx hy (fun e => n (e ▸ rfl)) (by
        have := sub_mem r (⟨k, rfl⟩ : M.out k ∈ M.out.range); rwa [← q, sub_sub, sub_add_cancel] at this)
    rw [this, ← q, sub_sub_cancel]
  · exact mean_le _ fun k _ => (ind_neg fun ⟨y, hy, q⟩ => c ⟨y, hy, k, by rw [← q, sub_sub_cancel]⟩).le.trans zero_le
variable (ans : (a : Act) → Ans a) (see : Option M.Key → (p : Peek) → Seen p)
/-- A hashed point that the key sends to one of the blocks. -/
def Drawn (ω : List M.X) (k : M.Key) : Set (Fin 1 → M.X) := {v | v 0 + M.inn k ∈ 0 :: ω}
theorem drawn_mass (ω : List M.X) (k) : mass (unif _) (Drawn ω k) ≤ (ω.length + 1) / card M.X := by
  have := Modes.set_le (Drawn ω k) (k := (0 :: ω).length) (by
    refine le_trans (Function.Embedding.encard_le (t := ((0 :: ω).toFinset : Set M.X))
      ⟨fun v => ⟨v.1 0 + M.inn k, by simpa [Drawn] using v.2⟩, fun v w e => Subtype.ext (funext fun i => ?_)⟩) ?_
    · rw [Subsingleton.elim i 0]; exact add_right_cancel (congrArg Subtype.val e)
    · rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast List.toFinset_card_le _)
  simpa using this
/-- What the calls chose. -/
def Chosen (c : M.X) (t : M.Key → M.X) (k : M.Key) (u : Held M Peek) (e : List (M.In × M.X × M.X)) : Prop :=
  (∃ x ∈ u.1, ∃ f ∈ used [(c + M.inn k, t k)] (some fun _ => k) e, if x.1 then x.2.1 = f.1 else x.2.2 = f.2) ∨ ∃ p ∈ u.2.2, see (some k) p ≠ see none p
theorem chosen_le (ok : M.Ok ν) {μ m n : ℕ} {ε η : ℝ} (hε : M.Load μ m ε) (hη : ∀ x, mass (unif M.Key) {s | see (some s) x ≠ see none x} ≤ η)
    {pk} {r : Idle M (α × Held M Peek) Ans Seen} (h : ¬ Scarce μ m n pk r) : mean (unif M.Key) (fun k => ind (Chosen see r.2.1 r.2.2 k r.1.1.2 r.1.2.1)) ≤
      (r.1.1.2.1.length + r.1.1.2.2.2.length : ℕ) * .ofReal (max ε η) := by
  simp only [Scarce, Ideal.Odd, not_or, not_not] at h
  have cast {a : ℕ} (ha : (a : ℝ) / card M.Key ≤ ε) : (a / card M.Key : ℝ≥0∞) ≤ .ofReal (max ε η) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (card M.Key), ← ENNReal.ofReal_div_of_pos (by exact_mod_cast card_pos)]
    exact ENNReal.ofReal_le_ofReal (ha.trans (le_max_left ..))
  rw [Nat.cast_add, add_mul]
  refine (mean_ind_or_le ..).trans (add_le_add ((mean_mono _ fun k _ => Modes.ind_list _ _).trans ?_)
    ((mean_mono _ fun k _ => Modes.ind_list _ _).trans ?_))
  · rw [Modes.mean_list _ _ fun (x : Bool × M.X × M.X) k => ind (∃ f ∈ used [(r.2.1 + M.inn k, r.2.2 k)] (some fun _ => k) r.1.2.1, if x.1 then x.2.1 = f.1 else x.2.2 = f.2)]
    refine Modes.list_le _ fun ⟨d, a, b⟩ _ => ?_
    cases d
    · refine (le_of_eq_of_le ?_ (out_le h.1.1 h.2.2.2 b)).trans (cast (by exact_mod_cast hε.2.2))
      simp [used, eq_comm]
    · refine (le_of_eq_of_le ?_ (in_le ok (points_nodup pk ok r.2.1 h.1.2.2) h.2.1 a)).trans (cast hε.2.1)
      simp [used, points, eq_comm]
  · rw [Modes.mean_list _ _ fun p k => ind (see (some k) p ≠ see none p)]
    refine Modes.list_le _ fun p _ => ?_
    rw [mean_ind]
    exact (ENNReal.ofReal_toReal (by rw [← mean_ind]; exact mean_ind_ne_top _ _)).ge.trans (ENNReal.ofReal_le_ofReal ((hη p).trans (le_max_right ..)))
abbrev Touched (k : M.Key) (r : Idle M (α × Held M Peek) Ans Seen) : Prop :=
  Touch (see (some k)) (see none) [(r.2.1 + M.inn k, r.2.2 k)] (some fun _ => k) r.1.1.2 r.1.2.1
theorem touch_cases {μ m n : ℕ} {pk} {r : Idle M (α × Held M Peek) Ans Seen} {k ω} (ok : M.Ok ν)
    (hω : ∀ x ∈ r.1.1.2.1, x.1 = false → x.2.1 ∈ 0 :: ω) (h : Touched see k r) :
    Scarce μ m n pk r ∨ Has (Drawn ω k) (points M pk r.2.1 r.1.2.1) ∨ Chosen see r.2.1 r.2.2 k r.1.1.2 r.1.2.1 := by
  have e : (used [(r.2.1 + M.inn k, r.2.2 k)] (some fun _ => k) r.1.2.1).map (·.1) = (points M pk r.2.1 r.1.2.1).map (·.2 + M.inn k) := by simp [used, points]
  rcases h with ⟨x, hx, f, hf, q | q⟩ | h | h
  · cases d : x.1
    · have := List.mem_map_of_mem (f := (·.1)) hf
      rw [e] at this
      obtain ⟨y, hy, u⟩ := List.mem_map.1 this
      exact .inr (.inl ⟨fun _ => y, fun _ => hy, fun _ _ _ => Subsingleton.elim .., show y.2 + M.inn k ∈ 0 :: ω by rw [u, ← q]; exact hω x hx d⟩)
    · exact .inr (.inr (.inl ⟨x, hx, f, hf, by simp [d, q]⟩))
  · exact .inr (.inr (.inl ⟨x, hx, f, hf, by simp [q]⟩))
  · by_cases nd : (r.1.2.1.map (·.1)).Nodup
    · refine .inl (.inr (.inr (.inl (by_contra fun no => h ?_))))
      rw [e, List.Nodup, List.pairwise_map]
      refine (List.pairwise_map.1 (points_nodup pk ok r.2.1 nd)).imp_of_mem fun {x x'} hx hx' ne eq => no ⟨![x, x'], fun i => ?_, fun i j ij => ?_, ?_⟩
      · fin_cases i <;> assumption
      · fin_cases i <;> fin_cases j <;> first | rfl | exact absurd ij ne | exact absurd ij.symm ne
      · exact add_right_cancel eq
    · exact .inl (.inl (.inr (.inr nd)))
  · exact .inr (.inr (.inr h))
/-- The masked player keeps the counts of all calls but those of P. -/
theorem mask_calls (o : M.Call ⊕ Ask M Act Peek → Bool) {p : Prog _ (Rep M Ans Seen) α} {n} (h : Law.Calls o p n) (u) :
    Law.Calls o (p.serve mask u) n := Modes.calls_serve (fun x u => by
  rcases x with (z | ⟨d, x⟩) | x | a | x
  · exact ⟨le_rfl, fun _ => trivial⟩
  · simp only [mask]; split <;> trivial
  all_goals exact ⟨le_rfl, fun _ => trivial⟩) h u
theorem mask_length {p : Prog _ (Rep M Ans Seen) α} {h} (c : Law.Calls onP p h) (u : Held M Peek) :
    Ends (fun r => r.2.1.length + r.2.2.2.length ≤ u.1.length + u.2.2.length + h) (p.serve mask u) := by
  induction p generalizing u h with
  | ret a => exact Nat.le_add_right ..
  | draw d k ih => exact fun b hb => ih b (c b hb) u
  | ask x k ih =>
    have c₁ := c.1
    rcases x with (z | ⟨d, x⟩) | x | a | x
    · exact fun r => ih r (c.2 r) u
    · simp only [Prog.serve, mask]
      split
      · exact (ih _ (c.2 _) u).imp fun _ e => e.trans (by omega)
      · exact (ih _ (c.2 _) _).imp fun _ e => e.trans (by simp only [onP, Bool.toNat_true, List.length_cons] at c₁ ⊢; omega)
    · exact fun r => ih r (c.2 r) u
    · exact fun r => ih r (c.2 r) u
    · exact fun r => (ih r (c.2 r) _).imp fun _ e => e.trans (by simp only [onP, Bool.toNat_true, List.length_cons] at c₁ ⊢; omega)
theorem _root_.Vrf.Symmetric.Ends.fixed {Q : Type} {R : Q → Type} {T : α → Prop} {p : Prog Q R α} (h : Ends T p) (g) :
    ∀ a ∈ (fixed g p).support, T a := by
  induction p with
  | ret a => intro b hb; rw [(PMF.mem_support_pure_iff _ _).1 hb]; exact h
  | draw d k ih => intro b hb; obtain ⟨x, hx, hb⟩ := (PMF.mem_support_bind_iff ..).1 hb; exact ih x (h x hx) b hb
  | ask x k ih => exact ih _ (h _)
end Vrf.Symmetric.Sharp
