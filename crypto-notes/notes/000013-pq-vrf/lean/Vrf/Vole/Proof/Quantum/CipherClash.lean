import Vrf.Vole.Proof.Quantum.CipherSlots
/-! # A new slot rarely clashes, and the cells of the slots -/
noncomputable section
namespace Vrf.Vole
open Classical Common Common.Subgaussian Gadget Shape Function Plant Fintype Late Qrom
open scoped ENNReal
attribute [-instance] instDecidableEqSum instDecidableEqProd
namespace CipherTree
variable {F : CipherTree} {μ : ℕ} [F.Way]
def Clashes (pl : F.Seat μ → F.Plan) (ω : F.Place μ → F.Seed) (k : F.Seat μ) : Prop :=
  ∃ x ∈ F.arcs' (pl k), ∃ t ∈ F.tris pl, t ≠ F.tri k x ∧ Clash [t.at ω] ((F.tri k x).at ω)
theorem holds {pl : F.Seat μ → F.Plan} {ω k} (h : ¬ Clashes pl ω k) (E : F.Cip) {x} (hx : x ∈ F.arcs' (pl k)) :
    F.out (run ω (F.tris pl) [] E) k.1 (ω (k, .inl x.1)) x.2.1 = ω (k, x.2.2) :=
  run_holds ω _ (R := []) nofun (mem_tris.2 ⟨k, x, hx, rfl⟩) nofun fun t m n c => h ⟨x, hx, t, m, n, c⟩
variable (F μ) in
def clash' : ℝ≥0∞ := F.h * (μ * (card F.Seed : ℝ≥0∞)⁻¹ + F.h * (card F.Seed : ℝ≥0∞)⁻¹ +
  (F.h * μ * card F.B : ℕ) * ((card F.Seed : ℝ≥0∞)⁻¹ * (card F.Seed : ℝ≥0∞)⁻¹))
omit [F.Way] in
theorem clash_eq : ENNReal.ofReal (F.clash μ) = F.clash' μ + F.blocks * .ofReal (F.load μ) := by
  have : (0 : ℝ) < card F.Seed := by exact_mod_cast card_pos
  have l : 0 ≤ F.load μ := by unfold load; positivity
  rw [clash, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (p := F.blocks) (by positivity), ENNReal.ofReal_natCast, clash',
    ← ENNReal.ofReal_natCast (card F.Seed), ← ENNReal.ofReal_inv_of_pos this, ← ENNReal.ofReal_natCast μ, ← ENNReal.ofReal_natCast (_ * _ * _),
    ← ENNReal.ofReal_natCast F.h, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 2; push_cast; field_simp
variable [Fintype F.P]
theorem clashes_le (f : F.Place μ → Option F.Seed) (pl : F.Seat μ → F.Plan) (k) (hf : ∀ y, f (k, y) = none) :
    mean (unif _) (fun ω => ind (Clashes pl (atop' f ω) k)) ≤ F.clash' μ := by
  set N := (card F.Seed : ℝ≥0∞)⁻¹
  refine (mean_list_le _ _ _ (fun _ => μ * N + F.h * N + (F.h * μ * card F.B : ℕ) * (N * N)) fun x hx => ?_).trans ?_
  swap
  · rw [List.map_const', List.sum_replicate, nsmul_eq_mul, clash']
    gcongr; exact length_arcs _
  refine (mean_list_le _ _ _ (fun t => ind (t.a = k.1.1 ∧ t.z = (F.tri k x).z) * N + ind (t.ki.1 = k) * N + ind (t.a = k.1.1) * (N * N))
    fun t ht => ?_).trans ?_
  · obtain ⟨k', x', hx', rfl⟩ := mem_tris.1 ht
    by_cases ne : F.tri k' x' = F.tri k x
    · exact mean_le _ fun ω _ => (ind_neg fun h => h.1 ne).trans_le zero_le
    by_cases e : k' = k
    · subst e
      have nx : x' ≠ x := fun e => ne (e ▸ rfl)
      have : Std.Symm fun x y : F.Adr × F.Slot × F.Coord => x.2.2 ≠ y.2.2 ∧ x.2.1 ≠ y.2.1 := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      have pw := ((arcs_pair (pl k')).1.imp (S := fun x y => x.2.2 ≠ y.2.2 ∧ x.2.1 ≠ y.2.1) fun h => ⟨h.1.symm, h.2.2⟩).forall hx' hx nx
      refine le_add_right (le_add_left ?_)
      rw [ind_pos (p := (F.tri k' x').ki.1 = k') rfl, one_mul]
      refine le_trans (mean_ind_mono _ fun ω _ h => ?_) (hit_one f (hf x.2.2) (fun ω => ω (k', x'.2.2))
        fun ω y => update_of_ne (fun e => pw.1 (Prod.mk.inj e).2) ..)
      obtain ⟨_, m, -, c⟩ := h.2
      obtain rfl := List.mem_singleton.1 m
      exact (c.resolve_left fun c => pw.2 (F.ctr.injective (Prod.mk.inj (F.blk.injective c)).2)).symm
    have far (y y') : ((k', y') : F.Place μ) ≠ (k, y) := fun c => e (Prod.mk.inj c).1
    by_cases a : k'.1.1 = k.1.1
    swap
    · refine mean_le _ fun ω _ => (ind_neg fun h => ?_).trans_le zero_le
      obtain ⟨_, m, c, -⟩ := h.2
      obtain rfl := List.mem_singleton.1 m
      exact a (congrArg Prod.snd c)
    by_cases b : (F.tri k' x').z = (F.tri k x).z
    · refine le_add_right (le_add_right ?_)
      rw [ind_pos ⟨a, b⟩, one_mul]
      refine le_trans (mean_ind_mono _ fun ω _ h => ?_) (hit_one f (hf (.inl x.1)) (fun ω => ω (k', .inl x'.1))
        fun ω y => update_of_ne (far _ _) ..)
      obtain ⟨_, m, c, -⟩ := h.2
      obtain rfl := List.mem_singleton.1 m
      exact (congrArg Prod.fst c).symm
    · refine le_add_left ?_
      rw [ind_pos (p := (F.tri k' x').a = k.1.1) a, one_mul]
      refine le_trans (mean_ind_mono _ fun ω _ h => ?_) (hit_two f (hf (.inl x.1)) (hf x.2.2)
        (fun c => ((arcs_pair _).2 x hx).1 (Prod.mk.inj c).2.symm) (fun ω => ω (k', .inl x'.1)) (fun ω => ω (k', x'.2.2))
        (fun ω y => update_of_ne (far _ _) ..) (fun ω y => update_of_ne (far _ _) ..) fun ω y => update_of_ne (far _ _) ..)
      obtain ⟨_, m, c, c'⟩ := h.2
      obtain rfl := List.mem_singleton.1 m
      exact ⟨(congrArg Prod.fst c).symm, (c'.resolve_left b).symm⟩
  · simp only [List.sum_map_add, sum_ind_le]
    gcongr
    · exact count_block pl _ _
    · rw [count_tris]
      exact (Finset.sum_eq_single k (fun k' _ n => List.countP_eq_zero.2 fun _ _ h => n (of_decide_eq_true h)) (by simp)).trans_le
        (List.countP_le_length.trans (length_arcs _))
    · exact count_key pl _

/-! ## Cells -/
variable (F μ)
/-- What a slot shows: the plan, the opened seeds and the blocks of the hidden leaves. -/
abbrev Show := F.Plan × (F.Shown → F.Seed)
abbrev Cells : F.Seat μ ⊕ F.Seat μ → Type := Two (fun _ => F.Show) fun _ => F.Adr → F.Seed
instance (k) : Fintype (F.Cells μ k) := by cases k <;> infer_instance
instance (k) : Nonempty (F.Cells μ k) := by cases k <;> infer_instance
def cells (k : F.Seat μ ⊕ F.Seat μ) : PMF (F.Cells μ k) := unif _
variable {F μ}
def plans (c : Table (F.Cells μ)) (k : F.Seat μ) : F.Plan := (c (.inl k)).1
def seeds (c : Table (F.Cells μ)) : F.Place μ → F.Seed | (k, .inl a) => c (.inr k) a | (k, .inr y) => (c (.inl k)).2 y
def cellEquiv : (F.Seat μ → F.Plan) × (F.Place μ → F.Seed) ≃ Table (F.Cells μ) :=
  ⟨fun y => fun | .inl k => (y.1 k, fun a => y.2 (k, .inr a)) | .inr k => fun a => y.2 (k, .inl a), fun c => (plans c, seeds c),
    fun y => Prod.ext rfl (funext fun | (_, .inl _) | (_, .inr _) => rfl), fun c => funext fun | .inl _ | .inr _ => rfl⟩
def fixedAt (T : Over (F.Cells μ)) : F.Place μ → Option F.Seed | (_, .inl _) => none | (k, .inr y) => (T (.inl k)).map (·.2 y)
def plansAt (T : Over (F.Cells μ)) (pl : F.Seat μ → F.Plan) (k : F.Seat μ) : F.Plan := (T (.inl k)).elim (pl k) (·.1)
omit [F.Way] in
theorem mean_cells {T : Over (F.Cells μ)} (hT : ∀ k, T (.inr k) = none) (φ : (F.Seat μ → F.Plan) → (F.Place μ → F.Seed) → ℝ≥0∞) :
    mean (pi (F.cells μ)) (fun c => φ (plans (Late.fill T c)) (seeds (Late.fill T c))) =
      mean (unif _) fun pl => mean (unif _) fun ω => φ (plansAt T pl) (atop' (fixedAt T) ω) := by
  letI : Fintype (F.Seat μ → F.Plan) := inferInstance
  letI : Fintype (F.Place μ → F.Seed) := inferInstance
  rw [show pi (F.cells μ) = unif _ from pi_unifs, ← mean_unif_congr cellEquiv, mean_unif_prod]
  refine congrArg _ (funext fun pl => congrArg _ (funext fun ω => congrArg₂ φ (funext fun k => ?_) (funext fun y => ?_)))
  · simp only [plans, plansAt, Late.fill]; cases T (.inl k) <;> rfl
  · rcases y with ⟨k, a | y⟩
    · simp only [seeds, Late.fill, hT]; rfl
    · simp only [seeds, Late.fill, atop', fixedAt]; cases T (.inl k) <;> rfl
/-- The planted cipher. -/
def planted (c : Table (F.Cells μ)) (E : F.Cip) : F.Cip := run (seeds c) (F.tris (plans c)) [] E
omit [Fintype F.P] in
theorem touched_fwd {c : Table (F.Cells μ)} {E : F.Cip} {k z} (h : planted c E k z ≠ E k z) : Touched (plans c) (seeds c) k z (E k z) := by
  by_contra n
  exact h (run_keep _ _ _ _ _ _ fun t m e => ⟨fun a => n ⟨t, m, e, .inl a⟩, fun a => n ⟨t, m, e, .inr a⟩⟩)
omit [Fintype F.P] in
theorem touched_both {c : Table (F.Cells μ)} {E : F.Cip} {k x} (h : Core.both (planted c E k) x ≠ Core.both (E k) x) :
    ∃ z, z = (if x.1 then x.2 else (E k).symm x.2) ∧ Touched (plans c) (seeds c) k z (E k z) := by
  refine ⟨_, rfl, touched_fwd fun e => h ?_⟩
  obtain ⟨_ | _, y⟩ := x
  · exact (Equiv.symm_apply_eq _).2 (e.trans (Equiv.apply_symm_apply _ y)).symm
  · exact e
end CipherTree
end Vrf.Vole
