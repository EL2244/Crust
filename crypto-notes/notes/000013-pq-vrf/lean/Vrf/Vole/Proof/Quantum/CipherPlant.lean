import Vrf.Vole.Proof.Hide.Lazy
import Common.Tools.Product
/-! # Planting a list of triples in a family of permutations

A triple reads its seed and its output from a table ω of uniform blocks. It is planted unless it clashes with an earlier one. -/
noncomputable section
namespace Vrf.Vole.Plant
open Classical Common Function
open scoped ENNReal
variable {I M A : Type}
abbrev Fam (M A : Type) := M × A → Equiv.Perm M
/-- The places of the seed and of the output, the rest of the key, and the block. -/
structure Tri (I M A : Type) where (ki : I) (a : A) (z : M) (oi : I)
abbrev Done (M A : Type) := List ((M × A) × M × M)
def Tri.at (t : Tri I M A) (ω : I → M) : (M × A) × M × M := ((ω t.ki, t.a), t.z, ω t.oi)
def Clash (R : Done M A) (x : (M × A) × M × M) : Prop := ∃ y ∈ R, y.1 = x.1 ∧ (y.2.1 = x.2.1 ∨ y.2.2 = x.2.2)
def Agree (R : Done M A) (E : Fam M A) : Prop := ∀ y ∈ R, E y.1 y.2.1 = y.2.2
def put (E : Fam M A) (x : (M × A) × M × M) : Fam M A := update E x.1 (E x.1 * Equiv.swap x.2.1 ((E x.1).symm x.2.2))
def run (ω : I → M) : List (Tri I M A) → Done M A → Fam M A → Fam M A
  | [], _, E => E
  | t :: L, R, E => if Clash R (t.at ω) then run ω L R E else run ω L (t.at ω :: R) (put E (t.at ω))
theorem put_self (E : Fam M A) (x) : put E x x.1 x.2.1 = x.2.2 := by simp [put]
theorem put_keep {E : Fam M A} {x k z} (h : k = x.1 → z ≠ x.2.1 ∧ E k z ≠ x.2.2) : put E x k z = E k z := by
  by_cases e : k = x.1
  · subst e
    obtain ⟨a, b⟩ := h rfl
    rw [put, update_self, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne a fun c => b (by rw [c]; simp)]
  · rw [put, update_of_ne e]
theorem Agree.put {R : Done M A} {E x} (h : Agree R E) (n : ¬ Clash R x) : Agree (x :: R) (put E x) :=
  List.forall_mem_cons.2 ⟨put_self E x, fun y m => (put_keep fun e =>
    ⟨fun c => n ⟨y, m, e, .inl c⟩, fun c => n ⟨y, m, e, .inr ((h y m).symm.trans c)⟩⟩).trans (h y m)⟩
/-- A pair that no triple touches stays. -/
theorem run_keep (ω : I → M) (L : List (Tri I M A)) (R E k z)
    (h : ∀ t ∈ L, k = (t.at ω).1 → z ≠ t.z ∧ E k z ≠ ω t.oi) : run ω L R E k z = E k z := by
  induction L generalizing R E with
  | nil => rfl
  | cons t L ih =>
    have e : put E (t.at ω) k z = E k z := put_keep (h t List.mem_cons_self)
    rw [run]; split
    · exact ih _ _ fun t m => h t (List.mem_cons_of_mem _ m)
    · rw [ih _ _ fun t m => e ▸ h t (List.mem_cons_of_mem _ m), e]
theorem run_agree (ω : I → M) (L : List (Tri I M A)) {R E} (h : Agree R E) : Agree R (run ω L R E) := by
  induction L generalizing R E with
  | nil => exact h
  | cons t L ih =>
    rw [run]; split
    · exact ih h
    · next n => exact fun y m => ih (h.put n) y (List.mem_cons_of_mem _ m)
/-- A triple that clashes with no other one holds at the end. -/
theorem run_holds (ω : I → M) (L : List (Tri I M A)) {R E} (h : Agree R E) {t} (m : t ∈ L) (n : ¬ Clash R (t.at ω))
    (n' : ∀ t' ∈ L, t' ≠ t → ¬ Clash [t'.at ω] (t.at ω)) : run ω L R E (t.at ω).1 t.z = ω t.oi := by
  induction L generalizing R E with
  | nil => cases m
  | cons s L ih =>
    by_cases e : s = t
    · subst e; rw [run, if_neg n]; exact run_agree ω L (h.put n) _ List.mem_cons_self
    · have m' := (List.mem_cons.1 m).resolve_left (Ne.symm e)
      have n'' := fun t' m => n' t' (List.mem_cons_of_mem _ m)
      rw [run]; split
      · exact ih h m' n n''
      · next c =>
        refine ih (h.put c) m' (fun ⟨y, my, hy⟩ => ?_) n''
        rcases List.mem_cons.1 my with rfl | my
        exacts [n' s List.mem_cons_self e ⟨_, List.mem_singleton_self _, hy⟩, n ⟨y, my, hy⟩]

variable [Fintype M] [Nonempty M] [Fintype A]
theorem mean_sum_eq (f : M → ℝ≥0∞) (a : M) : mean (unif M) (fun y => ind (a = y) * f y) * Fintype.card M = f a := by
  rw [mean_unif, Finset.sum_eq_single a (fun b _ n => by simp [ind_neg n.symm]) (by simp), ind_pos rfl, one_mul,
    ENNReal.div_mul_cancel (by simp) (by simp)]
/-- One step, for a key k and a block z that R does not hold. -/
theorem step (R : Done M A) (k z) (hz : ∀ y ∈ R, y.1 = k → y.2.1 ≠ z) (G : Fam M A → M → ℝ≥0∞) :
    (mean (unif M) fun y => mean (unif (Fam M A)) fun E => ind (Agree R E ∧ ¬ Clash R (k, z, y)) * G (put E (k, z, y)) y) =
      (mean (unif M) fun y => mean (unif (Fam M A)) fun E => ind (Agree ((k, z, y) :: R) E) * G E y) * Fintype.card M *
        mean (unif M) fun y => ind (¬ Clash R (k, z, y)) := by
  have inv : Involutive fun p : Fam M A × M => (put p.1 (k, z, p.2), p.1 k z) := fun p => by
    refine Prod.ext ?_ (put_self ..)
    have : (p.1 k * Equiv.swap z ((p.1 k).symm p.2)).symm (p.1 k z) = (p.1 k).symm p.2 := by
      rw [Equiv.symm_apply_eq]; simp
    simp only [put, update_self, update_idem, this, mul_assoc, Equiv.swap_mul_self, mul_one, update_eq_self]
  have key (E : Fam M A) (y) : (Agree R (put E (k, z, y)) ∧ ¬ Clash R (k, z, E k z)) ↔ (Agree R E ∧ ¬ Clash R (k, z, y)) := by
    have one (E : Fam M A) (y) (h : Agree R E ∧ ¬ Clash R (k, z, y)) : Agree R (put E (k, z, y)) ∧ ¬ Clash R (k, z, E k z) :=
      ⟨fun x m => h.1.put h.2 x (List.mem_cons_of_mem _ m), fun ⟨x, m, e, c⟩ => c.elim (hz x m e) fun c =>
        hz x m e ((E k).injective (by rw [← show x.2.2 = E k z from c, ← h.1 x m, show x.1 = k from e]))⟩
    refine ⟨fun h => ?_, one E y⟩
    have := one _ _ h
    have i := inv (E, y)
    simp only [Prod.mk.injEq] at i
    rwa [i.1, i.2] at this
  rw [mean_comm, ← mean_unif_prod fun p : Fam M A × M => ind (Agree R p.1 ∧ ¬ Clash R (k, z, p.2)) * G (put p.1 (k, z, p.2)) p.2,
    ← mean_unif_equiv inv.toPerm, mean_unif_prod, mean_comm (unif M), ← mean_mul_const, ← mean_mul_const]
  refine congrArg _ (funext fun E => ?_)
  have i := fun y => inv (E, y)
  simp only [Prod.mk.injEq] at i
  simp only [Involutive.coe_toPerm, key, fun y => (i y).1, ind_and]
  have : (fun y => ind (Agree ((k, z, y) :: R) E) * G E y) = fun y => ind (E k z = y) * (ind (Agree R E) * G E y) :=
    funext fun y => by rw [← mul_assoc, ← ind_and]; exact congrArg (· * _) (ind_congr List.forall_mem_cons)
  rw [this, mean_sum_eq fun y => ind (Agree R E) * G E y, ← mean_mul]
  exact congrArg _ (funext fun y => by ring)
variable [Fintype I]
/-- f does not read the places of the outputs. -/
def Blind {β : Type} (L : List (Tri I M A)) (f : (I → M) → β) : Prop := ∀ t ∈ L, ∀ ω y, f (update ω t.oi y) = f ω
theorem law_from (L : List (Tri I M A)) (ord : L.Pairwise fun s t => t.oi ≠ s.oi ∧ t.oi ≠ s.ki) (own : ∀ t ∈ L, t.oi ≠ t.ki)
    (R : (I → M) → Done M A) (hR : Blind L R) (φ : Fam M A → (I → M) → ℝ≥0∞) (hφ : Blind L fun ω E => φ E ω) :
    (mean (unif (I → M)) fun ω => mean (unif (Fam M A)) fun E => ind (Agree (R ω) E) * φ (run ω L (R ω) E) ω) =
      mean (unif (I → M)) fun ω => mean (unif (Fam M A)) fun E => ind (Agree (R ω) E) * φ E ω := by
  induction L generalizing R φ with
  | nil => rfl
  | cons t L ih =>
    obtain ⟨o1, o2⟩ := List.pairwise_cons.1 ord
    have ot := own t List.mem_cons_self
    have bt : Blind L t.at := fun s m ω y => by simp only [Tri.at, update_of_ne (o1 s m).1.symm, update_of_ne (o1 s m).2.symm]
    have bR : Blind L R := fun s m => hR s (List.mem_cons_of_mem _ m)
    have bφ : ∀ s ∈ L, ∀ ω y E, φ E (update ω s.oi y) = φ E ω := fun s m ω y E => congrFun (hφ s (List.mem_cons_of_mem _ m) ω y) E
    have tφ : ∀ ω y E, φ E (update ω t.oi y) = φ E ω := fun ω y E => congrFun (hφ t List.mem_cons_self ω y) E
    have tR := hR t List.mem_cons_self
    have ta (ω y) : t.at (update ω t.oi y) = ((ω t.ki, t.a), t.z, y) := by simp only [Tri.at, update_self, update_of_ne ot.symm]
    let free (ω : I → M) := mean (unif M) fun y => ind (¬ Clash (R ω) ((ω t.ki, t.a), t.z, y))
    have bf : Blind L free := fun s m ω y => by simp only [free, bR s m, update_of_ne (o1 s m).2.symm]
    have tf (ω y) : free (update ω t.oi y) = free ω := by simp only [free, tR, update_of_ne ot.symm]
    have a := ih o2 (fun s m => own s (List.mem_cons_of_mem _ m)) R bR (fun E ω => ind (Clash (R ω) (t.at ω)) * φ E ω)
      fun s m ω y => funext fun E => by simp only [bR s m, bt s m, bφ s m]
    have b := ih o2 (fun s m => own s (List.mem_cons_of_mem _ m)) (fun ω => t.at ω :: R ω)
      (fun s m ω y => by simp only [bR s m, bt s m]) (fun E ω => φ E ω * Fintype.card M * free ω)
      fun s m ω y => funext fun E => by simp only [bf s m, bφ s m]
    -- the part that plants, for any continuation H
    have c (H : Fam M A → (I → M) → ℝ≥0∞) : (mean (unif (I → M)) fun ω => mean (unif (Fam M A)) fun E =>
        ind (Agree (R ω) E ∧ ¬ Clash (R ω) (t.at ω)) * H (put E (t.at ω)) ω) = mean (unif (I → M)) fun ω => mean (unif (Fam M A)) fun E =>
        ind (Agree (t.at ω :: R ω) E) * (H E ω * Fintype.card M * free ω) := by
      rw [mean_unif_update t.oi, mean_unif_update t.oi fun ω => mean (unif (Fam M A)) fun E => _ * (H E ω * _ * free ω)]
      refine congrArg _ (funext fun ω => ?_)
      simp only [tR, ta, tf]
      by_cases hz : ∀ y ∈ R ω, y.1 = (ω t.ki, t.a) → y.2.1 ≠ t.z
      · rw [step _ _ _ hz fun E y => H E (update ω t.oi y), ← mean_mul_const, ← mean_mul_const]
        refine congrArg _ (funext fun y => ?_)
        rw [← mean_mul_const, ← mean_mul_const]
        exact congrArg _ (funext fun E => by ring)
      · have all (y) : Clash (R ω) ((ω t.ki, t.a), t.z, y) := by
          push Not at hz
          obtain ⟨x, m, e, e'⟩ := hz; exact ⟨x, m, e, .inl e'⟩
        simp [free, all]
    have split (H H' : Fam M A → (I → M) → ℝ≥0∞) : (mean (unif (I → M)) fun ω => mean (unif (Fam M A)) fun E =>
        ind (Agree (R ω) E) * if Clash (R ω) (t.at ω) then H E ω else H' E ω) =
        (mean (unif (I → M)) fun ω => mean (unif (Fam M A)) fun E => ind (Agree (R ω) E) * (ind (Clash (R ω) (t.at ω)) * H E ω)) +
        mean (unif (I → M)) fun ω => mean (unif (Fam M A)) fun E => ind (Agree (R ω) E ∧ ¬ Clash (R ω) (t.at ω)) * H' E ω := by
      simp only [← mean_add]
      refine congrArg _ (funext fun ω => congrArg _ (funext fun E => ?_))
      by_cases e : Clash (R ω) (t.at ω) <;> simp [e]
    have d : (mean (unif (I → M)) fun ω => mean (unif (Fam M A)) fun E =>
        ind (Agree (t.at ω :: R ω) E) * (φ E ω * Fintype.card M * free ω)) = mean (unif (I → M)) fun ω => mean (unif (Fam M A)) fun E =>
        ind (Agree (R ω) E ∧ ¬ Clash (R ω) (t.at ω)) * φ E ω := by
      rw [mean_unif_update t.oi, mean_unif_update t.oi fun ω => mean (unif (Fam M A)) fun E => _ * φ E ω]
      refine congrArg _ (funext fun ω => ?_)
      simp only [tR, ta, tf, tφ]
      rw [mean_comm, mean_comm (unif M)]
      refine congrArg _ (funext fun E => ?_)
      have : (fun y => ind (Agree (((ω t.ki, t.a), t.z, y) :: R ω) E) * (φ E ω * Fintype.card M * free ω)) =
          fun y => ind (E (ω t.ki, t.a) t.z = y) * (ind (Agree (R ω) E) * φ E ω * free ω) * Fintype.card M := funext fun y => by
        rw [show ind (Agree (_ :: _) E) = ind _ * ind _ from (ind_congr List.forall_mem_cons).trans (ind_and ..)]
        show ind (E (ω t.ki, t.a) t.z = y) * ind (Agree (R ω) E) * _ = _
        ring
      rw [this, mean_mul_const, mean_sum_eq fun _ => ind (Agree (R ω) E) * φ E ω * free ω]
      simp only [free, ← mean_mul, ind_and]
      exact congrArg _ (funext fun y => by ring)
    have e (ω E) : φ (run ω (t :: L) (R ω) E) ω = if Clash (R ω) (t.at ω) then φ (run ω L (R ω) E) ω else
        φ (run ω L (t.at ω :: R ω) (put E (t.at ω))) ω := by rw [run]; split <;> rfl
    simp only [e]
    rw [split, a, c fun E ω => φ (run ω L (t.at ω :: R ω) E) ω, b, d, ← split]
    simp only [ite_self]
/-- **The planted family is uniform, and independent of all places but those of the outputs.** -/
theorem law (L : List (Tri I M A)) (ord : L.Pairwise fun s t => t.oi ≠ s.oi ∧ t.oi ≠ s.ki) (own : ∀ t ∈ L, t.oi ≠ t.ki)
    (φ : Fam M A → (I → M) → ℝ≥0∞) (hφ : Blind L fun ω E => φ E ω) :
    (mean (unif (I → M)) fun ω => mean (unif (Fam M A)) fun E => φ (run ω L [] E) ω) =
      mean (unif (I → M)) fun ω => mean (unif (Fam M A)) fun E => φ E ω := by
  simpa [Agree] using law_from L ord own (fun _ => []) (fun _ _ _ _ => rfl) φ hφ
end Vrf.Vole.Plant
