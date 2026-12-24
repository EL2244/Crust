import Vrf.Math.Rounds.Proof.Commute
import Vrf.Nizk.Proof.Counts
/-! # Zero knowledge, one proof at a time -/
noncomputable section
namespace Vrf.Rounds
open Classical Common Nizk Function
open scoped ENNReal
variable {G S W Z P K α : Type} {RG : G → Type} {V : Z → Type} {rel : S → W → Prop}

/-- A program of the world, with the other calls answered by draws. -/
def fold (E : Env G RG) (p : World RG V α) (e : E.σ) : Prog Z V (α × E.σ) :=
  p.serve (fun | .inl g, e => sample (E.answer g e) | .inr z, e => (·, e) <$> call z) e
variable (E : Env G RG) (ν : (z : Z) → PMF (V z))
/-- The host of `rom`, on pairs. -/
def romA : (c : G ⊕ Z) → E.σ × Table V → PMF (Two RG V c × E.σ × Table V) := (rom E ν).answer
theorem romA_inl (g : G) (u : E.σ × Table V) : romA E ν (.inl g) u = (E.answer g u.1).map fun r => (r.1, r.2, u.2) := rfl
theorem romA_inr (z : Z) (u : E.σ × Table V) : romA E ν (.inr z) u = (ro ν z u.2).map fun r => (r.1, u.1, r.2) := rfl
theorem mean_fold (p : World RG V α) (e : E.σ) (T : Table V) (F : α × E.σ × Table V → ℝ≥0∞) :
    mean (lawWith (romA E ν) p (e, T)) F = mean (lawWith (ro ν) (fold E p e) T) fun r => F (r.1.1, r.1.2, r.2) := by
  rw [fold, mean_lawWith_serve]
  congr 2
  funext c u
  cases c with
  | inl g => exact ext_mean fun φ => by simp only [romA_inl, under, mean_map, mean_lawWith_sample]
  | inr z => exact ext_mean fun φ => by simp only [romA_inr, under, mean_map, mean_lawWith_map, lawWith_call]
theorem calls_fold {p : World RG V α} {n : ℕ} (h : Law.Calls Sum.isRight p n) (e : E.σ) :
    Law.Calls (fun _ => true) (fold E p e) n :=
  calls_serve_le (fun c _ => by
    cases c with
    | inl g => exact Hop.calls_sample _
    | inr z => exact Law.calls_map.2 (Hop.calls_one _)) h e
theorem mean_own (p : Prog Z V α) (e : E.σ) (T : Table V) (F : α × E.σ × Table V → ℝ≥0∞) :
    mean (lawWith (romA E ν) (own p) (e, T)) F = mean (lawWith (ro ν) p T) fun r => F (r.1, e, r.2) := by
  induction p generalizing T with
  | ret a => simp only [own, Prog.via, lawWith, mean_pure]
  | draw l k ih => simp only [own, Prog.via, lawWith, mean_bind]; exact congrArg _ (funext fun b => ih b T)
  | ask z k ih =>
    show mean ((romA E ν (.inr z) (e, T)).bind _) F = mean ((ro ν z T).bind _) _
    rw [mean_bind, mean_bind, romA_inr, mean_map]
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem mean_record (p : Prog Z V α) (L : Log V) (T : Table V) (F : α × Table V → ℝ≥0∞) :
    mean (lawWith (ro ν) (record p L) T) (fun r => F (r.1.1, r.2)) = mean (lawWith (ro ν) p T) F := by
  conv_rhs => rw [← record_fst p L, mean_lawWith_map]

variable (Γ : System rel V P K)
/-- The table that the adversary sees in the simulated world. -/
def seen (u : Γ.σ) (T : Table V) : Table V := fun z => (Γ.set u z).or (T z)
/-- One real proof against one simulated proof, before any program with M calls, on states that meet Inv. -/
structure Step (Inv : Γ.σ → Prop) (np N : ℕ) (ε : ℝ≥0∞) : Prop where
  keeps : ∀ s u T, Inv u → ∀ r ∈ (lawWith (ro ν) (Γ.simulate s u) T).support,
    Inv r.1.2 ∧ Tab.size (seen Γ r.1.2 r.2) ≤ Tab.size (seen Γ u T) + np
  le : ∀ s w u T (M : ℕ) (C : Option P → Prog Z V Prop), rel s w → Inv u → (∀ π, Law.Calls (fun _ => true) (C π) M) →
    Tab.size (seen Γ u T) + (np + M : ℕ) ≤ N →
    mean (lawWith (ro ν) (Γ.prove s w) (seen Γ u T)) (fun r => val ν (C r.1) r.2) ≤
      mean (lawWith (ro ν) (Γ.simulate s u) T) (fun r => val ν (C r.1.1) (seen Γ r.1.2 r.2)) + ε
variable {Γ ν}
theorem real_calls {np : ℕ} (l : ∀ s w, Law.Calls (fun _ => true) (Γ.prove s w) np) {B : Asker RG V S W P α} {q n : ℕ}
    (h : B.Fits q n) (L : List (S × W)) : Law.Calls Sum.isRight (B.serve Γ.realHost L) (q + np * n) := by
  have := calls_serve (Finset.univ : Finset (Fin 2)) ![(· matches .hash _), (· matches .prove ..)] ![1, np]
    (h := Γ.realHost) (o' := Sum.isRight) (m := ![q, n]) (fun c L => by
      cases c with
      | other g => exact Law.calls_map.2 (Hop.calls_call _ (by simp))
      | hash z => exact Law.calls_map.2 (Hop.calls_call _ (by simp))
      | prove s w =>
        simp only [System.realHost]; split
        · exact Law.calls_map.2 (by simpa using calls_own (l s w))
        · trivial) (p := B) (fun i _ => by fin_cases i; exacts [h.1, h.2]) L
  simpa using this
theorem steps {Inv : Γ.σ → Prop} {np N : ℕ} {ε : ℝ≥0∞} (l : ∀ s w, Law.Calls (fun _ => true) (Γ.prove s w) np)
    (st : Step ν Γ Inv np N ε) (B : Asker RG V S W P Prop) {q n : ℕ} (h : B.Fits q n) (L : List (S × W)) (t : Γ.State)
    (e : E.σ) (T : Table V) (hi : Inv t.sim) (hs : Tab.size (seen Γ t.sim T) + (q + np * n : ℕ) ≤ N) :
    mean (lawWith (romA E ν) (B.serve Γ.realHost L) (e, seen Γ t.sim T)) (fun r => ind r.1.1) ≤
      mean (lawWith (romA E ν) ((B.serve Γ.forgetHost L).serve (Γ.idealHost true) t) (e, T))
        (fun r => ind r.1.1.1) + n * ε := by
  induction B generalizing q n L t e T with
  | ret a => simp [Prog.serve, lawWith]
  | draw μ k ih =>
    simp only [Prog.serve, lawWith, mean_bind]
    rw [← mean_add_const]
    exact mean_mono _ fun b hb => ih b ⟨h.1 b hb, h.2 b hb⟩ L t e T hi hs
  | ask c k ih =>
    rw [Prog.ask_eq]
    simp only [serve_seq, serve_call, mean_lawWith_seq]
    cases c with
    | other g =>
      simp only [System.realHost, System.forgetHost, serve_map, serve_call, System.idealHost, mean_lawWith_map, lawWith_call,
        romA_inl, mean_map]
      rw [← mean_add_const]
      exact mean_mono _ fun r _ => ih r.1 ⟨by simpa using h.1.2 r.1, by simpa using h.2.2 r.1⟩ L t r.2 T hi hs
    | hash z =>
      obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by have : 1 ≤ q := h.1.1; omega⟩
      have hk : ∀ v, Asker.Fits (k v) q n := fun v => ⟨by simpa using h.1.2 v, by simpa using h.2.2 v⟩
      have hs' : Tab.size (seen Γ t.sim T) + 1 + (q + np * n : ℕ) ≤ N := by
        refine le_trans (le_of_eq ?_) hs; push_cast; ring
      simp only [System.realHost, System.forgetHost, serve_map, serve_call, System.idealHost, mean_lawWith_map, lawWith_call,
        romA_inr, mean_map, mean_own, System.query]
      rcases hz : Γ.set t.sim z with _ | v
      · simp only [mean_lawWith_map, lawWith_call, if_true]
        rw [← mean_add_const]
        have e1 : seen Γ t.sim T z = T z := by simp [seen, hz]
        have e2 : ∀ v, update (seen Γ t.sim T) z (some v) = seen Γ t.sim (update T z (some v)) := fun v => funext fun x => by
          by_cases c : x = z
          · subst c; simp [seen, hz]
          · simp [seen, update_of_ne c]
        have := prog_off (ν := ν) (A := fun _ => none) (H := {x | x ≠ z}) (z := z) (T := T) (T' := seen Γ t.sim T) (by simp)
          (fun x m => by have : x = z := by simpa using m
                         subst this; exact e1)
        rw [prog_none] at this
        rw [this]
        refine mean_mono _ fun r hr => ?_
        rw [e2, ← (mem_ro ν hr).1]
        refine ih r.1 (hk _) L { t with asked := ⟨z, r.1⟩ :: t.asked, log := ⟨z, r.1⟩ :: t.log } e r.2 hi ?_
        rw [(mem_ro ν hr).1, ← e2]
        exact le_trans (by gcongr; exact Tab.size_update_le _ _ _) hs'
      · have e1 : seen Γ t.sim T z = some v := by simp [seen, hz]
        simp only [ro_some ν e1, mean_pure, mean_lawWith_pure, if_true]
        exact ih v (hk _) L { t with asked := ⟨z, v⟩ :: t.asked } e T hi (le_trans (by gcongr; exact le_self_add) hs')
    | prove s w =>
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have : 1 ≤ n := h.2.1; omega⟩
      have hk : ∀ v, Asker.Fits (k v) q n := fun v => ⟨by simpa using h.1.2 v, by simpa using h.2.2 v⟩
      have hs' : Tab.size (seen Γ t.sim T) + (np + (q + np * n) : ℕ) ≤ N := by
        refine le_trans (le_of_eq ?_) hs; push_cast; ring
      simp only [System.realHost, System.forgetHost]
      split_ifs with a
      · simp only [serve_map, serve_call, System.idealHost, mean_lawWith_map, mean_own]
        let C : Option P → Prog Z V Prop := fun π => (·.1.1) <$> fold E ((k π).serve Γ.realHost ((s, w) :: L)) e
        have hC : ∀ π U, mean (lawWith (romA E ν) ((k π).serve Γ.realHost ((s, w) :: L)) (e, U)) (fun r => ind r.1.1) =
            val ν (C π) U := fun π U => by rw [mean_fold, val, mean_lawWith_map]
        simp only [hC]
        refine (st.le s w t.sim T (q + np * n) C a.1 hi
          (fun π => Law.calls_map.2 (calls_fold E (real_calls l (hk π) _) e)) hs').trans ?_
        rw [← mean_record ν (Γ.simulate s t.sim) t.log, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
        refine add_le_add_left (le_trans (mean_mono _ fun r hr => ?_) (mean_add_const ..).le) _
        have hr' : (r.1.1, r.2) ∈ (lawWith (ro ν) (Γ.simulate s t.sim) T).support := by
          rw [← record_fst (Γ.simulate s t.sim) t.log]; exact mem_lawWith_map.2 ⟨r, hr, rfl⟩
        obtain ⟨i, z⟩ := st.keeps s t.sim T hi _ hr'
        rw [← hC]
        refine ih r.1.1.1 (hk _) _ { t with sim := r.1.1.2, simulated := s :: t.simulated, log := r.1.2 } e r.2 i ?_
        refine le_trans ?_ hs'
        refine le_trans (add_le_add_left z _) (le_of_eq ?_); push_cast; ring
      · simp only [serve_pure, mean_lawWith_pure]
        refine (ih none (hk _) L t e T hi (le_trans ?_ hs')).trans (by gcongr; simp)
        exact add_le_add_right (Nat.cast_le.2 (Nat.le_add_left _ _)) _
/-- Zero knowledge from the step. -/
theorem hides_of_step {Inv : Γ.σ → Prop} {np : ℕ} {ε : ℕ → ℝ} (hε : ∀ N, 0 ≤ ε N) (h0 : ∀ z, Γ.set Γ.start z = none)
    (i0 : Inv Γ.start) (l : ∀ s w, Law.Calls (fun _ => true) (Γ.prove s w) np)
    (st : ∀ N, Step ν Γ Inv np N (.ofReal (ε N))) : Γ.Hides ν fun q n => n * ε (q + n * np) := by
  intro G RG E B q n h
  rw [System.slack, sub_le_iff_le_add']
  have := Env.pr_le_of_law (rom E ν) (rom E ν) (p := Γ.real B) (p' := Prod.fst <$> Γ.ideal true (Γ.orGuessed B)) (k := 1)
    (e := n * ε (q + n * np)) zero_le_one (mul_nonneg n.cast_nonneg (hε _)) ?_
  · simpa using this
  rw [ENNReal.ofReal_one, one_mul, Env.law_true, Env.law_true, ← mean_add_const, ENNReal.ofReal_mul n.cast_nonneg,
    ENNReal.ofReal_natCast]
  show mean (E.start.map _) (fun u => mean (lawWith (romA E ν) _ u) _) ≤ mean (E.start.map _) fun u => mean (lawWith (romA E ν) _ u) _ + _
  simp only [mean_map]
  refine mean_mono _ fun e _ => ?_
  have o : seen Γ Γ.start (fun _ => none) = fun _ => none := funext fun z => by simp [seen, h0]
  have := steps E l (st (q + n * np)) B h [] Γ.first e (fun _ => none) i0 (by
    show Tab.size (seen Γ Γ.start _) + _ ≤ _
    rw [o]; simp [Tab.size, Tab.dom, mul_comm])
  rw [show Γ.first.sim = Γ.start from rfl, o] at this
  show (mean (lawWith (romA E ν) (Γ.real B) (e, fun _ => none)) fun r : Prop × E.σ × Table V => ind r.1) ≤
    mean (lawWith (romA E ν) (Prod.fst <$> Γ.ideal true (Γ.orGuessed B)) (e, fun _ => none))
      (fun r : Prop × E.σ × Table V => ind r.1) + _
  simp only [System.real, mean_lawWith_map, System.orGuessed, System.ideal_bind, mean_lawWith_seq]
  refine this.trans (add_le_add_left (mean_mono _ fun r _ => ?_) _)
  simp only [serve_seq, serve_call, System.idealHost, pure_bind, serve_pure, mean_lawWith_pure]
  exact ind_mono Or.inl
end Vrf.Rounds
