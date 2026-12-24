import Vrf.Vole.Proof.Hide.MeetJobs
/-! # Proofs meet rarely -/
noncomputable section
namespace Vrf.Vole.Setup
open Classical Common Fintype Gadget Shape Function
open scoped ENNReal
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {ζ : Ending X} {A : Setup R X ζ}

/-- The list has room, and holds the statements that were served. -/
def Keeps (n₀ n : ℕ) (L : List (A.St × A.W)) (l : A.Sim) : Prop := l.length + n ≤ n₀ ∧
  (A.co.once → ∀ a, (∃ y ∈ L, A.U.st y.1 = a) ↔ ∃ y ∈ l, A.U.st y.1 = a)
theorem keeps_step {n₀ n L l} (s : A.St) (w : A.W) (h : Keeps n₀ (n + 1) L l) :
    Leaves (fun r => Keeps n₀ n ((s, w) :: L) r.2) (A.sim s l) := by
  unfold sim Setup.Γ Ops.system
  dsimp only
  split
  · next y e =>
    refine ⟨by have := h.1; dsimp only; omega, fun o a => ?_⟩
    have m := List.mem_of_find?_eq_some e
    have e : A.U.st y.1 = A.U.st s := And.right (by simpa using List.find?_some e)
    simp only [List.mem_cons, exists_eq_or_imp, h.2 o]
    exact or_iff_right_of_imp fun e' => ⟨y, m, e.trans e'⟩
  · exact fun _ => Hop.leaves_map _ fun m => ⟨by have := h.1; simp only [List.length_cons]; omega, fun o a => by
      simp only [List.mem_cons, exists_eq_or_imp, h.2 o]⟩
theorem firsts_within (L : List (A.St × A.W)) : firsts L ⊆ L := by
  induction L with
  | nil => exact fun _ h => h
  | cons x L ih => rw [firsts]; split; exacts [List.subset_cons_of_subset _ ih, List.cons_subset_cons _ ih]
theorem prove_step (hU : A.U.Direct A.x A.a) {ns N q n n₀ L} {t : A.Γ.State} {T} (hs : A.Short ns) (h : A.Γ.Fine ns N q (n + 1) t T)
    (i : Keeps n₀ (n + 1) L t.sim) (s w) {φ : List A.Job → A.Sim → Tab (Pt.Ans (R := R) (X := X)) → ℝ≥0∞} {c : ℝ≥0∞} (h0 : φ (jobs (firsts L) t.sim) t.sim T ≤ c)
    (h1 : (A.co.once → ∀ j ∈ jobs (firsts L) t.sim, A.U.st j.s ≠ A.U.st s) →
      (∀ r ∈ (lawWith (ro Pt.law) (A.fresh s) T).support, Tab.size r.2 ≤ N) → mean (lawWith (ro Pt.law) (A.fresh s) T) (fun r =>
        φ ((r.1.map fun m => Job.mk s w m (show A.Sim from t.sim).length).toList ++ jobs (firsts L) t.sim) ((s, r.1) :: t.sim) r.2) ≤ c) :
    mean (lawWith (ro Pt.law) (Nizk.record (A.sim s t.sim) t.log) T)
      (fun r => φ (jobs (firsts ((s, w) :: L)) r.1.1.2) r.1.1.2 r.2) ≤ c := by
  refine (Nizk.mean_record Pt.law (A.sim s t.sim) t.log T fun r => φ (jobs (firsts ((s, w) :: L)) r.1.2) r.1.2 r.2).trans_le ?_
  rcases simulate_same hU s t.sim with ⟨y, m, o, e⟩ | ⟨f, e⟩
  · rw [e, firsts, if_pos ⟨o.1, (i.2 o.1 _).2 ⟨y, m, o.2⟩⟩]; exact (mean_pure ..).trans_le h0
  · have f' (o : A.co.once) (y) (m : y ∈ L) : A.U.st y.1 ≠ A.U.st s := fun e =>
      let ⟨y', m', e'⟩ := (i.2 o _).1 ⟨y, m, e⟩; f y' m' ⟨o, e'⟩
    have sz := ro_table_grows Pt.law (hs s t.sim) (fun _ => rfl) T
    change ∀ r ∈ (lawWith _ (A.sim s t.sim) T).support, _ at sz
    rw [e] at sz ⊢
    rw [mean_lawWith_map, firsts, if_neg fun ⟨o, y, m, e⟩ => f' o y m e]
    refine h1 (fun o j m => f' o _ (firsts_within L (jobs_index _ _ j m).2)) fun r hr =>
      (sz _ (mem_lawWith_map.2 ⟨r, hr, rfl⟩)).trans ((add_le_add_left h.1.size _).trans ?_)
    have := h.2 hs
    rw [Nat.add_mul] at this
    exact_mod_cast (by omega)
theorem sum_salts {T : Tab (Pt.Ans (R := R) (X := X))} {N : ℕ} (h : Tab.size T ≤ N) : ∑ σ, salts T σ ≤ N := by
  have fin := Set.finite_of_encard_le_coe h
  rw [Tab.size, fin.encard_eq_coe_toFinset_card, Nat.cast_le] at h
  simp only [salts, ← tsum_fintype (L := .unconditional _)]
  rw [ENNReal.tsum_comm, tsum_eq_sum (s := fin.toFinset) fun z m => by
    simp only [ind_neg fun e : T z ≠ none ∧ _ => m (fin.mem_toFinset.2 e.1), tsum_zero]]
  refine (Finset.sum_le_card_nsmul _ _ 1 fun z _ => ?_).trans (by simpa using h)
  rcases z.salted with _ | σ
  · simp [ind]
  · rw [tsum_eq_single σ fun b e => ind_neg fun h => e (Option.some.inj h.2).symm]; exact ind_le_one _
theorem sum_mult (l : A.Sim) : ∑ σ, mult l σ ≤ l.length := by
  induction l with
  | nil => simp [mult]
  | cons y l ih =>
    simp only [mult, List.countP_cons, Finset.sum_add_distrib, List.length_cons] at ih ⊢
    refine add_le_add ih ?_
    rcases y with ⟨s, _ | m⟩
    · simp
    · rw [Finset.sum_eq_single (show X.Salt from m.σ) (fun b _ e => if_neg (by simpa using e.symm)) fun h => (h (Finset.mem_univ _)).elim]; split <;> simp
theorem salts_mono {T T' : Tab (Pt.Ans (R := R) (X := X))} (h : ∀ z, T z ≠ none → T' z ≠ none) (σ) : salts T σ ≤ salts T' σ :=
  ENNReal.tsum_le_tsum fun z => ind_mono (And.imp_left (h z))
theorem salt_keeps {a b T r} (hr : r ∈ (lawWith (ro Pt.law) (A.O.salt a b) T).support) (z) (h : ∀ a b, z ≠ .salt a b) : r.2 z = T z :=
  (only_salt (D := fun z => ∃ a b, z = .salt a b) (fun _ _ => ⟨_, _, rfl⟩) a b).keeps _ hr fun ⟨_, _, e⟩ => h _ _ e

/-! ## Fresh coins -/
variable (A) in
def collT (T : Tab (Pt.Ans (R := R) (X := X))) : Prop := A.sa = .hashed ∧ ∃ s a s' a' σ, (s, a) ≠ (s', a') ∧ T (.salt s a) = some σ ∧ T (.salt s' a') = some σ
theorem collT_mono {T T' : Tab (Pt.Ans (R := R) (X := X))} (h : ∀ z v, T z = some v → T' z = some v) (c : A.collT T) : A.collT T' :=
  c.imp_right fun ⟨s, a, s', a', σ, n, e, e'⟩ => ⟨s, a, s', a', σ, n, h _ _ e, h _ _ e'⟩
theorem salt_share (st T σ) : mean (unif X.Sent) (fun a => mean (lawWith (ro Pt.law) (A.O.salt st a) T) fun r =>
    ind (¬ A.collT r.2 ∧ r.1 = σ)) ≤ A.saltShare := by
  have one (B : Set X.Sent) (h : B.Subsingleton) : mean (unif X.Sent) (fun a => ind (a ∈ B)) ≤ (card X.Sent : ℝ≥0∞)⁻¹ :=
    (mean_unif_set B 1 (Set.encard_le_one_iff_subsingleton.2 h)).trans (by simp)
  unfold saltShare collT Setup.O hashed
  dsimp only
  rcases A.sa with _ | e | e
  · refine le_trans (mean_mono _ (g' := fun a => ind (a ∈ {a | ¬ (∃ s a s' a' σ, (s, a) ≠ (s', a') ∧ T (.salt s a) = some σ ∧
      T (.salt s' a') = some σ) ∧ T (.salt st a) = some σ}) + (card X.Salt : ℝ≥0∞)⁻¹) fun a _ => ?_) ?_
    · rw [at', lawWith_call]
      rcases h : T (.salt st a) with _ | v
      · rw [ro_none _ h, mean_map]
        exact ((mean_ind_mono _ fun v _ e => e.2).trans ((mean_ind_eq ..).trans_le (unif_apply _).le)).trans le_add_self
      · rw [ro_some _ h, mean_pure]
        exact (ind_mono fun e => ⟨fun c => e.1 ⟨rfl, c⟩, h.trans (congrArg some e.2)⟩).trans le_self_add
    · rw [mean_add_const]
      exact add_le_add_left (one _ fun a h b h' => by_contra fun n => h.1 ⟨_, _, _, _, _, by simpa using n, h.2, h'.2⟩) _
  · exact ((mean_mono _ fun a _ => (mean_lawWith_pure ..).trans_le (ind_mono And.right)).trans (one {a | e (st, a) = σ}
      fun a h b h' => by simpa using e.injective (h.trans h'.symm))).trans le_self_add
  · exact ((mean_mono _ fun a _ => (mean_lawWith_pure ..).trans_le (ind_mono And.right)).trans (one {a | e a = σ}
      fun a h b h' => e.injective (h.trans h'.symm))).trans le_self_add
theorem salt_weight (st T) (cnt : X.Salt → ℝ≥0∞) : mean (unif X.Sent) (fun a => mean (lawWith (ro Pt.law)
    (show Run X R X.Salt from A.O.salt st a) T) fun r => ind (¬ A.collT r.2) * cnt r.1) ≤ ∑ σ, A.saltShare * cnt σ := by
  have e (P : Prop) (σ) : ind P * cnt σ = ∑ σ', ind (P ∧ σ = σ') * cnt σ' := by
    rw [Finset.sum_eq_single σ (fun b _ e => by rw [ind_neg fun h => e h.2.symm, zero_mul]) (by simp)]; simp
  refine (congrArg _ (funext fun a => congrArg _ (funext fun r => e ..))).trans_le ?_
  simp only [mean_sum, mean_mul_const]
  exact Finset.sum_le_sum fun σ _ => mul_le_mul_left (salt_share _ T σ) _
theorem mirror_mem {L T z v} (h : Nizk.Mirror (V := Pt.Ans (R := R) (X := X)) L T) (e : T z = some v) : ⟨z, v⟩ ∈ L := by
  obtain ⟨⟨y, v'⟩, m, e'⟩ := h.2 z (by simp [e])
  obtain rfl : y = z := e'
  obtain rfl : v = v' := Option.some.inj (e.symm.trans (h.1 _ m))
  exact m
variable (A)
theorem meet_rare : A.Meet := fun ns ε hU hs hc hε G α RG E B q n₀ hB => by
  let N := q + n₀ * ns
  let δ : ℝ≥0∞ := (N + n₀ * nv S R) * A.saltShare * ε
  have no : ¬ A.co.once := by rw [hc]; exact id
  refine (A.Γ.potential Pt.law ns N (Inv := Keeps n₀)
    (f := fun L t => mean (unif (A.Ω n₀)) fun ω => ind (meet (L, t) ω ∧ ¬ collide (L, t)))
    (Ψ := fun _ n L t T => mean (unif (A.Ω n₀)) (fun ω => ind (meetT (jobs (firsts L) t.sim) t.asked T ω ∧ ¬ A.collT T)) + n * δ)
    (fun q n L t T z _ _ => mean_le _ fun r hr => ?_) (fun q n L t T s w h i a => ?_) (fun _ _ _ s w h _ => keeps_step s w h)
    (fun _ _ _ h => ⟨by have := h.1; omega, h.2⟩) (fun _ _ _ _ _ => by gcongr; omega) (fun _ _ L t T h _ => ?_) E B hB le_rfl
    ⟨by simp [Setup.Γ, Ops.system], fun o => (no o).elim⟩).trans ?_
  · rw [(A.Γ.mem_query _ hr).1]
    exact add_le_add_left (mean_ind_mono _ fun ω _ m => ⟨meetT_query hr m.1, mt (collT_mono fun _ _ => ro_grows _ hr) m.2⟩) _
  · refine prove_step hU hs h i s w (c := _ + (n + 1 : ℕ) * δ) (φ := fun J _ T => mean (unif (A.Ω n₀))
      (fun ω => ind (meetT J t.asked T ω ∧ ¬ A.collT T)) + n * δ) (by gcongr; omega) fun _ _ => ?_
    have hT : Tab.size T ≤ N := h.1.size.trans (by have := h.2 hs; exact_mod_cast (by omega))
    let cnt (σ) : ℝ≥0∞ := salts T σ + nv S R * (jobs (firsts L) t.sim).countP (·.m.σ = σ)
    rw [mean_add_const, Nat.cast_succ, add_mul, one_mul, add_comm (_ * _), ← add_assoc, fresh, nonce_fresh hc]
    refine add_le_add_left ((mean_lawWith_sample_seq ..).trans_le ?_) _
    simp only [mean_lawWith_seq]
    refine ((mean_mono _ fun a' _ => mean_mono _ fun y hy => (mean_mono _ fun _ _ => le_self_add).trans
      (step_late (b := ind (¬ A.collT y.2) * cnt y.1 * ε) (ψ := fun _ => 0) hε (hU.cut s w a.1) (by have := i.1; omega)
        (fun j m => (jobs_index _ _ j m).1) (fun o => (no o).elim) (salt_keeps hy) (Set.finite_of_encard_le_coe hT)
        (fun r hr => mt fun c => collT_mono (fun _ _ => ro_grows _ hr) (collT_mono (fun _ _ => ro_grows _ hy) c)) zero_le ?_)).trans ?_)
    · by_cases c : A.collT y.2
      · exact .inl fun r hr _ => ⟨not_not.2 (collT_mono (fun _ _ => ro_grows _ hr) c), zero_le⟩
      · exact .inr fun r hr _ => by rw [ind_pos c, one_mul, zero_add]
    simp only [mean_add, mean_const, mean_mul_const]
    refine (mean_add ..).trans_le (add_le_add (mean_const ..).le ((mean_mul_const ..).trans_le (mul_le_mul_left ?_ ε)))
    refine (salt_weight _ T cnt).trans ?_
    rw [← Finset.mul_sum, mul_comm, Finset.sum_add_distrib, ← Finset.mul_sum, mul_comm (n₀ : ℝ≥0∞)]
    gcongr
    · exact sum_salts hT
    · exact_mod_cast (Finset.sum_le_sum fun σ _ => jobs_mult _ _ σ).trans ((sum_mult _).trans (by have := i.1; omega))
  · refine le_trans (mean_ind_mono _ fun ω _ m => ⟨meet_le (r := (L, t)) h.1 m.1, fun ⟨o, s, a, s', a', σ, n, e, e'⟩ =>
      m.2 ⟨o, s, a, s', a', σ, n, mirror_mem h.1 e, mirror_mem h.1 e'⟩⟩) le_self_add
  · rw [(mean_ind_eq_zero ..).2 (by simp [meetT, jobs, firsts]), zero_add]
    simp only [δ, N, Nat.cast_add, Nat.cast_mul, mul_assoc, le_refl]

/-! ## Shared salts -/
/-- More than t proofs have one salt. -/
def crowded (l : A.Sim) : Prop := ∃ σ, A.t < mult l σ
/-- Each logged or hidden point with the salt σ is paid once for each proof with σ. -/
def MeetShort : Prop := ∀ ns ε, A.U.Direct A.x A.a → A.Short ns → (A.co.once → X.binds) → A.Y.Spread ε →
  A.Rare (fun n r => mean (unif (A.Ω n)) fun ω => ind (meet r ω ∧ ¬ A.crowded r.sim)) fun q n => A.t * (q + n * ns + n * nv S R) * ε
variable {A}
def paid (T : Tab (Pt.Ans (R := R) (X := X))) (l : A.Sim) : ℝ≥0∞ := ∑ σ, mult l σ * (salts T σ + nv S R * mult l σ)
theorem mult_le (y) (l : A.Sim) (σ) : mult l σ ≤ mult (y :: l) σ := (List.sublist_cons_self ..).countP_le
theorem paid_mono {T T' : Tab (Pt.Ans (R := R) (X := X))} (h : ∀ z, T z ≠ none → T' z ≠ none) {l l' : A.Sim} (h' : ∀ σ, mult l σ ≤ mult l' σ) :
    paid T l ≤ paid T' l' := Finset.sum_le_sum fun σ _ => by have := h' σ; have := salts_mono h σ; gcongr
theorem mult_cons {s} {y : Option (A.O.Made A.F)} {σ : X.Salt} (h : ∃ m ∈ y, m.σ = σ) (l : A.Sim) (σ') :
    mult ((s, y) :: l) σ' = mult l σ' + if σ = σ' then 1 else 0 := by
  obtain ⟨m, rfl, rfl⟩ := h
  rw [mult, List.countP_cons]; exact congrArg _ (if_congr (by simp) rfl rfl)
theorem paid_cons {T T' : Tab (Pt.Ans (R := R) (X := X))} (h : ∀ z, T z ≠ none → T' z ≠ none) {s} {y : Option (A.O.Made A.F)} {σ : X.Salt} (e : ∃ m ∈ y, m.σ = σ)
    (l : A.Sim) : paid T l + (salts T σ + nv S R * mult l σ) ≤ paid T' ((s, y) :: l) := by
  rw [paid, ← Finset.sum_ite_eq_of_mem Finset.univ σ (fun σ => salts T σ + nv S R * mult l σ) (Finset.mem_univ _),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun σ' _ => ?_
  have := salts_mono h σ'
  rw [mult_cons e]; split
  · rw [← add_one_mul, Nat.cast_succ]; gcongr; exact le_self_add
  · rw [add_zero, add_zero]; gcongr
theorem paid_le {T : Tab (Pt.Ans (R := R) (X := X))} {l : A.Sim} {N n : ℕ} (hT : Tab.size T ≤ N) (hl : l.length ≤ n) (c : ¬ A.crowded l) :
    paid T l ≤ A.t * (N + n * nv S R) := by
  refine (Finset.sum_le_sum fun σ _ => mul_le_mul_left (Nat.cast_le.2 (not_lt.1 fun e => c ⟨σ, e⟩)) _).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, mul_comm (n : ℝ≥0∞)]
  gcongr
  · exact sum_salts hT
  · exact_mod_cast (sum_mult l).trans hl
variable (A)
theorem meetShort_rare : A.MeetShort := fun ns ε hU hs hb hε G α RG E B q n₀ hB => by
  let N := q + n₀ * ns
  let cap : ℝ≥0∞ := A.t * (N + n₀ * nv S R)
  refine (A.Γ.potential Pt.law ns N (Inv := Keeps n₀)
    (f := fun L t => mean (unif (A.Ω n₀)) fun ω => ind (meet (L, t) ω ∧ ¬ A.crowded t.sim))
    (Ψ := fun _ n L t T => mean (unif (A.Ω n₀)) (fun ω => ind (meetT (jobs (firsts L) t.sim) t.asked T ω ∧ ¬ A.crowded t.sim)) +
      (cap - paid T t.sim) * ε)
    (fun q n L t T z _ _ => mean_le _ fun r hr => ?_) (fun q n L t T s w h i a => ?_) (fun _ _ _ s w h _ => keeps_step s w h)
    (fun _ _ _ h => ⟨by have := h.1; omega, h.2⟩) (fun _ _ _ _ _ => le_rfl) (fun _ _ L t T h _ =>
      (mean_ind_mono _ fun ω _ m => ⟨meet_le (r := (L, t)) h.1 m.1, m.2⟩).trans le_self_add) E B hB le_rfl
    ⟨by simp [Setup.Γ, Ops.system], fun _ => by simp [Setup.Γ, Ops.system]⟩).trans ?_
  · rw [(A.Γ.mem_query _ hr).1]
    exact add_le_add (mean_ind_mono _ fun ω _ m => ⟨meetT_query hr m.1, m.2⟩)
      (mul_le_mul_left (tsub_le_tsub_left (paid_mono (fun _ => ro_ne _ hr) fun _ => le_rfl) _) _)
  · refine prove_step hU hs h i s w (φ := fun J l T => mean (unif (A.Ω n₀))
      (fun ω => ind (meetT J t.asked T ω ∧ ¬ A.crowded l)) + (cap - paid T l) * ε) le_rfl fun hJ sz => ?_
    have hT : Tab.size T ≤ N := h.1.size.trans (by have := h.2 hs; exact_mod_cast (by omega))
    simp only [fresh, mean_lawWith_seq]
    refine mean_le _ fun x hx => mean_le _ fun y hy => ?_
    obtain rfl : T = x.2 := funext fun z => ((only_nonce (D := fun _ => False)).keeps _ hx id).symm
    have up {r} (hr : r ∈ (lawWith (ro Pt.law) (A.late s x.1 y.1) y.2).support) (z) (e : x.2 z ≠ none) := ro_ne _ hr (ro_ne _ hy e)
    have less {T} {l : A.Sim} (e : paid x.2 t.sim ≤ paid T l) : (cap - paid T l) * ε ≤ (cap - paid x.2 t.sim) * ε :=
      mul_le_mul_left (tsub_le_tsub_left e _) _
    refine step_late (G := fun r => ¬ A.crowded ((s, r.1) :: t.sim)) (ψ := fun r => (cap - paid r.2 ((s, r.1) :: t.sim)) * ε) hε
      (hU.cut s w a.1) (by have := i.1; omega) (fun j m => (jobs_index _ _ j m).1) (fun o => ⟨hb o, hJ o⟩) (salt_keeps hy)
      (Set.finite_of_encard_le_coe hT) (fun r hr => mt fun ⟨σ, c⟩ => ⟨σ, c.trans_le (mult_le ..)⟩)
      (less (paid_mono (fun _ => ro_ne _ hy) (mult_le _ _))) ?_
    by_cases c : A.crowded t.sim ∨ A.t ≤ mult t.sim y.1
    · refine .inl fun r hr e => ⟨not_not.2 ?_, less (paid_mono (up hr) (mult_le _ _))⟩
      exact c.elim (fun ⟨σ, c⟩ => ⟨σ, c.trans_le (mult_le ..)⟩) fun c => ⟨y.1, (Nat.lt_succ_of_le c).trans_eq ((mult_cons e t.sim y.1).trans (congrArg _ (if_pos rfl))).symm⟩
    refine .inr fun r hr e => ?_
    have top := paid_le (l := (s, r.1) :: t.sim) (n := n₀) (sz r (mem_lawWith_seq.2 ⟨x, hx, mem_lawWith_seq.2 ⟨y, hy, hr⟩⟩))
      (le_trans (Nat.succ_le_succ (Nat.le_add_right _ n)) i.1) fun ⟨σ, c'⟩ => by
        replace c' := c'.trans_eq (mult_cons e t.sim σ)
        split at c'
        · next e' => exact c (.inr (by subst e'; omega))
        · exact c (.inl ⟨σ, c'⟩)
    have more := paid_cons (up hr) (s := s) e t.sim
    rw [← add_mul]
    refine mul_le_mul_left (ENNReal.le_sub_of_add_le_right (ne_top_of_le_ne_top (by finiteness) (le_self_add.trans (more.trans top))) ?_) _
    rw [add_assoc]
    refine (add_le_add_right (le_trans ((add_comm ..).trans_le ?_) more) _).trans_eq (tsub_add_cancel_of_le top)
    exact add_le_add_right (add_le_add_right (mul_le_mul_right (Nat.cast_le.2 (jobs_mult ..)) _) _) _
  · rw [(mean_ind_eq_zero ..).2 (by simp [meetT, jobs, firsts]), zero_add]
    refine (mul_le_mul_left tsub_le_self _).trans ?_
    simp only [cap, N, Nat.cast_add, Nat.cast_mul, le_refl]
end Vrf.Vole.Setup
