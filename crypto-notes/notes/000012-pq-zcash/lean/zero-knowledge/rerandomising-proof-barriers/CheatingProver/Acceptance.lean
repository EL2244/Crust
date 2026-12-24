import CheatingProver.Sessions
/-! Lemma 3, for one string, statement and witness. -/
open scoped ENNReal Classical
namespace RerandBarriers
noncomputable section
variable {X Y In Out α : Type} [Fintype X] [Fintype Y] [Nonempty Y] (v : Pubs X Y In Out) (N : ℕ) (P : Alg X Y In)

/-- The check accepts, and touches D only inside K. -/
def good (K D : Finset X) (o : In) (W : X → Y) : ℝ≥0∞ :=
  Ex ((v.rer o).val W) fun o' => Ex ((v.cout o').run W) fun r => ind (r.1 = true ∧ r.2 ∩ D ⊆ K)
/-- A public run meets Z outside D. -/
def hit (Z D : Finset X) (o : In) (W : X → Y) : ℝ≥0∞ := Ex ((v.pub o).pts W) fun S => ind (¬ S ∩ Z ⊆ D)
def hist (j : ℕ) (O : X → Y) : PMF (Finset X) := cont v N (fun _ => real P) 0 ∅ O j
/-- History, final proof and i public runs, all under O. -/
def stage (j i : ℕ) (O : X → Y) (f : Finset X → In × Finset X → Finset X → ℝ≥0∞) : ℝ≥0∞ :=
  Ex (hist v N P j O) fun K => Ex (P.run O) fun r => Ex ((v.pubs r.1 i).pts O) fun D => f K r D
theorem loc_hist (j) : Loc (hist v N P j) id := loc_cont v N _ 0 ∅ j
theorem stage_mono {j i O f g} (h : ∀ K r D, f K r D ≤ g K r D) : stage v N P j i O f ≤ stage v N P j i O g :=
  Ex_mono fun _ => Ex_mono fun _ => Ex_mono fun _ => h _ _ _
theorem stage_add (j i O f g) : stage v N P j i O (fun K r D => f K r D + g K r D) = stage v N P j i O f + stage v N P j i O g := by
  simp [stage, Ex_add]
theorem stage_fresh (j i) (f : Finset X → In × Finset X → Finset X → (X → Y) → ℝ≥0∞) :
    (Ex (U (X → Y)) fun O => stage v N P j i O fun K r D => f K r D O) =
    Ex (U (X → Y)) fun O => stage v N P j i O fun K r D => Ex (U (X → Y)) fun F => f K r D (pw (K ∪ r.2 ∪ D) O F) := by
  have l := ((loc_hist v N P j).bind fun _ => loc_run P).bind fun z => loc_run (v.pubs z.2.1 i)
  simpa [stage, pts_run] using resample l fun z O => f z.1.1 z.1.2 z.2.2 O

theorem claim1 (K D o O G) : good v K D o (pw D O (pw K O G)) ≤
    Ex ((v.rer o).val (pw D O (pw K O G))) fun o' => Pr (v.cout o') (pw K O G) true := by
  refine Ex_mono fun o' => ?_
  rw [loc_run (v.cout o') _ (pw K O G) _ fun r hr x hx => ?_, Pr, val_run]
  · exact Ex_mono fun r => ind_mono And.left
  · have c : r.2 ∩ D ⊆ K := by by_contra n; exact hr (ind_false fun d => n d.2)
    by_cases a : x ∈ D
    · simp [pw, a, c (Finset.mem_inter.2 ⟨hx, a⟩)]
    · simp [pw, a]
theorem claim2 (K Z D o O G) : good v K D o (pw (K ∪ Z ∪ D) O G) ≤
    good v K D o (pw D O (pw K O G)) + hit v Z D o (pw (K ∪ Z ∪ D) O G) := by
  have := upto ((v.rer o).bind fun o' => (v.cout o').trace) (pw (K ∪ Z ∪ D) O G) (pw D O (pw K O G))
    (fun r => ind (r.1.1 = true ∧ dom r.1.2 ∩ D ⊆ K)) fun _ => ind_le _
  simp only [run_bind, run_trace, dom_res] at this
  simp only [good, val_run]
  refine this.trans (add_le_add le_rfl ?_)
  simp only [hit, pts_run, Pubs.pub, run_bind, run_ret]
  refine le_Ex fun b => Ex_mono fun o' => Ex_mono fun r => ind_mono fun c d => c fun x hx => ?_
  by_cases a : x ∈ D
  · simp [pw, a]
  · have : x ∉ Z := fun z => a (d (by simp only [Finset.mem_inter, Finset.mem_union] at hx ⊢; tauto))
    simp [pw, a, this]

def acc (mk : ℕ → Maker X Y In) (j i : ℕ) : ℝ≥0∞ := Ex (U (X → Y)) fun G => Pr ((body v N mk j i).bind v.cout) G true
def good0 (j i : ℕ) : ℝ≥0∞ := Ex (U (X → Y)) fun O => stage v N P j i O fun K r D => good v K D r.1 O
def hit0 (i : ℕ) : ℝ≥0∞ := Ex (U (X → Y)) fun O => Ex (P.run O) fun r => Ex ((v.pubs r.1 i).pts O) fun D => hit v r.2 D r.1 O

theorem good0_le (j i) : good0 v N P j i ≤ acc v N (fun _ => real P) j i + hit0 v P i := by
  have a : acc v N (fun _ => real P) j i = Ex (U (X → Y)) fun O => stage v N P j i O fun K r D => Ex (U (X → Y)) fun G =>
      Ex ((v.rer r.1).val (pw D O (pw K O G))) fun o' => Pr (v.cout o') (pw K O G) true := by
    have := swap (loc_hist v N P j) fun K G H => Ex (P.run H) fun r => Ex ((v.pubs r.1 i).pts H) fun D =>
      Ex ((v.rer r.1).val (pw D H G)) fun o' => Pr (v.cout o') G true
    refine Eq.trans ?_ (this.trans ?_)
    · simp only [acc, Pr, body, val_bind, val_learn0, final, val_samp, val_patch, atop_res, real, Ex_map, hist]
      simp only [val_run _ P]
    · refine Ex_congr fun O => Ex_congr fun K => ?_
      rw [Ex_comm]; exact Ex_congr fun r => Ex_comm _ _ _
  have b : hit0 v P i = Ex (U (X → Y)) fun O => stage v N P j i O fun _ r D => hit v r.2 D r.1 O := by simp [hit0, stage]
  rw [a, b, good0, stage_fresh, stage_fresh v N P j i fun _ r D O => hit v r.2 D r.1 O, ← Ex_add]
  refine Ex_mono fun O => ?_
  rw [← stage_add]
  refine stage_mono v N P fun K r D => ?_
  rw [← Ex_add]
  exact Ex_mono fun G => (claim2 v K r.2 D r.1 O G).trans (add_le_add (claim1 v K D r.1 O G) le_rfl)

theorem sum_hit0 {q : ℕ} (h : P.Asks q) (n) : ∑ i ∈ Finset.range n, hit0 v P i ≤ q := by
  refine (tele (fun i => Ex (U (X → Y)) fun O => Ex (P.run O) fun r => Ex ((v.pubs r.1 i).pts O) fun D => (r.2 ∩ D).card) _
    (fun i => ?_) n).trans (Ex_le fun O => ?_)
  · simp only [hit0, ← Ex_add, pubs_succ]
    refine Ex_mono fun O => Ex_mono fun r => Ex_mono fun D => ?_
    rw [hit, ← Ex_const ((v.pub r.1).pts O) ((r.2 ∩ D).card : ℝ≥0∞), ← Ex_add]
    exact Ex_mono fun S => count_up _ _ _
  · exact (Ex_mono_on fun r hr => Ex_le fun D => by
      exact_mod_cast (Finset.card_le_card Finset.inter_subset_left).trans (Asks.card h O r hr)).trans (Ex_const _ _).le

def chal (β : Bool) (o0 o1 : In) (K D : Finset X) (O : X → Y) : ℝ≥0∞ := Pr ((challenge v o0 o1 β).bind (watch v K D)) O true
theorem chal_eq (β o0 o1 K D O) : chal v β o0 o1 K D O = Ex ((v.cin o0).val O) fun b0 => Ex ((v.cin o1).val O) fun b1 =>
    if b0 && b1 then good v K D (if β then o1 else o0) O else 0 := by
  simp only [chal, Pr, challenge, val_bind]
  refine Ex_congr fun b0 => Ex_congr fun b1 => ?_
  split_ifs <;> simp [watch, good, val_trace, ind_false]
theorem chal_false (o0 o1 K D O) : chal v false o0 o1 K D O ≤ good v K D o0 O := by
  rw [chal_eq]; exact Ex_le fun _ => Ex_le fun _ => by split_ifs <;> simp_all
theorem chal_true (o0 o1 K Z D O F) : 1 ≤ chal v true o0 o1 K D O + Pr (v.pub o0) O false +
    (Pr (v.pub o1) (pw ((Z ∪ D) \ K) F O) false + hit v Z K o1 (pw ((Z ∪ D) \ K) F O) + hit v D K o1 (pw ((Z ∪ D) \ K) F O)) := by
  set H := pw ((Z ∪ D) \ K) F O
  have e := loc_run (v.pub o1) H O (fun r => ind (r.1 = true ∧ r.2 ∩ (Z ∪ D) ⊆ K)) fun r hr x hx => by
    have c : r.2 ∩ (Z ∪ D) ⊆ K := by by_contra n; exact hr (ind_false fun d => n d.2)
    have : x ∉ (Z ∪ D) \ K := fun a => (Finset.mem_sdiff.1 a).2 (c (Finset.mem_inter.2 ⟨hx, (Finset.mem_sdiff.1 a).1⟩))
    simp only [H, pw, if_neg this]
  have a : Ex ((v.pub o1).run O) (fun r => ind (r.1 = true ∧ r.2 ∩ (Z ∪ D) ⊆ K)) ≤
      Ex ((v.cin o1).val O) fun b1 => if b1 then good v K D o1 O else 0 := by
    simp only [Pubs.pub, run_bind, run_ret, val_run, good]
    refine Ex_mono fun b => ?_
    split_ifs with hb
    · refine Ex_mono fun o' => Ex_mono fun r => ind_mono fun c => ⟨by simp_all, fun x hx => c.2 ?_⟩
      simp only [Finset.mem_inter, Finset.mem_union] at hx ⊢; tauto
    · exact Ex_le fun _ => Ex_le fun _ => (ind_false (by simp [hb])).le
  have b : 1 ≤ Ex ((v.pub o1).run H) (fun r => ind (r.1 = true ∧ r.2 ∩ (Z ∪ D) ⊆ K)) +
      (Pr (v.pub o1) H false + hit v Z K o1 H + hit v D K o1 H) := by
    simp only [Pr, hit, val_run, pts_run, ← Ex_add]
    refine le_Ex fun r => ?_
    by_cases c1 : r.1 = false
    · rw [ind_true c1]; exact le_add_left (le_add_right le_self_add)
    by_cases c2 : r.2 ∩ Z ⊆ K
    · by_cases c3 : r.2 ∩ D ⊆ K
      · rw [ind_true ⟨by simpa using c1, by rw [Finset.inter_union_distrib_left]; exact Finset.union_subset c2 c3⟩]
        exact le_self_add
      · rw [ind_true c3]; exact le_add_left le_add_self
    · rw [ind_true c2]; exact le_add_left (le_add_right le_add_self)
  have c := b.trans (add_le_add (e.le.trans a) le_rfl)
  rw [chal_eq, Pr, Pubs.pub, val_bind, ← Ex_add, ← Ex_const ((v.cin o0).val O) (_ + hit v D K o1 H), ← Ex_add]
  refine le_Ex fun b0 => ?_
  cases b0
  · exact le_add_right (le_add_left (by simp [ind_true]))
  · refine c.trans (add_le_add (le_add_right (le_of_eq ?_)) le_rfl)
    simp
end
end RerandBarriers
