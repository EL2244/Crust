import Vrf.Vole.Proof.Hide.MeetStep
/-! # The event meet, step by step -/
noncomputable section
namespace Vrf.Vole.Setup
open Classical Common Fintype Gadget Shape Function
open scoped ENNReal
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {ζ : Ending X} {A : Setup R X ζ} {n : ℕ}

theorem sum_union_le' {ι : Type} [DecidableEq ι] (s t : Finset ι) (f : ι → ℝ≥0∞) : ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x :=
  le_self_add.trans Finset.sum_union_inter.le
theorem Job.reps (j : A.Job) (u) : ∃ F : Finset (Pt R X), F.card ≤ nv S R ∧ (∀ z ∈ F, z.salted = some j.m.σ) ∧
    ∀ z, j.dark u z → ∃ z' ∈ F, z.alike z' := by
  have few := A.Y.few j.m.σ (A.x j.s j.w ∘ .inl) j.m.π.later.c j.m.π.opening u
  have fin := Set.finite_of_encard_le_coe few
  let leaf (i) : Pt R X := .leaf j.m.σ i (part j.m.π.later.c i) (A.Y.seed (A.x j.s j.w ∘ .inl) j.m.π.later.c j.m.π.opening u i)
  let lab (k) : Pt R X := .label j.m.σ (X.tag default) k (j.m.note k + S.cut (A.x j.s j.w))
  refine ⟨fin.toFinset ∪ Finset.univ.image leaf ∪ Finset.univ.image lab, ?_, fun z hz => ?_, fun z h => ?_⟩
  · rw [fin.encard_eq_coe_toFinset_card, Nat.cast_le] at few
    have a : (Finset.univ.image leaf).card ≤ ∑ i, 2 ^ (S.n i + 1) := Finset.card_image_le.trans
      ((Finset.card_eq_sum_ones _).trans_le (Finset.sum_le_sum fun _ _ => Nat.one_le_two_pow))
    have b : (Finset.univ.image lab).card ≤ card S.E := Finset.card_image_le
    refine (Finset.card_union_le ..).trans ((add_le_add_left (Finset.card_union_le ..) _).trans ?_)
    unfold nv; omega
  · simp only [Finset.mem_union, Set.Finite.mem_toFinset, Finset.mem_image] at hz
    rcases hz with (h | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩
    exacts [Job.dark_salt (.inl (.inl h)), rfl, rfl]
  · rcases h with (h | ⟨i, rfl⟩) | ⟨t, k, rfl⟩
    · exact ⟨z, by simp only [Finset.mem_union, Set.Finite.mem_toFinset]; exact .inl (.inl h), .inl rfl⟩
    · exact ⟨leaf i, by simp, .inl rfl⟩
    · exact ⟨lab k, by simp, .inr ⟨_, _, _, _, _, rfl, rfl⟩⟩
theorem reps (J : List A.Job) (u : A.Job → A.Y.Rest) : ∃ F : Finset (Pt R X),
    (∀ σ, ∑ z ∈ F, ind (z.salted = some σ) ≤ nv S R * J.countP (·.m.σ = σ)) ∧ ∀ j ∈ J, ∀ z, j.dark (u j) z → ∃ z' ∈ F, z.alike z' := by
  induction J with
  | nil => exact ⟨∅, by simp, by simp⟩
  | cons j J ih =>
    obtain ⟨F, a, b⟩ := ih
    obtain ⟨F', a', b', c'⟩ := j.reps (u j)
    refine ⟨F' ∪ F, fun σ => (sum_union_le' ..).trans ?_, fun j' m z h => ?_⟩
    · rw [List.countP_cons, Nat.cast_add, mul_add, add_comm]
      refine add_le_add (a σ) ?_
      by_cases e : j.m.σ = σ
      · exact (Finset.sum_le_card_nsmul _ _ 1 fun _ _ => ind_le_one _).trans (by simpa [e] using a')
      · exact (Finset.sum_eq_zero fun z m => ind_neg fun h => e (Option.some.inj ((b' z m).symm.trans h))).trans_le zero_le
    · rcases List.mem_cons.1 m with rfl | m
      · exact (c' z h).imp fun _ e => ⟨Finset.mem_union_left _ e.1, e.2⟩
      · exact (b j' m z h).imp fun _ e => ⟨Finset.mem_union_right _ e.1, e.2⟩
theorem jobs_index (L : List (A.St × A.W)) (l : A.Sim) : ∀ j ∈ jobs L l, j.k < l.length ∧ (j.s, j.w) ∈ L := by
  induction l generalizing L with
  | nil => cases L <;> simp [jobs]
  | cons y l ih =>
    rcases L with _ | ⟨x, L⟩
    · simp [jobs]
    · intro j hj
      rcases List.mem_append.1 hj with h | h
      · obtain ⟨m, -, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 h); simp
      · exact ⟨Nat.lt_succ_of_lt (ih L j h).1, List.mem_cons_of_mem _ (ih L j h).2⟩
/-- The number of proofs in the list with a salt. -/
def mult (l : A.Sim) (σ : X.Salt) : ℕ := l.countP fun y => ∃ m ∈ y.2, m.σ = σ
theorem jobs_mult (L : List (A.St × A.W)) (l : A.Sim) (σ : X.Salt) : (jobs L l).countP (·.m.σ = σ) ≤ mult l σ := by
  induction l generalizing L with
  | nil => cases L <;> simp [jobs]
  | cons y l ih =>
    rcases L with _ | ⟨x, L⟩
    · simp [jobs]
    · have := ih L
      rcases y with ⟨s, _ | m⟩
      · exact this.trans (List.sublist_cons_self ..).countP_le
      · simp only [jobs, mult, Option.map_some, Option.toList_some, List.singleton_append, List.countP_cons]
        exact add_le_add this (by by_cases e : m.σ = σ <;> simp [e])
theorem only_late (s sent σ) : Only (fun z => ∀ a b e, z ≠ .coins a b e) (A.late s sent σ) := fun p => by
  show Only _ (match A.F.found p with | some (i, c) => _ | _ => _)
  split
  · refine only_bind (only_sample _) fun o => only_bind (only_sample _) fun d =>
      only_bind ((A.Y.regrow_only ..).mono fun _ ⟨_, _, e, _⟩ => by simp [e]) fun y => ?_
    rcases y with _ | y
    · trivial
    refine only_bind ?_ fun _ => only_bind (A.only_labels (by simp) (by simp) ..) fun _ => trivial
    exact only_bind (only_allD fun _ => only_ite (fun _ => trivial) fun _ => only_call (by simp)) fun _ =>
      only_bind (only_all fun _ => only_call (by simp)) fun _ => only_bind (only_call (by simp)) fun _ =>
      only_bind (only_call (by simp)) fun _ => only_bind (only_call (by simp)) fun _ =>
      only_bind (ζ.only_rounds (by simp) (by simp) ..) fun _ => only_bind (ζ.only_chi (by simp)) fun _ =>
      only_bind (ζ.only_third (by simp)) fun _ => trivial
  · trivial
theorem late_cases {s sent σ T r} (hr : r ∈ (lawWith (ro Pt.law) (A.late s sent σ) T).support) :
    r = (none, T) ∨ ∃ m ∈ r.1, m.σ = σ := by
  obtain ⟨⟨p, T'⟩, hp, h⟩ := mem_lawWith_seq.1 hr
  obtain ⟨-, rfl : T' = T⟩ := mem_lawWith_sample.1 hp
  rcases e : A.F.found p with _ | ⟨i, c⟩ <;> simp only [e] at h
  · exact .inl (mem_lawWith_pure.1 h)
  obtain ⟨o, ho, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain ⟨d, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  change r ∈ (lawWith _ (drawn σ c o d s sent p i) _).support at h
  rw [drawn_eq d s sent p i (found_short e) ho] at h
  obtain ⟨y, hy, h⟩ := mem_lawWith_seq.1 h
  obtain ⟨⟨m, a, b, -⟩, -⟩ := after_probe d s sent p i (found_short e) ho hy h
  exact .inr ⟨m, a, b⟩

/-- The event meet read from the table, or a point of coins that the adversary did not ask. -/
def meetT (J : List A.Job) (asked : Nizk.Log (Pt.Ans (R := R) (X := X))) (T : Tab (Pt.Ans (R := R) (X := X))) (ω : A.Ω n) : Prop :=
  (∃ j ∈ J, ∃ z, T z ≠ none ∧ (∀ y ∈ asked, y.1 ≠ z) ∧ j.hid (ω.at j.k).1 z) ∨
    (¬ J.Pairwise fun j j' => ∀ z, ¬ (j.hid (ω.at j.k).1 z ∧ j'.hid (ω.at j'.k).1 z)) ∨
    ∃ a b e, T (.coins a b e) ≠ none ∧ ∀ y ∈ asked, y.1 ≠ .coins a b e
theorem meet_le {r : A.End} {T} (h : Nizk.Mirror r.2.log T) {ω : A.Ω n} (m : meet r ω) : meetT r.jobs r.2.asked T ω :=
  m.imp (fun ⟨j, a, z, b, c⟩ => ⟨j, a, z.1, by simp [h.1 z b], c⟩) .inl
theorem meetT_query {J t T z r} (hr : r ∈ (lawWith (ro Pt.law) (A.Γ.query true z t) T).support) {ω : A.Ω n}
    (m : meetT J r.1.2.asked r.2 ω) : meetT J t.asked T ω := by
  have key : r.1.2.asked = ⟨z, r.1.1⟩ :: t.asked ∧ ∀ y, y ≠ z → r.2 y = T y := by
    unfold Nizk.System.query at hr
    split at hr
    · rw [mem_lawWith_pure.1 hr]; exact ⟨rfl, fun _ _ => rfl⟩
    · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
      rw [lawWith_call] at hy; exact ⟨rfl, fun x e => by rw [(mem_ro _ hy).1, update_of_ne e]⟩
  have k {y} (a : r.2 y ≠ none) (b : ∀ x ∈ r.1.2.asked, x.1 ≠ y) : T y ≠ none ∧ ∀ x ∈ t.asked, x.1 ≠ y := by
    rw [key.1] at b
    exact ⟨key.2 y (b _ List.mem_cons_self).symm ▸ a, fun x m => b x (List.mem_cons_of_mem _ m)⟩
  exact m.imp (fun ⟨j, a, y, b, c, d⟩ => ⟨j, a, y, (k b c).1, (k b c).2, d⟩) (.imp_right fun ⟨a, b, e, c, d⟩ => ⟨a, b, e, k c d⟩)
variable {J : List A.Job} {asked : Nizk.Log (Pt.Ans (R := R) (X := X))} {T T₁ : Tab (Pt.Ans (R := R) (X := X))} {s : A.St} {w : A.W} {k : ℕ} {sent : X.Sent} {σ : X.Salt}
theorem meetT_step (hJ : A.co.once → X.binds ∧ ∀ j ∈ J, A.U.st j.s ≠ A.U.st s) (h₁ : ∀ z, (∀ a b, z ≠ .salt a b) → T₁ z = T z) {r}
    (hr : r ∈ (lawWith (ro Pt.law) (A.late s sent σ) T₁).support) {ω : A.Ω n}
    (m : meetT ((r.1.map fun m => Job.mk s w m k).toList ++ J) asked r.2 ω) :
    meetT J asked T ω ∨ Fresh s w k T₁ (fun z => ∃ j ∈ J, j.dark (ω.at j.k).1 z) (ω.at k).1 r := by
  have co {a b e} (h : r.2 (.coins a b e) ≠ none) : T (.coins a b e) ≠ none := by
    rwa [(only_late s sent σ).keeps _ hr fun h => h _ _ _ rfl, h₁ _ (by simp)] at h
  have sa {j : A.Job} {u z} (h : j.dark u z) : T₁ z = T z := h₁ z (by rintro _ _ rfl; exact nomatch Job.dark_salt h)
  rcases m with ⟨j, a, z, b, c, ⟨-, rfl⟩ | d⟩ | m | ⟨a, b, e, c, d⟩
  · exact .inl (.inr (.inr ⟨_, _, _, co b, c⟩))
  · rcases List.mem_append.1 a with a | a
    · obtain ⟨m, e, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 a)
      exact .inr ⟨z, .inr ⟨m, e, d, .inl b⟩⟩
    · by_cases f : T z = none
      · exact .inr ⟨z, .inl ⟨⟨j, a, d⟩, b, (sa d).trans f⟩⟩
      · exact .inl (.inl ⟨j, a, z, f, c, .inr d⟩)
  · rcases e : r.1 with _ | y <;> rw [e] at m
    · exact .inl (.inr (.inl m))
    simp only [Option.map_some, Option.toList_some, List.singleton_append, List.pairwise_cons, not_and_or, not_forall, not_not] at m
    rcases m with ⟨j, a, z, b⟩ | m
    swap; · exact .inl (.inr (.inl (by simpa only [not_and_or] using m)))
    obtain ⟨⟨o, rfl⟩ | b, ⟨-, e'⟩ | b'⟩ := (by simpa only [not_or, not_not] using b : _ ∧ _)
    · simp only [coinsAt, (hJ o).1, if_true] at e'
      injection e' with e'
      exact ((hJ o).2 j a (Option.some.inj e').symm).elim
    · exact nomatch Job.dark_salt b'
    · subst e'; exact nomatch Job.dark_salt b
    · exact .inr ⟨z, .inr ⟨y, e, b, .inr ⟨j, a, b'⟩⟩⟩
  · exact .inl (.inr (.inr ⟨a, b, e, co c, d⟩))
theorem at_here (ω : A.Ω n) (hk : k < n) (v) (j : ℕ) : Ω.at (update ω ⟨k, hk⟩ v) j = if j = k then v else ω.at j := by
  unfold Ω.at; split <;> split <;> simp_all [update_apply, Fin.ext_iff]
/-- The points of T with the salt σ. -/
def salts (T : Tab (Pt.Ans (R := R) (X := X))) (σ : X.Salt) : ℝ≥0∞ := ∑' z, ind (T z ≠ none ∧ z.salted = some σ)
theorem step_late {ε b : ℝ≥0∞} (hε : A.Y.Spread ε) (cut : Nonempty S.E → S.cut (A.x s w) ≠ 0) (hk : k < n) (hk' : ∀ j ∈ J, j.k < k)
    (hJ : A.co.once → X.binds ∧ ∀ j ∈ J, A.U.st j.s ≠ A.U.st s) (h₁ : ∀ z, (∀ a b, z ≠ .salt a b) → T₁ z = T z)
    (fin : (Tab.dom T).Finite) {G₀ : Prop} {G : Option (A.O.Made A.F) × Tab (Pt.Ans (R := R) (X := X)) → Prop}
    {ψ : Option (A.O.Made A.F) × Tab (Pt.Ans (R := R) (X := X)) → ℝ≥0∞} (hG : ∀ r ∈ (lawWith (ro Pt.law) (A.late s sent σ) T₁).support, G r → G₀)
    (h0 : ψ (none, T₁) ≤ b) (h : (∀ r ∈ (lawWith (ro Pt.law) (A.late s sent σ) T₁).support, (∃ m ∈ r.1, m.σ = σ) → ¬ G r ∧ ψ r ≤ b) ∨
      ∀ r ∈ (lawWith (ro Pt.law) (A.late s sent σ) T₁).support, (∃ m ∈ r.1, m.σ = σ) →
        ψ r + (salts T σ + nv S R * J.countP (·.m.σ = σ)) * ε ≤ b) :
    mean (lawWith (ro Pt.law) (A.late s sent σ) T₁) (fun r => mean (unif (A.Ω n)) (fun ω =>
      ind (meetT ((r.1.map fun m => Job.mk s w m k).toList ++ J) asked r.2 ω ∧ G r)) + ψ r) ≤
      mean (unif (A.Ω n)) (fun ω => ind (meetT J asked T ω ∧ G₀)) + b := by
  rcases h with h | h
  · refine mean_le _ fun r hr => ?_
    rcases late_cases hr with rfl | e
    · refine add_le_add (mean_ind_mono _ fun ω _ m => ⟨(meetT_step hJ h₁ hr m.1).resolve_right ?_, hG _ hr m.2⟩) h0
      rintro ⟨z, ⟨-, a, b⟩ | ⟨_, h, -⟩⟩
      exacts [a b, nomatch h]
    · exact add_le_add (mean_ind_mono _ fun ω _ m => ((h r hr e).1 m.2).elim) (h r hr e).2
  choose F hF hF' using fun ω : A.Ω n => reps J fun j => (ω.at j.k).1
  have := late_fresh (s := s) (w := w) (T := T₁) sent k hε cut (unif (A.Ω n)) (B := fun ω z => ∃ j ∈ J, j.dark (ω.at j.k).1 z)
    (Old := fun ω => fin.toFinset ∪ F ω) (fun ω z a c => Finset.mem_union_left _ (fin.mem_toFinset.2 (by
      rwa [h₁ z (by rintro _ _ rfl; exact c rfl)] at a))) (fun ω z ⟨j, a, c⟩ => ⟨fun e => (nomatch (Job.dark_salt c).symm.trans e),
      (hF' ω j a z c).imp fun _ e => ⟨Finset.mem_union_right _ e.1, e.2⟩⟩) (fun ω => ?_) h0 h
  · refine le_trans ?_ (add_le_add_right this _)
    rw [← mean_const (lawWith (ro Pt.law) (A.late s sent σ) T₁) (mean _ fun ω => ind (meetT J asked T ω ∧ G₀)), ← mean_add]
    refine mean_mono _ fun r hr => ?_
    rw [← add_assoc]
    refine add_le_add_left ((mean_ind_mono _ fun ω _ m => (meetT_step hJ h₁ hr m.1).imp_left (⟨·, hG r hr m.2⟩)).trans
      ((mean_ind_or_le ..).trans (add_le_add_right (le_of_eq ?_) _))) _
    rw [mean_unif_update ⟨k, hk⟩]
    refine congrArg _ (funext fun ω => ?_)
    have e (v) : (fun z => ∃ j ∈ J, j.dark (Ω.at (update ω ⟨k, hk⟩ v) j.k).1 z) = fun z => ∃ j ∈ J, j.dark (Ω.at ω j.k).1 z :=
      funext fun z => propext (exists_congr fun j => and_congr_right fun a => by rw [at_here, if_neg (hk' j a).ne])
    simp only [e]
    simp only [at_here, if_true, mean_unif_prod, mean_const]
  · refine (sum_union_le' ..).trans (add_le_add ?_ (hF ω σ))
    exact (Finset.sum_le_sum fun z m => ind_mono fun e => ⟨fin.mem_toFinset.1 m, e⟩).trans (ENNReal.sum_le_tsum _)
end Vrf.Vole.Setup
