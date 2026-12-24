import CheatingProver.Games
/-! The sessions as distributions of sets of points, and the counting that replaces a union bound. -/
open scoped ENNReal Classical
namespace RerandBarriers
noncomputable section
variable {X Y In Out α : Type} [Fintype X] [Fintype Y] [Nonempty Y] (v : Pubs X Y In Out) (N : ℕ)

def step (mk : Maker X Y In) (G : X → Y) (K : Finset X) : PMF (Finset X) :=
  (U (X → Y)).bind fun F => (mk (pw K G F)).bind fun r => ((v.pubs r.1 (N - 1)).pts r.2).map (K ∪ ·)
def cont (mk : ℕ → Maker X Y In) (a : ℕ) (K : Finset X) (G : X → Y) : ℕ → PMF (Finset X)
  | 0 => PMF.pure K
  | n + 1 => (cont mk a K G n).bind (step v N (mk (a + n)) G)

theorem val_session (mk G K f) : Ex ((session v N mk (res G K)).val G) f = Ex (step v N mk G K) fun K' => f (res G K') := by
  simp [session, step, val_lookup, join_res]
theorem val_learn (mk a K G n f) : Ex ((learn v N mk a (res G K) n).val G) f = Ex (cont v N mk a K G n) fun K' => f (res G K') := by
  induction n generalizing f with
  | zero => simp [learn, cont]
  | succ n ih => simp [learn, cont, ih, val_session]
theorem val_learn0 (mk G n f) : Ex ((learn v N mk 0 (fun _ => none) n).val G) f = Ex (cont v N mk 0 ∅ G n) fun K' => f (res G K') := by
  rw [← res_empty G, val_learn]
theorem cont_congr {mk mk' : ℕ → Maker X Y In} (a K G n) (h : ∀ t, t < n → mk (a + t) = mk' (a + t)) :
    cont v N mk a K G n = cont v N mk' a K G n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cont, cont, ih fun t ht => h t (by omega), h n (by omega)]
theorem cont_add (mk a K G m n f) : Ex (cont v N mk a K G (m + n)) f =
    Ex (cont v N mk a K G m) fun K' => Ex (cont v N mk (a + m) K' G n) f := by
  induction n generalizing f with
  | zero => simp [cont]
  | succ n ih => rw [← Nat.add_assoc]; simp [cont, ih, Nat.add_assoc]
theorem loc_cont (mk a K n) : Loc (fun G => cont v N mk a K G n) id := by
  intro G G' f h
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have z : ∀ K', (¬ ∀ x ∈ K', G x = G' x) → ∀ P, f (K' ∪ P) = 0 := fun K' c P => by
      by_contra n; exact c fun x hx => h _ n x (Finset.mem_union_left _ hx)
    simp only [cont, Ex_bind]
    rw [Ex_congr (g := fun K' => Ex (step v N (mk (a + n)) G' K') f) fun K' => ?_]
    · exact ih _ fun K' c => by by_contra n; exact c (by simp [step, z K' n])
    · by_cases c : ∀ x ∈ K', G x = G' x
      · have : pw K' G = pw K' G' := by funext F x; by_cases b : x ∈ K' <;> simp [pw, b, c x]
        simp [step, this]
      · simp [step, z K' c]

omit [Fintype X] [Fintype Y] [Nonempty Y] in
theorem pw_pw (K : Finset X) (O G F : X → Y) : pw K (pw K O G) F = pw K O F := by
  funext x; by_cases b : x ∈ K <;> simp [pw, b]
/-- Given the history, the real oracle and a private one can change places. -/
theorem swap {κ : (X → Y) → PMF (Finset X)} (l : Loc κ id) (h : Finset X → (X → Y) → (X → Y) → ℝ≥0∞) :
    (Ex (U (X → Y)) fun O => Ex (κ O) fun K => Ex (U (X → Y)) fun F => h K O (pw K O F)) =
    Ex (U (X → Y)) fun O => Ex (κ O) fun K => Ex (U (X → Y)) fun F => h K (pw K O F) O := by
  rw [resample l fun K O => Ex (U (X → Y)) fun F => h K O (pw K O F),
    resample l fun K O => Ex (U (X → Y)) fun F => h K (pw K O F) O]
  simp only [id, pw_pw]
  exact Ex_congr fun O => Ex_congr fun K => Ex_comm _ _ _

omit [Fintype X] [Fintype Y] [Nonempty Y]
theorem pubs_succ (o n H f) : Ex ((v.pubs o (n + 1)).pts H) f =
    Ex ((v.pubs o n).pts H) fun D => Ex ((v.pub o).pts H) fun S => f (D ∪ S) := by
  simp [pts_run, Pubs.pubs]
theorem pubs_mono (o H) {f : Finset X → ℝ≥0∞} (hf : Monotone f) {n m : ℕ} (h : n ≤ m) :
    Ex ((v.pubs o n).pts H) f ≤ Ex ((v.pubs o m).pts H) f := by
  induction h with
  | refl => rfl
  | step _ ih =>
    rw [pubs_succ]
    exact ih.trans (Ex_mono fun D => le_Ex fun S => hf Finset.subset_union_left)
theorem pub_le (o H) {f : Finset X → ℝ≥0∞} (hf : Monotone f) {m : ℕ} (h : 1 ≤ m) :
    Ex ((v.pub o).pts H) f ≤ Ex ((v.pubs o m).pts H) f := by
  refine le_trans (le_of_eq ?_) (pubs_mono v o H hf h)
  rw [pubs_succ]; simp [pts_run, Pubs.pubs]
theorem tele (φ b : ℕ → ℝ≥0∞) (h : ∀ i, φ i + b i ≤ φ (i + 1)) (n : ℕ) : ∑ i ∈ Finset.range n, b i ≤ φ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ]; exact (add_le_add ih le_rfl).trans (h n)
/-- A set that meets Z outside D raises the count of points of Z seen. -/
theorem count_up (Z D S : Finset X) : ((Z ∩ D).card : ℝ≥0∞) + ind (¬ S ∩ Z ⊆ D) ≤ (Z ∩ (D ∪ S)).card := by
  have sub : Z ∩ D ⊆ Z ∩ (D ∪ S) := Finset.inter_subset_inter_left Finset.subset_union_left
  by_cases c : S ∩ Z ⊆ D
  · rw [ind_false (not_not.2 c), add_zero]; exact_mod_cast Finset.card_le_card sub
  · rw [ind_true c]
    obtain ⟨x, hx, hn⟩ := Finset.not_subset.1 c
    have : (Z ∩ D).card < (Z ∩ (D ∪ S)).card := Finset.card_lt_card
      ((Finset.ssubset_iff_of_subset sub).2 ⟨x, by simp_all, by simp [hn]⟩)
    exact_mod_cast this
theorem mono_new (Z K : Finset X) : Monotone fun S : Finset X => ind (¬ S ∩ Z ⊆ K) :=
  fun _ _ h => ind_mono fun c d => c ((Finset.inter_subset_inter_right h).trans d)
theorem card_pts {A : Alg X Y α} {q : ℕ} (h : A.Asks q) (H) (g : Finset X → Finset X) :
    Ex (A.run H) (fun r => ((r.2 ∩ g r.2).card : ℝ≥0∞)) ≤ q :=
  (Ex_mono_on fun r hr => by
    exact_mod_cast (Finset.card_le_card Finset.inter_subset_left).trans (Asks.card h H r hr)).trans (Ex_const _ _).le
end
end RerandBarriers
