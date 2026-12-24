import CheatingProver.Acceptance
/-! Claim 3 of Lemma 3, and the averages over the stopping indices. -/
open scoped ENNReal Classical
namespace RerandBarriers
noncomputable section
variable {X Y In Out α : Type} [Fintype X] [Fintype Y] [Nonempty Y] (v : Pubs X Y In Out) (N : ℕ) (P : Alg X Y In)

def lnk (β : Bool) (j i : ℕ) : ℝ≥0∞ := Ex (U (X → Y)) fun O => stage v N P j i O fun K r D =>
  Ex (U (X → Y)) fun F => Ex (P.val (pw ((r.2 ∪ D) \ K) F O)) fun o1 => chal v β r.1 o1 K D O
def gam : ℝ≥0∞ := Ex (U (X → Y)) fun H => Pr (P.bind v.pub) H false
/-- Session j meets Z at a point that the earlier ones missed. -/
def miss (Z : Finset X) (O : X → Y) (j : ℕ) : ℝ≥0∞ := Ex (hist v N P j O) fun K => Ex (U (X → Y)) fun F =>
  Ex (P.val (pw K O F)) fun o => Ex ((v.pubs o (N - 1)).pts (pw K O F)) fun S => ind (¬ S ∩ Z ⊆ K)
def missZ (j : ℕ) : ℝ≥0∞ := Ex (U (X → Y)) fun O => Ex (P.run O) fun r => miss v N P r.2 O j
def missT (j : ℕ) : ℝ≥0∞ := Ex (U (X → Y)) fun O => Ex (P.val O) fun o => Ex ((v.pub o).run O) fun r => miss v N P r.2 O j

theorem sum_miss (Z O n) : ∑ j ∈ Finset.range n, miss v N P Z O j ≤ Z.card := by
  refine (tele (fun j => Ex (hist v N P j O) fun K => (Z ∩ K).card) _ (fun j => ?_) n).trans
    (Ex_le fun K => by exact_mod_cast Finset.card_le_card Finset.inter_subset_left)
  simp only [miss, hist, cont, step, real, Ex_bind, Ex_map, ← Ex_add]
  refine Ex_mono fun K => ?_
  refine le_trans (le_of_eq ?_) (Ex_mono fun F => Ex_mono fun o => Ex_mono fun S => count_up Z K S)
  simp [Ex_add]
theorem sum_missZ {q : ℕ} (h : P.Asks q) (n) : ∑ j ∈ Finset.range n, missZ v N P j ≤ q := by
  simp only [missZ, ← Ex_sum]
  exact Ex_le fun O => (Ex_mono_on fun r hr => (sum_miss v N P _ O n).trans
    (by exact_mod_cast Asks.card h O r hr)).trans (Ex_const _ _).le
theorem sum_missT {T : ℕ} (h : ∀ o, (v.pub o).Asks T) (n) : ∑ j ∈ Finset.range n, missT v N P j ≤ T := by
  simp only [missT, ← Ex_sum]
  exact Ex_le fun O => Ex_le fun o => (Ex_mono_on fun r hr => (sum_miss v N P _ O n).trans
    (by exact_mod_cast Asks.card (h o) O r hr)).trans (Ex_const _ _).le

theorem altered (j i) (ψ : Finset X → In × Finset X → Finset X → (X → Y) → ℝ≥0∞) :
    (Ex (U (X → Y)) fun O => stage v N P j i O fun K r D => Ex (U (X → Y)) fun F => ψ K r D (pw ((r.2 ∪ D) \ K) F O)) =
    Ex (U (X → Y)) fun O => stage v N P j i O fun K r D => Ex (U (X → Y)) fun F => ψ K r D (pw K O F) := by
  rw [stage_fresh v N P j i fun K r D O => Ex (U (X → Y)) fun F => ψ K r D (pw ((r.2 ∪ D) \ K) F O)]
  refine Ex_congr fun O => Ex_congr fun K => Ex_congr fun r => Ex_congr fun D => ?_
  beta_reduce
  rw [Ex_comm, ← mix ((r.2 ∪ D) \ K) fun F => ψ K r D (pw K O F)]
  refine Ex_congr fun F => Ex_congr fun G => congrArg _ (funext fun x => ?_)
  by_cases a : x ∈ K <;> by_cases b : x ∈ r.2 <;> by_cases c : x ∈ D <;> simp [pw, a, b, c]

theorem lnk_false (j i) : lnk v N P false j i ≤ good0 v N P j i :=
  Ex_mono fun _ => stage_mono v N P fun _ _ _ => Ex_le fun _ => Ex_le fun _ => chal_false v _ _ _ _ _

theorem lnk_true (j i) (h1 : 1 ≤ N - 1) (hi : i ≤ N - 1) :
    1 ≤ lnk v N P true j i + gam v P + (gam v P + missZ v N P j + missT v N P j) := by
  have a : (Ex (U (X → Y)) fun O => stage v N P j i O fun _ r _ => Pr (v.pub r.1) O false) = gam v P := by
    simp [stage, gam, Pr, val_run _ P]
  have b : (Ex (U (X → Y)) fun O => stage v N P j i O fun K _ _ => Ex (U (X → Y)) fun F =>
      Ex (P.val (pw K O F)) fun o => Pr (v.pub o) (pw K O F) false) = gam v P := by
    have := resample (loc_hist v N P j) fun _ H => Ex (P.val H) fun o => Pr (v.pub o) H false
    simp only [stage, Ex_const, gam, Pr, val_bind, id] at this ⊢
    exact this.symm
  have c : (Ex (U (X → Y)) fun O => stage v N P j i O fun K r _ => Ex (U (X → Y)) fun F =>
      Ex (P.val (pw K O F)) fun o => hit v r.2 K o (pw K O F)) ≤ missZ v N P j := by
    refine Ex_mono fun O => ?_
    simp only [stage, Ex_const, miss]
    rw [Ex_comm]
    exact Ex_mono fun r => Ex_mono fun K => Ex_mono fun F => Ex_mono fun o => pub_le v o _ (mono_new _ _) h1
  have d : (Ex (U (X → Y)) fun O => stage v N P j i O fun K _ D => Ex (U (X → Y)) fun F =>
      Ex (P.val (pw K O F)) fun o => hit v D K o (pw K O F)) ≤ missT v N P j := by
    have := swap (loc_hist v N P j) fun K O H => Ex (P.run O) fun r => Ex ((v.pubs r.1 i).pts O) fun D =>
      Ex (P.val H) fun o => hit v D K o H
    refine le_trans (le_of_eq (Eq.trans ?_ this)) (Ex_mono fun O => ?_)
    · refine Ex_congr fun O => Ex_congr fun K => ?_
      rw [Ex_comm (U (X → Y))]; exact Ex_congr fun r => Ex_comm _ _ _
    · simp only [miss, hit, pts_run O (v.pub _), val_run _ P]
      simp only [Ex_comm ((v.pub _).run O), Ex_comm (P.run O)]
      refine Ex_mono fun K => Ex_mono fun F => Ex_mono fun r => ?_
      refine le_trans (le_of_eq ?_) (pubs_mono v r.1 (pw K O F)
        (f := fun b => Ex (P.run O) fun a => Ex ((v.pub a.1).run O) fun a => ind (¬ b ∩ a.2 ⊆ K))
        (fun S S' h => Ex_mono fun _ => Ex_mono fun a => mono_new a.2 K h) hi)
      exact Ex_congr fun _ => Ex_congr fun _ => Ex_congr fun _ => by rw [Finset.inter_comm]
  have e := altered v N P j i fun K r D H => Ex (P.val H) fun o => Pr (v.pub o) H false + hit v r.2 K o H + hit v D K o H
  simp only [Ex_add, stage_add] at e
  refine le_trans ?_ (add_le_add (add_le_add le_rfl a.le) (e.le.trans (add_le_add (add_le_add b.le c) d)))
  simp only [lnk, ← Ex_add, ← stage_add]
  refine le_Ex fun O => le_Ex fun K => le_Ex fun r => le_Ex fun D => ?_
  beta_reduce
  rw [← Ex_const (U (X → Y)) (Pr (v.pub r.1) O false), ← Ex_add, ← Ex_add]
  refine le_Ex fun F => ?_
  rw [← Ex_const (P.val (pw ((r.2 ∪ D) \ K) F O)) (Pr (v.pub r.1) O false), ← Ex_add, ← Ex_add]
  exact le_Ex fun o => chal_true v _ _ _ _ _ _ _

/-- The mean over the two stopping indices. -/
def avg (M N : ℕ) [NeZero M] [NeZero N] (f : ℕ → ℕ → ℝ≥0∞) : ℝ≥0∞ := Ex (U (Fin M)) fun j => Ex (U (Fin N)) fun i => f j i
theorem Ex_fin {n : ℕ} [NeZero n] {f : ℕ → ℝ≥0∞} {q : ℝ≥0∞} (h : ∑ i ∈ Finset.range n, f i ≤ q) :
    Ex (U (Fin n)) (fun i => f i) ≤ q / n := by
  rw [Ex_U, Fin.sum_univ_eq_sum_range f, Fintype.card_fin]; gcongr
variable (M : ℕ) [NeZero M] [NeZero N] {q T : ℕ}
theorem avg_false (h : P.Asks q) : avg M N (lnk v N P false) ≤ avg M N (acc v N fun _ => real P) + q / N := by
  refine (Ex_mono fun j : Fin M => Ex_mono fun i : Fin N => (lnk_false v N P j i).trans (good0_le v N P j i)).trans ?_
  simp only [Ex_add, Ex_const]
  exact add_le_add le_rfl (Ex_fin (sum_hit0 v P h N))
theorem avg_true (h : P.Asks q) (g : ∀ o, (v.pub o).Asks T) (hN : 2 ≤ N) :
    1 ≤ avg M N (lnk v N P true) + 2 * gam v P + (q + T) / M := by
  have : 1 ≤ Ex (U (Fin M)) fun j => Ex (U (Fin N)) fun i =>
      lnk v N P true j i + gam v P + (gam v P + missZ v N P j + missT v N P j) :=
    le_Ex fun j => le_Ex fun i => lnk_true v N P j i (by omega) (by omega)
  simp only [Ex_add, Ex_const] at this
  refine this.trans ((add_le_add le_rfl (add_le_add (add_le_add le_rfl (Ex_fin (sum_missZ v N P h M)))
    (Ex_fin (sum_missT v N P g M)))).trans (le_of_eq ?_))
  rw [avg, ENNReal.add_div]; ring
end
end RerandBarriers
