import Vrf.Math.Database.Witness.Controls
/-! # A step that reads the list, and a load with the top 2 -/
noncomputable section
namespace Vrf.Database.Witness
open Classical Common Quantum Quantum.Textbook

/-- A step draws a beacon, and a list wins if it holds the beacon as an answer. -/
def beacon (X Y : Type) [Fintype Y] [Nonempty Y] : Game X Y Unit Y (Option Y) Empty :=
  ⟨.pure none, fun _ _ => unif Y, fun _ _ b => some b, fun s D => ∃ a ∈ D, s = some a.2, fun _ _ _ => 0, 1⟩
/-- A step wins with chance N/|Y| at most on tables of N entries, and for certain on a table that holds all values. -/
def Beacon : Prop := ∀ (Y : Type) [Fintype Y] [Nonempty Y], let M : ℝ := Fintype.card Y
  (∀ X N, (beacon X Y).Ok N (1 / M) 0 (N / M)) ∧ ∀ δ η ε, (beacon Y Y).Ok (Fintype.card Y) δ η ε → 1 ≤ ε
/-- The load counts the entries with the value 0, and two of them make a list heavy. -/
def zeros : Game Bool (Fin 4) Empty Unit Unit Unit :=
  ⟨.pure (), fun _ _ => .pure (), fun _ _ _ => (), fun _ _ => False, fun _ _ D => (D.filter (·.2 = 0)).card, 2⟩
/-- Two looks meet the classical bound on heavy lists exactly, at C(2, 2) η² = 1/16. -/
def Paired : Prop := (∀ N, zeros.Ok N 0 (1 / 4) 0) ∧ Resists (fun _ => false) both 2 0 2 1 2 0 (1 / 4) 0 (1 / 16) (1 / 16) ∧
  ∀ e, ∀ e' < 1 / 16, ¬ Resists (fun _ => false) both 2 0 2 1 2 0 (1 / 4) 0 e e'

theorem beacons : Beacon := fun Y _ _ => by
  refine ⟨fun X N => ⟨fun s h => ⟨by simp [beacon], nofun⟩, fun _ D D' _ l => ⟨fun ⟨a, h, e⟩ => ⟨a, l h, e⟩, nofun⟩,
    fun s D x _ w _ => (pr_mono (E' := (· = s.getD (Classical.arbitrary Y))) _ ?_).trans (Textbook.Witness.pr_point _).le, nofun,
    fun s D k _ c => ⟨fun _ => nofun, fun _ => (pr_mono (E' := (· ∈ D.image Prod.snd)) _ ?_).trans ?_⟩⟩, fun δ η ε ok => ?_⟩
  · rintro y ⟨a, h, rfl⟩
    rcases Finset.mem_insert.1 h with rfl | h
    exacts [rfl, (w ⟨a, h, rfl⟩).elim]
  · rintro b ⟨a, h, e⟩; exact Finset.mem_image.2 ⟨a, h, (Option.some.inj e).symm⟩
  · refine (pr_finset _).trans_le ?_
    gcongr; exact Finset.card_image_le.trans c
  · refine le_trans ?_ ((ok.late none (Finset.univ.image fun y => (y, y)) () (by simp [Table]) Finset.card_image_le).2 (by simp [beacon]))
    simp [beacon, pr]
theorem paired : Paired := by
  have ok (N) : zeros.Ok N 0 (1 / 4) 0 := by
    refine ⟨fun _ _ => by simp [zeros], fun _ D D' _ l => ⟨id, fun _ => Finset.card_le_card (Finset.filter_subset_filter _ l)⟩,
      fun _ D x _ _ _ => by simp [zeros, pr], fun _ D x _ _ => ⟨fun y => ?_,
        (pr_mono _ fun y h => ?_).trans ((Textbook.Witness.pr_point 0).trans_le (by simp))⟩, fun _ _ => nofun⟩
    · simp only [zeros, Finset.filter_insert]; split_ifs
      exacts [@Finset.card_insert_le _ (_) _ _, Nat.le_succ _]
    · by_contra n; simp [zeros, Finset.filter_insert, n] at h
  have c : Law.Calls (fun c : Call Bool Empty => !c matches .step _) both 2 := ⟨by simp, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  have val : chance zeros (fun _ => (fun _ => ()) <$> both) zeros.Heavy = 1 / 16 := by
    rw [chance_eq zeros fun _ => both, show zeros.start = .pure () from rfl, tsum_pure_mul', both, look_none _ _ _ _ rfl]
    refine (congrArg ENNReal.toReal (tsum_congr fun y => congrArg _ (look_none _ _ _ _ (by simp) _))).trans ?_
    simp only [mean_ret, mark]
    simp [zeros, Game.Heavy, tsum_fintype, Fin.sum_univ_four, Finset.filter_insert, Finset.filter_singleton]
    norm_num
  refine ⟨ok, ?_, fun e e' h r => ?_⟩
  · convert claim.1 _ _ _ (fun _ => false) both 0 2 0 1 2 0 (1 / 4) 0 ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩ le_rfl
      (by norm_num) le_rfl two_pos using 1 <;> norm_num
  · have := (r _ _ _ _ _ _ zeros (fun _ => through _) (ok _) (by simp) rfl fun _ => ⟨(through_ok c).2, by
      rw [(through_ok (a := fun _ => true) c).1]; exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩).2
    rw [(through_ok (a := fun _ => true) c).1, val] at this
    linarith
theorem sizes : Beacon ∧ Paired := ⟨beacons, paired⟩
end Vrf.Database.Witness
