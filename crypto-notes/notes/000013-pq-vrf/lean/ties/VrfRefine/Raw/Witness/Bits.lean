import VrfRefine.Raw.Main
import VrfRefine.Raw.Statement.Controls
/-! # Two bits of one string -/
noncomputable section
namespace VrfRefine.Raw.Witness
open Classical Vrf.Core Vrf.Core.Proof VrfRefine.Raw.Proof
open Common hiding right
open scoped ENNReal

theorem mean_pair (g : Bool → Bool → ℝ≥0∞) :
    mean (unif (Bool → Bool)) (fun v => g (v false) (v true)) = mean (unif Bool) fun a => mean (unif Bool) (g a) :=
  (mean_unif_congr (Equiv.boolArrowEquivProd Bool) fun y => g y.1 y.2).trans (mean_unif_prod _)
theorem mean_guess {A : Type} [Fintype A] [Nonempty A] (a : A) : mean (unif A) (fun c => ind (a = c)) = (Fintype.card A : ℝ≥0∞)⁻¹ := by
  simp only [eq_comm (a := a), mean_ind_eq, unif_apply]
theorem cut_bits (part x v) : (twoBits part).cut x [⟨(), v⟩] = v (part x) := by simp [twoBits, pick]
theorem read_bits (part β x) : ((twoBits part).bridge β).read x = .ask () fun v => .ret (v (part x)) :=
  congrArg (Prog.ask ()) (funext fun v => congrArg Prog.ret (cut_bits part x v))
def same : Prog Bool (fun _ => Bool) Prop := .ask false fun a => .ask true fun c => .ret (a = c)
theorem same_coins : coins.law same True = 2⁻¹ := by
  rw [Env.law_random, ← mean_ind_true]
  simp [same, lazy, mean_guess]
theorem same_bits (part β) : (pairs Unit).law (same.via ((twoBits part).bridge β).read) True =
    mean (unif (Bool → Bool)) fun v => ind (v (part false) = v (part true)) := by
  rw [Env.law_random, ← mean_ind_true]
  simp [same, read_bits, Prog.bind, Prog.via, lazy]
theorem agree_same : (agree.verify () () () >>= fun v => pure (∃ y ∈ v, y ∈ Set.univ)) = same :=
  congrArg (Prog.ask false) (funext fun a => congrArg (Prog.ask true) (funext fun c => congrArg Prog.ret (propext (by
    by_cases h : a = c
    · rw [if_pos h]; exact iff_of_true ⟨(), rfl, trivial⟩ h
    · rw [if_neg h]; exact iff_of_false nofun h))))
theorem breaks : Breaks := by
  have e (part) : (agree.via ((twoBits part).bridge fun _ => unif _).read).hits (pairs Unit) (fun _ _ => .univ) (fun _ => pure ((), (), ())) =
      (mean (unif (Bool → Bool)) fun v => ind (v (part false) = v (part true))).toReal := by
    rw [← same_bits part fun _ => unif _, ← agree_same, via_bind]; rfl
  refine ⟨(congrArg coins.Pr agree_same).trans (by rw [Env.Pr, same_coins]; simp), (e id).trans ?_, (e _).trans (by simp)⟩
  exact (congrArg ENNReal.toReal (mean_pair fun a c => ind (a = c))).trans (by simp [mean_guess])
theorem mean_one {S : Type} {B : S → Type} (β : (s : S) → PMF (B s)) (s) (g : Named B → ℝ≥0∞) :
    mean (drawn β [s]) g = mean (β s) fun v => g [⟨s, v⟩] := by simp [drawn]
theorem mean_two {S : Type} {B : S → Type} (β : (s : S) → PMF (B s)) (s s') (g : Named B → ℝ≥0∞) :
    mean (drawn β [s, s']) g = mean (β s) fun v => mean (β s') fun v' => g [⟨s, v⟩, ⟨s', v'⟩] := by simp [drawn]
theorem overlap : Overlap := by
  refine ⟨fun x => ext_mean fun g => ?_, fun k s => ?_, fun b e x => ?_, fun k s => ?_⟩
  · simp only [mean_map, mean_one, cut_bits]; exact (mean_pair fun a _ => g a).trans (by simp)
  · have := congrArg (mean · fun l => ind (l[0]!.2 = l[1]!.2)) (s.law ())
    erw [mean_map, mean_one, mean_two] at this
    simp [twoBits, Cells.cuts, mean_guess] at this
    exact absurd (congrArg ENNReal.toReal this) (by norm_num)
  · have := pr_read x same
    rw [e, Env.Pr, Env.Pr, same_bits, same_coins] at this
    norm_num at this
  · cases s.apart ⟨false, trivial⟩ ⟨true, trivial⟩ () (.head _) (.head _)

/-- From one bit and no other randomness, some pair of bits never comes. -/
theorem misses {S : Type} {B : S → Type} (b : Bridge B fun _ : Unit => Bool) (z : IsEmpty b.Z) (nd : ∀ s t, NoDraw (b.back s t))
    {p : Prog S B (Bool → Bool)} (np : NoDraw p) : ∃ w, (Env.random fun _ => unif Bool).law (b.ideal (left p)) w = 0 := by
  let g (y : Bool) : (x : Unit ⊕ b.Z) → Two (fun _ => Bool) b.V x | .inl _ => y | .inr w => z.elim w
  obtain ⟨w, hw⟩ : ∃ w, ∀ y, (Hop.eval (g y) (p.serve b.back b.start)).1 ≠ w := by
    by_contra h
    push Not at h
    exact absurd (Fintype.card_le_of_surjective _ fun w => h w) (by decide)
  have z := pr_le (whole_tabled (whole_beside (whole_random fun _ : Unit => unif Bool) (whole_random b.ζ)) _)
    (p := (· = w) <$> Prod.fst <$> p.serve b.back b.start) (p' := pure False) fun g' => by
      obtain ⟨y, rfl⟩ : ∃ y, g' = g y := ⟨g' (.inl ()), funext fun | .inl _ => rfl | .inr w => z.elim w⟩
      rw [Functor.map_map, Hop.fixed_map, Hop.fixed_eval _ (Hop.noDraw_serve np nd _), PMF.pure_map, eq_false (hw _)]; rfl
  rw [Env.Pr, Env.Pr, Env.law_pure, Env.law_map, ← law_aside, ← mean_ind_true, mean_map, mean_ind_eq] at z
  refine ⟨w, ?_⟩
  rw [ideal_left, layer_run]
  simpa [ENNReal.toReal_eq_zero_iff, PMF.apply_ne_top] using le_antisymm (z.trans_eq (by simp)) ENNReal.toReal_nonneg
theorem spare : NeedsCoins := by
  refine ⟨fun b z nd x => ?_, fun b z nd x => ?_⟩
  · obtain ⟨w, h⟩ := misses b z nd (p := call ()) fun _ => trivial
    rw [← x, real_left, Env.law_random] at h
    simp [call, lazy] at h
  · obtain ⟨w, h⟩ := misses b z nd (p := .ask false fun a => .ask true fun c => .ret fun x => if x then c else a) fun _ _ => trivial
    rw [← x, real_left, Env.law_random] at h
    refine (PMF.mem_support_iff _ _).1 ?_ h
    refine (PMF.mem_support_bind_iff _ _ _).2 ⟨w false, by simp, ?_⟩
    simp only [lazy, up_ne (show true ≠ false by decide)]
    exact (PMF.mem_support_bind_iff _ _ _).2 ⟨w true, by simp, (PMF.mem_support_pure_iff _ _).2 (funext fun x => by cases x <;> rfl)⟩
theorem unread : Unread := by
  have r := Proof.reads _ _ _ _ _ _ _ _ (singles Bool Unit (fun _ => Bool) (fun _ => Bool) (fun _ => True) (fun _ => false) (fun _ v => v)
    (fun _ => unif Bool) (fun _ => unif Bool) (fun _ _ _ _ _ => rfl) fun _ _ => PMF.map_id _).1
  exact ⟨r.2.1 fun _ => by simp [single], r.2.2.2.2.2 _ _ fun _ _ h _ _ _ => by rw [List.mem_singleton.1 h]; rfl⟩

theorem disjoint : PartsApart := by
  refine ⟨⟨fun _ => by simp [twoBits], fun _ _ _ _ _ => rfl, fun x _ => iff_of_true rfl (by cases x <;> simp [twoBits]),
    fun _ => ext_mean fun g => ?_⟩, fun b e c x => ?_⟩
  · erw [mean_map, mean_one, mean_two]; simpa [Cells.cuts, twoBits, pick] using mean_pair fun a c => g [⟨false, a⟩, ⟨true, c⟩]
  let f (v : Bool → Bool) : Prog Bool (fun _ => Bool) Prop := .ask false fun a => .ask true fun c => .ret (v false = a ∧ v true = c)
  have := congrArg (fun l : PMF Prop => l True) (x _ (left (call ()) >>= fun v => right (f v)))
  have i : b.ideal (left (call ()) >>= fun v => right (f v)) = aside b.ζ (b.back () b.start >>= fun r => left (f r.1)) := by
    simp only [ideal_eq, serve_seq, below_left, below_right, serve_call, _root_.map_bind, Functor.map_map, id_map']
  simp only [real_bind, real_left, real_right] at this
  rw [i, e, Env.law_random, law_aside, ← mean_ind_true, ← mean_ind_true, mean_beside] at this
  have one : mean (lazy (fun _ => unif (Bool → Bool)) (call () >>= fun v => (f v).via ((twoBits id).bridge fun _ => unif _).read) fun _ => none)
      ind = 1 := by simp [f, read_bits, Prog.bind_eq, call, Prog.bind, Prog.via, lazy]
  refine absurd (one.symm.trans this).le (not_le.2 (lt_of_le_of_lt (b := 2⁻¹) ?_ (by simp)))
  refine (mean_pure _ _).trans_le ((mean_pure _ _).trans_le ?_)
  rw [mean_lawWith_seq]
  refine mean_le _ fun ⟨r, T, T'⟩ hr => ?_
  obtain ⟨m, y, h, -⟩ := lawWith_inv_calls (Inv := fun m (u : Tab (fun _ : Bool => Bool) × Tab b.V) => ∃ y, u.1 y = none ∧ (0 < m → u.1 (!y) = none) ∧ m ≤ 1)
    (fun x u m l ⟨y, h, h', t⟩ r hr => by
      rcases x with x | z <;> obtain ⟨r, hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      · have n : u.1 (!x) = none := by
          by_cases q : y = !x
          exacts [q ▸ h, by have := h' l; cases x <;> cases y <;> simp_all]
        refine ⟨!x, ?_, fun p => absurd p (by simp; omega), by simp; omega⟩
        exact (congrFun (mem_ro _ hr').1 _).trans ((up_ne (by simp)).trans n)
      · exact ⟨y, h, h', t⟩) (c () b.start) ⟨false, rfl, fun _ => rfl, le_rfl⟩ _ hr
  rw [lawWith_left, mean_map]
  simp only [f, lawWith, mean_bind, mean_pure]
  have g (a : Bool) := (mean_guess a).trans (show _ = 2⁻¹ by simp)
  cases y
  · rw [show coins.answer false T = _ from ro_none _ h, ← g (r.1 false)]
    refine (mean_map _ _ _).trans_le ?_
    exact mean_mono _ fun a _ => mean_le _ fun _ _ => ind_mono (·.1)
  · refine mean_le _ fun a ha => ?_
    rw [show coins.answer true a.2 = _ from ro_none _ ((congrFun (mem_ro _ ha).1 _).trans ((up_ne (by simp)).trans h)), ← g (r.1 true)]
    refine (mean_map _ _ _).trans_le ?_
    exact mean_mono _ fun a _ => ind_mono (·.2)
theorem slots : Slots := by
  have r := Proof.reads _ _ _ _ _ _ _ _ disjoint.1
  exact ⟨r.2.2.1, fun l s => disjoint.2 _ rfl ((Proof.lifts _ _ _ _ _ Unit Unit).2.2 1 l s).1 (r.2.1 fun _ => nofun)⟩
end VrfRefine.Raw.Witness
