import Garbling.Blind.Decoupling.Information
import Garbling.Blind.Decoupling.Symmetry
import Shared.Probability.Independence

/-!
# Pinning (Lemma A.8)

The whole history tells little about the watched views, because it depends on them only through their lists. By the
chain rule a typical opening tells `M` times less, and by symmetry so would any hidden view.

The watched views may be joined by side information that changes with time, provided that it treats the unopened seats
alike and that its whole history has little entropy. This makes the paper's second series of openings, (D3),
unnecessary.
-/

noncomputable section
namespace Garbling.Blind.Crowd
open Classical

variable (K : Crowd) {γ : Type}

/-- A list has at most `h` bits of entropy. -/
def ListEntropy (h : ℝ) : Prop := ∀ p, ((K.law p).map K.list).entropy ≤ h

/-- Side information whose history has at most `z` bits of entropy, and which does not tell the view that is opened next
from a hidden one. -/
structure SideInfo (Z : ℕ → K.Sample → γ) (z : ℝ) : Prop where
  symm : ∀ (s : Fin K.M) p g ω, Z s (swap (K.hidden p g) (K.opened p s) ω) = Z s ω
  entropy_le : (K.sample.map fun ω (s : Fin K.M) => Z s ω).entropy ≤ z

variable {K} {h z ξ δ : ℝ} {Z : ℕ → K.Sample → γ}

theorem sideInfo_none : K.SideInfo (fun _ _ => ()) 0 := ⟨fun _ _ _ _ => rfl, by rw [Law.map_const, Law.entropy_pure]⟩

/-- The record tells no more about the watched views than their lists do. -/
theorem entropy_watch_le (lists : K.ListEntropy h) (t : ℕ) :
    (K.sample.map K.watch).entropy ≤ K.sample.condEntropy K.watch (K.record t) + 2 * K.d * h := by
  let rest (ω : K.Sample) := (fun k : Party × (Fin K.G ⊕ Fin K.M) => ω.1 (k.1, .inr k.2), ω.2)
  let L (ω : K.Sample) (i : Party × Fin K.d) := K.list (K.watch ω i)
  -- The watched views are independent of the other views and the table,
  have indep : K.sample.Indep K.watch rest := by
    have views := Law.indep_pi_of_disjoint (fun k : K.Seat => K.law k.1) (fun k => k.2.isLeft)
      (f := fun v (i : Party × Fin K.d) => v (K.watched i.1 i.2))
      (g := fun v (k : Party × (Fin K.G ⊕ Fin K.M)) => v (k.1, .inr k.2))
      (fun _ _ e => funext fun _ => e _ rfl) fun _ _ e => funext fun _ => e _ (by simp)
    refine Law.ext' fun φ => ?_
    simp only [Law.ex_prod, Law.ex_map]
    exact (views.ex_eq fun y o => K.table.ex fun H => φ (y, o, H)).trans
      (K.views.ex_congr fun v => (Law.ex_const K.table _).symm)
  -- their lists have little entropy,
  have short : (K.sample.map L).entropy ≤ 2 * K.d * h := by
    refine (Law.entropy_family_le_sum K.sample fun i ω => L ω i).trans
      ((Finset.sum_le_sum (g := fun _ => h) fun i _ => ?_).trans (by simp [card_party]))
    rw [show (K.sample.map fun ω => L ω i) = (K.law i.1).map K.list from
      Law.ext' fun φ => ex_seat (K.watched i.1 i.2) fun w => φ (K.list w)]
    exact lists i.1
  -- and the record is a function of these lists, the other views and the table.
  have known : K.sample.condEntropy K.watch (fun ω => (L ω, rest ω)) ≤ K.sample.condEntropy K.watch (K.record t) := by
    refine Law.condEntropy_mono _ _ _ _ _ fun ω _ ω' _ e => ⟨?_, id⟩
    have others (p : Party) (k) : ω.1 (p, .inr k) = ω'.1 (p, .inr k) := congrArg (·.2.1 (p, k)) e
    have same : ∀ k, K.list (ω.1 k) = K.list (ω'.1 k)
      | (p, .inl i) => congrArg (·.1 (p, i)) e
      | (p, .inr k) => congrArg K.list (others p k)
    refine record_congr (by funext q a; simp only [Lists, same]) ?_ fun q _ => congrArg (·.2.2 q) e
    rintro ⟨p, j⟩ ⟨u, rfl : j = _, -⟩
    exact others p _
  have more : K.sample.condEntropy K.watch rest ≤ K.sample.condEntropy (fun ω => (L ω, K.watch ω)) rest :=
    Law.condEntropy_mono _ _ _ _ _ fun _ _ _ _ e => ⟨e, congrArg Prod.snd⟩
  linarith [indep.condEntropy_eq, K.sample.condEntropy_pair L K.watch rest, K.sample.condEntropy_le_entropy L rest]

variable (K) in
/-- What a hidden view tells about the watched views and `Z`, given the record just before the opening number `s`. -/
def info (Z : K.Sample → γ) (p : Party) (g : Fin K.G) (s : ℕ) : ℝ :=
  K.sample.condMutualInfo (fun ω => (K.watch ω, Z ω)) (·.1 (K.hidden p g)) (K.record (K.time s))

/-- By symmetry, a hidden view tells just as much as the view that is opened next, which is part of the next record. -/
theorem SideInfo.info_le_next (side : K.SideInfo Z z) (p : Party) (g : Fin K.G) (s : Fin K.M) :
    K.info (Z s) p g s ≤ K.sample.condMutualInfo (fun ω => (K.watch ω, fun s : Fin K.M => Z s ω))
      (K.record (K.time (s + 1))) (K.record (K.time s)) := by
  have watched (ω : K.Sample) : K.watch (swap (K.hidden p g) (K.opened p s) ω) = K.watch ω :=
    funext fun _ => swap_of_ne (by simp) (by simp)
  have closed : ¬K.IsOpen (K.time s) (K.opened p s) := by simp [isOpen_opened]
  have e := Law.condMutualInfo_map K.sample (swap (K.hidden p g) (K.opened p s)) (fun ω => (K.watch ω, Z s ω))
    (·.1 (K.hidden p g)) (K.record (K.time s))
  simp only [map_swap (k := K.hidden p g) (l := K.opened p s) rfl, watched, side.symm, swap_left,
    record_swap (k := K.hidden p g) not_isOpen_hidden closed] at e
  rw [info, e]
  refine Law.condMutualInfo_mono _ _ _ _ _ _ _ (fun _ _ _ _ => Iff.rfl)
    fun _ _ _ _ _ => ⟨fun e => congrArg (fun y => (y.1, y.2 s)) e, fun e => eq_of_isOpen e (isOpen_opened.2 ?_)⟩
  simp only [time, Nat.add_mul]
  omega

/-- **Lemma A.8(a) and (c).** At a typical moment, a hidden view tells almost nothing about the watched views and the
side information. -/
theorem SideInfo.info_le (side : K.SideInfo Z z) (lists : K.ListEntropy h) (p : Party) (g : Fin K.G) :
    ((unif (Fin K.M)).ex fun s => K.info (Z s) p g s) ≤ (2 * K.d * h + z) / K.M := by
  let Y (ω : K.Sample) := (K.watch ω, fun s : Fin K.M => Z s ω)
  have chain := Law.sum_condMutualInfo_succ K.sample Y (fun s => K.record (K.time s)) K.M
    fun s _ _ _ _ _ => record_of_le (time_mono s.le_succ)
  rw [Finset.sum_range] at chain
  have total := (Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => side.info_le_next p g s).trans chain.le
  have more : K.sample.condEntropy K.watch (K.record (K.time K.M)) ≤ K.sample.condEntropy Y (K.record (K.time K.M)) :=
    Law.condEntropy_mono _ _ _ _ _ fun _ _ _ _ e => ⟨e, congrArg Prod.fst⟩
  rw [ex_unif, Fintype.card_fin]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  linarith [entropy_watch_le lists (K.time K.M), K.sample.condEntropy_le_entropy Y (K.record (K.time 0)),
    side.entropy_le, K.sample.entropy_pair_le K.watch fun ω (s : Fin K.M) => Z s ω]

/-- **A hidden view is as good as a fresh sample from the posterior,** for any test that sees the record, the watched
views and the side information. -/
theorem SideInfo.pinning (side : K.SideInfo Z z) (lists : K.ListEntropy h) (p : Party) (g : Fin K.G)
    {φ : K.Record → (Party × Fin K.d → K.View) → γ → K.View → ℝ} (h0 : ∀ R Y c w, 0 ≤ φ R Y c w)
    (h1 : ∀ R Y c w, φ R Y c w ≤ 1) (pos : 0 < ξ) (le : ξ ≤ 1) :
    Comparable ξ ((2 * K.d * h + z) / K.M)
      (K.runs.ex fun r => φ r.final (K.watch r.2) (Z r.1 r.2) (r.2.1 (K.hidden p g)))
      (K.runs.ex fun r => (r.final.posterior p).ex (φ r.final (K.watch r.2) (Z r.1 r.2))) := by
  refine Comparable.mono (Comparable.ex (unif (Fin K.M)) fun s => ?_) pos (side.info_le lists p g)
  have key := comparable_of_condMutualInfo K.sample (fun ω => (K.watch ω, Z s ω)) (·.1 (K.hidden p g))
    (K.record (K.time s)) (φ := fun R y w => φ R y.1 y.2 w) (fun _ _ _ => h0 _ _ _ _) (fun _ _ _ => h1 _ _ _ _) pos le
  have fresh (ω : K.Sample) := congrArg (·.ex (φ (K.record (K.time s) ω) (K.watch ω) (Z s ω)))
    (cond_map_seat (t := K.time s) (ω := ω) (k := K.hidden p g) not_isOpen_hidden)
  simp only [Law.ex_map] at fresh
  simp only [fresh] at key
  exact key

/-- By symmetry again, one watched view tells no more about the others than a hidden view does. -/
theorem condMutualInfo_watched_le (s : ℕ) (j : Party × Fin K.d) (S : Finset (Party × Fin K.d)) (new : j ∉ S) :
    K.sample.condMutualInfo (fun ω (i : S) => ω.1 (K.watched i.1.1 i.1.2)) (·.1 (K.watched j.1 j.2))
      (K.record (K.time s)) ≤ K.info (fun _ => ()) j.1 0 s := by
  have watched (ω : K.Sample) (i : S) :
      (swap (K.watched j.1 j.2) (K.hidden j.1 0) ω).1 (K.watched i.1.1 i.1.2) = ω.1 (K.watched i.1.1 i.1.2) := by
    refine swap_of_ne (fun e => new ?_) (by simp)
    have : i.1 = j := Prod.ext (congrArg Prod.fst e :) (Sum.inl.inj (congrArg Prod.snd e :))
    exact this ▸ i.2
  have e := Law.condMutualInfo_map K.sample (swap (K.watched j.1 j.2) (K.hidden j.1 0))
    (fun ω (i : S) => ω.1 (K.watched i.1.1 i.1.2)) (·.1 (K.watched j.1 j.2)) (K.record (K.time s))
  simp only [map_swap (k := K.watched j.1 j.2) (l := K.hidden j.1 0) rfl, watched, swap_left,
    record_swap not_isOpen_watched not_isOpen_hidden] at e
  rw [e]
  exact Law.condMutualInfo_mono _ _ _ _ _ _ _ (fun _ _ _ _ => Iff.rfl)
    fun _ _ _ _ _ => ⟨fun e => congrArg (fun y (i : S) => y.1 i.1) e, id⟩

/-- `d` independent samples from the posterior of each party. -/
def Record.resample (R : K.Record) : Law (Party × Fin K.d → K.View) := Law.pi fun i => R.posterior i.1

/-- **Lemma A.8(d).** The watched views are nearly independent, given the record. -/
theorem close_resample (lists : K.ListEntropy h) (pos : 0 < δ) :
    Close (δ + 2 * K.d * (2 * K.d * h / K.M) / δ) (K.runs.map fun r => (r.final, K.watch r.2))
      (K.runs.bind fun r => r.final.resample.map (r.final, ·)) := by
  have each (s : Fin K.M) : Close (δ + (∑ j : Party × Fin K.d, K.info (fun _ => ()) j.1 0 s) / δ)
      (K.sample.map fun ω => (K.record (K.time s) ω, K.watch ω))
      (K.sample.bind fun ω => (K.record (K.time s) ω).resample.map (K.record (K.time s) ω, ·)) := by
    have close := close_pi_of_condMutualInfo K.sample (fun (i : Party × Fin K.d) ω => ω.1 (K.watched i.1 i.2))
      (K.record (K.time s)) pos (condMutualInfo_watched_le s)
    simp only [cond_map_seat not_isOpen_watched] at close
    exact close
  refine Close.mono (Close.bind_ex (unif (Fin K.M)) each) ?_
  rw [Law.ex_add, Law.ex_const, Law.ex_div_const, Law.ex_sum]
  refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ pos.le)
  exact (Finset.sum_le_sum fun j _ => sideInfo_none.info_le lists j.1 0).trans (by simp [card_party])

end Garbling.Blind.Crowd
