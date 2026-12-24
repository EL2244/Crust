import Vrf.Transparency.Statement.Pointers
import Vrf.Transparency.Proof.Histories.Agreement
/-! # Pointers and snapshots -/
noncomputable section
namespace Vrf.Transparency.Pointers
open Classical Common Vrf.Core Vrf.Nizk Merkle
variable {Pk X Salt C Y D N : Type} {H : Hash Pk X Salt C Y D} {T : Tree Pk Y D N}
theorem Follows.mono {look look' : Y → Option D → Prop} (i : ∀ y v, look y v → look' y v) {pk : Pk} {x : X} {y : Y} {n : ℕ}
    {l : List (Salt × C)} (h : Follows H look pk x y n l) : Follows H look' pk x y n l ∧ ∃ y, look y none := by
  induction l generalizing y n with
  | nil => exact ⟨i _ _ h, _, h⟩
  | cons a l ih => exact ⟨⟨i _ _ h.1, (ih h.2).1⟩, (ih h.2).2⟩
theorem compare {t t' : Y → Option D} (g : ∀ y v, t y = some v → t' y = some v) {pk : Pk} {x : X} {y : Y} {n : ℕ}
    {l l' : List (Salt × C)} (h : Follows H (fun y v => v = t y) pk x y n l) (h' : Follows H (fun y v => v = t' y) pk x y n l')
    (nb : ∀ r ∈ (l.zip l').zipIdx n, H.record (pk, r.1.1.1, x, r.2, r.1.1.2) = H.record (pk, r.1.2.1, x, r.2, r.1.2.2) → r.1.1 = r.1.2) :
    l <+: l' ∧ (t = t' → l = l') := by
  induction l generalizing y n l' with
  | nil =>
    refine ⟨List.nil_prefix, fun e => ?_⟩
    cases l' with
    | nil => rfl
    | cons b l' => cases h'.1.trans (e ▸ (Eq.symm h : t y = none))
  | cons a l ih =>
    have := g _ _ h.1.symm
    cases l' with
    | nil => cases (show none = _ from h').trans this
    | cons b l' =>
      obtain rfl : a = b := nb ((a, b), n) (by simp) (Option.some.inj (this.symm.trans h'.1.symm))
      have := ih h.2 h'.2 fun r m => nb r (by simp [m])
      exact ⟨List.cons_prefix_cons.2 ⟨rfl, this.1⟩, fun e => this.2 e ▸ rfl⟩
theorem agrees {o : Fork Pk X Salt C Y D N} (ap : T.Apart) {y y' : Y} (p : o.Passes H T y y') (nb : ∀ b ∈ o.suspects T, ¬ Holds H T b) :
    o.a.pk = o.pk ∧ o.a'.pk = o.pk ∧ (y = y' → o.Agrees) := by
  obtain ⟨nd', nd, s, f, f'⟩ := p
  simp only [Fork.suspects, List.forall_mem_append, List.map_append, List.forall_mem_map] at nb
  have b := fun y v s => binds_proof _ _ _ _ T _ _ _ _ y v ap nd s nb.2.1
  have b' := fun y v s => binds_proof _ _ _ _ T _ _ _ _ y v ap nd' s nb.2.2
  obtain ⟨g, z, hz⟩ := f.mono fun y v s => (b y v s).2
  obtain ⟨g', z', hz'⟩ := f'.mono fun y v s => (b' y v s).2
  refine ⟨(b _ _ hz).1, (b' _ _ hz').1, ?_⟩
  rintro rfl
  rw [(b _ _ hz).1] at g; rw [(b' _ _ hz').1] at g'
  have := compare (fun _ _ => Agreement.find_mono nd' s) g g' fun r m e => by_contra fun n =>
    nb.1 r m ⟨fun q => n (Prod.ext (by simp_all) (by simp_all)), e⟩
  exact ⟨this.1, fun e => this.2 (e ▸ rfl)⟩
theorem snapshot_proof : Snapshot := by
  intro Pk X Salt C Y D N H T pos o ap p nb
  obtain ⟨e, e', h⟩ := agrees ap p nb
  exact h (by rw [e, e'])
theorem labelled_proof : Labelled := by
  intro Q Pk Salt C D N R S E key H T B
  refine ⟨fun ap => ?_, fun o k h => ⟨Law.calls_map.2 h, Law.calls_map.2 h⟩⟩
  simp only [forks, Verifier.forks, twoProofs, finder, Env.pr_eq_mean, bind_map_left, Functor.map_map, mean_lawWith_seq,
    mean_lawWith_map, mean_lawWith_pure]
  refine toReal_le_add (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_ind_le_one _ _)
    (mean_ne_top _ fun _ => mean_ind_le_one _ _) ?_
  rw [← mean_add]
  refine mean_mono _ fun s _ => ?_
  rw [← mean_add]
  refine mean_mono _ fun r _ => ?_
  by_cases q : ∃ b ∈ r.1.1.suspects T, Holds H T b
  · rw [ind_pos (List.find?_isSome.2 (by simpa using q))]
    exact (mean_le_one _ fun _ => mean_ind_le_one _ _).trans le_add_self
  refine le_trans ?_ le_self_add
  simp only [not_exists, not_and] at q
  by_cases e : r.1.1.a.pk = r.1.1.pk ∧ r.1.1.a'.pk = r.1.1.pk
  · rw [e.1, e.2]
    refine mean_mono _ fun y _ => mean_mono _ fun y' _ => ind_mono fun ⟨l, hl, l', hl', p, na⟩ => ?_
    rw [Option.mem_def.1 hl, Option.mem_def.1 hl']
    exact ⟨by simp, by simp, fun e => na ((agrees ap p q).2.2 (Option.some.inj e))⟩
  · refine (mean_le _ fun y _ => mean_le _ fun y' _ => (ind_neg fun ⟨l, _, l', _, p, _⟩ => e ?_).le).trans zero_le
    exact ⟨(agrees ap p q).1, (agrees ap p q).2.1⟩
end Vrf.Transparency.Pointers
