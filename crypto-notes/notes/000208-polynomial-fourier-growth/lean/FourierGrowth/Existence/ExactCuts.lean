import FourierGrowth.Triangulated.Stability
/-!
# From cuts without error to a stability condition (Section 4.6)

Suppose that an object between two nearby cuts has its arrow between them. Call an object semistable if no cut
divides it. Cutting an object again and again must stop, because every part advances by a fixed amount.
-/
namespace FourierGrowth
open CategoryTheory Limits Real Set

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Cuts with the property of Lemma 4.8 (a), where "nearby" means at a distance of at most `δ`. -/
structure ExactCuts (Z : C → ℂ) extends Cuts C where
  additive : IsAdditive Z
  μ : ℝ
  μ_pos : 0 < μ
  δ : ℝ
  δ_pos : 0 < δ
  δ_small : δ < π / 2
  direction : ∀ {a b E}, b ≤ a + δ → toCuts.Between a b E → ¬ IsZero E → ∃ ψ ∈ Ioc a b, ∃ r ≥ μ, Z E = r • arrow ψ

namespace ExactCuts
variable {Z : C → ℂ} (Q : ExactCuts Z) {a b γ φ α : ℝ} {E : C}

/-- The objects that lie below the cut at `ψ` and above all lower cuts. -/
def semistable (ψ : ℝ) : ObjectProperty C := fun E => ∀ φ < ψ, Q.Between φ ψ E

instance : ExtClosed (Q.semistable φ) where
  zero zero _ _ := ExtClosed.zero _ zero
  extension t hX hY φ lt := ExtClosed.extension _ t (hX φ lt) (hY φ lt)

theorem atMost_of_semistable (hE : Q.semistable φ E) : Q.atMost φ E := (hE _ (sub_one_lt φ)).atMost

theorem turn_semistable {σ : C ⥤ C} (turns : Q.TurnedBy σ α) (hE : Q.semistable φ E) :
    Q.semistable (φ + α) (σ.obj E) := by
  intro a lt
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + α := ⟨a - α, by ring⟩
  exact ⟨turns.above.2 (hE a (by linarith)).above, turns.atMost.2 (Q.atMost_of_semistable hE)⟩

/-- An object that no cut divides is semistable. Its phase is the direction of its arrow. -/
theorem semistable_of_undivided (near : b ≤ a + Q.δ) (hE : Q.Between a b E) (nonzero : ¬ IsZero E)
    (undivided : ∀ φ ∈ Icc a b, Q.above φ E ∨ Q.atMost φ E) : ∃ ψ ∈ Ioc a b, Q.semistable ψ E := by
  obtain ⟨ψ, mem, r, long, eq⟩ := Q.direction near hE nonzero
  have locate {a' b'} (lower : a ≤ a') (upper : b' ≤ b) (hE' : Q.Between a' b' E) : ψ ∈ Ioc a' b' := by
    obtain ⟨ψ', mem', r', long', eq'⟩ := Q.direction (by linarith) hE' nonzero
    rwa [direction_unique (Q.μ_pos.trans_le long) (Q.μ_pos.trans_le long') (eq.symm.trans eq')]
    rw [abs_sub_lt_iff]
    constructor <;> linarith [mem.1, mem.2, mem'.1, mem'.2, Q.δ_small, pi_pos]
  refine ⟨ψ, mem, fun φ lt => ⟨?_, ?_⟩⟩
  · obtain le | le := le_total φ a
    · exact Q.above_mono hE.above le
    · exact (undivided φ ⟨le, lt.le.trans mem.2⟩).resolve_right fun low =>
        lt.not_ge (locate le_rfl (lt.le.trans mem.2) ⟨hE.above, low⟩).2
  · exact (undivided ψ ⟨mem.1.le, mem.2⟩).resolve_left fun high =>
      lt_irrefl ψ (locate mem.1.le le_rfl ⟨high, hE.atMost⟩).1

variable [IsTriangulated C]

/-- An object between nearby cuts has a filtration, by induction on how far it advances in the direction `γ`. -/
theorem filtration_of_near (lower : γ - Q.δ ≤ a) (upper : b ≤ γ) (hE : Q.Between a b E) :
    HasFiltration Q.semistable (Ioc a b) E := by
  have pos : 0 < Q.μ * cos Q.δ := mul_pos Q.μ_pos (cos_pos_of_mem_Ioo ⟨by linarith [Q.δ_pos, pi_pos], Q.δ_small⟩)
  have advances {a b E} (lower : γ - Q.δ ≤ a) (upper : b ≤ γ) (hE : Q.Between a b E) (nonzero : ¬ IsZero E) :
      Q.μ * cos Q.δ ≤ along γ (Z E) := by
    obtain ⟨ψ, mem, r, long, eq⟩ := Q.direction (by linarith) hE nonzero
    exact eq ▸ (InSector.single mem (Q.μ_pos.trans_le long) long).le_along Q.δ_small.le Q.δ_pos.le
      fun _ h => ⟨by linarith [h.1], by linarith [h.2, Q.δ_pos]⟩
  induction E using induction_on_size (fun E => along γ (Z E)) pos generalizing a b with | _ E ih
  by_cases zero : IsZero E
  · exact .zero zero
  by_cases undivided : ∀ φ ∈ Icc a b, Q.above φ E ∨ Q.atMost φ E
  · obtain ⟨ψ, mem, piece⟩ := Q.semistable_of_undivided (by linarith) hE zero undivided
    exact .single piece mem
  simp only [not_forall, not_or] at undivided
  obtain ⟨φ, ⟨aφ, φb⟩, not_above, not_atMost⟩ := undivided
  obtain ⟨X, Y, t, hX, hY⟩ := hE.truncate aφ φb
  have X_advances := advances (lower.trans aφ) upper hX fun zero =>
    not_atMost (ExtClosed.extension _ t (ExtClosed.zero _ zero) hY.atMost)
  have Y_advances := advances lower (φb.trans upper) hY fun zero =>
    not_above (ExtClosed.extension _ t hX.above (ExtClosed.zero _ zero))
  have total : along γ (Z E) = along γ (Z X) + along γ (Z Y) := by rw [Q.additive t, map_add]
  exact .append_Ioc t (ih X (by linarith) (by linarith) (lower.trans aφ) upper hX)
    (ih Y (by linarith) (by linarith) lower (φb.trans upper) hY) aφ φb

/-- Every object has a filtration: first cut it into narrow slices. -/
theorem filtration (hE : Q.Between a b E) : HasFiltration Q.semistable (Ioc a b) E := by
  induction b using induction_on_size (· - a) Q.δ_pos generalizing E with | _ b ih
  obtain near | far := le_total (b - Q.δ) a
  · exact Q.filtration_of_near near le_rfl hE
  · obtain ⟨X, Y, t, hX, hY⟩ := hE.truncate far (sub_le_self b Q.δ_pos.le)
    exact .append_Ioc t (Q.filtration_of_near le_rfl le_rfl hX) (ih _ (by linarith) (by linarith) hY) far
      (sub_le_self b Q.δ_pos.le)

/-- **Lemma 4.9.** Cuts without error come from a reasonable stability condition. -/
def stability : Stability Z where
  semistable := Q.semistable
  shift_mem := Q.turn_semistable Q.shift_turns
  orthogonal lt hX hY := (Q.cut _).orthogonal (hX _ lt).above (Q.atMost_of_semistable hY)
  filtration E := by
    obtain ⟨a, b, above, atMost⟩ := Q.bounded E
    exact (Q.filtration ⟨above, atMost⟩).mono (subset_univ _)
  additive := Q.additive
  μ := Q.μ
  μ_pos := Q.μ_pos
  charge {φ E} hE nonzero := by
    -- The direction lies in (ψ, φ] for all ψ slightly below φ, so it is φ.
    obtain ⟨ψ, mem, r, long, eq⟩ := Q.direction (by simp) (hE _ (sub_lt_self φ Q.δ_pos)) nonzero
    obtain rfl | lt := mem.2.eq_or_lt
    · exact ⟨r, long, eq⟩
    obtain ⟨ψ', mem', r', long', eq'⟩ := Q.direction (by linarith [mem.1]) (hE ψ lt) nonzero
    refine absurd (direction_unique (Q.μ_pos.trans_le long) (Q.μ_pos.trans_le long') (eq.symm.trans eq') ?_) mem'.1.ne
    rw [abs_sub_lt_iff]
    constructor <;> linarith [mem.1, mem'.1, mem'.2, Q.δ_small, pi_pos]

theorem above_of_stability (hE : Q.stability.cuts.above b E) : Q.above b E :=
  Q.stability.within_le _ (fun _ lt _ hX => (hX b lt).above) hE

theorem atMost_of_stability (hE : Q.stability.cuts.atMost b E) : Q.atMost b E :=
  Q.stability.within_le _ (fun _ le _ hX => Q.atMost_mono (Q.atMost_of_semistable hX) le) hE

/-- **Lemma 4.9.** The cuts of that stability condition are the given ones. -/
theorem stability_above : Q.stability.cuts.above b E ↔ Q.above b E :=
  ⟨Q.above_of_stability, fun hE =>
    (Q.stability.cuts.cut b).high_of_orthogonal fun _ hY => (Q.cut b).orthogonal hE (Q.atMost_of_stability hY)⟩

theorem stability_atMost : Q.stability.cuts.atMost b E ↔ Q.atMost b E :=
  ⟨Q.atMost_of_stability, fun hE =>
    (Q.stability.cuts.cut b).low_of_orthogonal fun _ hX => (Q.cut b).orthogonal (Q.above_of_stability hX) hE⟩

end ExactCuts

end FourierGrowth
