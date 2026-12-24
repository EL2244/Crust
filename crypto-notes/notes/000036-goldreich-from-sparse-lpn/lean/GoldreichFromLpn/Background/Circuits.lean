import GoldreichFromLpn.Background.Samples
import Shared.Cryptography.Efficient
import Shared.Cryptography.Spaces
import Shared.LinearAlgebra.GrowthTactic

/-! # Distinguishers of polynomial size

Algorithms with advice become circuits, and the two notions of hardness hold at every polynomially bounded size. -/

noncomputable section
namespace GoldreichFromLpn
open Complexity Cryptography Filter Shared

/-- A probabilistic polynomial-time algorithm with short advice has randomized circuits of polynomial size. The advice
may include numbers on which the types depend. -/
theorem exists_hasRandomCirc {X Y A : ℕ → Type} [∀ n, Bits (X n)] [∀ n, Coded (X n)] [∀ n, Coded (Idx (X n))]
    [∀ n, Bits (Y n)] [∀ n, Coded (Y n)] [∀ n, Coded (Idx (Y n))] [∀ n, Coded (A n)]
    (f : ∀ n, X n → Law (Y n)) (advice : ∀ n, A n) (short : PSize enc advice)
    (h : ∀ e : ℕ → Tree, (PTime e fun n => n) → PTime e advice →
      PSample (ext e X) (fun p => f p.1 p.2) ∧ PSpace e X ∧ PSpace e Y ∧ Bounded e X) :
    ∃ s, PolyBounded s ∧ ∀ n, HasRandomCirc (f n) (s n) := by
  obtain ⟨e, hn, ha, size⟩ : ∃ e : ℕ → Tree, (PTime e fun n => n) ∧ PTime e advice ∧ PBound enc fun n => (e n).size :=
    ⟨fun n => .node (enc n) (enc (advice n)), PTree.self.fst, PTree.self.snd, (PBound.size.add short).add (.const 1)⟩
  obtain ⟨samples, hX, hY, bounded⟩ := h e hn ha
  obtain ⟨r, g, hr, hg, eq⟩ := samples.common (Z := fun n _ => Y n) bounded
  obtain ⟨s, hs, circuit⟩ :=
    PTime.hasCirc (e := e) (f := fun n (p : X n × Str (r n)) => g n p.1 p.2) (by ptime) (by ptime) hY
  exact ⟨_, polyBounded_of_pbound ((hr.pbound.add hs).pull_of_size id size), fun n =>
    ⟨r n, Nat.le_add_right .., _, (circuit n).mono (Nat.le_add_left ..), eq n⟩⟩

theorem psize_of_polyBounded {m : ℕ → ℕ} (h : PolyBounded m) : PSize enc m := (pbound_of_polyBounded h).size_enc_nat

theorem polyBounded_ceil_rpow (σ : ℝ) : PolyBounded fun n => ⌈(n : ℝ) ^ σ⌉₊ :=
  polyBounded_iff_eventually.2 ⟨⌈σ⌉₊, (eventually_ge_atTop 1).mono fun n one => Nat.ceil_le.2 <| by
    rw [Nat.cast_pow, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 one) (Nat.le_ceil σ)⟩

section
variable {k : ℕ} {m s : ℕ → ℕ} {η ε ε' : ℕ → ℝ} {P : Str k → F2}

theorem SparseLpnHard.at_size (h : SparseLpnHard k m η ε) (hs : PolyBounded s) : ∀ᶠ n in atTop, ∀ [NeZero n],
    (unif (Str n)).bind (lpnSamples k (m n) (η n)) ≈[s n, ε n] uniformSamples n (m n) k := by
  obtain ⟨c, le⟩ := polyBounded_iff_eventually.1 hs
  filter_upwards [h c, le] with n hard le _ using hard.mono le le_rfl

theorem GoldreichPseudorandom.at_size (h : GoldreichPseudorandom P m ε) (hs : PolyBounded s) :
    ∀ᶠ n in atTop, ∀ [NeZero n],
    (unif (Str n)).bind (goldreichSamples P (m n)) ≈[s n, ε n] uniformSamples n (m n) k := by
  obtain ⟨c, le⟩ := polyBounded_iff_eventually.1 hs
  filter_upwards [h c, le] with n hard le _ using hard.mono le le_rfl

theorem GoldreichPseudorandom.mono (h : GoldreichPseudorandom P m ε) (le : ∀ᶠ n in atTop, ε n ≤ ε' n) :
    GoldreichPseudorandom P m ε' := fun c => by
  filter_upwards [h c, le] with n hard le _ using hard.mono le_rfl le

end

/-! ## Dropping samples -/

variable {k m n M S : ℕ} {ε η : ℝ} {P : Str k → F2} (le : m ≤ M)

/-- The first `m` of `M` samples. -/
def firstSamples (w : Samples n M k) : Samples n m k := (fun i => w.1 (i.castLE le), fun i => w.2 (i.castLE le))

theorem isProj_firstSamples : IsProj (firstSamples (n := n) (k := k) le) := by
  unfold firstSamples
  fun_prop

theorem iid_firstSamples (L : Law (Sample n k)) :
    ((L.iid (Fin M)).map unzip).map (firstSamples le) = (L.iid (Fin m)).map unzip :=
  congrArg (Law.map · unzip) (Law.pi_map_comp (fun _ => L) (Fin.castLE_injective le))

variable [NeZero n]

theorem lpnSamples_first (x : Str n) : (lpnSamples k M η x).map (firstSamples le) = lpnSamples k m η x := by
  rw [lpnSamples_eq, iid_firstSamples, lpnSamples_eq]

include le

theorem fewer_samples (h : (unif (Str n)).bind (lpnSamples k M η) ≈[S, ε] uniformSamples n M k) :
    (unif (Str n)).bind (lpnSamples k m η) ≈[S, ε] uniformSamples n m k := by
  simpa only [Law.bind_map, uniformSamples_eq, lpnSamples_first, iid_firstSamples] using
    h.map_proj (isProj_firstSamples le)

theorem fewer_outputs (h : (unif (Str n)).bind (goldreichSamples P M) ≈[S, ε] uniformSamples n M k) :
    (unif (Str n)).bind (goldreichSamples P m) ≈[S, ε] uniformSamples n m k := by
  rw [funext (goldreichSamples_eq P)] at h ⊢
  simpa only [Law.bind_map, uniformSamples_eq, iid_firstSamples] using h.map_proj (isProj_firstSamples le)

end GoldreichFromLpn
