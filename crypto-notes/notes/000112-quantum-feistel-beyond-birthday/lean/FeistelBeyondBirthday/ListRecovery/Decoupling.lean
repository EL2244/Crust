import FeistelBeyondBirthday.ListRecovery.Formulas
import FeistelBeyondBirthday.ListRecovery.Deletion
import FeistelBeyondBirthday.ListRecovery.Multicollision

/-! # The past and the future are nearly independent (Lemma 11.3)

Cut the network at two adjacent rounds. Take a set of plaintexts that is described by the entries read before the cut, and another
that is described by those read after it. Under almost every key their densities multiply, up to a factor 2, once the plaintexts
that read a few entries at the cut are deleted. The number of entries is proportional to the length of the descriptions, which makes
the failure probability small enough for a union bound over all descriptions. -/

noncomputable section
namespace FeistelBeyondBirthday.ListRecovery
open Equiv Finset Function

/-- The rounds in `I` and those in `J` are nearly independent, at the price of `Ξ` entries of the rounds `w` and `w + 1` for each leaf
of the two descriptions. -/
def Decoupled {V G : Type} [Finite V] [Nonempty V] (z : V → ℕ → G) (Ξ : ℕ) (I J : Set ℕ) (w : ℕ) : Prop :=
  ∀ {F F' s s'}, Describable I F s → Describable J F' s' → ∃ Z : Finset G, #Z ≤ Ξ * (s + s') ∧
    ((unif V).pr fun x => F (z x) ∧ F' (z x) ∧ z x w ∉ Z ∧ z x (w + 1) ∉ Z) ≤
      2 * ((unif V).pr fun x => F (z x)) * (unif V).pr fun x => F' (z x)

theorem Decoupled.symm {V G : Type} [Finite V] [Nonempty V] {z : V → ℕ → G} {Ξ w : ℕ} {I J : Set ℕ}
    (h : Decoupled z Ξ I J w) : Decoupled z Ξ J I w := fun hF hF' =>
  (h hF' hF).imp fun _ hZ => ⟨hZ.1.trans_eq (by ring), (Law.pr_congr _ fun _ => and_left_comm).trans_le (hZ.2.trans_eq (by ring))⟩

/-- The network can be cut at any two adjacent rounds. -/
def DecoupledEverywhere {V G : Type} [Finite V] [Nonempty V] (z : V → ℕ → G) (r Ξ : ℕ) : Prop :=
  ∀ w, w + 1 < r → Decoupled z Ξ (Set.Iic w) (Set.Ioo w r) w

variable {G : Type} [AddCommGroup G] {r w : ℕ}

/-- Two plaintexts that reach the same state, and meet the same tables from there on, read the same entries from there on. -/
theorem path_eq_of_state_eq {key key' : Fin r → G → G} {x x' : G × G} {j h : ℕ} (hj : j < r)
    (tables : ∀ i : Fin r, j < i → key i = key' i)
    (state : firstRounds feistelRound key (j + 1) x = firstRounds feistelRound key' (j + 1) x') (hh : j ≤ h) :
    path key x h = path key' x' h := by
  obtain rfl | lt := hh.eq_or_lt
  · rw [firstRounds_succ _ _ hj, firstRounds_succ _ _ hj] at state
    exact congrArg Prod.fst state
  refine congrArg Prod.snd ?_
  clear hh
  induction h, lt using Nat.le_induction with
  | base => exact state
  | succ h lt ih =>
    rw [firstRounds, firstRounds, Perm.mul_apply, Perm.mul_apply, ih]
    split_ifs with hr
    · rw [tables ⟨h, hr⟩ lt]
    · rfl

variable [Fintype G] [DecidableEq G]

/-- The deletion lemma for two given descriptions. All tables but those of the cut are fixed. -/
theorem pr_coupled_le (hw : w + 1 < r) {F F' : (ℕ → G) → Prop} {n n' : ℕ} (hF : HasFormula (Set.Iic w) F n)
    (hF' : HasFormula (Set.Ioo w r) F' n') (i : ℕ) :
    ((unif (Fin r → G → G)).pr fun key => ∀ Z : Finset G, #Z ≤ 2 * i →
      2 * ((unif _).pr fun x => F (path key x)) * ((unif _).pr fun x => F' (path key x)) <
        (unif _).pr fun x => F (path key x) ∧ F' (path key x) ∧ path key x w ∉ Z ∧ path key x (w + 1) ∉ Z) ≤ (1 / 2) ^ i := by
  have hw' : w < r := by omega
  let recut (key : Fin r → G → G) (f : (G → G) × (G → G)) (i : Fin r) := if i = w then f.1 else if i = w + 1 then f.2 else key i
  have part : IsPart (fun key => (key ⟨w, hw'⟩, key ⟨w + 1, hw⟩)) recut :=
    ⟨by simp [recut], fun key => funext fun ⟨i, _⟩ => by grind, fun key f f' => funext fun i => by grind⟩
  refine part.pr_le fun key => ?_
  let π := firstRounds feistelRound key w
  let σ := firstRounds feistelRound key (w + 2)
  refine (Law.pr_mono _ fun f coupled Z hZ => ?_).trans
    (deletion (fun p => F (path key (π.symm p))) (fun q => F' (path key (σ.symm q))) i ∅)
  have before {h} (hh : h ≤ w) : firstRounds feistelRound (recut key f) h = firstRounds feistelRound key h :=
    firstRounds_congr _ fun i hi => by grind
  have across (x) : firstRounds feistelRound (recut key f) (w + 2) x = twoRounds f (π x) := by
    rw [firstRounds_succ _ _ hw, firstRounds_succ _ _ hw', before le_rfl]
    simp [recut, twoRounds, π]
  have past (x) : F (path (recut key f) x) = F (path key x) := hF.dependsOn fun h hh => by simp only [path, entry, before hh]
  have future (x) : F' (path (recut key f) x) = F' (path key (σ.symm (twoRounds f (π x)))) :=
    hF'.dependsOn fun h hh => path_eq_of_state_eq hw (fun i hi => by grind) ((across x).trans (σ.apply_symm_apply _).symm) hh.1
  have first (x) : path (recut key f) x w = (π x).2 := by rw [path, entry, before le_rfl]
  have second (x) : path (recut key f) x (w + 1) = (twoRounds f (π x)).1 := by rw [← across, firstRounds_succ _ _ hw]; rfl
  rw [survivors, ← pr_unif_equiv π fun p => F (path key (π.symm p)), ← pr_unif_equiv π fun p => _ ∧ _,
    ← pr_unif_equiv (firstRounds feistelRound (recut key f) (w + 2)) fun q => F' (path key (σ.symm q))]
  simpa only [past, future, first, second, across, symm_apply_apply, empty_union] using coupled Z hZ

theorem pr_not_decoupled_le {k : ℕ} (hk : 16 * (1 + r * Fintype.card G) ≤ 2 ^ k) (hw : w + 1 < r) :
    ((unif (Fin r → G → G)).pr fun key => ¬Decoupled (path key) (4 * k) (Set.Iic w) (Set.Ioo w r) w) ≤ (1 / 2) ^ k := by
  have pos : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
  have small : 16 * (1 + r * Fintype.card G) * (1 / 2 : ℝ) ^ k ≤ 1 := by
    rw [one_div_pow, mul_one_div, div_le_one (by positivity)]; exact_mod_cast hk
  have each {F F' n n'} (hF : HasFormula (G := G) (Set.Iic w) F n) (hF' : HasFormula (G := G) (Set.Ioo w r) F' n') :=
    (pr_coupled_le hw hF hF' (k + k * n + k * n')).trans_eq
      (show _ = (1 / 2 : ℝ) ^ k * ((1 / 2) ^ k) ^ n * ((1 / 2) ^ k) ^ n' by simp only [pow_add, pow_mul])
  have all := pr_exists_formula_le _ (I := Set.Iic w) (fun h (hh : h ≤ w) => by omega) pos small (c := (1 / 2) ^ k / 4) (by positivity) _
    fun F n hF => (pr_exists_formula_le _ (I := Set.Ioo w r) (fun h hh => hh.2) pos small (by positivity) _
      fun F' n' hF' => each hF hF').trans_eq (by ring)
  refine ((Law.pr_mono _ fun key coupled => ?_).trans all).trans (by linarith)
  contrapose! coupled
  rintro F F' s s' ⟨n, hF, hn⟩ ⟨n', hF', hn'⟩
  obtain ⟨Z, hZ, h⟩ := coupled F n hF F' n' hF'
  have : #Z ≤ 4 * k * (n + n') := by nlinarith [hF.pos, Nat.zero_le (k * n')]
  exact ⟨Z, (Nat.cast_le.2 this).trans (by push_cast; gcongr), h⟩

/-- **Under almost every key, the network can be cut anywhere.** -/
theorem pr_not_decoupledEverywhere_le {k : ℕ} (hk : 16 * (1 + r * Fintype.card G) ≤ 2 ^ k) :
    ((unif (Fin r → G → G)).pr fun key => ¬DecoupledEverywhere (path key) r (4 * k)) ≤ r * (1 / 2) ^ k := by
  refine ((Law.pr_mono _ fun key h => ?_).trans (Law.pr_exists_mem_le_card_mul _ (range (r - 1)) fun w hw =>
    pr_not_decoupled_le (w := w) hk (by have := mem_range.1 hw; omega))).trans ?_
  · obtain ⟨w, h⟩ := not_forall.1 h
    obtain ⟨hw, h⟩ := Classical.not_imp.1 h
    exact ⟨w, mem_range.2 (by omega), h⟩
  · gcongr; simp

end FeistelBeyondBirthday.ListRecovery
