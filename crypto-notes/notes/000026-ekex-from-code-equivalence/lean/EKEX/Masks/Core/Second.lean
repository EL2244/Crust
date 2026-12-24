import EKEX.Masks.Core.Frames
import EKEX.Masks.Core.Spread
import EKEX.Masks.Resampling
import EKEX.Masks.Unmarking
import EKEX.Geometry.Shortenings

/-! # The second distinguisher

It is given a code that is one coordinate longer than a base. It shortens that code at the coordinate in question, lengthens
the result by a random frame, and measures the gap of the first distinguisher there. It has only two marked coordinates, so it
can afford to guess more for resampling. -/

noncomputable section
namespace EKEX.Masks
open Geometry LinearCode
variable {p : ℕ} [Modulus p] {I : Type} [Coordinates I] {u c h : ℕ} {A : Finset I} {e : Fin u ⊕ Fin c ≃ I} {Y Y' : Code p I}

/-- `e` lists the marked coordinates first. -/
def MarkedFirst (A : Finset I) (e : Fin u ⊕ Fin c ≃ I) : Prop := ∀ x, e x ∈ A ↔ x.isLeft

theorem exists_markedFirst (hA : A.card = u) (hI : Fintype.card I = u + c) : ∃ e : Fin u ⊕ Fin c ≃ I, MarkedFirst A e := by
  have left : Fin u ≃ {i // i ∈ A} := Fintype.equivOfCardEq (by simp [hA])
  have right : Fin c ≃ {i // i ∉ A} := Fintype.equivOfCardEq (by simp [hA, hI])
  refine ⟨(Equiv.sumCongr left right).trans (Equiv.sumCompl (· ∈ A)), ?_⟩
  rintro (x | x)
  exacts [iff_of_true (left x).2 rfl, iff_of_false (right x).2 (by simp)]

/-- The base, as a code on the unmarked coordinates. -/
def rest (e : Fin u ⊕ Fin c ≃ I) (Y : Code p I) : Code p (Fin c) := shortened (Y.restrict e)

theorem mem_rest {x : Fin c → ZMod p} : x ∈ rest e Y ↔ Sum.elim (0 : Fin u → ZMod p) x ∘ e.symm ∈ Y := by
  rw [rest, mem_shortened, mem_restrict_equiv]

/-- The code `X`, lengthened by a uniform frame. -/
def lengthened (h : ℕ) (A : Finset I) (e : Fin u ⊕ Fin c ≃ I) (X : Code p (Fin c)) : Law (Code p I) :=
  uniformOn fun Y => Regular (h + u) (space p A) Y ∧ rest e Y = X

section
variable (first : MarkedFirst A e)
include first

theorem MarkedFirst.mem_dual {v : I → ZMod p} : v ∈ (space p A).dual ↔ ∃ x, Sum.elim (0 : Fin u → ZMod p) x ∘ e.symm = v := by
  simp only [dual_space, mem_space, Finset.mem_compl, not_not]
  constructor
  · refine fun zero => ⟨fun k => v (e (.inr k)), funext fun i => ?_⟩
    obtain ⟨k | k, rfl⟩ := e.surjective i
    · simpa using (zero _ ((first (.inl k)).2 rfl)).symm
    · simp
  · rintro ⟨x, rfl⟩ i hi
    obtain ⟨k | k, rfl⟩ := e.surjective i
    · simp
    · simpa using (first _).1 hi

theorem MarkedFirst.base_eq : base (space p A) Y' = base (space p A) Y ↔ rest e Y' = rest e Y := by
  simp only [Submodule.ext_iff, base, Submodule.mem_inf, first.mem_dual, mem_rest]
  exact ⟨fun same x => by simpa using same (Sum.elim 0 x ∘ e.symm),
    fun same v => and_congr_left fun ⟨x, hx⟩ => hx ▸ same x⟩

theorem MarkedFirst.regular {H : ℕ} : Regular H (space p A) Y ↔ SelfOrthogonal H (Y.restrict e) ∧ Projects (Y.restrict e) := by
  refine and_congr (selfOrthogonal_restrict e).symm ⟨fun d a => ?_, fun onto => detects_iff.2 fun w hw orth => funext fun i => ?_⟩
  · obtain ⟨y, hy, z, hz, sum⟩ := Submodule.mem_sup.1 (d.sup_dual.ge (Submodule.mem_top (x := Sum.elim a 0 ∘ e.symm)))
    obtain ⟨x, rfl⟩ := first.mem_dual.1 hz
    refine ⟨-x, (mem_restrict_equiv e).2 ?_⟩
    convert hy using 1
    rw [eq_sub_of_add_eq sum]
    funext i
    obtain ⟨k | k, rfl⟩ := e.surjective i <;> simp
  · obtain ⟨k | k, rfl⟩ := e.surjective i
    · obtain ⟨x, hx⟩ := onto (Pi.single k 1)
      have dot := orth _ ((mem_restrict_equiv e).1 hx)
      have off (k) : w (e (.inr k)) = 0 := mem_space.1 hw _ (by simp [first _])
      rw [dotProduct, ← e.sum_comp] at dot
      simpa [Fintype.sum_sum_type, off, Pi.single_apply] using dot
    · exact mem_space.1 hw _ (by simp [first _])

theorem MarkedFirst.lengthened_rest : lengthened h A e (rest e Y) = overBase (h + u) (space p A) (base (space p A) Y) :=
  uniformOn_congr fun _ => and_congr_right' first.base_eq.symm

theorem MarkedFirst.lengthened_eq (fits : 2 * h + u ≤ c) (large : 65 ≤ h) (X : Code p (Fin c)) :
    lengthened h A e X = withFrame h e X := by
  unfold withFrame
  split_ifs with s
  · obtain ⟨b, frame⟩ := exists_frame (e := u) s (by simpa) large
    rw [← Law.map_map _ (lengthen X) fun Y : Code p _ => Y.restrict e.symm, randomFrame_lengthen s.2 ⟨b, frame⟩]
    refine (map_uniformOn_equiv ⟨_, ⟨frame.lengthen s.2, projects_lengthen X b⟩, shortened_lengthen X b⟩
      ⟨fun Y : Code p _ => Y.restrict e.symm, fun Y : Code p I => Y.restrict e, restrict_restrict_symm e.symm, restrict_restrict_symm e⟩
      fun Y => ?_).symm
    have back : (Y.restrict e.symm).restrict e = Y := restrict_restrict_symm e.symm Y
    show Regular _ _ (Y.restrict e.symm) ∧ rest e (Y.restrict e.symm) = X ↔ _
    simp only [first.regular, rest, back]
  · refine uniformOn_of_not fun ⟨Y, r, same⟩ => s ?_
    obtain ⟨so, onto⟩ := first.regular.1 r
    have := onto.dim_minor so.1 ⊥
    rw [dim_bot, so.2, Fintype.card_fin] at this
    exact same ▸ ⟨orth_minor so.1 bot_le, Nat.add_right_cancel this⟩

/-- A function that ignores the order of some unmarked coordinates still does so after averaging over the frame. -/
theorem MarkedFirst.ex_lengthened_restrict {Δ : Code p I → ℝ} {a b : Fin c}
    (symmetric : ∀ π : Equiv.Perm I, (∀ i ∈ A, π i = i) → π (e (.inr a)) = e (.inr a) → π (e (.inr b)) = e (.inr b) →
      ∀ Y : Code p I, Δ (Y.restrict π) = Δ Y)
    (σ : Equiv.Perm (Fin c)) (fix : ∀ i ∈ ({a, b} : Finset _), σ i = i) (X : Code p (Fin c)) :
    (lengthened h A e (X.restrict σ)).ex Δ = (lengthened h A e X).ex Δ := by
  let π : Equiv.Perm I := (e.symm.trans (Equiv.sumCongr (.refl _) σ)).trans e
  have marked : ∀ i ∈ A, π i = i := fun i hi => by
    obtain ⟨k | k, rfl⟩ := e.surjective i
    · simp [π]
    · simpa using (first _).1 hi
  have commutes (Y : Code p I) : rest e (Y.restrict π) = (rest e Y).restrict σ := Submodule.ext fun x => by
    simp only [mem_rest, mem_restrict_equiv]
    refine iff_of_eq (congrArg (· ∈ Y) (funext fun i => ?_))
    obtain ⟨k | k, rfl⟩ := e.surjective i <;> simp [π]
  have moved : (lengthened h A e X).map ((Isom.ofPerm π : Isom p I) • ·) = lengthened h A e (X.restrict σ) :=
    map_smul_uniformOn _ fun Y => and_congr (regular_smul ((fixes_ofPerm marked).smul_of_le le_rfl)) (by
      rw [Isom.ofPerm_smul_code, commutes]; exact smul_left_cancel_iff (Isom.ofPerm σ : Isom p _))
  rw [← moved, Law.ex_map]
  exact Law.ex_congr _ (symmetric π marked (by simp [π, fix a]) (by simp [π, fix b]))

end

/-- The second distinguisher, for a function `Θ` of the base. -/
def second (M : Finset (Fin c)) (Θ : Code p (Fin c) → ℝ) : Pointed p (Fin 1 ⊕ Fin c) → Pointed p (Fin 1 ⊕ Fin c) → ℝ :=
  placing ((∅ : Finset (Fin 1)).disjSum M) (.inl 0) fun _ V => Θ (shortened V) / 2

theorem distinguisher_second {O : Observers} {T : ℝ} {f : Pointed p I → Pointed p I → ℝ} (d : O.Distinguisher T A f)
    (short : u + c < 2 ^ 14) (M : Finset (Fin c)) (o o' : I) :
    O.Distinguisher (T + overhead + overhead) ((∅ : Finset (Fin 1)).disjSum M) (second M fun X => (withFrame h e X).ex (gap f o o')) := by
  refine distinguisher_placing ?_ (by simp; omega) (by simp)
  obtain ⟨samples, size⟩ := samples_framing (p := p) h e short.le o o'
  convert bias_signed d.bias samples size using 2 with x
  rw [Law.ex_bind, ← Law.ex_div_const]
  exact Law.ex_congr _ fun Y => by rw [ex_law, ex_unif_bool]; simp [weight, gap, sub_eq_add_neg]

/-- Its gap controls the variance of every function of `Θ`, because two shortenings of a code are far from perfectly correlated. -/
theorem controls_second {M : Finset (Fin c)} {Θ : Code p (Fin c) → ℝ} {d k : ℕ} {κ : ℝ} {a : Fin c} (few : M.card ≤ 2)
    (symmetric : ∀ σ : Equiv.Perm (Fin c), (∀ i ∈ M, σ i = i) → ∀ X : Code p (Fin c), Θ (X.restrict σ) = Θ X)
    (decays : Decays p c (c - h) d k 130) (large : 65 ≤ h) (spare : 2 * h + 8 ≤ c) (free : a ∉ M) (rate : κ ≤ 0.9998 * d / c) :
    Controls (randomCode p (Fin 1 ⊕ Fin c) (h + 1)) (gap (second M Θ) (.inl 0) (.inr a)) κ (randomCode p (Fin c) h) (|Θ ·|) := by
  have value (x y : Pointed p (Fin 1 ⊕ Fin c)) :
      second M Θ x y = Θ (shortened (y.code.restrict (Equiv.swap (.inl 0) y.point))) / 2 := by
    simp only [second, placing, placed, Law.ex_map, Law.ex_const]
    refine (Law.ex_congr_support _ fun π mem => ?_).trans (Law.ex_const (shuffle _) _)
    obtain ⟨σ, fix, rfl⟩ := exists_sumCongr (A := M) (π := π) fun i hi => fixes_of_mem mem i (by
      rcases i with i | i
      · simp [Subsingleton.elim i 0]
      · simpa using hi)
    rw [← restrict_mul, shortened, minor_restrict, symmetric σ fix, shortened]
  intro X pos χ bounded slope
  have far := Decays.two_shortenings (I := Fin c) (J := Fin 1) (h := h) (by simpa using decays) (M := M) (φ := fun X => χ |Θ X|)
    (fun _ => bounded _) few ((Finset.card_le_univ _).trans (Fintype.card_fin c).le)
    (fun i hi j hj X => by simp only [symmetric _ (swap_fixes (Finset.mem_compl.1 hi) (Finset.mem_compl.1 hj))])
    large (by simpa) (by simp; omega) 0 free
  have atMost : 0.9998 * (d : ℝ) / c ≤ 1 := by
    have : (d : ℝ) ≤ c := by exact_mod_cast decays.1.trans decays.2.1
    exact div_le_one_of_le₀ (by linarith [d.cast_nonneg (α := ℝ)]) c.cast_nonneg
  refine (mul_le_mul_of_nonneg_right (le_trans ?_ far) (sq_nonneg X)).trans ?_
  · linarith [negligible_small, mul_le_mul_of_nonneg_right rate ((randomCode p (Fin c) h).variance_nonneg fun X => χ |Θ X|)]
  rw [← Law.ex_mul_const]
  refine Law.ex_mono _ fun V => ?_
  rw [← sq_abs (_ - _), ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  have same : V.restrict ⇑(Equiv.swap (.inl 0) (.inl 0) : Equiv.Perm (Fin 1 ⊕ Fin c)) = V := by
    rw [Equiv.swap_self]; exact restrict_one V
  rw [gap, value, value, same, Equiv.swap_comm]
  generalize Θ (shortened V) = s
  generalize Θ (shortened (V.restrict _)) = t
  refine le_min ?_ (mul_le_of_le_one_left (le_of_lt pos) (abs_le.2 ?_))
  · rw [← sub_div, abs_div, abs_two]; linarith [slope |s| |t|, abs_abs_sub_abs_le_abs_sub s t]
  · constructor <;> linarith [(bounded |s|).1, (bounded |s|).2, (bounded |t|).1, (bounded |t|).2]

end EKEX.Masks
