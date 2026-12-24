import FeistelBeyondBirthday.ListRecovery.Decoupling
import FeistelBeyondBirthday.ListRecovery.Pieces

/-! # Containers

To show that a set of plaintexts is small, we find a *container* for it: a sparse set with a short description that holds most of
its members. A list of entries is a container. Containers on the two sides of a cut can be joined, and their densities multiply,
provided that the set is spread over many more entries at the cut than the descriptions are long. A single list can be attached
even if it is longer than that, by splitting it into pieces.

The set is given by its uniform distribution `τ`, and `z x h` is the entry that `x` reads in round `h`. -/

noncomputable section
namespace FeistelBeyondBirthday.ListRecovery
open Finset

variable {V G : Type} {z : V → ℕ → G} {τ : Law V} {H I J : Set ℕ} {Ξ v w : ℕ} {s s' d d' η η' p p' : ℝ}

/-- No entry of the rounds `w` and `w + 1` is read by more than a fraction `p` of the set. -/
structure SpreadAt (z : V → ℕ → G) (τ : Law V) (w : ℕ) (p : ℝ) : Prop where
  first : ∀ y, τ.pr (z · w = y) ≤ p
  second : ∀ y, τ.pr (z · (w + 1) = y) ≤ p

variable [Finite V] [Nonempty V]

/-- Some set of density at most `d`, with a description of size `s` in the rounds `I`, holds all but a fraction `η` of `τ`. -/
def HasContainer (z : V → ℕ → G) (τ : Law V) (I : Set ℕ) (s d η : ℝ) : Prop :=
  ∃ F, Describable I F s ∧ ((unif V).pr fun x => F (z x)) ≤ d ∧ (τ.pr fun x => ¬F (z x)) ≤ η

theorem HasContainer.mono (h : HasContainer z τ I s d η) (sub : I ⊆ J) (hs : s ≤ s') (hd : d ≤ d') (hη : η ≤ η') :
    HasContainer z τ J s' d' η' :=
  h.imp fun _ h => ⟨(h.1.mono sub).congr (fun _ => .rfl) hs, h.2.1.trans hd, h.2.2.trans hη⟩

/-- A list is a container. -/
theorem HasContainer.of_list {L : Finset G} (hv : v ∈ I) (holds : ∀ x ∈ τ.support, z x v ∈ L) :
    HasContainer z τ I (#L + 1) ((unif V).pr (z · v ∈ L)) 0 :=
  ⟨_, .mem hv L, le_rfl, (Law.pr_eq_zero_iff.2 fun x hx => not_not.2 (holds x hx)).le⟩

/-- What is left of an intersection after the deletion has a short description too. -/
theorem Decoupled.intersect (cut : Decoupled z Ξ I J w) (hΞ : 1 ≤ Ξ) (hw : w ∈ H) (hw' : w + 1 ∈ H) {F F' : (ℕ → G) → Prop}
    (hF : Describable (H ∩ I) F s) (hF' : Describable (H ∩ J) F' s') :
    ∃ (Z : Finset G) (Y : (ℕ → G) → Prop), #Z ≤ Ξ * (s + s') ∧ Describable H Y (4 * Ξ * (s + s')) ∧
      ((unif V).pr fun x => Y (z x)) ≤ 2 * ((unif V).pr fun x => F (z x)) * ((unif V).pr fun x => F' (z x)) ∧
      ∀ u, F u → ¬Y u → ¬F' u ∨ u w ∈ Z ∨ u (w + 1) ∈ Z := by
  obtain ⟨Z, few, sparse⟩ := cut (hF.mono fun _ h => h.2) (hF'.mono fun _ h => h.2)
  refine ⟨Z, fun u => F u ∧ F' u ∧ u w ∉ Z ∧ u (w + 1) ∉ Z, few, ?_, sparse, fun u => by tauto⟩
  refine ((hF.mono fun _ h => h.1).and ((hF'.mono fun _ h => h.1).and
    ((Describable.mem hw Z).not.and (Describable.mem hw' Z).not))).congr (fun _ => .rfl) ?_
  have := hF.one_le
  have := hF'.one_le
  linarith [le_mul_of_one_le_left (by linarith : 0 ≤ s + s') (Nat.one_le_cast.2 hΞ : (1 : ℝ) ≤ Ξ)]

/-- **Joining two containers** across a cut. -/
theorem HasContainer.join (left : HasContainer z τ (H ∩ I) s d η) (right : HasContainer z τ (H ∩ J) s d' η')
    (cut : Decoupled z Ξ I J w) (hΞ : 1 ≤ Ξ) (hw : w ∈ H) (hw' : w + 1 ∈ H) (spread : SpreadAt z τ w p) (hp : 0 ≤ p) :
    HasContainer z τ H (8 * Ξ * s) (2 * d * d') (η + η' + 4 * Ξ * (s * p)) := by
  obtain ⟨F, hF, sparse, holds⟩ := left
  obtain ⟨F', hF', sparse', holds'⟩ := right
  obtain ⟨Z, Y, few, hY, product, missed⟩ := cut.intersect hΞ hw hw' hF hF'
  refine ⟨Y, hY.congr (fun _ => .rfl) (le_of_eq (by ring)), product.trans ?_, ?_⟩
  · exact mul_le_mul (by linarith) sparse' (Law.pr_nonneg _ _) (by linarith [(unif V).pr_nonneg fun x => F (z x)])
  have deleted {h} (light : ∀ y, τ.pr (z · h = y) ≤ p) : τ.pr (z · h ∈ Z) ≤ Ξ * (s + s) * p :=
    ((τ.pr_mono fun x hx => ⟨_, hx, rfl⟩).trans (τ.pr_exists_mem_le_card_mul Z fun y _ => light y)).trans (by gcongr)
  refine (τ.pr_le_add fun x hx => imp_iff_not_or.1 (missed (z x) · hx)).trans ?_
  linarith [τ.pr_or_le (fun x => ¬F' (z x)) fun x => z x w ∈ Z ∨ z x (w + 1) ∈ Z,
    τ.pr_or_le (z · w ∈ Z) (z · (w + 1) ∈ Z), deleted spread.first, deleted spread.second]

/-- **Attaching a list of any length** across a cut. The list is split into pieces about as long as the description of the container,
and each piece is joined to the container separately. -/
theorem HasContainer.attach [Fintype G] [DecidableEq G] (right : HasContainer z τ (H ∩ J) s d η) {L : Finset G} {θ : ℝ}
    (hv : v ∈ H ∩ I) (inList : ∀ x ∈ τ.support, z x v ∈ L)
    (uniform : ∀ L : Finset G, (unif V).pr (z · v ∈ L) = #L / Fintype.card G)
    (cut : Decoupled z Ξ I J w) (hΞ : 1 ≤ Ξ) (hw : w ∈ H) (hw' : w + 1 ∈ H) (spread : SpreadAt z τ w p)
    (jointly : ∀ h, h = w ∨ h = w + 1 → ∀ y y', (τ.pr fun x => z x v = y ∧ z x h = y') ≤ p')
    (hp : 0 ≤ p) (hp' : 0 ≤ p') (hθ : 0 ≤ θ) (small : 12 * Ξ * (s * p + (#L + s) * p') ≤ θ ^ 2) :
    HasContainer z τ H (13 * Ξ * (#L + s)) (2 * (#L / Fintype.card G) * d) (η + θ) := by
  obtain ⟨F, hF, sparse, holds⟩ := right
  have hs := hF.one_le
  obtain ⟨K, _, enough, notMore⟩ : ∃ K : ℕ, NeZero K ∧ #L ≤ K * s ∧ K * s ≤ #L + s := by
    have pos : 0 < s := by linarith
    refine ⟨⌊#L / s⌋₊ + 1, inferInstance, ?_, ?_⟩ <;> push_cast
    · exact (div_le_iff₀ pos).1 (Nat.lt_floor_add_one _).le
    · linarith [(le_div_iff₀ pos).1 (Nat.floor_le (by positivity : 0 ≤ #L / s))]
  have hK : (1 : ℝ) ≤ K := Nat.one_le_cast.2 (Nat.pos_of_neZero K)
  obtain ⟨c, loss⟩ := exists_pieces K τ spread.first spread.second (jointly _ (.inl rfl)) (jointly _ (.inr rfl))
  choose Z Y few hY product missed using fun j => cut.intersect hΞ hw hw' (.mem hv {y ∈ L | c y = j}) hF
  have partition : ∑ j, (#{y ∈ L | c y = j} : ℝ) = #L := by
    rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise fun _ _ => mem_univ _]
  have total : ∑ j, (#{y ∈ L | c y = j} + 1 + s) ≤ 3 * (K * s) := by
    simp only [sum_add_distrib, partition, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith
  refine ⟨_, (Describable.exists_mem hY univ).congr (fun _ => .rfl) ?_, ?_, ?_⟩
  · have hΞ : (1 : ℝ) ≤ Ξ := Nat.one_le_cast.2 hΞ
    rw [← mul_sum]
    linarith [mul_le_mul_of_nonneg_left (total.trans (by linarith) : _ ≤ 3 * (#L + s)) Ξ.cast_nonneg,
      one_le_mul_of_one_le_of_one_le hΞ (le_add_of_nonneg_of_le (#L).cast_nonneg hs)]
  · rw [← partition, sum_div, mul_sum, sum_mul]
    refine (Law.pr_exists_mem_le _ _ _).trans (sum_le_sum fun j _ => (product j).trans ?_)
    rw [uniform]; gcongr
  · refine (τ.pr_mono_support fun x hx out => missed (c (z x v)) (z x) (mem_filter.2 ⟨inList x hx, rfl⟩)
      fun h => out ⟨_, mem_univ _, h⟩).trans ((τ.pr_or_le _ _).trans (add_le_add holds ?_))
    refine le_of_pow_le_pow_left₀ two_ne_zero hθ ((loss Z).trans (le_trans ?_ small))
    calc 4 * (∑ j, (#(Z j) : ℝ)) * (p / K + p')
      _ ≤ 4 * (Ξ * (3 * (K * s))) * (p / K + p') := by
        gcongr
        exact (sum_le_sum fun j _ => few j).trans (by rw [← mul_sum]; gcongr)
      _ = 12 * Ξ * (s * p + K * s * p') := by field_simp; ring
      _ ≤ 12 * Ξ * (s * p + (#L + s) * p') := by gcongr

end FeistelBeyondBirthday.ListRecovery
