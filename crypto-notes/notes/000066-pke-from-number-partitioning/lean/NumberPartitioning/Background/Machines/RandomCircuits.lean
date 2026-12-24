import Shared.Cryptography.Efficient
import Shared.Complexity.Circuit.Numbers
import Shared.Complexity.Circuit.Bool
import Shared.Probability.Part

/-!
# Boolean circuits for independent copies

Many copies of a circuit with coins, and a vote among their results, take a number of gates that is linear in the number of
copies.
-/

noncomputable section
namespace NumberPartitioning
open Complexity Cryptography

/-- A sampler that runs in polynomial time has circuits of polynomial size. -/
theorem hasRandomCirc_of_psample {α : Type*} {e : α → Tree} {X Y : α → Type} [∀ a, Bits (X a)] [∀ a, Coded (X a)]
    [∀ a, Coded (Idx (X a))] [∀ a, Bits (Y a)] [∀ a, Coded (Y a)] [∀ a, Coded (Idx (Y a))] {f : ∀ a, X a → Law (Y a)}
    (h : PSample (ext e X) fun p => f p.1 p.2) (hX : PSpace e X := by ptime) (hY : PSpace e Y := by ptime)
    (short : Bounded e X := by ptime) : ∃ s, PBound e s ∧ ∀ a, HasRandomCirc (f a) (s a) := by
  obtain ⟨r, g, hr, hg, eq⟩ := h.common (Z := fun a _ => Y a) short
  obtain ⟨s, hs, gates⟩ := PTime.hasCirc (e := e) (f := fun a (p : X a × Str (r a)) => g a p.1 p.2) (by ptime) (by ptime) hY
  exact ⟨_, hr.pbound.add hs, fun a => ⟨r a, Nat.le_add_right .., _, (gates a).mono (Nat.le_add_left ..), eq a⟩⟩

variable {X Y Z W ι : Type} [Bits X] [Bits Y] [Bits Z] [Bits W] [Fintype ι] {f : X → Law Y} {s t : ℕ}

/-! ## Circuits with coins -/

/-- The coins may have any names. -/
theorem hasRandomCirc_of_coins {g : X × (ι → F2) → Y} (gates : HasCirc g s) (few : Fintype.card ι ≤ s)
    (eq : ∀ x, f x = law fun ρ => g (x, ρ)) : HasRandomCirc f s :=
  ⟨_, few, fun v => g (v.1, fun i => v.2 (Fintype.equivFin ι i)), gates.comp_proj (by fun_prop),
    fun x => (eq x).trans (law_comp (law_restrict (Fintype.equivFin ι).injective) _).symm⟩

/-- Rearranging the input and the output is free. -/
theorem hasRandomCirc_rewire (h : HasRandomCirc f s) (before : Z → X) (after : Z → Y → W)
    (hbefore : IsProj before := by fun_prop) (hafter : IsProj fun v : Z × Y => after v.1 v.2 := by fun_prop) :
    HasRandomCirc (fun z => (f (before z)).map (after z)) s := by
  obtain ⟨r, few, g, gates, eq⟩ := h
  have inner : HasCirc (fun v : Z × Str r => g (before v.1, v.2)) s := gates.comp_proj (by fun_prop)
  exact ⟨r, few, _, (hafter.comp_circ ((IsProj.id.fst.hasCirc (s := 0)).prodMk inner)).mono (zero_add s).le,
    fun z => congrArg (·.map (after z)) (eq (before z))⟩

theorem hasRandomCirc_bind {f' : Y → Law Z} (h : HasRandomCirc f s) (h' : HasRandomCirc f' t) :
    HasRandomCirc (fun x => (f x).bind f') (s + t) := by
  obtain ⟨r, few, g, gates, eq⟩ := h
  obtain ⟨r', few', g', gates', eq'⟩ := h'
  have first : HasCirc (fun v : X × (Fin r ⊕ Fin r' → F2) => g (v.1, fun i => v.2 (.inl i))) s :=
    gates.comp_proj (by fun_prop)
  have second : HasCirc (fun v : (X × (Fin r ⊕ Fin r' → F2)) × Y => g' (v.2, fun i => v.1.2 (.inr i))) t :=
    gates'.comp_proj (by fun_prop)
  refine hasRandomCirc_of_coins (first.share second) (by simp only [Fintype.card_sum, Fintype.card_fin]; omega) fun x => ?_
  rw [funext eq', eq]
  simp only [law, unif_fun, Law.iid, Law.pi_sumElim]
  rfl

/-- Independent runs on separate inputs. -/
theorem hasRandomCirc_copies (h : HasRandomCirc f s) (ι : Type) [Fintype ι] :
    HasRandomCirc (fun x : ι → X => Law.pi fun i => f (x i)) (Fintype.card ι * s) := by
  obtain ⟨r, few, g, gates, eq⟩ := h
  have all : HasCirc (fun (v : (ι → X) × (ι × Fin r → F2)) i => g (v.1 i, fun j => v.2 (i, j))) (Fintype.card ι * s) :=
    .pi_const fun i => gates.comp_proj (by fun_prop)
  refine hasRandomCirc_of_coins all
    (by rw [Fintype.card_prod, Fintype.card_fin]; exact Nat.mul_le_mul_left _ few) fun x => ?_
  simp only [eq, law, unif_fun, Law.iid, Law.pi_uncurry, Law.pi_map]
  rfl

/-! ## Adding up -/

/-- Leading zeros are free. -/
theorem isProj_zeroPad (l b : ℕ) : IsProj fun x : Str l => bin b (num x) := by
  refine IsProj.pi fun j => ?_
  rcases lt_or_ge j.val l with lt | ge
  · rw [show (fun x : Str l => bin b (num x) j) = fun x => x ⟨j, lt⟩ from funext fun x => congrFun (bin_num x) ⟨j, lt⟩]
    fun_prop
  · have zero (x : Str l) : bin b (num x) j = 0 := by
      rw [bin, binDigit, Nat.testBit_lt_two_pow ((num_lt x).trans_le (Nat.pow_le_pow_right two_pos ge))]
      rfl
    simp only [zero]
    fun_prop

theorem hasCirc_sum_num (l b : ℕ) (T : Finset ι) :
    HasCirc (fun x : ι → Str l => bin b (∑ i ∈ T, num (x i))) (T.card * (5 * b)) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact (IsProj.const (bin b 0)).hasCirc
  | insert i T hi ih =>
    have dropCarry : IsProj fun (y : Str (b + 1)) (j : Fin b) => y j.castSucc := by fun_prop
    have next := ((isProj_zeroPad l b).comp (IsProj.apply (δ := fun _ : ι => Str l) i)).hasCirc (s := 0)
    refine ((dropCarry.comp_circ ((hasCirc_num_add b).comp (next.prodMk ih))).mono ?_).congr fun x => ?_
    · rw [Finset.card_insert_of_notMem hi, Nat.succ_mul T.card]
      omega
    · change _ = bin b (num (bin b _) + num (bin b _))
      rw [Finset.sum_insert hi, num_bin_eq_mod, num_bin_eq_mod, ← bin_mod, Nat.add_mod, bin_mod]

/-- Comparing a sum of numbers of `l` bits with a constant, when everything fits into `b` bits. -/
theorem hasCirc_lt_sum {l b c : ℕ} (fits : Fintype.card ι * 2 ^ l < 2 ^ b) (hc : c < 2 ^ b) :
    HasCirc (fun x : ι → Str l => decide (c < ∑ i, num (x i))) (4 * b + Fintype.card ι * (5 * b)) := by
  refine (((hasCirc_num_lt b).comp (((IsProj.const (bin b c)).hasCirc (s := 0)).prodMk
    (hasCirc_sum_num l b (Finset.univ : Finset ι)))).mono (by rw [zero_add, Finset.card_univ])).congr fun x => ?_
  have total : ∑ i, num (x i) ≤ Fintype.card ι * 2 ^ l := Finset.sum_le_card_nsmul _ _ _ fun i _ => (num_lt (x i)).le
  simp only [num_bin hc, num_bin (total.trans_lt fits)]

end NumberPartitioning
