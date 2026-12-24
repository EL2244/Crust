import TerminalBackEnd
import Mathlib.FieldTheory.Finite.Extension
/-! GF(2)[X]/(X^s + low) and bit strings; Rabin's test. -/
open Polynomial Finset Module
namespace TerminalVerifier.FieldLiftQuotients
open SampledLists.BuiltInstances
theorem rabin {F : Type} [Field F] [Fintype F] {m : F[X]} (hm : m.Monic) (h0 : 0 < m.natDegree)
    (h1 : AdjoinRoot.root m ^ Fintype.card F ^ m.natDegree = AdjoinRoot.root m)
    (h2 : ∀ d < m.natDegree, d ∣ m.natDegree → IsUnit (AdjoinRoot.root m ^ Fintype.card F ^ d - AdjoinRoot.root m)) : Irreducible m := by
  obtain ⟨g, gi, gd⟩ := exists_irreducible_of_natDegree_pos h0
  have e : ∀ n, AdjoinRoot.mk m (X ^ Nat.card F ^ n - X) = AdjoinRoot.root m ^ Fintype.card F ^ n - AdjoinRoot.root m := by simp
  have a := gi.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X (gd.trans (AdjoinRoot.mk_eq_zero.1 ((e _).trans (sub_eq_zero.2 h1))))
  refine (associated_of_dvd_of_natDegree_le gd hm.ne_zero (not_lt.1 fun l => ?_)).irreducible gi
  obtain ⟨u, hu⟩ := (e _ ▸ h2 _ l a).exists_right_inv
  obtain ⟨u, rfl⟩ := AdjoinRoot.mk_surjective u
  rw [← map_mul, ← map_one (AdjoinRoot.mk m), AdjoinRoot.mk_eq_mk] at hu
  exact gi.not_dvd_one ((dvd_sub_right ((gi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.1 dvd_rfl).mul_right u)).1 (gd.trans hu))
section
variable {R : Type} [CommRing R] (x : R)
def ev (s : ℕ) (β : ℕ → Bool) : R := ∑ i ∈ range s, if β i then x ^ i else 0
variable {x} {s : ℕ} {β γ δ : ℕ → Bool}
theorem ev_congr (h : ∀ i < s, β i = γ i) : ev x s β = ev x s γ := sum_congr rfl fun i e => by rw [h i (mem_range.1 e)]
theorem ev_succ : ev x (s + 1) β = x * ev x s (fun i => β (i + 1)) + if β 0 then 1 else 0 := by
  simp [ev, sum_range_succ', mul_sum, pow_succ']
theorem ev_one {i} (hi : i < s) (h : ∀ j < s, β j = decide (i = j)) : ev x s β = x ^ i := by rw [ev_congr h]; simp [ev, hi]
theorem ev_and (c : Bool) (h : ∀ i < s, β i = (γ i && c)) : ev x s β = if c then ev x s γ else 0 := by
  rw [ev_congr h]; cases c <;> simp [ev]
variable [CharP R 2]
theorem ev_xor (h : ∀ i < s, β i = (γ i ^^ δ i)) : ev x s β = ev x s γ + ev x s δ := by
  rw [ev_congr h, ev, ev, ev, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by cases γ i <;> cases δ i <;> simp [CharTwo.add_self_eq_zero]
theorem ev_mx (h0 : 0 < s) (hx : x ^ s = ev x s δ) (h : ∀ i < s, β i = ((decide (0 < i) && γ (i - 1)) ^^ (δ i && γ (s - 1)))) :
    ev x s β = x * ev x s γ := by
  obtain ⟨s, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
  rw [ev_xor h, ev_and (γ := δ) (γ (s + 1 - 1)) fun _ _ => rfl, ← hx, ev_succ]
  simp [ev, sum_range_succ, mul_add, pow_succ']
end
noncomputable def pol (s : ℕ) (l : ℕ → Bool) : Z2[X] := X ^ s + ev X s l
variable {s : ℕ} {l : ℕ → Bool}
theorem ev_deg (β) : (ev X s β : Z2[X]).degree < s := (degree_sum_le _ _).trans_lt <| (Finset.sup_lt_iff (WithBot.bot_lt_coe s)).2 fun i e => by
  split
  · rw [degree_X_pow]; exact WithBot.coe_lt_coe.2 (mem_range.1 e)
  · simp
theorem pol_monic : (pol s l).Monic := monic_X_pow_add (ev_deg l)
theorem pol_deg : (pol s l).natDegree = s := natDegree_eq_of_degree_eq_some (by rw [pol, degree_add_eq_left_of_degree_lt] <;> simp [ev_deg])
abbrev KK (s l) := AdjoinRoot (pol s l)
noncomputable abbrev rt (s l) : KK s l := AdjoinRoot.root _
/-- the basis X^i -/
noncomputable def bas (s l) : Basis (Fin s) Z2 (KK s l) := (AdjoinRoot.powerBasis' pol_monic).basis.reindex (finCongr pol_deg)
theorem bas_eq (i) : bas s l i = rt s l ^ i.1 := by simp [bas]; rfl
noncomputable instance : Fintype (KK s l) := Module.fintypeOfFintype (bas s l)
theorem card_KK : Fintype.card (KK s l) = 2 ^ s := by simpa using Module.card_fintype (bas s l)
theorem rank_KK : finrank Z2 (KK s l) = s := by simpa using finrank_eq_card_basis (bas s l)
def zb (b : Bool) : Z2 := if b then 1 else 0
theorem repr_ev (β) (i) : (bas s l).repr (ev (rt s l) s β) i = zb (β i) := by
  rw [show ev (rt s l) s β = ∑ i : Fin s, zb (β i) • bas s l i by simp [ev, zb, bas_eq, Finset.sum_range], Basis.repr_sum_self]
theorem ev_inj {β γ} (h : ev (rt s l) s β = ev (rt s l) s γ) : ∀ i < s, β i = γ i := fun i e => by
  have := congrArg ((bas s l).repr · ⟨i, e⟩) h
  simp only [repr_ev] at this
  exact (by decide : ∀ a b, zb a = zb b → a = b) _ _ this
theorem chr (h : 0 < s) : CharP (KK s l) 2 :=
  have : Nontrivial (KK s l) := Fintype.one_lt_card_iff_nontrivial.1 (by rw [card_KK]; exact Nat.one_lt_two_pow h.ne')
  charP_of_injective_algebraMap (algebraMap Z2 _).injective 2
theorem rt_pow (h : 0 < s) : rt s l ^ s = ev (rt s l) s l := by
  have := chr (l := l) h
  have e := AdjoinRoot.mk_self (f := pol s l)
  rw [← AdjoinRoot.aeval_eq] at e
  change aeval (rt s l) (X ^ s + ev X s l) = 0 at e
  simpa [ev, apply_ite (AdjoinRoot.mk _), CharTwo.add_eq_zero] using e
theorem pol_irr (h : 0 < s) (h1 : rt s l ^ 2 ^ s = rt s l) (h2 : ∀ d < s, d ∣ s → IsUnit (rt s l ^ 2 ^ d + rt s l)) : Irreducible (pol s l) := by
  have := chr (l := l) h
  refine rabin pol_monic ?_ ?_ ?_ <;> simpa [pol_deg, CharTwo.sub_eq_add]
/-- the inverse by squarings -/
theorem inv_rep {W R : Type} [CommMonoid R] {ι : W → R} {m : W → W → W} (hm : ∀ a b, ι (m a b) = ι a * ι b) (a o : W) (ho : ι o = 1) : ∀ n,
    let p := Nat.repeat (fun p : W × W => (m p.1 p.1, m p.2 (m p.1 p.1))) n (a, o); ι p.1 = ι a ^ 2 ^ n ∧ ι p.2 * ι a ^ 2 = ι a ^ 2 ^ (n + 1)
  | 0 => by simp [Nat.repeat, ho]
  | n + 1 => by
    obtain ⟨p, q⟩ := inv_rep hm a o ho n
    simp only [Nat.repeat, hm, p]
    exact ⟨by rw [← pow_add]; congr 1; ring, by rw [mul_right_comm, q, ← pow_add, ← pow_add]; congr 1; ring⟩
theorem inv_fin {K : Type} [Field K] [Fintype K] {a b : K} {n} (hK : Fintype.card K = n) (h : b * a ^ 2 = a ^ n) (h0 : a = 0 → b = 0) : b = a⁻¹ := by
  by_cases z : a = 0
  · simp [h0 z, z]
  · rw [← hK, FiniteField.pow_card] at h
    exact eq_inv_of_mul_eq_one_left (mul_right_cancel₀ z (by linear_combination h))
theorem fold_sum {W R : Type} [AddCommMonoid R] (ι : W → R) (g : ℕ → R) (o : W) : ∀ n (f : ∀ i < n, W → W), (∀ i e r, ι (f i e r) = ι r + g i) →
    ι (Nat.fold n f o) = ι o + ∑ i ∈ range n, g i
  | 0, _, _ => by simp
  | n + 1, f, h => by rw [Nat.fold_succ, h, fold_sum ι g o n _ fun i _ => h i _, sum_range_succ, add_assoc]
theorem fold_prod {W R : Type} [CommMonoid R] (ι : W → R) (g : ℕ → R) (o : W) : ∀ n (f : ∀ i < n, W → W), (∀ i e r, ι (f i e r) = ι r * g i) →
    ι (Nat.fold n f o) = ι o * ∏ i ∈ range n, g i := fold_sum (R := Additive R) ι g o
theorem nall {n : ℕ} {p : ∀ i < n, Bool} : n.all p = true ↔ ∀ i e, p i e = true := by
  rw [Nat.all_eq_finRange_all, List.all_eq_true]; exact ⟨fun h i e => h ⟨i, e⟩ (List.mem_finRange _), fun h i _ => h i i.2⟩
/-- the list of iterates -/
theorem iter_get {W : Type} [Inhabited W] (g : W → W) (a : W) (c) : ∀ n, let p := Nat.repeat (fun p : Array W × W => (p.1.push p.2, g p.2)) n (.mkEmpty c, a)
    p.1.size = n ∧ p.2 = g^[n] a ∧ ∀ i < n, p.1[i]! = g^[i] a
  | 0 => ⟨rfl, rfl, nofun⟩
  | n + 1 => by
    obtain ⟨p, q, r⟩ := iter_get g a c n
    simp only [Nat.repeat]
    generalize Nat.repeat _ n _ = z at *
    refine ⟨by simp [p], by rw [q, Function.iterate_succ_apply'], fun i e => ?_⟩
    rw [getElem!_pos _ i (by simp; omega), Array.getElem_push]
    split
    · rw [← r i (by omega), getElem!_pos]
    · rw [q, show i = n by omega]
end TerminalVerifier.FieldLiftQuotients
