import AffineExtractors.OwnSeed
import Shared.Complexity.PolyTime.Calculus.Coded
import Shared.LinearAlgebra.Binomial

/-!
# The lightest-bin game has low degree, almost exactly

The winner is the first bin with at most `L` members. Counting the members of a bin takes high degree, even if
membership has low degree. So the analysis gives each candidate a short random tag, and looks only at the sum of the
tags in each bin. Addition does not raise the degree, and the sum almost always tells whether the bin is light, and if
so, who is in it. This is Lemma 9.8 for any game of this kind.
-/

noncomputable section

namespace AffineExtractors.Election

open Finset
open Complexity (Coded allOf)

variable {Candidate Bin : Type} [Fintype Bin] [Coded Bin] {n d L : ℕ}

/-- The members of the first bin that has at most `L` of them. -/
def firstLight (L : ℕ) (C : Bin → Finset Candidate) : Finset Candidate :=
  (((allOf Bin).map C).find? fun S => #S ≤ L).getD ∅

/-- If the bins have at most `L` members on average, some bin wins. -/
theorem exists_firstLight {C : Bin → Finset Candidate} [Nonempty Bin] (average : ∑ β, #(C β) ≤ Fintype.card Bin * L) :
    ∃ β, #(C β) ≤ L ∧ firstLight L C = C β := by
  cases found : ((allOf Bin).map C).find? fun S => #S ≤ L with
  | none =>
    obtain ⟨β, -, light⟩ := exists_le_of_sum_le (g := fun _ => L) univ_nonempty (average.trans (by simp))
    exact absurd (decide_eq_true light) (List.find?_eq_none.1 found _ (List.mem_map_of_mem (Complexity.mem_allOf β)))
  | some S =>
    obtain ⟨β, -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some found)
    exact ⟨β, by simpa using List.find?_some found, by rw [firstLight, found]; rfl⟩

/-! ## Going through the bins -/

section Search

variable {β γ : Type}

/-- The first bin in a list that has something to report, with its report. -/
def firstReport (bins : List β) (report : β → Option γ) : Option (β × γ) :=
  bins.findSome? fun b => (report b).map (b, ·)

/-- An outcome of the search is one condition on each bin: the earlier bins report nothing, and this one reports what it
does. So the number of bins does not enter the degree. -/
theorem isVariety_firstReport {bins : List β} (distinct : bins.Nodup) {report : BitString n → β → Option γ}
    (low : ∀ b v, IsVariety d (report · b = v)) (v : Option (β × γ)) :
    IsVariety d fun x => firstReport bins (report x) = v := by
  induction bins with
  | nil => exact (IsVariety.eq (.const 0) (if v.isNone then 0 else 1)).congr fun x => by cases v <;> simp [firstReport]
  | cons b bins ih =>
    obtain ⟨new, distinct⟩ := List.nodup_cons.1 distinct
    by_cases here : ∃ c, some (b, c) = v
    · obtain ⟨c, rfl⟩ := here
      refine (low b (some c)).congr fun x => ?_
      have later : firstReport bins (report x) ≠ some (b, c) := fun h => by
        obtain ⟨b', mem, eq⟩ := List.exists_of_findSome?_eq_some h
        obtain ⟨_, _, ⟨⟩⟩ := Option.map_eq_some_iff.1 eq
        exact new mem
      cases h : report x b <;> simp_all [firstReport]
    · refine ((low b none).and (ih distinct)).congr fun x => ?_
      cases h : report x b <;> simp_all [firstReport]

theorem map_snd_firstReport (bins : List β) (C : β → γ) (light : γ → Bool) :
    (firstReport bins fun b => Option.guard light (C b)).map Prod.snd = (bins.map C).find? light := by
  induction bins with
  | nil => rfl
  | cons b bins ih => cases h : light (C b) <;> simp [firstReport, Option.guard, h, ← ih]

end Search

/-! ## Tags -/

section Tags

open Classical

variable [Fintype Candidate] {t : ℕ}

/-- A set of at most `L` candidates whose tags add up to `v`, if there is one. -/
def decode (L : ℕ) (tag : Candidate → BitString t) (v : BitString t) : Option (Finset Candidate) :=
  if h : ∃ S : Finset Candidate, #S ≤ L ∧ ∑ z ∈ S, tag z = v then some h.choose else none

theorem card_light_le (L : ℕ) : #{S : Finset Candidate | #S ≤ L} ≤ (Fintype.card Candidate + 1) ^ L :=
  calc _ ≤ #((range (L + 1)).biUnion fun j => powersetCard j (univ : Finset Candidate)) :=
        card_le_card fun S h => by simpa [Nat.lt_succ_iff] using h
    _ ≤ _ := card_biUnion_le.trans (by simpa using Nat.sum_choose_le_add_one_pow (Fintype.card Candidate) L)

/-- Different sets rarely have the same sum of tags. -/
theorem pr_collision {S S' : Finset Candidate} (ne : S ≠ S') :
    ((unif (Candidate → BitString t)).pr fun tag => ∑ z ∈ S, tag z = ∑ z ∈ S', tag z) = 2⁻¹ ^ t := by
  let difference : (Candidate → BitString t) →+ BitString t :=
    .mk' (fun tag => ∑ z ∈ S, tag z - ∑ z ∈ S', tag z) fun _ _ => by simp only [Pi.add_apply, sum_add_distrib]; abel
  have onto : Function.Surjective difference := fun v => by
    obtain ⟨z, differ⟩ := not_forall.1 (mt Finset.ext ne)
    by_cases h : z ∈ S
    exacts [⟨Pi.single z v, by simp_all [difference]⟩, ⟨Pi.single z (-v), by simp_all [difference]⟩]
  simpa [difference, sub_eq_zero] using pr_eq_of_unif (law_of_surjective difference onto) 0

/-- The sum of its tags almost always tells whether a set is light, and if so, which set it is. -/
theorem pr_decode_ne (S : Finset Candidate) :
    ((unif (Candidate → BitString t)).pr fun tag => decode L tag (∑ z ∈ S, tag z) ≠ Option.guard (#· ≤ L) S) ≤
      (Fintype.card Candidate + 1) ^ L * 2⁻¹ ^ t :=
  calc _ ≤ (unif (Candidate → BitString t)).pr fun tag =>
          ∃ S' ∈ ({S' | #S' ≤ L} : Finset (Finset Candidate)).erase S, ∑ z ∈ S', tag z = ∑ z ∈ S, tag z := by
        refine Law.pr_mono _ fun tag => not_imp_comm.1 fun unique => ?_
        unfold decode
        split_ifs with h
        · obtain ⟨light, same⟩ := h.choose_spec
          have eq : h.choose = S := by_contra fun ne => unique ⟨_, by simpa using ⟨ne, light⟩, same⟩
          rw [eq] at light ⊢
          exact (ite_eq_left (decide_eq_true light)).symm
        · exact (ite_eq_right fun light => h ⟨S, of_decide_eq_true light, rfl⟩).symm
    _ ≤ _ := Law.pr_exists_mem_le_card_mul _ _ fun S' h => (pr_collision (ne_of_mem_erase h)).le
    _ ≤ _ := by
        gcongr
        exact_mod_cast card_erase_le.trans (card_light_le L)

end Tags

/-- Suppose that membership in each bin has degree at most `d`. With tags of `t` bits, a choice of degree `t d` almost
always gives the winner. Here `K` bounds the number of pairs of a bin and a light set. -/
theorem firstLight_lowDegree [Fintype Candidate] [DecidableEq Candidate] {C : BitString n → Bin → Finset Candidate}
    (low : ∀ β z, HasDegreeLE (fun x => if z ∈ C x β then 1 else 0) d) (X : Law (BitString n)) (t : ℕ) {K : ℕ}
    (pairs : Fintype.card Bin * (Fintype.card Candidate + 1) ^ L < K) :
    ∃ (Part : Type) (part : BitString n → Part) (members : Part → Finset Candidate), LowDegreeChoice (t * d) K part ∧
      (X.pr fun x => firstLight L (C x) ≠ members (part x)) ≤ K * 2⁻¹ ^ t := by
  -- Fix tags that rarely mislead.
  let Misleads (tag : Candidate → BitString t) (x : BitString n) : Prop :=
    ∃ β, decode L tag (∑ z ∈ C x β, tag z) ≠ Option.guard (#· ≤ L) (C x β)
  obtain ⟨tag, rarely⟩ : ∃ tag, X.pr (Misleads tag) ≤ K * 2⁻¹ ^ t := by
    refine ((unif _).exists_le_ex fun tag => X.pr (Misleads tag)).imp fun tag h => h.trans ?_
    refine (Law.ex_comm _ X _).trans_le (X.ex_le_const fun x => ?_)
    refine (Law.pr_exists_le_card_mul_const _ fun β => pr_decode_ne (C x β)).trans ?_
    rw [← mul_assoc]
    gcongr
    exact_mod_cast pairs.le
  have sums (β) : MapDegreeLE (fun x => ∑ z ∈ C x β, tag z) d := fun i =>
    (HasDegreeLEIn.sum (I := univ) fun z _ => (low β z).mul_const (tag z i)).congr fun x => by simp
  -- Play the game with the sums of the tags in place of the bins.
  refine ⟨_, fun x => firstReport (allOf Bin) fun β => decode L tag (∑ z ∈ C x β, tag z),
    fun outcome => (outcome.map Prod.snd).getD ∅, ⟨?few, isVariety_firstReport Complexity.nodup_allOf fun β v => ?low⟩,
    (X.pr_mono fun x => not_imp_comm.1 fun faithful => ?correct).trans rarely⟩
  case few =>
    classical
    refine ⟨insert none ((univ ×ˢ ({S | #S ≤ L} : Finset (Finset Candidate))).image some), ?_, fun x => ?_⟩
    · refine (card_insert_le _ _).trans (lt_of_le_of_lt (card_image_le.trans ?_) pairs)
      rw [card_product]
      exact Nat.mul_le_mul_left _ (card_light_le L)
    · cases found : firstReport (allOf Bin) fun β => decode L tag (∑ z ∈ C x β, tag z) with
      | none => exact mem_insert_self _ _
      | some pair =>
        obtain ⟨β, -, eq⟩ := List.exists_of_findSome?_eq_some found
        obtain ⟨S, decoded, rfl⟩ := Option.map_eq_some_iff.1 eq
        obtain ⟨h, ⟨⟩⟩ := Option.dite_none_right_eq_some.1 decoded
        simpa using h.choose_spec.1
  case low =>
    have test := (sums β).select (d' := 0) fun sum => .const (if decode L tag sum = v then 0 else 1)
    exact (IsVariety.eq (test.mono (by simp)) 0).congr fun x => by simp
  case correct =>
    simp only [Misleads, not_exists, not_not] at faithful
    simp only [faithful, map_snd_firstReport, firstLight]

end AffineExtractors.Election
