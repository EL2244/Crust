import QuantumIdealCipher.Oracles.Families

/-! # From functions of the oracle to functions of a database

An amplitude of an algorithm is a function `f` of its oracle. To a database `I` we assign the alternating sum, over the
subsets `J` of `I`, of the mean of `f` given that the oracle contains `J`. For a random function these numbers are
exactly the amplitudes of Zhandry's compressed oracle, up to a factor that depends on the size of `I`. For permutations
they nearly are, because of the identity `sum_embed_insert`. This map takes the place of the isometry of Lemma 9.4. -/

noncomputable section
namespace QuantumIdealCipher.Compressed
open Finset
open scoped BigOperators

/-! ## Alternating sums over subsets -/

section Delta
variable {E ι : Type} {g g' : Finset E → ℂ} {I : Finset E}

/-- The Möbius transform: the part of `g I` that no proper subset of `I` accounts for. -/
def delta (g : Finset E → ℂ) (I : Finset E) : ℂ := ∑ J ∈ I.powerset, (-1) ^ (I.card + J.card) * g J

theorem delta_empty : delta g ∅ = g ∅ := by simp [delta]

theorem delta_congr (h : ∀ J ⊆ I, g J = g' J) : delta g I = delta g' I :=
  sum_congr rfl fun J hJ => by rw [h J (mem_powerset.1 hJ)]

theorem delta_eq_zero (h : ∀ J ⊆ I, g J = 0) : delta g I = 0 :=
  sum_eq_zero fun J hJ => by rw [h J (mem_powerset.1 hJ), mul_zero]

theorem delta_neg : delta (fun J => -g J) I = -delta g I := by simp [delta]

theorem sum_delta (t : Finset ι) (g : ι → Finset E → ℂ) :
    ∑ i ∈ t, delta (g i) I = delta (fun J => ∑ i ∈ t, g i J) I := by
  simp only [delta, mul_sum]
  exact sum_comm

theorem delta_insert [DecidableEq E] {e : E} (he : e ∉ I) :
    delta g (insert e I) = delta (fun J => g (insert e J) - g J) I := by
  rw [delta, sum_powerset_insert he, ← sum_add_distrib]
  refine sum_congr rfl fun J hJ => ?_
  rw [card_insert_of_notMem he, card_insert_of_notMem fun h => he (mem_powerset.1 hJ h)]
  ring

end Delta

open Classical
variable {σ : Shape} {V : Type} [Fintype V]

scoped instance : Fintype (Oracle σ V) := Fintype.ofFinite _
scoped instance : Fintype (Entry σ V) := Fintype.ofFinite _

/-! ## Conditioning on a database -/

/-- The oracles that contain `I`. -/
def containing (I : Finset (Entry σ V)) : Finset (Oracle σ V) := univ.filter fun O => ∀ e ∈ I, e ∈ O.entries

/-- Some oracle contains `I`. -/
def IsDatabase (I : Finset (Entry σ V)) : Prop := (containing I).Nonempty

/-- `J` has no entry at `z`. -/
def Unmatched (z : Point σ V) (J : Finset (Entry σ V)) : Prop := ∀ e ∈ J, ¬ e.Matches z

/-- `J` leaves it possible that the answer at `z` is `a`. -/
def Available (z : Point σ V) (J : Finset (Entry σ V)) (a : σ.Block V) : Prop := ∀ e ∈ J, ¬ e.Excludes z a

/-- The mean of `f` over the oracles that contain `I`. -/
def meanGiven (f : Oracle σ V → ℂ) (I : Finset (Entry σ V)) : ℂ := 𝔼 O ∈ containing I, f O

/-- The function of a database that stands for the function `f` of the oracle. -/
def embed (f : Oracle σ V → ℂ) (I : Finset (Entry σ V)) : ℂ := if IsDatabase I then delta (meanGiven f) I else 0

variable {z : Point σ V} {I J : Finset (Entry σ V)} {a a' : σ.Block V} {O : Oracle σ V} (f : Oracle σ V → ℂ)

theorem mem_containing : O ∈ containing I ↔ ∀ e ∈ I, e ∈ O.entries := by simp [containing]

theorem mem_containing_insert : O ∈ containing (insert (z.entry a) J) ↔ O ∈ containing J ∧ O.answer z = a := by
  simp [mem_containing, Oracle.entry_mem_iff, and_comm]

theorem containing_empty : containing (∅ : Finset (Entry σ V)) = univ := by simp [containing]

theorem isDatabase_empty : IsDatabase (∅ : Finset (Entry σ V)) := ⟨default, by simp [containing]⟩

theorem IsDatabase.mono (h : IsDatabase I) (sub : J ⊆ I) : IsDatabase J :=
  h.imp fun _ hO => mem_containing.2 fun e he => mem_containing.1 hO e (sub he)

theorem IsDatabase.exists_answer (h : IsDatabase J) (z : Point σ V) : ∃ a, IsDatabase (insert (z.entry a) J) :=
  h.elim fun O hO => ⟨O.answer z, O, mem_containing_insert.2 ⟨hO, rfl⟩⟩

omit [Fintype V] in
theorem Unmatched.mono (h : Unmatched z I) (sub : J ⊆ I) : Unmatched z J := fun e he => h e (sub he)

omit [Fintype V] in
theorem Unmatched.notMem (h : Unmatched z J) (a : σ.Block V) : z.entry a ∉ J := fun he => h _ he (z.entry_matches a)

omit [Fintype V] in
theorem not_available : ¬ Available z J a ↔ ∃ e ∈ J, e.Excludes z a := by simp [Available]

/-- In a database, at most one entry excludes a given answer. -/
theorem IsDatabase.eq_of_excludes (h : IsDatabase J) {e e' : Entry σ V} (he : e ∈ J) (he' : e' ∈ J)
    (ex : e.Excludes z a) (ex' : e'.Excludes z a) : e = e' := by
  obtain ⟨O, hO⟩ := h
  exact Oracle.eq_of_same_point (mem_containing.1 hO e he) (mem_containing.1 hO e' he') (ex.trans ex'.symm)

theorem IsDatabase.available (h : IsDatabase (insert (z.entry a) J)) (hJ : Unmatched z J) : Available z J a :=
  fun _ he ex => hJ.notMem a (h.eq_of_excludes (mem_insert_of_mem he) (mem_insert_self _ _) ex rfl ▸ he)

/-- Given `J`, all available answers at `z` are equally likely. -/
theorem card_containing_eq (hJ : Unmatched z J) (ha : Available z J a) (ha' : Available z J a') :
    (containing (insert (z.entry a) J)).card = (containing (insert (z.entry a') J)).card := by
  have le {a a'} (ha : Available z J a) (ha' : Available z J a') :
      (containing (insert (z.entry a) J)).card ≤ (containing (insert (z.entry a') J)).card := by
    obtain ⟨ρ, injective, reprograms⟩ := Oracle.exists_reprogramming z a a'
    refine card_le_card_of_injOn ρ (fun O hO => ?_) injective.injOn
    obtain ⟨contains, answer⟩ := mem_containing_insert.1 hO
    obtain ⟨changes, keeps⟩ := reprograms O
    refine mem_containing_insert.2 ⟨mem_containing.2 fun e he => ?_, changes answer⟩
    exact keeps e (mem_containing.1 contains e he) (hJ e he) (ha e he) (ha' e he)
  exact (le ha ha').antisymm (le ha' ha)

theorem IsDatabase.insert_iff (h : IsDatabase J) (hJ : Unmatched z J) :
    IsDatabase (insert (z.entry a) J) ↔ Available z J a := by
  refine ⟨fun h => h.available hJ, fun ha => ?_⟩
  obtain ⟨a₀, possible⟩ := h.exists_answer z
  rwa [IsDatabase, ← card_pos, card_containing_eq hJ ha (possible.available hJ), card_pos]

/-- How far the mean of `f` given `J` moves if the answer at `z` turns out to be `a`. -/
def gain (z : Point σ V) (a : σ.Block V) (J : Finset (Entry σ V)) : ℂ :=
  if Available z J a then meanGiven f (insert (z.entry a) J) - meanGiven f J else 0

/-- The mean given `J` is the average of the means given `J` and an available answer. -/
theorem sum_gain (h : IsDatabase J) (hJ : Unmatched z J) : ∑ a, gain f z a J = 0 := by
  obtain ⟨a₀, possible⟩ := h.exists_answer z
  have term (a : σ.Block V) : gain f z a J =
      (∑ O ∈ (containing J).filter (·.answer z = a), (f O - meanGiven f J)) /
        (containing (insert (z.entry a₀) J)).card := by
    have fiber : (containing J).filter (·.answer z = a) = containing (insert (z.entry a) J) := by
      ext
      simp [mem_containing_insert]
    rw [fiber, gain]
    split_ifs with ha
    · rw [card_containing_eq hJ (possible.available hJ) ha, ← expect_eq_sum_div_card, expect_sub_distrib,
        expect_const ((h.insert_iff hJ).2 ha)]
      rfl
    · simp [not_nonempty_iff_eq_empty.1 (mt (h.insert_iff hJ).1 ha)]
  simp only [term]
  rw [← sum_div, sum_fiberwise, sum_sub_distrib, sum_const, meanGiven, card_smul_expect, sub_self, zero_div]

/-! ## The embedding -/

/-- At the empty database, the embedding is the mean over all oracles. -/
theorem embed_empty : embed f ∅ = 𝔼 O, f O := by
  rw [embed, ite_eq_left isDatabase_empty, delta_empty, meanGiven, containing_empty]

/-- Before the first query, the database is empty. -/
theorem embed_const (c : ℂ) : embed (fun _ : Oracle σ V => c) I = if I = ∅ then c else 0 := by
  have mean {J : Finset (Entry σ V)} (h : IsDatabase J) : meanGiven (fun _ => c) J = c := expect_const h c
  induction I using Finset.induction_on with
  | empty => rw [embed, ite_eq_left isDatabase_empty, delta_empty, mean isDatabase_empty, ite_eq_left rfl]
  | insert e J he _ =>
    rw [ite_eq_right (insert_ne_empty e J), embed, ite_eq_right_iff, delta_insert he]
    refine fun h => delta_eq_zero fun J' sub => ?_
    rw [mean (h.mono (insert_subset_insert e sub)), mean (h.mono (sub.trans (subset_insert e J))), sub_self]

/-- The embedding is linear. -/
theorem embed_sum {ι : Type} [Fintype ι] (c : ι → ℂ) (f : ι → Oracle σ V → ℂ) :
    embed (fun O => ∑ i, c i * f i O) I = ∑ i, c i * embed (f i) I := by
  unfold embed
  split_ifs
  · simp only [delta, meanGiven, expect_sum_comm, ← mul_expect, mul_sum, mul_left_comm (c _)]
    exact sum_comm
  · simp

theorem embed_insert (h : IsDatabase J) (hJ : Unmatched z J) (ha : Available z J a) :
    embed f (insert (z.entry a) J) = delta (gain f z a) J := by
  rw [embed, ite_eq_left ((h.insert_iff hJ).2 ha), delta_insert (hJ.notMem a)]
  exact delta_congr fun _ sub => (ite_eq_left fun e he => ha e (sub he)).symm

/-- If an entry of `J` excludes the answer, the same alternating sum is minus the amplitude of the database in which the
new entry replaces that one. -/
theorem delta_gain_of_excludes (h : IsDatabase J) (hJ : Unmatched z J) {e : Entry σ V} (he : e ∈ J)
    (ex : e.Excludes z a) : delta (gain f z a) J = -embed f (insert (z.entry a) (J.erase e)) := by
  have available : Available z (J.erase e) a :=
    fun e' he' ex' => ne_of_mem_erase he' (h.eq_of_excludes (mem_of_mem_erase he') he ex' ex)
  have blocked (J') : gain f z a (insert e J') = 0 := ite_eq_right fun h => h e (mem_insert_self e J') ex
  rw [embed_insert f (h.mono (erase_subset e J)) (hJ.mono (erase_subset e J)) available, ← delta_neg]
  conv_lhs => rw [← insert_erase he, delta_insert (notMem_erase e J)]
  simp only [blocked, zero_sub]

/-- **The answer at `z` is almost never in the uniform superposition.** The sum over all answers has only one term for
each entry that excludes an answer. For functions it is zero. -/
theorem sum_embed_insert (h : IsDatabase J) (hJ : Unmatched z J) :
    ∑ a, embed f (insert (z.entry a) J) =
      ∑ a, ∑ e ∈ J, if e.Excludes z a then embed f (insert (z.entry a) (J.erase e)) else 0 := by
  have total : ∑ a, delta (gain f z a) J = 0 := by
    rw [sum_delta]
    exact delta_eq_zero fun J' sub => sum_gain f (h.mono sub) (hJ.mono sub)
  rw [← sub_eq_zero, ← sum_sub_distrib]
  refine (sum_congr rfl fun a _ => ?_).trans total
  by_cases ha : Available z J a
  · rw [embed_insert f h hJ ha, sum_eq_zero fun e he => ite_eq_right (ha e he), sub_zero]
  · obtain ⟨e, he, ex⟩ := not_available.1 ha
    rw [sum_eq_single_of_mem e he fun e' he' ne => ite_eq_right fun ex' => ne (h.eq_of_excludes he' he ex' ex), ite_eq_left ex,
      delta_gain_of_excludes f h hJ he ex, embed, ite_eq_right (mt (h.insert_iff hJ).1 ha), zero_sub]

end QuantumIdealCipher.Compressed
