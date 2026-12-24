import PerfectCorrectness.Oracle.Base
import PerfectCorrectness.Oracle.Certificates

/-!
# Spoiling the candidates one at a time (Lemma 10.5)

Stage `j` considers a candidate commitment that runs in time `T = 2 ^ m_j`. If the values above the `j`-th gap can be chosen
so that one message has two openings, then `2 T` changes make it so. If they cannot, then any two imaginable runs with the
same message and different bits disagree about the oracle, and an attacker finds the bit with `poly(T)` queries.
-/

noncomputable section
namespace PerfectCorrectness.Separation
open Complexity Cryptography Function

/-- A candidate commitment at one security parameter. With `T` queries, it turns its coins into a message and a hidden
bit. -/
structure Candidate (T : ℕ) : Type 1 where
  Coins : Type
  length : ℕ
  run : Coins → Oracle → Str length × F2
  length_le : length ≤ T
  few : ∀ r, HasQueries (run r) T

/-- The message determines the bit. -/
def Candidate.Binds {T : ℕ} (C : Candidate T) (O : Oracle) : Prop :=
  FactorsThrough (fun r => (C.run r O).2) fun r => (C.run r O).1

/-- If the candidate binds, then an oracle circuit of size `S` reads the bit from every message. -/
def Candidate.IsSpoiled {T : ℕ} (C : Candidate T) (O : Oracle) (S : ℕ) : Prop :=
  C.Binds (cut T O) → ∃ D, HasCircWith O.gates D S ∧ ∀ r, D (C.run r (cut T O)).1 = (C.run r (cut T O)).2

namespace Gaps
variable (G : Gaps) (j : ℕ)

/-! ## One stage -/

/-- The strings that stage `j` may change: those above the gap and within the candidate's reach, except for the marks. -/
def Free (w : List Bool) : Prop := G.stop j < level w ∧ w.length ≤ 2 ^ G.start j ∧ w.length % 96 ≠ 1

/-- What the candidate would see if the values below the gap were those of `low`, and the free values those of `free`. -/
def imagine (low free : Oracle) : Oracle := cut (2 ^ G.start j) fun w =>
  if level w ≤ G.start j then low w else if level w ≤ G.stop j then false else if w.length % 96 = 1 then true else free w

/-- The stage has done what it can: if the candidate still binds, then it binds for every choice of the free values. -/
def Settled (C : Candidate (2 ^ G.start j)) (O : Oracle) : Prop :=
  C.Binds (G.imagine j O O) → ∀ free, C.Binds (G.imagine j O free)

variable {G j}

theorem Free.active {w : List Bool} (h : G.Free j w) : G.Active (level w) :=
  G.active_of_between h.1 ((Nat.div_le_self ..).trans (h.2.1.trans (G.lt_hintLevel j).le))

theorem Free.start_lt {w : List Bool} (h : G.Free j w) : G.start j < w.length :=
  (G.start_le_stop j).trans_lt (h.1.trans_le (Nat.div_le_self ..))

theorem imagine_congr {low low' free free' : Oracle} (h : ∀ w, w.length ≤ 2 ^ G.start j → low' w = low w)
    (h' : ∀ w, w.length ≤ 2 ^ G.start j → free' w = free w) : G.imagine j low' free' = G.imagine j low free :=
  funext fun w => ite_congr rfl (fun short => by simp only [h w short, h' w short]) fun _ => rfl

variable (C : Candidate (2 ^ G.start j))

/-- Two runs that collide are made real by changing the values that they ask for. -/
theorem exists_settled (O : Oracle) : ∃ (O' : Oracle) (Δ : Finset (List Bool)),
    Δ.card ≤ 2 * 2 ^ G.start j ∧ (∀ w, O' w ≠ O w → w ∈ Δ ∧ G.Free j w) ∧ G.Settled j C O' := by
  classical
  by_cases always : ∀ free, C.Binds (G.imagine j O free)
  · exact ⟨O, ∅, by simp, by simp, fun _ => always⟩
  simp only [Candidate.Binds, FactorsThrough, not_forall] at always
  obtain ⟨free, r, r', same, differ⟩ := always
  obtain ⟨S, small, shows⟩ := certified_of_hasQueries (C.few r) _ (G.imagine j O free) rfl
  obtain ⟨S', small', shows'⟩ := certified_of_hasQueries (C.few r') _ (G.imagine j O free) rfl
  let O' : Oracle := fun w => if w ∈ S ∪ S' ∧ G.Free j w then free w else O w
  have real (w) (asked : w ∈ S ∪ S') : G.imagine j O' O' w = G.imagine j O free w := by
    have := G.start_le_stop j
    simp only [imagine, cut, O', Free, asked, true_and]
    split_ifs <;> first | rfl | omega
  refine ⟨O', S ∪ S', (Finset.card_union_le ..).trans (by omega),
    fun w ne => by_contra fun h => ne (ite_eq_right h), fun binds => ?_⟩
  have collide := @binds r r'
  simp only [shows _ fun w h => real w (Finset.mem_union_left _ h),
    shows' _ fun w h => real w (Finset.mem_union_right _ h)] at collide
  exact (differ (collide same)).elim

/-- The attacker reads everything below the gap, and then checks imagined runs against the oracle. -/
theorem exists_attack : ∃ attack : Str C.length → Oracle → F2, (∀ y, HasQueries (attack y) (budget (G.start j))) ∧
    ∀ O, (∀ free, C.Binds (G.imagine j O free)) →
      ∀ r, attack (C.run r (G.imagine j O O)).1 O = (C.run r (G.imagine j O O)).2 := by
  let lowPart (O : Oracle) : Oracle := cut (96 * (G.start j + 1)) O
  have read : HasQueries lowPart (3 ^ (96 * (G.start j + 1))) := by
    have := Fintype.ofFinite (Short Bool (96 * (G.start j + 1)))
    exact ((HasQueries.pi fun w : Short Bool (96 * (G.start j + 1)) => .query w.1).map
      fun table w => if h : List.length w ≤ _ then table ⟨w, h⟩ else false).mono
      (by simpa using Short.card_le (α := Bool) (n := 96 * (G.start j + 1)))
  have enough (O : Oracle) : G.imagine j (lowPart O) = G.imagine j O := by
    funext free w
    exact ite_congr rfl
      (fun _ => ite_congr rfl (fun low => ite_eq_left (by unfold level at low; omega)) fun _ => rfl) fun _ => rfl
  have search (y : Str C.length) (low : Oracle) : ∃ f : Oracle → F2, HasQueries f (2 ^ G.start j * 2 ^ G.start j) ∧
      ((∀ free, C.Binds (G.imagine j low free)) → ∀ O r x, C.run r (G.imagine j low O) = (y, x) → f O = x) := by
    by_cases always : ∀ free, C.Binds (G.imagine j low free)
    swap
    · exact ⟨fun _ => 0, .const _, fun h => (always h).elim⟩
    have once (w) : HasQueries (G.imagine j low · w) 1 := (HasQueries.query w).map fun b => G.imagine j low (fun _ => b) w
    have certified (x : F2) : Certified (2 ^ G.start j) fun O => ∃ r, C.run r (G.imagine j low O) = (y, x) :=
      .exists fun r => certified_of_hasQueries (((C.few r).comp once).mono (by simp)) _
    obtain ⟨f, few, right⟩ := (certified 0).exists_separator (certified 1)
      (fun O ⟨r, h⟩ ⟨r', h'⟩ => by simpa [h, h'] using @always O r r') (0 : F2) 1
    refine ⟨f, few, fun _ O r x h => ?_⟩
    obtain rfl | rfl := F2.eq_zero_or_one x
    exacts [(right O).1 ⟨r, h⟩, (right O).2 ⟨r, h⟩]
  choose f few right using search
  refine ⟨fun y O => f y (lowPart O) O, fun y => (read.bind (few y)).mono ?_,
    fun O always r => right _ _ (by rwa [enough]) O r _ (by rw [enough])⟩
  have pos := G.start_pos j
  calc _ ≤ 2 ^ (384 * G.start j) + 2 ^ (384 * G.start j) := Nat.add_le_add
        ((Nat.pow_le_pow_left (by decide : 3 ≤ 2 ^ 2) _).trans
          (by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega)))
        (by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega))
    _ ≤ budget (G.start j) := by rw [← mul_two, ← pow_succ]; exact Nat.pow_le_pow_right two_pos (by omega)

/-- With its hint, the attack is a circuit of size `poly(T)`. -/
theorem exists_spoiling_hint : ∃ hint, ∀ O, HasHint O (96 * hintLevel (G.start j)) hint →
    G.imagine j O O = cut (2 ^ G.start j) O → G.Settled j C O → C.IsSpoiled O ((96 * hintLevel (G.start j)) ^ 3) := by
  obtain ⟨attack, few, right⟩ := exists_attack C
  have reach := two_pow_le_budget (G.start j)
  have pos : 1 ≤ budget (G.start j) := Nat.one_le_two_pow
  obtain ⟨hint, easy⟩ := exists_hint_of_hasQueries (H := 96 * hintLevel (G.start j)) few
    (by simpa [len_fun, len_F2] using C.length_le.trans reach) (by unfold hintLevel; nlinarith)
  refine ⟨hint, fun O has shape settled binds => ⟨_, easy O has, ?_⟩⟩
  have same (w : List Bool) (short : w.length ≤ 2 ^ G.start j) : cut (budget (G.start j)) O w = O w :=
    ite_eq_left (short.trans reach)
  simpa only [imagine_congr same same, shape] using right (cut (budget (G.start j)) O) fun free =>
    imagine_congr same (fun _ _ => rfl) ▸ settled (shape ▸ binds) free

/-! ## All the stages -/

variable (G) in
/-- `O` arises from `B` by changing at most `2 T` free strings at each stage. -/
def Reprogrammed (B O : Oracle) : Prop := ∃ Δ : ℕ → Finset (List Bool),
  (∀ j, (Δ j).card ≤ 2 * 2 ^ G.start j) ∧ ∀ w, O w ≠ B w → ∃ j, w ∈ Δ j ∧ G.Free j w

/-- A later stage changes nothing that an earlier candidate can see. -/
theorem exists_all_settled (C : ∀ j, Candidate (2 ^ G.start j)) (B : Oracle) :
    ∃ O, G.Reprogrammed B O ∧ ∀ j, G.Settled j (C j) O := by
  choose next Δ few changed settled using fun j => exists_settled (C j)
  obtain ⟨stage, rfl, step⟩ : ∃ stage : ℕ → Oracle, stage 0 = B ∧ ∀ j, stage (j + 1) = next j (stage j) :=
    ⟨Nat.rec B next, rfl, fun _ => rfl⟩
  have culprit {i k : ℕ} (le : i ≤ k) {w} (ne : stage k w ≠ stage i w) : ∃ j ≥ i, w ∈ Δ j (stage j) ∧ G.Free j w := by
    induction k, le using Nat.le_induction with
    | base => exact (ne rfl).elim
    | succ k le ih =>
      by_cases h : stage (k + 1) w = stage k w
      exacts [ih (h ▸ ne), ⟨k, le, changed k _ w (step k ▸ h)⟩]
  have stable {i k : ℕ} (le : i ≤ k) {w : List Bool} (short : w.length ≤ G.start i) : stage k w = stage i w := by
    by_contra ne
    obtain ⟨j, later, -, free⟩ := culprit le ne
    exact free.start_lt.not_ge (short.trans (G.strictMono_start.monotone later))
  refine ⟨fun w => stage w.length w, ⟨fun j => Δ j (stage j), fun j => few j _, fun w ne =>
    (culprit (Nat.zero_le _) ne).imp fun _ h => h.2⟩, fun j binds free => ?_⟩
  have final (w : List Bool) (short : w.length ≤ 2 ^ G.start j) : stage w.length w = next j (stage j) w :=
    step j ▸ (stable (le_max_left ..) (G.le_start _)).symm.trans
      (stable (le_max_right ..) (short.trans (G.two_pow_lt_start j.lt_succ_self).le))
  rw [imagine_congr final final] at binds
  rw [imagine_congr final fun _ _ => rfl]
  exact settled j _ binds free

/-- The changes leave the gaps empty and the marks in place. -/
theorem Reprogrammed.imagine_self {B O : Oracle} (h : G.Reprogrammed B O) (base : IsBase G B) (j : ℕ) :
    G.imagine j O O = cut (2 ^ G.start j) O := by
  obtain ⟨_, -, changed⟩ := h
  refine funext fun w => ite_congr rfl (fun short => ?_) fun _ => rfl
  split_ifs with low gap mark
  · rfl
  · have removed : ¬G.Active (level w) := fun active => (active j (not_le.1 low)).not_ge gap
    rw [← base.silent w removed]
    exact .symm (by_contra fun ne => let ⟨_, _, free⟩ := changed w ne; removed free.active)
  · rw [← base.marked w (G.active_of_between (not_le.1 gap)
      ((Nat.div_le_self ..).trans (short.trans (G.lt_hintLevel j).le))) mark]
    exact .symm (by_contra fun ne => let ⟨_, _, free⟩ := changed w ne; free.2.2 mark)
  · rfl

variable (G) in
/-- **Lemma 10.5.** A few changes to a good base oracle spoil one candidate above each gap. -/
theorem exists_spoiling_oracle (C : ∀ j, Candidate (2 ^ G.start j)) :
    ∃ B O, IsBase G B ∧ G.Reprogrammed B O ∧ ∀ j, (C j).IsSpoiled O ((96 * hintLevel (G.start j)) ^ 3) := by
  choose hints spoils using fun j => exists_spoiling_hint (C j)
  obtain ⟨B, base, has⟩ := exists_base G hints
  obtain ⟨O, reprogrammed, settled⟩ := exists_all_settled C B
  refine ⟨B, O, base, reprogrammed, fun j => spoils j O (fun w length => ?_) (reprogrammed.imagine_self base j) (settled j)⟩
  -- The hint lies above the changes of its own stage and below those of the next.
  refine Eq.trans (by_contra fun ne => ?_) (has j w length)
  obtain ⟨_, -, changed⟩ := reprogrammed
  obtain ⟨i, -, above, below, -⟩ := changed w ne
  have := G.lt_hintLevel j
  obtain le | lt := le_or_gt i j
  · have := Nat.pow_le_pow_right two_pos (G.strictMono_start.monotone le)
    omega
  · have := (G.hintLevel_le lt).trans (G.start_le_stop i)
    unfold level at above
    omega

end Gaps
end PerfectCorrectness.Separation
