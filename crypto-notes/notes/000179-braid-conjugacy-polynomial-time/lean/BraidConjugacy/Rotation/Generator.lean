import BraidConjugacy.Rotation.Match
import BraidConjugacy.Outer.Spec

/-!
# A tuple of rotations has a single generator

If some braids and their commutators are periodic, then they commute, and in the group that they generate with the full
twist a braid is determined by its exponent sum. So this group is cyclic, and its generator is a root of the full twist.
We find a word for it by writing the greatest common divisor of the exponent sums as a combination of them.
-/

noncomputable section

namespace BraidConjugacy.Rotation

open FreeGroup hiding map_mul
open Finset Complexity

variable {n N : ℕ} {β γ : Braid}

/-- Some power of `β` is a power of the full twist. -/
structure IsPeriodic (n : ℕ) (β : Braid) : Prop where
  mem : β ∈ Br 0 n
  pow : ∃ q : ℕ, 0 < q ∧ ∃ p : ℤ, β ^ q = fullTwist n ^ p

theorem exponentSum_fullTwist_pos (two : 2 ≤ n) : 0 < exponentSum (fullTwist n) := by
  rw [exponentSum_fullTwist]; exact mul_pos (by omega) (by omega)

/-- Braids preserve an order, so they have no torsion. -/
theorem IsPeriodic.eq_one (h : IsPeriodic n β) (two : 2 ≤ n) (sum : exponentSum β = 0) : β = 1 := by
  obtain ⟨q, pos, p, e⟩ := h.pow
  have := congrArg exponentSum e
  rw [exponentSum_pow, exponentSum_zpow, sum, mul_zero] at this
  obtain rfl : p = 0 := (mul_eq_zero.1 this.symm).resolve_right (exponentSum_fullTwist_pos two).ne'
  refine Braid.ext fun i => ((Function.Commute.id_right (f := (β • · : F → F))).iterate_pos_eq_iff_map_eq
    β.strictMono.monotone strictMono_id pos).1 ?_
  simp [smul_iterate, e]

theorem IsPeriodic.mul (hβ : IsPeriodic n β) (hγ : IsPeriodic n γ) (comm : Commute β γ) : IsPeriodic n (β * γ) := by
  obtain ⟨⟨q, pos, p, e⟩, q', pos', p', e'⟩ := And.intro hβ.pow hγ.pow
  refine ⟨mul_mem hβ.mem hγ.mem, q * q', Nat.mul_pos pos pos', p * q' + p' * q, ?_⟩
  rw [comm.mul_pow, pow_mul, pow_mul', e, e', zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]

/-- The members of the set and their commutators are periodic. -/
def AreRotations (n : ℕ) (S : Set Braid) : Prop := ∀ β ∈ S, IsPeriodic n β ∧ ∀ γ ∈ S, IsPeriodic n (β * γ * β⁻¹ * γ⁻¹)

theorem AreRotations.isPeriodic {S : Set Braid} (h : AreRotations n S) (two : 2 ≤ n)
    (mem : β ∈ Subgroup.closure (insert (fullTwist n) S)) : IsPeriodic n β := by
  have gens : ∀ γ ∈ insert (fullTwist n) S, ∀ β ∈ insert (fullTwist n) S, Commute γ β := by
    rintro γ (rfl | hγ) β (rfl | hβ)
    exacts [.refl _, (commute_fullTwist (h β hβ).1.mem).symm, commute_fullTwist (h γ hγ).1.mem,
      mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 (((h γ hγ).2 β hβ).eq_one two
        (by simp only [exponentSum_mul, exponentSum_inv]; omega)))]
  have := Subgroup.isMulCommutative_closure fun γ hγ β hβ _ => gens γ hγ β hβ
  induction mem using Subgroup.closure_induction with
  | mem β mem => exact mem.elim (· ▸ ⟨fullTwist_mem n, 1, Nat.one_pos, 1, by simp⟩) fun k => (h β k).1
  | one => exact ⟨one_mem _, 1, Nat.one_pos, 0, by simp⟩
  | mul _ _ hβ hγ a b => exact a.mul b (setLike_mul_comm hβ hγ)
  | inv _ _ a => exact let ⟨q, pos, p, e⟩ := a.pow; ⟨inv_mem a.mem, q, pos, -p, by rw [inv_pow, e, zpow_neg]⟩

/-! ## The greatest common divisor -/

/-- The greatest common divisor of `N` and the exponent sums in the first tuple. -/
def commonDivisor (N : ℕ) (l : List (Word × Word)) : ℕ := l.foldr (fun f => (writhe f.1).natAbs.gcd) N

theorem dvd_commonDivisor (N : ℕ) (l : List (Word × Word)) (d : ℕ) :
    d ∣ commonDivisor N l ↔ d ∣ N ∧ ∀ f ∈ l, d ∣ (writhe f.1).natAbs := by
  induction l with
  | nil => simp [commonDivisor]
  | cons f l ih => rw [List.forall_mem_cons, and_left_comm, ← ih]; exact Nat.dvd_gcd_iff

theorem commonDivisor_le (N : ℕ) (l : List (Word × Word)) :
    commonDivisor N l ≤ N + (l.map fun f => (writhe f.1).natAbs).sum := by
  obtain ⟨self, all⟩ := (dvd_commonDivisor N l _).1 dvd_rfl
  obtain zero | pos := (N + (l.map fun f => (writhe f.1).natAbs).sum).eq_zero_or_pos
  · rw [Nat.add_eq_zero_iff, List.sum_eq_zero_iff, List.forall_mem_map] at zero
    exact (Nat.eq_zero_of_zero_dvd ((dvd_commonDivisor N l 0).2 (by simpa only [zero_dvd_iff] using zero))).trans_le
      (Nat.zero_le _)
  · exact Nat.le_of_dvd pos (dvd_add self (List.dvd_sum (List.forall_mem_map.2 all)))

theorem exists_coefficient (pos : 0 < N) (f : Word × Word) (l : List (Word × Word)) {t : ℤ}
    (h : (commonDivisor N (f :: l) : ℤ) ∣ t) : ∃ c : ℕ, c < N ∧ (commonDivisor N l : ℤ) ∣ t - c * writhe f.1 := by
  obtain ⟨s, rfl⟩ : (((writhe f.1).natAbs.gcd (commonDivisor N l) : ℕ) : ℤ) ∣ t := h
  obtain ⟨x, y, bezout⟩ : ∃ x y : ℤ, ((writhe f.1).natAbs.gcd (commonDivisor N l) : ℕ) =
    writhe f.1 * x + commonDivisor N l * y := ⟨_, _, Int.gcd_eq_gcd_ab (writhe f.1) (commonDivisor N l)⟩
  obtain ⟨k, hk⟩ := Int.natCast_dvd_natCast.2 ((dvd_commonDivisor N l _).1 dvd_rfl).1
  have := Int.emod_lt_of_pos (x * s) (Int.natCast_pos.2 pos)
  refine ⟨(x * s % N).toNat, by omega, y * s + k * (x * s / N) * writhe f.1, ?_⟩
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.emod_def]
  linear_combination s * bezout + x * s / N * writhe f.1 * hk

/-- Take as many copies of the next pair as leave a remainder that the later pairs can make up. -/
def takeCopies (N d : ℕ) (s : List (Word × Word) × List (Word × Word)) : List (Word × Word) × List (Word × Word) :=
  match s.2 with
  | [] => s
  | f :: l => (s.1 ++ List.replicate (((List.range N).find? fun c : ℕ =>
      decide (commonDivisor N l ∣ (d - writhe (s.1.flatMap (·.1)) - c * writhe f.1).natAbs)).getD 0) f, l)

/-- A list of the given pairs whose exponent sums add up to the common divisor, modulo `N`. -/
def combination (N : ℕ) (l : List (Word × Word)) : List (Word × Word) :=
  ((takeCopies N (commonDivisor N l))^[l.length] ([], l)).1

theorem takeCopies_iterate (N d : ℕ) (l : List (Word × Word)) (i : ℕ) :
    ∀ s, s = (takeCopies N d)^[i] ([], l) → s.2 = l.drop i ∧
      (s.1 ++ s.2.flatMap (List.replicate N)).Sublist (l.flatMap (List.replicate N)) := by
  rintro _ rfl
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ← List.tail_drop, ← ih.1]
    generalize (takeCopies N d)^[i] ([], l) = s at ih
    obtain ⟨p, _ | ⟨f, r⟩⟩ := s
    · exact ⟨rfl, ih.2⟩
    refine ⟨rfl, .trans ?_ ih.2⟩
    simp only [takeCopies, List.flatMap_cons, List.append_assoc, List.append_sublist_append_left,
      List.append_sublist_append_right, List.replicate_sublist_replicate]
    cases found : (List.range N).find? _
    exacts [Nat.zero_le N, (List.mem_range.1 (List.mem_of_find?_eq_some found)).le]

theorem mem_of_mem_combination {l : List (Word × Word)} {f : Word × Word} (h : f ∈ combination N l) : f ∈ l := by
  obtain ⟨g, hg, e⟩ :=
    List.mem_flatMap.1 ((takeCopies_iterate N _ l l.length _ rfl).2.subset (List.mem_append_left _ h))
  exact List.eq_of_mem_replicate e ▸ hg

theorem dvd_combination (pos : 0 < N) (l : List (Word × Word)) :
    (N : ℤ) ∣ commonDivisor N l - writhe ((combination N l).flatMap (·.1)) := by
  suffices ∀ (d : ℕ) (p : List (Word × Word)), (commonDivisor N l : ℤ) ∣ d - writhe (p.flatMap (·.1)) →
      (N : ℤ) ∣ d - writhe (((takeCopies N d)^[l.length] (p, l)).1.flatMap (·.1)) from this _ [] (by simp [writhe])
  induction l with
  | nil => exact fun _ _ h => h
  | cons f l ih =>
    refine fun d p h => ih d _ ?_
    obtain ⟨c, lt, hc⟩ := exists_coefficient pos f l h
    cases found : (List.range N).find? _ with
    | none => exact absurd (decide_eq_true (Int.natCast_dvd.1 hc)) (List.find?_eq_none.1 found c (List.mem_range.2 lt))
    | some c =>
      have := List.find?_some found
      have := Int.natCast_dvd.2 (of_decide_eq_true this)
      have copies : (List.replicate c f).flatMap (·.1) = powWord f.1 c := by simp [List.flatMap_def, powWord]
      simpa only [Option.getD_some, List.flatMap_append, copies, ← exponentSum_braid, braid_append, braid_powWord,
        exponentSum_mul, exponentSum_pow, sub_sub] using this

@[polytime] theorem polyTime_commonDivisor : PolyTime fun p : ℕ × List (Word × Word) => commonDivisor p.1 p.2 :=
  PTime.polyTime <| .listRecursion (σ := fun p : ℕ × List (Word × Word) => commonDivisor p.1) (l := (·.2))
    (fun _ f _ d => (writhe f.1).natAbs.gcd d) (fun _ _ _ => rfl)
    (.le (n := fun p => p.1 + (p.2.map fun f => (writhe f.1).natAbs).sum) (by polytime))
    (fun p s hs => (commonDivisor_le p.1 s).trans (Nat.add_le_add_left ((hs.sublist.map _).sum_le_sum (by simp)) _))
    (by polytime) (show PTime _ fun p : ℕ × List (Word × Word) => p.1 by polytime) (by polytime)

@[polytime] theorem polyTime_combination : PolyTime fun p : ℕ × List (Word × Word) => combination p.1 p.2 := by
  have step : PolyTime fun p : ℕ × ℕ × List (Word × Word) × List (Word × Word) => takeCopies p.1 p.2.1 p.2.2 := by
    unfold takeCopies; polytime
  refine PTime.polyTime <| PTime.fst <| .iterate_of_small
    (f := fun p : ℕ × List (Word × Word) => takeCopies p.1 (commonDivisor p.1 p.2))
    (by polytime) (by polytime) (by polytime)
    (PTime.size (f := fun p : ℕ × List (Word × Word) => (p.2.flatMap (List.replicate p.1), p.2)) (by polytime))
    fun p i _ => ?_
  obtain ⟨rest, taken⟩ := takeCopies_iterate p.1 (commonDivisor p.1 p.2) p.2 i _ rfl
  exact Nat.succ_le_succ (Nat.add_le_add (size_enc_le_of_sublist ((List.sublist_append_left _ _).trans taken))
    (size_enc_le_of_sublist (rest ▸ List.drop_sublist i p.2)))

/-! ## The conjugator -/

/-- The word `w` followed by `s` full twists. -/
def twisted (n : ℕ) (w : Word) (s : ℤ) : Word :=
  w ++ (powWord (fullTwistWord n) s.toNat ++ invRev (powWord (fullTwistWord n) (-s).toNat))

theorem braid_twisted (w : Word) (s : ℤ) : braid (twisted n w s) = braid w * fullTwist n ^ s := by
  simp only [twisted, braid_append, braid_invRev, braid_powWord, ← zpow_natCast, ← zpow_sub]
  congr 2; omega

/-- A conjugator between two tuples of rotations that permutes the pegs as the word `o` does. -/
def conjugateRotations (I : Problem) (o : Word) : Word :=
  let N := I.1 * (I.1 - 1)
  let l := combination N I.2
  let s := (commonDivisor N I.2 - writhe (l.flatMap (·.1))) / N
  matchRings I.1 ((I.1, N / commonDivisor N I.2, twisted I.1 (l.flatMap (·.1)) s), twisted I.1 (l.flatMap (·.2)) s, o)

@[polytime] theorem polyTime_conjugateRotations : PolyTime fun p : Problem × Word => conjugateRotations p.1 p.2 := by
  have : PolyTime fun p : ℕ × Word × ℤ => twisted p.1 p.2.1 p.2.2 := by unfold twisted; polytime
  unfold conjugateRotations; polytime

/-- **Proposition 18.3(b).** If two tuples of rotations are conjugate, then every bijection of the pegs that takes the
permutations of one tuple to those of the other is induced by a conjugator, which we can find. -/
theorem conjugateRotations_spec {I : Problem} {φ : Braid} {o : Word} (two : 2 ≤ I.1) (hφ : I.Conjugator φ)
    (rotations : AreRotations I.1 {β | ∃ f ∈ I.2, braid f.1 = β}) (ho : braid o ∈ Br 0 I.1)
    (semi : ∀ f ∈ I.2, SemiconjBy (perm (braid o)) (perm (braid f.1)) (perm (braid f.2))) :
    ∀ ψ, ψ = conjugateRotations I o → OnStrands 0 I.1 ψ ∧ I.Conjugator (braid ψ) ∧ perm (braid ψ) = perm (braid o) := by
  obtain ⟨n, fs⟩ := I
  intro ψ eq
  simp only [conjugateRotations] at eq two rotations ho semi ⊢
  have twist : exponentSum (fullTwist n) = (n * (n - 1) : ℕ) := by
    rw [exponentSum_fullTwist, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  generalize n * (n - 1) = N at eq twist
  have pos : 0 < N := by have := exponentSum_fullTwist_pos two; omega
  obtain ⟨⟨q, hq⟩, divides⟩ := (dvd_commonDivisor N fs _).1 dvd_rfl
  obtain ⟨s, hs⟩ := dvd_combination pos fs
  have sub (f : Word × Word) := mem_of_mem_combination (N := N) (l := fs) (f := f)
  generalize commonDivisor N fs = d, combination N fs = l at *
  have ⟨dpos, qpos⟩ : 0 < d ∧ 0 < q := ⟨Nat.pos_of_mul_pos_right (hq ▸ pos), Nat.pos_of_mul_pos_left (hq ▸ pos)⟩
  rw [hs, Int.mul_ediv_cancel_left _ (by omega), Nat.div_eq_of_eq_mul_right dpos hq] at eq
  -- The two words are built in the same way from the two tuples.
  have parallel {M : Type} [Group M] (ρ : Braid →* M) (x : M) (central : Commute x (ρ (fullTwist n)))
      (h : ∀ f ∈ fs, SemiconjBy x (ρ (braid f.1)) (ρ (braid f.2))) :
      SemiconjBy x (ρ (braid (twisted n (l.flatMap (·.1)) s))) (ρ (braid (twisted n (l.flatMap (·.2)) s))) := by
    simp only [braid_twisted, map_mul, map_zpow]
    refine .mul_right ?_ (central.zpow_right s)
    clear eq hs
    induction l with
    | nil => simp
    | cons f l ih => simpa using (h f (sub f (by simp))).mul_right (ih fun g hg => sub g (by simp [hg]))
  set C := Subgroup.closure (insert (fullTwist n) {β | ∃ f ∈ fs, braid f.1 = β})
  have twist_mem : fullTwist n ∈ C := Subgroup.subset_closure (.inl rfl)
  have member_mem (f : Word × Word) (hf : f ∈ fs) : braid f.1 ∈ C := Subgroup.subset_closure (.inr ⟨f, hf, rfl⟩)
  have mem : braid (twisted n (l.flatMap (·.1)) s) ∈ C := by
    rw [braid_twisted, List.flatMap_def, braid_flatten, List.map_map]
    exact C.mul_mem (list_prod_mem (List.forall_mem_map.2 fun f hf => member_mem f (sub f hf))) (zpow_mem twist_mem s)
  have sum : exponentSum (braid (twisted n (l.flatMap (·.1)) s)) = d := by
    rw [braid_twisted, exponentSum_mul, exponentSum_zpow, exponentSum_braid, twist]; linarith
  generalize twisted n (l.flatMap (·.1)) s = w, twisted n (l.flatMap (·.2)) s = w' at *
  have power {β : Braid} (h : β ∈ C) {k : ℤ} (e : exponentSum β = d * k) : braid w ^ k = β :=
    mul_inv_eq_one.1 <| (rotations.isPeriodic two (C.mul_mem (zpow_mem mem k) (C.inv_mem h))).eq_one two <| by
      rw [exponentSum_mul, exponentSum_zpow, exponentSum_inv, sum, e]; ring
  have conj : SemiconjBy φ (braid w) (braid w') := parallel (.id Braid) φ (commute_fullTwist hφ.mem) hφ.conj
  have root : IsRoot n q (braid w) :=
    ⟨(rotations.isPeriodic two mem).mem, qpos,
      by rw [← zpow_natCast, power twist_mem (by rw [twist, hq, Nat.cast_mul])]⟩
  have root' : IsRoot n q (braid w') := by simpa [conj.eq] using root.conj (inv_mem hφ.mem)
  obtain ⟨strands, conj', same⟩ := matchRings_spec root root' ho
    (parallel perm _ (by rw [perm_fullTwist]; exact .one_right _) semi) le_rfl ψ eq
  refine ⟨strands, ⟨strands.mem, fun f hf => ?_⟩, same⟩
  obtain ⟨k, hk⟩ := Int.natCast_dvd.2 (divides f hf)
  have e := power (member_mem f hf) ((exponentSum_braid _).trans hk)
  have e' : braid w' ^ k = braid f.2 :=
    mul_right_cancel (((conj.zpow_right k).eq.symm.trans (by rw [e])).trans (hφ.conj f hf))
  exact e ▸ e' ▸ conj'.zpow_right k

end BraidConjugacy.Rotation
