import DecodingToLWE.LongLists.Pseudodensity

/-! # Pads hide what they are added to

This is the hybrid argument of Lemmas 9.5 and 9.6. Some entries of a vector have a pseudorandom pad as a summand. A pad hides its
entry only if its seed occurs nowhere else, and other entries may well depend on that seed. But if those have pads with earlier
seeds, then they have been replaced by uniform values by the time that its turn comes.

The seeds are indexed by `A`. With the public data `γ`, the seed `κ` gives one pad `φ γ κ s` for each slot `s`. -/

noncomputable section
namespace DecodingToLWE
open Classical
local prefix:max "#" => Fintype.card
variable {G N S A Γ Seed : Type} [AddCommGroup G] [Finite G] [Fintype N] {ν : Law G} {P P' Q : N → Prop}

/-! ## Noisy vectors -/

/-- The vector `y` with independent noise from `ν`, except that the entries in `P` are uniform. -/
def withNoise (ν : Law G) (P : N → Prop) (y : N → G) : Law (N → G) := (y + ·) <$> pi fun n => if P n then unif G else ν

theorem withNoise_eq_pi (y : N → G) : withNoise ν P y = pi fun n => if P n then unif G else (y n + ·) <$> ν := by
  refine (pi_map _ fun n e => y n + e).symm.trans (congrArg pi (funext fun n => ?_))
  split
  exacts [ext_ex fun F => ex_add_unif (y n) F, rfl]

/-- The uniform entries say nothing about `y`. -/
theorem withNoise_congr {y y' : N → G} (same : ∀ n, P n ↔ P' n) (agree : ∀ n, ¬ P n → y n = y' n) :
    withNoise ν P y = withNoise ν P' y' := by
  obtain rfl : P = P' := funext fun n => propext (same n)
  rw [withNoise_eq_pi, withNoise_eq_pi]
  refine congrArg pi (funext fun n => ?_)
  split
  exacts [rfl, by rw [agree n ‹_›]]

theorem withNoise_all (all : ∀ n, P n) (y : N → G) : withNoise ν P y = unif _ := by
  simp only [withNoise_eq_pi, ite_eq_left (all _), pi_unif]

theorem withNoise_efficient {B : Prims} {X : Type} [Layout X] [Layout G] {K : ℕ} {y : X → N → G} (two : 2 ≤ K)
    (adds : Adds G B (K ^ 2)) (hN : #N ≤ K ^ 2) (hy : ∀ n, Fn B (y · n) (K ^ 10)) :
    Prog B (fun x => withNoise ν P (y x)) (K ^ 20) := by
  have := adds.size
  refine Prog.le (Prog.map (g := fun x e => y x + e) (Prog.draw _)
    (Fn.array fun n => adds.fnAdd (Prog.call (hy n) Fn.id.fst) (Fn.get (i := n) Fn.id.snd))) ?_
  sized

/-! ## One step -/

variable [Fintype S] [Finite Seed] [Nonempty Seed]

/-- Given `γ` from `𝒢`, distinguish the pads of one uniform seed, with noise from `ν`, from uniform values. -/
def padsOfOneSeed (𝒢 : Law Γ) (φ : Γ → Seed → S → G) (ν : Law G) : Decision (Γ × (S → G)) := given 𝒢 fun γ => do
  let κ ← unif Seed
  let e ← iid ν S
  pure (φ γ κ + e)

/-- The reduction for one step adds its challenge to the entries in `Q`, in place of their noise. -/
def addChallenge (ν : Law G) (P Q : N → Prop) (slot : N → S) (rest : Γ → N → G) (z : Γ × (S → G)) : Law (Γ × (N → G)) := do
  let e ← pi fun n => if P n then unif G else ν
  pure (z.1, fun n => rest z.1 n + if Q n then z.2 (slot n) else e n)

variable {𝒢 : Law Γ} {φ : Γ → Seed → S → G} {slot : N → S} {rest : Γ → N → G}

/-- A real challenge gives these entries their pads. -/
theorem addChallenge_real (distinct : ∀ n m, Q n → Q m → slot n = slot m → n = m) (disjoint : ∀ n, Q n → ¬ P n)
    {y : Seed → Γ → N → G} (padded : ∀ κ γ n, Q n → y κ γ n = rest γ n + φ γ κ (slot n))
    (others : ∀ κ γ n, ¬ P n → ¬ Q n → y κ γ n = rest γ n) :
    (padsOfOneSeed 𝒢 φ ν).real >>= addChallenge ν P Q slot rest =
      unif Seed >>= fun κ => joint 𝒢 fun γ => withNoise ν P (y κ γ) := by
  have same (κ γ) : withNoise ν P (y κ γ) = withNoise ν P fun n => rest γ n + if Q n then φ γ κ (slot n) else 0 :=
    withNoise_congr (fun _ => .rfl) fun n noisy => by
      split
      exacts [padded κ γ n ‹_›, (others κ γ n noisy ‹_›).trans (add_zero _).symm]
  refine ext_ex fun F => ?_
  simp only [same]
  simp only [padsOfOneSeed, given, addChallenge, joint, withNoise, ex_bind, ex_map, ex_pure]
  refine (ex_comm _ _ _).trans (ex_congr fun κ => ex_congr fun γ => ?_)
  refine Eq.trans ?_ (ex_merge_same (ψ := ν) distinct (fun n q => ite_eq_right (disjoint n q)) _)
  refine ex_congr fun z => ex_congr fun e => congrArg (fun v => F (γ, v)) (funext fun n => ?_)
  by_cases q : Q n <;> simp [q, add_assoc]

/-- A uniform challenge makes them uniform. -/
theorem addChallenge_random (distinct : ∀ n m, Q n → Q m → slot n = slot m → n = m) (union : ∀ n, P' n ↔ P n ∨ Q n)
    {y : Γ → N → G} (others : ∀ γ n, ¬ Q n → y γ n = rest γ n) :
    (padsOfOneSeed 𝒢 φ ν).random >>= addChallenge ν P Q slot rest = joint 𝒢 fun γ => withNoise ν P' (y γ) := by
  have same (γ) : withNoise ν P' (y γ) = withNoise ν P' (rest γ) :=
    withNoise_congr (fun _ => .rfl) fun n noisy => others γ n fun q => noisy ((union n).2 (.inr q))
  have laws : (fun n => if P' n then unif G else ν) = fun n => if Q n then unif G else if P n then unif G else ν :=
    funext fun n => by by_cases q : Q n <;> simp [union, q]
  refine ext_ex fun F => ?_
  simp only [same]
  simp only [padsOfOneSeed, given, addChallenge, joint, withNoise, ex_bind, ex_map, ex_pure]
  refine ex_congr fun γ => ?_
  rw [laws, ← ex_merge distinct fun _ => unif G, pi_unif]
  rfl

/-! ## All steps -/

/-- The entries `y T γ n` depend on the seeds `T` in such a way that seed `k` hides the entries `n` with `hides k n`. -/
structure Padded (φ : Γ → Seed → S → G) (slot : N → S) (rank : A → ℕ) (hides : A → N → Prop) (y : (A → Seed) → Γ → N → G) :
    Prop where
  /-- No pad is used twice. -/
  distinct : ∀ k n m, hides k n → hides k m → slot n = slot m → n = m
  /-- In the entries that it hides, a seed occurs only in the pad. -/
  only_pad : ∀ k n γ, hides k n → DependsOn (fun T => y T γ n - φ γ (T k) (slot n)) {k}ᶜ
  /-- Any other entry in which it occurs is hidden by an earlier seed. -/
  earlier : ∀ k n γ, ¬ hides k n → DependsOn (y · γ n) {k}ᶜ ∨ ∃ i, rank i < rank k ∧ hides i n

variable [Fintype A]

/-- The public data and the entries, for uniform seeds. -/
def paddedEntries (𝒢 : Law Γ) (ν : Law G) (y : (A → Seed) → Γ → N → G) (P : N → Prop) : Law (Γ × (N → G)) :=
  unif (A → Seed) >>= fun T => joint 𝒢 fun γ => withNoise ν P (y T γ)

variable [Subroutines] [Layout Γ] [Layout G] {rank : A → ℕ} {hides : A → N → Prop} {y : (A → Seed) → Γ → N → G} {K a b : ℕ}
  (padded : Padded φ slot rank hides y) (hard : ProgramHard (padsOfOneSeed 𝒢 φ ν).adv (K ^ b)) (two : 2 ≤ K)
  (adds : Adds G (gates (K ^ 2)) (K ^ 20)) (hy : ∀ T n, Fn (gates (K ^ 2)) (y T · n) (K ^ 20))
  (hφ : ∀ κ s, Fn (gates (K ^ 2)) (φ · κ s) (K ^ 20)) (hN : #N ≤ K ^ 20)
include padded hard two adds hy hφ hN

/-- Once all earlier seeds have had their turn, the entries that seed `k` hides may be replaced as well. -/
theorem Padded.step (k : A) (done : ∀ i n, rank i < rank k → hides i n → P n) (union : ∀ n, P' n ↔ P n ∨ hides k n)
    (loss : a < b ∧ 50 + 1 < b) : Alike (paddedEntries 𝒢 ν y P) (paddedEntries 𝒢 ν y P') (K ^ a) := by
  obtain ⟨Q, hQ⟩ : ∃ Q : N → Prop, ∀ n, Q n ↔ hides k n ∧ ¬ P n := ⟨_, fun _ => .rfl⟩
  have distinct (n m) (hn : Q n) (hm : Q m) := padded.distinct k n m ((hQ n).1 hn).1 ((hQ m).1 hm).1
  -- The reduction knows all seeds, and removes the pads of seed `k` before it adds the challenge.
  let rest (T : A → Seed) (γ : Γ) (n : N) : G := if Q n then y T γ n - φ γ (T k) (slot n) else y T γ n
  have efficient (T) : Prog (gates (K ^ 2)) (addChallenge ν P Q slot (rest T)) (K ^ 50) := by
    have entry (n) : Fn (gates (K ^ 2)) (rest T · n) _ := Fn.iteStatic (adds.fnSub (hy T n) (hφ (T k) (slot n))) (hy T n)
    refine Prog.le (Prog.bind (Prog.draw _) (Fn.id.fst.fst.pair (Fn.array fun n =>
      adds.fnAdd (Prog.call (entry n) Fn.id.fst.fst) (Fn.iteStatic Fn.id.fst.snd.get Fn.id.snd.get)))) ?_
    have := adds.size
    sized
  refine (Alike.mixture (unif (A → Seed)) fun T => Alike.image hard two (efficient T) loss).congr ?real ?random
  case real =>
    have other (T : A → Seed) (κ : Seed) (i) (ne : i ≠ k) : Function.update T k κ i = T i := Function.update_of_ne ne ..
    refine (bind_congr fun T => addChallenge_real (y := fun κ => y (Function.update T k κ)) distinct (fun n q => ((hQ n).1 q).2)
      (fun κ γ n q => ?_) fun κ γ n noisy q => ?_).trans (ext_ex fun F => ?_)
    · have same := padded.only_pad k n γ ((hQ n).1 q).1 (other T κ)
      simp only [Function.update_self] at same
      simp only [rest, ite_eq_left q, ← same, sub_add_cancel]
    · obtain ignores | ⟨i, lt, hidden⟩ := padded.earlier k n γ fun hidden => q ((hQ n).2 ⟨hidden, noisy⟩)
      exacts [(ignores (other T κ)).trans (ite_eq_right q).symm, (noisy (done i n lt hidden)).elim]
    · simp only [paddedEntries, ex_bind]
      rw [← pi_unif]
      exact (Law.ex_pi_update (fun _ : A => unif Seed) k fun T => (joint 𝒢 fun γ => withNoise ν P (y T γ)).ex F).symm
  case random =>
    exact bind_congr fun T =>
      addChallenge_random (𝒢 := 𝒢) (φ := φ) distinct (fun n => by rw [union, hQ]; tauto) fun γ n q => (ite_eq_right q).symm

/-- **All entries that some seed hides look uniform.** There is one step for each seed, in the order of their ranks. -/
theorem Padded.alike (hA : #A ≤ K ^ 20) (hidden : ∀ n, P n ↔ ∃ k, hides k n) (loss : a + 60 ≤ b) :
    Alike (paddedEntries 𝒢 ν y fun _ => False) (paddedEntries 𝒢 ν y P) (K ^ a) := fun D attacker => by
  have le : K ^ a ≤ K ^ (a + 20) := by poly
  replace attacker := ((attackOps_mono le).lift attacker).le le
  clear le
  suffices upTo : ∀ U : Finset A, (∀ k ∈ U, ∀ i, rank i < rank k → i ∈ U) →
      (Decision.mk (paddedEntries 𝒢 ν y fun _ => False) (paddedEntries 𝒢 ν y fun n => ∃ k ∈ U, hides k n)).adv D ≤
        U.card * ((K ^ (a + 20) : ℕ) : ℝ)⁻¹ by
    obtain rfl : P = fun n => ∃ k ∈ Finset.univ, hides k n := funext fun n => by simp [hidden]
    exact (upTo _ fun _ _ _ _ => Finset.mem_univ _).trans (mul_inv_le_inv (F := #A) (Nat.pow_pos (by omega)) (by poly))
  intro U
  induction U using Finset.induction_on_max_value rank with
  | empty => simp [Decision.adv]
  | insert k U new last ih =>
    intro closed
    have before (i) (lt : rank i < rank k) : i ∈ U :=
      (Finset.mem_insert.1 (closed k (Finset.mem_insert_self ..) i lt)).resolve_left fun same => lt.ne (congrArg rank same)
    have step := padded.step (P := fun n => ∃ i ∈ U, hides i n) (P' := fun n => ∃ i ∈ insert k U, hides i n) (a := a + 20)
      hard two adds hy hφ hN k (fun i n lt h => ⟨i, before i lt, h⟩) (fun n => by simp [or_comm]) (by omega) D attacker
    rw [Finset.card_insert_of_notMem new, Nat.cast_succ, add_mul, one_mul]
    exact (Decision.adv_triangle _ _ _ D).trans (add_le_add (ih fun j hj i lt => before i (lt.trans_le (last j hj))) step)

end DecodingToLWE
