import Vrf.Lattice.Exec.Returns
import Vrf.Lattice.Exec.Proof.Keys
import Vrf.Lattice.Proof.Streams.Main
/-! # The executable forms return -/
namespace Vrf.Lattice.Exec
open Common Finset Vrf.Streams
open Streams (width)
variable {P : Params} {H : Hash} {g : Bytes → P.Stream} {L : ℕ}

/-- The bytes asked fit the model's streams, with room for the draws. -/
def Fits (P : Params) : Prop :=
  (∀ u ∈ Streams.uses P, let N := u.2.2 + u.2.2 / 128 + 64; 1 < u.2.1 ∧ u.1 + room u.2.1 u.2.2 ≤ P.stream ∧ (u.2.1 = 2 ^ bits u.2.1 ∨
    2 * (200 + u.2.2) * 2 ^ bits u.2.1 + 3 * (2 ^ bits u.2.1 - u.2.1) * N ≤ 2 * (N + 1) * 2 ^ bits u.2.1)) ∧
  (P.T + 7) / 8 ≤ P.stream ∧ 32 ≤ P.stream ∧ P.coin * (P.draws + P.T) ≤ P.stream ∧
  P.L1.q = 2 ^ bits P.L1.q ∧ P.L2.q = 2 ^ bits P.L2.q ∧ P.Q = 2 ^ bits P.Q
theorem fits : ∀ P ∈ [cat1, cat3, cat5, tight], Fits P := by unfold Fits; decide +kernel

theorem width_pos {M : ℕ} (h : 1 < M) : 0 < width M := by have : 0 < bits M := Nat.size_pos.2 (by omega); unfold width; omega
theorem le_room {start M n : ℕ} (h : 1 < M) (l : start + room M n ≤ L) : n + n / 128 + 64 ≤ Streams.room L start M :=
  (Nat.le_div_iff_mul_le (width_pos h)).2 (by rw [mul_comm]; exact Nat.le_sub_of_add_le' l)
theorem take_tries (s : Stream L) {start M N : ℕ} (h : N ≤ Streams.room L start M) : (tries s start M).take N =
    (List.range N).map fun i => word s (start + width M * i) (width M) % 2 ^ bits M := by
  rw [tries, ← List.map_take, List.take_range, min_eq_left h]
theorem lasts_two (s : Stream L) {start M n : ℕ} (h : 1 < M) (l : start + room M n ≤ L) (e : M = 2 ^ bits M) : Lasts s start M n := by
  rw [Lasts, take_tries s (le_room h l), List.filter_eq_self.2]
  · simp only [List.length_map, List.length_range]; omega
  · simp only [List.mem_map]; rintro _ ⟨i, -, rfl⟩
    exact decide_eq_true ((Nat.mod_lt _ (by positivity)).trans_eq e.symm)
theorem lasting : Lasting := fun P hP u hu => by
  obtain ⟨h, l, e | e⟩ := (fits P hP).1 u hu
  · rw [Set.eq_empty_of_forall_notMem (s := {s | ¬ _}) fun s n => n (lasts_two s h l e)]; simp
  obtain ⟨start, M, n⟩ := u
  dsimp only at h l e ⊢
  have m : (unif P.Stream).toOuterMeasure {s | ¬ Lasts s start M n} =
      (each (n + n / 128 + 64) fun _ => Streams.anyWord (width M)).toOuterMeasure {y | #{j | y j % 2 ^ bits M < M} < n} := by
    rw [← Streams.run_law Streams.words P.stream start (width M) _ (le_room h l), PMF.toOuterMeasure_map_apply]
    simp only [Lasts, take_tries _ (le_room h l), Streams.length_filter_range, not_le]; rfl
  have p : (0 : ℝ) < (2 ^ bits M : ℕ) := by positivity
  rw [m]
  generalize n + n / 128 + 64 = N at e
  convert fewer (Streams.anyWord (width M)) (· % 2 ^ bits M < M) (r := (2 ^ bits M - M : ℕ) / (2 ^ bits M : ℕ)) (by positivity) ?_ ?_
  · have := unif_ge (2 ^ bits M) M
    rw [← unif_mod (Streams.pow_width M), PMF.toOuterMeasure_map_apply] at this
    rw [Streams.anyWord, PMF.toOuterMeasure_map_apply]; exact this
  · have := (Nat.cast_le (α := ℝ)).2 e
    generalize 2 ^ bits M - M = a at this
    generalize 2 ^ bits M = b at this p
    push_cast at this ⊢
    refine le_of_mul_le_mul_right ?_ p
    have : (a : ℝ) / b * b = a := div_mul_cancel₀ _ p.ne'
    nlinarith

section
variable (hs : Serves P H g) (hn : ∀ x n, (H x n).size = n)
include hn
theorem ask_full (x) {n} (h : n ≤ P.stream) : ask P H x n = some (H x n) := if_pos ⟨hn .., h⟩
include hs
theorem draws_some {x start M n} (h : 1 < M) (l : start + room M n ≤ P.stream) (e : Lasts (g x) start M n) :
    ∃ a, draws (H x (start + room M n)) start M n = some a := by
  have p := tries_pad (ask_begins hs (ask_full hn x l)).2 start M
  have : (tries (pad (H x (start + room M n)) (H x (start + room M n)).size) start M).length = n + n / 128 + 64 := by
    simp only [tries, List.length_map, List.length_range, hn, room, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (width_pos h)]
  rw [List.prefix_iff_eq_take, this] at p
  exact ⟨_, if_pos (by rw [p, List.size_toArray]; exact e)⟩
theorem matrix_some {x r n n' q} (h : 1 < q) (l : 0 + room q (256 * n' * n * r) ≤ P.stream) (e : Lasts (g x) 0 q (256 * n' * n * r)) :
    ∃ a, matrix P H x r n n' q = some a := by
  have := draws_some hs hn h l e
  rw [zero_add] at this l
  rw [matrix, ask_full hn _ l]; exact this
end

theorem returns : Returns := fun P hP H g hs hn => by
  obtain ⟨hu, hc, ho, hd, q1, q2, qb⟩ := fits P hP
  simp only [Streams.uses, List.forall_mem_cons] at hu
  obtain ⟨⟨h1, l1, -⟩, ⟨h2, l2, -⟩, ⟨h3, l3, -⟩, ⟨-, l6, -⟩, ⟨-, l7, -⟩, ⟨hb, lb, -⟩, ⟨ht, lt, -⟩, -⟩ := hu
  have eA {head} (m : Matrices P g head) : ∃ A, shared P H = some A := by
    obtain ⟨_, m1⟩ := matrix_some hs hn (x := xofIn P 0 [1]) h1 l1 (lasts_two _ h1 l1 q1)
    obtain ⟨_, m2⟩ := matrix_some hs hn (x := xofIn P 0 [2]) h2 l2 (lasts_two _ h2 l2 q2)
    obtain ⟨_, m3⟩ := matrix_some hs hn h3 l3 (m.1 3 (by simp))
    obtain ⟨_, m4⟩ := matrix_some hs hn h3 l3 (m.1 4 (by simp))
    obtain ⟨_, m5⟩ := matrix_some hs hn h3 l3 (m.1 5 (by simp))
    obtain ⟨_, m6⟩ := matrix_some hs hn h3 l6 m.2.1
    exact ⟨_, by simp only [shared, m1, m2, m3, m4, m5, m6]; rfl⟩
  have eb (pk x) : ∃ b, inputVec P H pk x = some b := by
    obtain ⟨f, e⟩ := draws_some hs hn (x := hashIn P pk x 0 []) hb lb (lasts_two _ hb lb qb)
    rw [zero_add] at e lb
    exact ⟨_, by simp only [inputVec, ask_full hn _ lb, Option.bind_eq_bind, Option.bind_some, e]; rfl⟩
  choose b eb using eb
  refine ⟨fun seed k' e m t => ?_, fun k x => ?_, fun F pk x proof m => ?_, fun T rule k x rnd => ?_⟩
  · obtain ⟨A, eA⟩ := eA m
    obtain ⟨f, ef⟩ := draws_some hs hn ht lt t
    obtain ⟨S, eS⟩ : ∃ S, secrets P H (List.ofFn seed) = some S :=
      ⟨_, by simp only [secrets, ask_full hn _ (n := _ + room 255 (ternaries P)) lt, Option.bind_eq_bind, Option.bind_some]; erw [ef]; rfl⟩
    simp only [Lattice.expandSeed, fixed_bind, fixed_xof, PMF.pure_bind, fixed_shared hs eA, fixed_pure, ← secrets_eq hs eS] at e
    obtain rfl := (PMF.mem_support_pure_iff ..).1 (e ▸ (PMF.mem_support_pure_iff ..).2 rfl)
    obtain ⟨_, m7⟩ := matrix_some hs hn (x := xofIn P 2 (Head.make A S).bytes) h3 l7 m.2.2
    simp only [expandSeed, expandSeedWith, eA, eS, view_make, headBytes_eq, m7, Option.bind_eq_bind, Option.bind_some]; rfl
  · simp [evaluate, eb, out, ask_full hn _ ho]
  · obtain ⟨A, eA⟩ := eA m
    obtain ⟨_, m7⟩ := matrix_some hs hn h3 l7 m.2.2
    simp only [verify, verifyOn, readPublic, verifyWith, eA, m7, eb, challenge, out, ask_full hn _ hc, ask_full hn _ ho,
      Option.bind_eq_bind, Option.bind_some, pure]
    split_ifs <;> rfl
  · have hu (f : ℕ → Option (Verdict P)) (hf : ∀ a, ∃ v, f a = some v) (l) : ∃ r, untilBody f l = some r := by
      induction l with
      | nil => exact ⟨_, rfl⟩
      | cons a l ih =>
        obtain ⟨v, e⟩ := hf a; obtain ⟨r, ih⟩ := ih
        simp only [untilBody, e, ih, Option.bind_eq_bind, Option.bind_some]; split_ifs <;> exact ⟨_, rfl⟩
    simp only [prove, eb, Option.bind_eq_bind, Option.bind_some]
    split
    · rfl
    · next claim _ =>
      obtain ⟨r, e⟩ := hu (attempt H T rule k x rnd (b k.pk x) claim) (fun a => ⟨_, by
        simp only [attempt, challenge, ask_full hn _ hd, ask_full hn _ hc, Option.bind_eq_bind, Option.bind_some]; rfl⟩) (List.range 4096)
      rw [e]; rfl
end Vrf.Lattice.Exec
