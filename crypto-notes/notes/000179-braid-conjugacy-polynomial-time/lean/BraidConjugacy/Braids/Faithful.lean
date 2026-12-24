import BraidConjugacy.Braids.Delete

/-!
# The action on loops is faithful

Elements that satisfy Artin's relations satisfy every relation that holds between the automorphisms `σ i`. The proof is
Artin's combing. By the relations, any braid is a braid of the other strands, followed by pushing the first peg around a
loop `u`, followed by moving that peg to its final position. If the braid acts trivially then the peg ends where it
began, deleting the first strand shows that the braid of the other strands is trivial, and the image of the first
generator shows that `u = 1`.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup hiding map_one map_mul map_inv

variable {G : Type} [Group G] {s : ℕ → G} {n i j k : ℕ}

/-- The first `n - 1` members of `s` satisfy the relations of the braid group on `n` strands. -/
structure ArtinRelations (n : ℕ) (s : ℕ → G) : Prop where
  braid : ∀ i, i + 2 < n → s i * s (i + 1) * s i = s (i + 1) * s i * s (i + 1)
  commute : ∀ i j, i + 1 < j → j + 1 < n → Commute (s i) (s j)

theorem artinRelations_σ (n : ℕ) : ArtinRelations n σ where
  braid i _ := σ_braid i
  commute i j h _ :=
    commute_of_disjoint (σ_mem_Br le_rfl (i + 1).lt_succ_self) (σ_mem_Br le_rfl (j + 1).lt_succ_self) (.inr h)

namespace Combing

/-- Moves the first peg to position `k`. -/
def carry (s : ℕ → G) : ℕ → G
  | 0 => 1
  | k + 1 => s k * carry s k

/-- Pushes the first peg along a loop among the other pegs, which are numbered from `0`. -/
def push (s : ℕ → G) : F →* G := lift fun j => (carry s j)⁻¹ * (s j * s j) * carry s j

theorem push_of : push s (of j) = (carry s j)⁻¹ * (s j * s j) * carry s j := lift_apply_of

/-- The braids that push the first peg. -/
def pushes (s : ℕ → G) (n : ℕ) : Subgroup G := (Fr 0 n).map (push s)

theorem push_of_mem (h : j < n) : push s (of j) ∈ pushes s n := ⟨_, of_mem_Fr j.zero_le h, rfl⟩

section
variable (rel : ArtinRelations (n + 1) s)
include rel

theorem commute_carry (h : k ≤ i) (lt : i + 1 < n) : Commute (s (i + 1)) (carry s k) := by
  induction k with
  | zero => exact .one_right _
  | succ k ih => exact (rel.commute k (i + 1) (by omega) (by omega)).symm.mul_right (ih (by omega))

theorem mul_carry (h : i + 1 < k) (le : k ≤ n) : s i * carry s k = carry s k * s (i + 1) := by
  induction k, h using Nat.le_induction with
  | base =>
    simp only [carry, ← mul_assoc]
    rw [rel.braid i (by omega), mul_assoc _ (s (i + 1)), (commute_carry rel le_rfl (by omega)).eq, ← mul_assoc]
  | succ k h ih => rw [carry, ← mul_assoc, (rel.commute i k h (by omega)).eq, mul_assoc, ih (by omega), mul_assoc]

theorem commute_push (lt : i + 1 < n) (hj : j < n) (h : j < i ∨ i + 1 < j) : Commute (s (i + 1)) (push s (of j)) := by
  rw [push_of]
  rcases h with h | h
  · have a := commute_carry rel h.le lt
    have b := (rel.commute j (i + 1) (by omega) (by omega)).symm
    exact (a.inv_right.mul_right (b.mul_right b)).mul_right a
  · have b := rel.commute i j h (by omega)
    rw [← inv_mul_eq_iff_eq_mul.2 (mul_carry rel h hj.le)]
    simpa [mul_assoc] using (b.mul_right b).map (MulAut.conj (carry s j)⁻¹)

/-- A crossing of two other pegs acts on the pushes around them as it acts on loops. -/
theorem conj_push (lt : i + 1 < n) : s (i + 1) * push s (of i) * (s (i + 1))⁻¹ = push s (of (i + 1)) ∧
    Commute (s (i + 1)) (push s (of i) * push s (of (i + 1))) := by
  have c : s (i + 1) = (carry s i)⁻¹ * s (i + 1) * carry s i := by
    rw [mul_assoc, (commute_carry rel le_rfl lt).eq, inv_mul_cancel_left]
  have r := rel.braid i (by omega)
  simp only [push_of, carry]
  generalize s i = a, s (i + 1) = b, carry s i = d at *
  have swap : a⁻¹ * b * a = b * a * b⁻¹ := by
    calc _ = a⁻¹ * (b * a * b) * b⁻¹ := by group
      _ = _ := by rw [← r]; group
  constructor
  · calc _ = (d⁻¹ * b * d) * (d⁻¹ * (a * a) * d) * (d⁻¹ * b * d)⁻¹ := by rw [← c]
      _ = d⁻¹ * ((b * a * b⁻¹) * (b * a * b⁻¹)) * d := by group
      _ = _ := by rw [← swap]; group
  · calc _ = b * (d⁻¹ * (a * b * b * a) * d) := by group
      _ = (d⁻¹ * b * d) * (d⁻¹ * (a * b * b * a) * d) := by rw [← c]
      _ = d⁻¹ * ((b * a * b) * b * a) * d := by group
      _ = d⁻¹ * (a * b * (a * b * a)) * d := by rw [← r]; group
      _ = (d⁻¹ * (a * b * b * a) * d) * (d⁻¹ * b * d) := by rw [r]; group
      _ = _ := by rw [← c]; group

/-- The braids of the other strands normalize the pushes. -/
theorem conj_mem_pushes (lt : i + 1 < n) (sign : Bool) {p : G} (hp : p ∈ pushes s n) :
    MulAut.conj (cond sign (s (i + 1)) (s (i + 1))⁻¹) p ∈ pushes s n := by
  obtain ⟨u, hu, rfl⟩ := hp
  generalize e : cond sign (s (i + 1)) (s (i + 1))⁻¹ = t
  let H := ((pushes s n).comap (MulAut.conj t).toMonoidHom).comap (push s)
  have fixed {u : F} (mem : push s u ∈ pushes s n) (h : Commute (s (i + 1)) (push s u)) : u ∈ H := by
    have : Commute t (push s u) := by subst e; cases sign; exacts [h.inv_left, h]
    show t * push s u * t⁻¹ ∈ pushes s n
    rwa [this.eq, mul_inv_cancel_right]
  obtain ⟨next, both⟩ := conj_push rel lt
  have m₀ := push_of_mem (s := s) (j := i) (n := n) (by omega)
  have m₁ := push_of_mem (s := s) lt
  have prod : of i * of (i + 1) ∈ H := fixed (by rw [map_mul]; exact mul_mem m₀ m₁) (by rwa [map_mul])
  have one : of i ∈ H ∨ of (i + 1) ∈ H := by
    subst e
    cases sign
    · exact .inr (show (s (i + 1))⁻¹ * push s (of (i + 1)) * (s (i + 1))⁻¹⁻¹ ∈ pushes s n by simpa [← next, mul_assoc])
    · exact .inl (show s (i + 1) * push s (of i) * (s (i + 1))⁻¹ ∈ pushes s n from next ▸ m₁)
  refine Fr_le (H := H) (fun j _ hj => ?_) hu
  rcases (by omega : j = i ∨ j = i + 1 ∨ j < i ∨ i + 1 < j) with rfl | rfl | far
  · exact one.elim id fun h => (mul_mem_cancel_right h).1 prod
  · exact one.elim (fun h => (mul_mem_cancel_left h).1 prod) id
  · exact fixed (push_of_mem hj) (commute_push rel lt hj far)

/-- **Combing.** Every word equals a word in the other strands, followed by a push and a carry of the first peg. -/
theorem exists_combed {w : Word} (hw : OnStrands 0 (n + 1) w) : ∃ k ≤ n, ∃ p ∈ pushes s n, ∃ v, OnStrands 0 n v ∧
    evalWord s w = carry s k * p * evalWord (fun i => s (i + 1)) v := by
  induction w with
  | nil => exact ⟨0, n.zero_le, 1, one_mem _, [], by simp, by simp [carry]⟩
  | cons l w ih =>
    obtain ⟨i, sign⟩ := l
    obtain ⟨⟨-, lt : i + 1 < n + 1⟩, hw⟩ := onStrands_cons.1 hw
    obtain ⟨k, le, p, hp, v, hv, e⟩ := ih hw
    rw [evalWord_cons, e]
    dsimp only
    by_cases here : k = i
    · subst here
      refine ⟨k + 1, by omega, ?_⟩
      cases sign
      · exact ⟨_, mul_mem (inv_mem (push_of_mem (j := k) (by omega))) hp, v, hv, by simp [carry, push_of, mul_assoc]⟩
      · exact ⟨p, hp, v, hv, by simp [carry, mul_assoc]⟩
    by_cases next : k = i + 1
    · subst next
      refine ⟨i, by omega, ?_⟩
      cases sign
      · exact ⟨p, hp, v, hv, by simp [carry, mul_assoc]⟩
      · exact ⟨_, mul_mem (push_of_mem (j := i) (by omega)) hp, v, hv, by simp [carry, push_of, mul_assoc]⟩
    obtain ⟨j, hj, pass⟩ : ∃ j, j + 1 < n ∧ s i * carry s k = carry s k * s (j + 1) := by
      rcases lt_or_gt_of_ne here with h | h
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        exact ⟨j, by omega, commute_carry rel (by omega) (by omega)⟩
      · exact ⟨i, by omega, mul_carry rel (by omega) le⟩
    refine ⟨k, le, _, conj_mem_pushes rel hj sign hp, (j, sign) :: v, by simp [hv, hj], ?_⟩
    rw [eq_mul_inv_iff_mul_eq.2 pass]
    cases sign <;> simp only [MulAut.conj_apply, evalWord_cons, Bool.cond_true, Bool.cond_false] <;> group

end

theorem map_carry {G' : Type} [Group G'] (f : G →* G') : f (carry s k) = carry (fun i => f (s i)) k := by
  induction k <;> simp [carry, *]

theorem map_push {G' : Type} [Group G'] (f : G →* G') (u : F) : f (push s u) = push (fun i => f (s i)) u := by
  simp only [push, map_lift, map_mul, map_inv, map_carry]

/-! ## How the pushes act -/

attribute [local simp] smul_mul' smul_inv'

theorem perm_carry : perm (carry σ k) 0 = k := by induction k <;> simp [carry, *]

/-- Pulls out the first peg. -/
def others : F →* F := lift fun | 0 => 1 | j + 1 => of j

@[simp] theorem others_zero : others (of 0) = 1 := lift_apply_of
@[simp] theorem others_succ : others (of (j + 1)) = of j := lift_apply_of

/-- A loop that commutes with the first generator does not involve the other pegs. To see this, let the loops act on
`F × Bool`: the other generators by multiplication, and the first by flipping the bit over `1`. -/
theorem others_eq_one {c : F} (h : c * of 0 * c⁻¹ = of 0) : others c = 1 := by
  let act : F →* Equiv.Perm (F × Bool) :=
    lift fun | 0 => .swap (1, true) (1, false) | j + 1 => (Equiv.mulLeft (of j)).prodCongr (.refl _)
  have base (c : F) : ∀ z, (act c z).1 = others c * z.1 := by
    induction c using FreeGroup.induction_on with
    | one => simp
    | of j =>
      obtain _ | j := j <;> intro z
      · simp only [act, lift_apply_of, others_zero, one_mul, Equiv.swap_apply_def]
        split_ifs <;> simp [*]
      · simp [act]
    | inv_of j a => intro z; rw [map_inv others, eq_inv_mul_iff_mul_eq, ← a]; simp
    | mul _ _ a b => simp [a, b, mul_assoc]
  by_contra ne
  have fixed : act (of 0) (act c (1, true)) = act c (1, true) := by
    rw [show act (of 0) = .swap (1, true) (1, false) from lift_apply_of]
    apply Equiv.swap_apply_of_ne_of_ne <;> exact fun e => ne (by simpa [base] using congrArg Prod.fst e)
  rw [← Equiv.Perm.mul_apply, ← map_mul, ← mul_inv_eq_iff_eq_mul.1 h] at fixed
  simp [act] at fixed

/-- The braid `β` drags the first peg along `u`, and does nothing else. -/
structure Drags (β : Braid) (u : F) : Prop where
  others_smul (x : F) : others (β • x) = others x
  first : ∃ c, β • (of 0 : F) = c * of 0 * c⁻¹ ∧ others c = u

theorem Drags.mul {β γ : Braid} {u v : F} (a : Drags β u) (b : Drags γ v) : Drags (β * γ) (v * u) := by
  obtain ⟨a, c, hc, rfl⟩ := a
  obtain ⟨b, d, hd, rfl⟩ := b
  exact ⟨by simp [mul_smul, a, b], β • d * c, by simp [mul_smul, hc, hd, mul_assoc], by simp [a]⟩

theorem Drags.inv {β : Braid} {u : F} (a : Drags β u) : Drags β⁻¹ u⁻¹ := by
  obtain ⟨a, c, hc, rfl⟩ := a
  have a' (x : F) : others (β⁻¹ • x) = others x := by rw [← a, smul_inv_smul]
  exact ⟨a', β⁻¹ • c⁻¹, inv_smul_eq_iff.2 (by simp [hc, mul_assoc]), by simp [a']⟩

theorem shift_smul_first (β : Braid) : shift 1 β • (of 0 : F) = of 0 := by
  obtain ⟨n, h⟩ := exists_mem_Br β
  exact smul_of_of_outside (shift_mem (lo := 1) (hi := n + 1) h) (.inl Nat.one_pos)

theorem others_shift_smul (β : Braid) (x : F) : others (shift 1 β • x) = β • others x := by
  refine eq_on_F (fun x => others (shift 1 β • x)) (β • others ·) x ?_
  rintro (_ | j)
  · simp [shift_smul_first]
  rw [others_succ, Nat.add_comm, ← FreeGroup.map.of (f := (1 + ·)), shift_smul]
  exact eq_on_F (fun x => others (FreeGroup.map (1 + ·) x)) (·) _ fun i => by simp [Nat.add_comm 1]

/-- The loop along which `push σ u` drags the first peg, reversed. -/
def route : F →* F := lift fun j => around 0 j * (of j)⁻¹ * (around 0 j)⁻¹

theorem route_of : route (of j) = around 0 j * (of j)⁻¹ * (around 0 j)⁻¹ := lift_apply_of

theorem route_route (u : F) : route (route u) = u := by
  have (j : ℕ) : route (around 0 j) = (around 0 j)⁻¹ := by
    induction j with
    | zero => simp
    | succ j ih => simp [around_succ j.zero_le, ih, route_of, mul_assoc]
  exact eq_on_F (fun u => route (route u)) (·) u fun j => by simp [route_of, this, mul_assoc]

theorem drags_push_of (j : ℕ) : Drags (push σ (of j)) (around 0 j * of j * (around 0 j)⁻¹) := by
  induction j with
  | zero =>
    rw [show push σ (of 0) = σ 0 * σ 0 by simp [push_of, carry]]
    refine ⟨fun x => eq_on_F (fun x => others ((σ 0 * σ 0) • x)) others x ?_, of 0 * of 1,
      by simp [mul_smul, σ_smul_of, mul_assoc], by simp [others]⟩
    rintro (_ | _ | j) <;> simp [mul_smul, σ_smul_of, others]
  | succ j ih =>
    obtain ⟨rest, c, hc, e⟩ := ih
    rw [← (conj_push (artinRelations_σ _) (j + 1).lt_succ_self).1,
      show σ (j + 1) = shift 1 (σ j) by simp [Nat.add_comm], ← map_inv]
    refine ⟨fun x => ?_, shift 1 (σ j) • c, ?_, ?_⟩
    · simp only [mul_smul, others_shift_smul, rest, smul_inv_smul]
    · simp only [mul_smul, shift_smul_first, hc, smul_mul', smul_inv']
    · rw [others_shift_smul, e, around_succ j.zero_le]
      simp [σ_smul_around (i := j) (lo := 0) (hi := j) (by omega) (by omega), σ_smul_of, mul_assoc]

theorem drags_push {u : F} (hu : u ∈ Fr 0 n) : Drags (push σ u) (route u)⁻¹ := by
  induction hu using Fr_induction with
  | gen j => simpa [route_of, mul_assoc] using drags_push_of j
  | one => exact ⟨by simp, 1, by simp⟩
  | mul _ _ _ _ a b => simpa using a.mul b
  | inv _ _ a => simpa using a.inv

end Combing

open Combing in
/-- **The action is faithful**: a word that acts trivially is a consequence of Artin's relations. -/
theorem ArtinRelations.evalWord_eq_one (rel : ArtinRelations n s) {w : Word} (hw : OnStrands 0 n w)
    (h : BraidConjugacy.braid w = 1) : evalWord s w = 1 := by
  induction n generalizing s w with
  | zero => cases w <;> simp_all
  | succ n ih =>
    -- Comb the word in `G` and among the automorphisms at once.
    have both : ArtinRelations (n + 1) fun i => (s i, σ i) :=
      ⟨fun i h => Prod.ext (rel.braid i h) (σ_braid i),
        fun i j a b => Prod.ext (rel.commute i j a b) ((artinRelations_σ _).commute i j a b)⟩
    obtain ⟨k, -, _, ⟨u, hu, rfl⟩, v, hv, e⟩ := exists_combed both hw
    have inG := congrArg (MonoidHom.fst ..) e
    have acts := congrArg (MonoidHom.snd ..) e
    simp only [map_mul, map_evalWord, map_carry, map_push] at inG acts
    replace acts : carry σ k * push σ u * shift 1 (BraidConjugacy.braid v) = 1 := by
      rw [← h, BraidConjugacy.braid, map_evalWord]
      simp only [shift_σ, Nat.add_comm 1]
      exact acts.symm
    obtain ⟨rest, c, hc, along⟩ := drags_push hu
    have first := congrArg (· • (of 0 : F)) acts
    simp only [mul_smul, shift_smul_first, hc, one_smul] at first
    -- The three factors are trivial, one after the other.
    obtain rfl : k = 0 :=
      perm_carry.symm.trans <| (((encircles_of 0).conj c).smul _).unique (first.symm ▸ encircles_of 0)
    have trivial : BraidConjugacy.braid v = 1 := Braid.ext fun j => by
      simpa [carry, mul_smul, rest, others_shift_smul] using congrArg (fun β => others (β • (of (j + 1) : F))) acts
    have still : others c = 1 := others_eq_one (by simpa [carry] using first)
    obtain rfl : u = 1 := by rw [← route_route u, inv_eq_one.1 (along.symm.trans still), map_one]
    refine inG.trans ?_
    simpa [carry] using ih (s := fun i => s (i + 1))
      ⟨fun i _ => rel.braid _ (by omega), fun i j _ _ => rel.commute _ _ (by omega) (by omega)⟩ hv trivial

end BraidConjugacy
