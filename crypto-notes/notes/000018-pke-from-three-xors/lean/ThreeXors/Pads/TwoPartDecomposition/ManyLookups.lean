import ThreeXors.Pads.TwoPartDecomposition.WhatTheRefereeKnows

/-! # From one lookup to many

Lemma 17.18 (`gameSt`). A first digest splits each of K lookups into a part for the referee and a part for the players,
so that a function of the lookups is a polynomial of degree at most K in the players' parts. Each further digest, on a
fresh team, halves this degree at the cost of cylinder intersections. -/

open scoped Classical

noncomputable section
namespace Pke.Halving.GameStep
open Finset Pke.Keys Pke.BiasedNoise.Node Pke.LocalGenerators Classical

variable {K f T m R Rb N : ℕ} {ζ : (Fin K → V f) → (Fin T → V f) → V m} {c : Fin R → (Fin K → V f) → (Fin T → V f) → F2}
  {d : Fin T → Fin Rb → V f → F2}

/-- Replaces the blocks of the team `q` by `z`. -/
def setTeam (q : Fin N) (y : Pl N T → V f) (z : Fin T → V f) : Pl N T → V f :=
  fun i => i.elim (y none) fun j => if j.1 = q then z j.2 else y i

/-- The lookup in `S` at the pointer `a`, as a table. -/
def leaf (S : V f → (Pl N T → V f) → F2) (a : Fin K) : Table (Pt K f N T) := fun x => S (gP x a) (gY x)

variable (hζ : ∀ (a : Fin K) (Φ : V f → (Fin T → V f) → F2),
  ∃ (Φ₀ : Fin R → V m → (Fin T → V f) → F2) (Φ₁ : Fin T → Fin Rb → (Fin K → V f) → (Fin T → V f) → F2),
    (∀ i r p y y', (∀ j, j ≠ i → y j = y' j) → Φ₁ i r p y = Φ₁ i r p y') ∧
    ∀ p y, Φ (p a) y = (∑ r, c r p y * Φ₀ r (ζ p y) y) + ∑ i, ∑ r, d i r (y i) * Φ₁ i r p y)
  (S : V f → (Pl N T → V f) → F2)
include hζ

/-- A call, in the paper's words. The digest of the team `q` splits the product of a lookup with a function that the
referee already knows, into functions that the referee knows one round later and functions that ignore one block of this
team. -/
theorem round₀ (q : Fin N) {σ : Table (Pt K f N T)} (hσ : Det ζ q σ) (a : Fin K) :
    ∃ (Z : Fin R → Table (Pt K f N T)) (G : Fin T → Fin Rb → Table (Pt K f N T)),
      (∀ r, Det ζ (q + 1) (Z r)) ∧ (∀ t r, G t r ∈ Bl (gH K f (some (q, t)))) ∧
      ∀ x, σ x * leaf S a x =
        (∑ r, c r (gP x) (team q (gY x)) * Z r x) + ∑ t, ∑ r, d t r (gY x (some (q, t))) * G t r x := by
  -- σ is a function g of the earlier digests and the blocks.
  let lo (x : Pt K f N T → F2) : Fin N → V m := fun q' => if q'.1 < q.1 then vw ζ q' x else 0
  obtain ⟨g, hg⟩ := factor (fun x => (lo x, gY x)) σ fun x x' e => hσ x x' (congrArg Prod.snd e) fun q' hq => by
    have := congrFun (congrArg Prod.fst e) q'
    simpa only [lo, ite_eq_left hq] using this
  -- Fix the earlier digests and the blocks outside the team q, and split what remains with this team's digest.
  choose Φ₀ Φ₁ bl eq using fun s : (Fin N → V m) × (Pl N T → V f) =>
    hζ a fun pa z => g (s.1, setTeam q s.2 z) * S pa (setTeam q s.2 z)
  let s (x : Pt K f N T → F2) : (Fin N → V m) × (Pl N T → V f) := (lo x, setTeam q (gY x) 0)
  have back (x : Pt K f N T → F2) : setTeam q (setTeam q (gY x) 0) (team q (gY x)) = gY x := funext fun i => by
    rcases i with _ | i
    · rfl
    · by_cases h : i.1 = q
      · simp only [setTeam, Option.elim_some, ite_eq_left h, team]; rw [← h]
      · simp only [setTeam, Option.elim_some, ite_eq_right h]
  refine ⟨fun r x => Φ₀ (s x) r (vw ζ q x) (team q (gY x)), fun t r x => Φ₁ (s x) t r (gP x) (team q (gY x)),
    fun r x x' e e' => ?_, fun t r x x' e => ?_, fun x => ?_⟩
  -- After this round the referee knows the fixed data and the new digest.
  · have : lo x = lo x' := funext fun q' => by
      by_cases h : q'.1 < q.1
      · simp only [lo, ite_eq_left h]; exact e' q' (by omega)
      · simp only [lo, ite_eq_right h]
    simp only [s, this, e, e' q (Nat.lt_succ_self _)]
  -- The fixed data do not depend on the blocks of this team.
  · obtain ⟨eP, eY⟩ := off e
    have h1 : lo x = lo x' := funext fun q' => by
      by_cases h : q'.1 < q.1
      · simp only [lo, ite_eq_left h, vw, eP, earlier_team_unchanged e h]
      · simp only [lo, ite_eq_right h]
    have h2 : setTeam q (gY x) 0 = setTeam q (gY x') 0 := funext fun i => by
      rcases i with _ | i
      · exact eY none nofun
      · by_cases h : i.1 = q
        · simp only [setTeam, Option.elim_some, ite_eq_left h]
        · simp only [setTeam, Option.elim_some, ite_eq_right h]; exact eY _ fun c => h (congrArg Prod.fst (Option.some.inj c))
    simp only [s, h1, h2, eP]
    exact bl _ _ _ _ _ _ fun j hj => eY _ fun c => hj (congrArg Prod.snd (Option.some.inj c))
  · have := eq (s x) (gP x) (team q (gY x))
    simp only [s, back] at this
    rw [hg x]
    exact this

/-- A call for any member `σ` of a class. Up to cylinder intersections, `σ` times a lookup lies in the class of the next
round, with one more coefficient. -/
theorem round (q : Fin N) {e : ℕ} {σ : Table (Pt K f N T)} (hσ : Fil ζ c q e σ) (a : Fin K) :
    ∃ z : Table (Pt K f N T), Fil ζ c (q + 1) (e + 1) z ∧
      ProdSum (gH K f) (T * Rb) fun x => z x + σ x * leaf S a x := by
  obtain ⟨ι, _, t, W, ok, eq⟩ := hσ
  -- Make a call for each term of σ. The referee's parts gain one coefficient.
  choose Z G hZ hG id using fun i => round₀ hζ S q (ok i).2.2 a
  refine ⟨fun x => ∑ p : ι × Fin R, mon c ((q, p.2) :: t p.1) x * Z p.1 p.2 x,
    ⟨ι × Fin R, inferInstance, fun p => (q, p.2) :: t p.1, fun p => Z p.1 p.2,
      fun p => ⟨Nat.succ_le_succ (ok p.1).1, fun o ho => ?_, hZ _ _⟩, fun _ => rfl⟩, ?_⟩
  · rcases List.mem_cons.1 ho with rfl | ho
    · exact Nat.lt_succ_self _
    · exact ((ok _).2.1 o ho).trans (Nat.lt_succ_self _)
  -- What is left has one product for each player of the team and each of that player's coefficients.
  have sum : (fun x => (∑ p : ι × Fin R, mon c ((q, p.2) :: t p.1) x * Z p.1 p.2 x) + σ x * leaf S a x) =
      ∑ j : Fin T, ∑ r : Fin Rb,
          ((fun x => d j r (gY x (some (q, j)))) * fun x => ∑ i, mon c (t i) x * G i j r x : Table (Pt K f N T)) := by
    funext x
    have e₁ : σ x * leaf S a x = (∑ p : ι × Fin R, mon c ((q, p.2) :: t p.1) x * Z p.1 p.2 x) +
        ∑ i, ∑ j, ∑ r, d j r (gY x (some (q, j))) * (mon c (t i) x * G i j r x) := by
      rw [eq, sum_mul, Fintype.sum_prod_type, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_assoc, id i x, mul_add, mul_sum, mul_sum]
      refine congrArg₂ (· + ·) (sum_congr rfl fun r _ => ?_) (sum_congr rfl fun j _ => ?_)
      · (try dsimp only); rw [mon_cons]; ring
      · rw [mul_sum]; exact sum_congr rfl fun r _ => by ring
    (try beta_reduce)
    rw [e₁, add_add_cancel_left, sum_comm]
    simp only [Finset.sum_apply, Pi.mul_apply, mul_sum]
    exact sum_congr rfl fun j _ => sum_comm
  -- Its first factor is blind to the extra block, and its second to the player's block.
  rw [sum]
  refine (ProdSum.sum (n := Rb * (1 * 1)) univ fun j _ => (ProdSum.sum (n := 1 * 1) univ fun r _ =>
    (ProdSum.of_mem_Bl (j := none) fun x x' e => ?_).mul (ProdSum.of_mem_Bl (j := some (q, j)) fun x x' e => ?_)).mono
      (by simp)).mono (by simp)
  · exact congrArg (d j r) ((off e).2 _ nofun)
  · exact sum_congr rfl fun i _ => congrArg₂ (· * ·) (mon_blind_to_later_team e _ (ok i).2.1) (hG i j r x x' e)

/-- The same for the players' part `v + leaf S a` of a lookup, where `v` is the referee's part from the first round. -/
theorem call_on_players_part (q : Fin N) (hq : 1 ≤ q.1) {e : ℕ} {σ v : Table (Pt K f N T)} (hσ : Fil ζ c q e σ)
    (hv : Fil ζ c 1 1 v) (a : Fin K) :
    ∃ z : Table (Pt K f N T), Fil ζ c (q + 1) (e + 1) z ∧
      ProdSum (gH K f) (T * Rb) fun x => z x + σ x * (v x + leaf S a x) := by
  obtain ⟨z, hz, h⟩ := round hζ S q hσ a
  refine ⟨fun x => z x + σ x * v x, hz.add ((hσ.mono (Nat.le_succ _) le_rfl).mul (hv.mono (by omega) le_rfl)), ?_⟩
  have e : (fun x => z x + σ x * leaf S a x) = fun x => z x + σ x * v x + σ x * (v x + leaf S a x) := funext fun x => by
    rw [mul_add, add_assoc, add_add_cancel_left]
  rw [e] at h
  exact h

/-- One round. Expand `σ` over the fixed list of products of coefficients, and halve the degree in each term. The
coefficients are blind to the extra block, so they can join the cylinder intersections. -/
theorem step (Ha : OneHalving) (hT : 1 ≤ T * Rb) (q : Fin N) (hq : 1 ≤ q.1) {e A k : ℕ} (hA : (N * R + 1) ^ e ≤ 2 ^ A)
    {σ : Table (Pt K f N T)} (hσ : Fil ζ c q e σ) {v : Fin K → Table (Pt K f N T)} (hv : ∀ l, Fil ζ c 1 1 (v l))
    (hη : ∀ l, ProdSum (gH K f) (T * Rb) (v l + leaf S l)) (M : Finset (Fin K)) (hM : #M ≤ 2 * k + 1) :
    Low (gH K f) (fun l => v l + leaf S l) (Fil ζ c (q + 1) (e + K)) k (2 ^ A * (4 * (T * Rb)) ^ K)
      (σ * ∏ l ∈ M, (v l + leaf S l)) := by
  -- Write σ as a sum of products of coefficients times functions W r that the referee knows.
  obtain ⟨E, hE, ex⟩ := Fil.expand (ζ := ζ) (c := c) (n := q) hA
  obtain ⟨W, det, eq⟩ := ex σ hσ
  -- Calls give the tables z with which the degree is halved, for each W r.
  choose z hz p using fun r l => call_on_players_part hζ S q hq (Fil.ofDet (c := c) (det r)) (hv l) l
  have low := fun r => Ha _ _ _ (gH K f) (fun l => v l + leaf S l) (z r) (Fil ζ c (q + 1)) Fil.graded (W r) 0 (0 + 1)
    (T * Rb) k M ((Fil.ofDet (det r)).mono (Nat.le_succ _) le_rfl) (hz r) hT hη (p r) hM
  unfold Low at low
  choose co B hco zero hB id using low
  -- Multiply by the products of coefficients again, and add up.
  let Mn (r : Fin (2 ^ A)) : Table (Pt K f N T) := mon c (E r)
  have hs : σ = ∑ r, Mn r * W r := funext fun x => by rw [eq, Finset.sum_apply]; rfl
  refine ⟨fun M' => ∑ r, Mn r * co r M', ∑ r, Mn r * B r, fun M' => ?_, fun M' h => sum_eq_zero fun r _ => by
    rw [zero r M' h, mul_zero], ?_, ?_⟩
  · refine (Fil.sum univ fun r _ =>
      ((((Fil.ofMon (hE r)).mono (Nat.le_succ _) le_rfl).mul (hco r M')).mono le_rfl ?_)).congr fun x => ?_
    · simp
    · beta_reduce
      rw [Finset.sum_apply]; rfl
  · refine (ProdSum.sum univ fun r _ => (ProdSum.of_mem_Bl (j := none) (T := Mn r) fun x x' e => mon_spare e _).mul
      (hB r)).mono ?_
    simp
  · rw [hs, sum_mul]
    simp only [mul_assoc, id, mul_add (Mn _), sum_add_distrib, sum_mul]
    congr 1
    simp only [mul_sum]
    exact sum_comm

end Pke.Halving.GameStep

namespace Pke.Halving
open GameStep Finset Function Pke.Keys Pke.BiasedNoise.Node

/-- A sum of products can be filled up with zero terms. -/
theorem GameStep.sum_mul_extend_zero {α β : Type} [Fintype α] [Fintype β] {e : α → β} (he : Injective e)
    (f g : α → F2) :
    ∑ r, f r * g r = ∑ r, extend e f 0 r * extend e g 0 r :=
  Fintype.sum_of_injective e he _ _ (fun i hi => by rw [extend_apply' f _ _ hi]; exact zero_mul _)
    fun i => by rw [he.extend_apply, he.extend_apply]

/-- Bounds the number of products of at most `(Q + 1) K` coefficients, when each of `Q + 1` digests has `2 ^ a` of
them. -/
theorem GameStep.lists {Q a K e : ℕ} (he : e ≤ (Q + 1) * K) :
    ((Q + 1) * 2 ^ a + 1) ^ e ≤ 2 ^ ((Q + 1) * K * (a + Q + 1)) := by
  have h1 : (Q + 1) * 2 ^ a ≤ 2 ^ Q * 2 ^ a := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
  have h2 : (Q + 1) * 2 ^ a + 1 ≤ 2 ^ (a + Q + 1) := by
    have := Nat.two_pow_pos (a + Q)
    rw [← pow_add, add_comm Q a] at h1
    rw [pow_succ]; omega
  refine (Nat.pow_le_pow_left h2 e).trans ?_
  rw [← pow_mul, mul_comm]
  exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ he)

/-- Bounds the number of cylinder intersections that all `Q` rounds produce. -/
theorem GameStep.count {Q K A T b : ℕ} :
    Q * (2 ^ K * (2 ^ A * (4 * (T * 2 ^ b)) ^ K)) ≤ 2 ^ (Q + A + K * (b + T + 3)) := by
  have h1 : 4 * (T * 2 ^ b) ≤ 2 ^ (b + T + 2) :=
    calc _ ≤ 4 * (2 ^ T * 2 ^ b) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)
      _ = _ := by rw [pow_add, pow_add]; ring
  calc _ ≤ 2 ^ Q * (2 ^ K * (2 ^ A * (2 ^ (b + T + 2)) ^ K)) :=
        Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 K)))
    _ = _ := by
        rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
        exact congrArg (2 ^ ·) (by ring)

/-- After `Q` rounds of halving, what remains beside cylinder intersections is known to the referee up to coefficients.
The first part has a term for each product of coefficients and each value of the `Q + 1` digests. -/
theorem gameSt (S0 : ExpansionBeforeHalving) (Ha : OneHalving) (Ro : RepeatedHalving) : ManyLookups :=
  fun K f T m a b Q A B hT hK ⟨ζ, c, d, hζ⟩ hA hB => by
  classical
  have pw {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  have one : 1 ≤ T * 2 ^ b := Nat.mul_pos hT (Nat.two_pow_pos b)
  -- The first factors of the referee's part: a product of coefficients times the indicator of a value of all the
  -- digests.
  obtain ⟨E, -, ex⟩ := Fil.expand (ζ := ζ) (c := c) (N := Q + 1) (n := Q + 1) (lists (a := a) (K := K) le_rfl)
  obtain ⟨em⟩ : Nonempty ((Fin (Q + 1) → V m) × Fin (2 ^ ((Q + 1) * K * (a + Q + 1))) ↪ Fin (2 ^ A)) :=
    Function.Embedding.nonempty_of_card_le (by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
      rw [← pow_mul, ← pow_add, mul_comm m]
      exact pw hA)
  let Z (x : Pt K f (Q + 1) T → F2) : Fin (Q + 1) → V m := fun q => vw ζ q x
  refine ⟨fun r p y => extend em (fun i => (if Z (enc p y) = i.1 then 1 else 0) * mon c (E i.2) (enc p y)) 0 r,
    fun Φ S => ?_⟩
  -- The first team splits each lookup into the referee's part v l and the players' part.
  choose v hv hη using fun l => GameStep.round hζ S 0 (e := 0) (Fil.const 1) l
  simp only [one_mul] at hη
  have start := S0 _ _ _ (gH K f) (fun l => v l + leaf S l) v (Fil ζ c 1) Fil.graded hv Φ
  -- Each of the other Q teams halves the degree in the players' parts.
  obtain ⟨B', hB', fil⟩ := Ro _ _ _ (gH K f) (fun l => v l + leaf S l) (fun q => Fil ζ c (q + 1) ((q + 1) * K)) Q
    (2 ^ ((Q + 1) * K * (a + Q + 1)) * (4 * (T * 2 ^ b)) ^ K) (fun _ => Fil.const 0) (fun _ _ _ h h' => h.add h')
    (fun q hq σ hσ k M hM => by
      have := step hζ S Ha one ⟨q + 1, by omega⟩ (Nat.le_add_left 1 q)
        (lists (Nat.mul_le_mul_right K (show q + 1 ≤ Q + 1 by omega))) hσ hv hη M hM
      rwa [show (q + 1) * K + K = (q + 1 + 1) * K by ring] at this)
    (by rwa [Fintype.card_fin]) _ (by simpa only [Fintype.card_fin, zero_add, one_mul] using start)
  rw [Fintype.card_fin] at hB'
  -- The cylinder intersections are the players' part. The rest expands into functions W of the digests and the blocks.
  obtain ⟨g, free, e⟩ := (hB'.mono (count.trans (pw hB))).exists_fin
  obtain ⟨W₀, det, sum⟩ := ex _ fil
  choose W hW using fun r => factor (fun x : Pt K f (Q + 1) T → F2 => (Z x, gY x)) _ fun x x' e =>
    det r x x' (congrArg Prod.snd e) fun q _ => congrFun (congrArg Prod.fst e) q
  refine ⟨fun r y => extend em (fun i => W i.2 (i.1, y)) 0 r, fun ι i p y => g ι i (enc p y),
    fun ι i p y y' h => free ι i _ _ fun c hc => ?_, fun p y => ?_⟩
  · rcases c with c | ⟨j, b⟩
    · rfl
    · exact congrFun (h j fun e => hc (e ▸ mem_image.2 ⟨b, mem_univ _, rfl⟩)) b
  · have h := sum (enc p y)
    rw [e, Pi.add_apply, Finset.sum_apply] at h
    simp only [Finset.prod_apply, hW, Pi.add_apply, add_add_cancel_left] at h
    have h2 : ∑ i : (Fin (Q + 1) → V m) × Fin (2 ^ ((Q + 1) * K * (a + Q + 1))),
        (if Z (enc p y) = i.1 then 1 else 0) * mon c (E i.2) (enc p y) * W i.2 (i.1, y) =
        ∑ r, mon c (E r) (enc p y) * W r (Z (enc p y), gY (enc p y)) := by
      rw [Fintype.sum_prod_type]
      refine (sum_eq_single_of_mem (Z (enc p y)) (mem_univ _) fun ξ _ ne => sum_eq_zero fun r _ => ?_).trans
        (sum_congr rfl fun r _ => ?_)
      · rw [ite_eq_right ne.symm, zero_mul, zero_mul]
      · rw [ite_eq_left rfl, one_mul]; rfl
    beta_reduce
    rw [← sum_mul_extend_zero em.injective, h2, ← h]
    exact (add_add_cancel_right ..).symm

end Pke.Halving
