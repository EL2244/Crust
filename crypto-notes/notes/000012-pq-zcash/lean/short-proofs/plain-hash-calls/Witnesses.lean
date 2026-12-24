import HalfStepChecks
import FalseRowRounds
import FieldGenerator
/-! BLAKE3 test vectors for `Half.run`, an instance of `falseRowBound`, and variants of the statements that are false. -/
open Finset Polynomial
namespace HashRowRounds

/-! One compression of BLAKE3, as 112 half-steps. -/
def iv : List (BitVec 32) := [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19]
def gs : List (Fin 16 × Fin 16 × Fin 16 × Fin 16) :=
  [(0,4,8,12),(1,5,9,13),(2,6,10,14),(3,7,11,15),(0,5,10,15),(1,6,11,12),(2,7,8,13),(3,4,9,14)]
def perm : List ℕ := [2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8]
def sched (m : List (BitVec 32)) : ℕ → List (Half 32)
  | 0 => []
  | k + 1 => (gs.zipIdx.flatMap fun (g, i) => [⟨g.1, g.2.1, g.2.2.1, g.2.2.2, m.getD (2 * i) 0, 16, 12⟩,
      ⟨g.1, g.2.1, g.2.2.1, g.2.2.2, m.getD (2 * i + 1) 0, 8, 7⟩]) ++ sched (perm.map fun j => m.getD j 0) k
def tab (v : St 32) : List (BitVec 32) := List.ofFn v
def b3 (m : List (BitVec 32)) (len : BitVec 32) : List (BitVec 32) :=
  let v := (sched m 7).foldl (fun v s => tab (s.run fun i => v.getD i 0)) (iv ++ iv.take 4 ++ [0, 0, len, 11])
  (List.range 8).map fun i => v.getD i 0 ^^^ v.getD (i + 8) 0
/-- The empty input: af1349b9 f5f9a1a6 a0404dea 36dcc949 9bcb25c9 adc112b7 cc9a93ca e41f3262, little-endian words -/
theorem blake3_empty : b3 [] 0 =
    [0xb94913af, 0xa6a1f9f5, 0xea4d40a0, 0x49c9dc36, 0xc925cb9b, 0xb712c1ad, 0xca939acc, 0x62321fe4] := by decide +kernel
/-- "abc": 6437b3ac 38465133 ffb63b75 273a8db5 48c55846 5d79db03 fd359c6c d5bd9d85 -/
theorem blake3_abc : b3 [0x636261] 3 =
    [0xacb33764, 0x33514638, 0x753bb6ff, 0xb58d3a27, 0x4658c548, 0x03db795d, 0x6c9c35fd, 0x859dbdd5] := by decide +kernel

variable {F : Type} [Field F]
lemma off_meet [Fintype F] {d : ℕ} (hd : d < Fintype.card F) {p : F → Prop} (h : Off d p) : ∃ y, p y := by
  classical
  obtain ⟨B, hB, g⟩ := h
  obtain ⟨y, -, hy⟩ := exists_mem_notMem_of_card_lt_card (s := B) (t := univ) (by rw [card_univ]; omega)
  exact ⟨y, g y hy⟩
lemma meet' [Fintype F] {M : Type} {d : ℕ} (hd : d < Fintype.card F) {p q : M → F → Prop} (h : cheat' M d p) (g : honest' M d q) :
    ∃ a y, p a y ∧ q a y := let ⟨a, g⟩ := g; let ⟨y, h⟩ := off_meet hd (h a); ⟨a, y, h, g y⟩
lemma eqs_meet [Fintype F] (hd : 3 < Fintype.card F) (m : ℕ) : ∀ (r : ℕ → F) (c : F) (K K' : F → (ℕ → F) → Prop),
    eqs cheat' m r c K → eqs honest' m r c K' → ∃ c ys, K c ys ∧ K' c ys := by
  induction m with
  | zero => exact fun r c K K' h g => ⟨_, _, h, g⟩
  | succ m ih =>
    intro r c K K' h g
    obtain ⟨a, y, h, g⟩ := meet' hd h g
    obtain ⟨c, ys, h, g⟩ := ih _ _ _ _ h g
    exact ⟨_, _, h, g⟩
/-- The two games exclude each other in a field with more than 189 elements: the soundness game is not trivially won. -/
theorem front0_excl [Fintype F] (hd : 189 < Fintype.card F) {D : Finset F} {η κ : F} {m r v L}
    (h : front0 D η κ m r v L cheat' (· ≠ ·)) (g : front0 D η κ m r v L honest' (· = ·)) : False := by
  obtain ⟨_, _, h, g⟩ := meet' hd h g
  obtain ⟨_, _, h, g⟩ := eqs_meet (by omega) _ _ _ _ _ h g
  obtain ⟨_, _, h, g⟩ := meet' (by omega) h g
  exact h g

abbrev K := GaloisField 2 192
noncomputable instance : Fintype K := Fintype.ofFinite K
lemma cardK : Fintype.card K = 2 ^ 192 := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 192 (by norm_num)
lemma exD : ∃ D : Finset K, D.card = 64 :=
  let ⟨D, _, h⟩ := exists_subset_card_eq (s := (univ : Finset K)) (n := 64) (by rw [card_univ, cardK]; norm_num); ⟨D, h⟩

/-- `falseRowBound` in GF(2^192), with the two end conditions on P as parameters. -/
def FRB (e0 e64 : Prop → Prop) : Prop := ∀ (x : K), x ^ 64 = x ^ 4 + x ^ 3 + x + 1 → ∀ (D : Finset K) (v : Fin 8 → ℕ → K[X])
  (c : Fin 3 → ℕ → K[X]), D.card = 64 → (∀ i k, (v i k).natDegree ≤ 63) → (∀ i k, (c i k).natDegree ≤ 63) →
  ∀ ω ∈ D, ∀ A B C' P Q : Bits, e0 (P 0 = 0) → e64 (P 64 = 0) →
  (∀ j < 64, (v 0 (64 * 0 + j)).eval ω = algebraMap _ K (A j) ∧ (v 1 (64 * 0 + j)).eval ω = algebraMap _ K (B j) ∧
    (c 0 (64 * 0 + j)).eval ω = algebraMap _ K (C' j) ∧ (v 6 (64 * 0 + j)).eval ω = algebraMap _ K (P j) ∧
    (v 7 (64 * 0 + j)).eval ω = algebraMap _ K (Q j)) → ¬ (∀ j < 64, row A B C' P Q j = 0) →
  Off (3 * 2 ^ 0) (after x D 0 v c 0 cheat' (· ≠ ·))
theorem frb_true : FRB id id := fun x hx D v c hD hv hc ω hω A B C' P Q a b h hE =>
  falseRowBound 0 0 (modulus hx).1 hD hv hc hω (hi := 0) (by norm_num) ⟨a, b, h⟩ fun z => hE z.1

/-- False without P 64 = 0. -/
theorem no_top_false : ¬ FRB id fun _ => True := by
  intro h
  obtain ⟨x, hx⟩ := root_192
  obtain ⟨D, hD⟩ := exD
  obtain ⟨ω, hω⟩ : D.Nonempty := card_pos.1 (by omega)
  have := h x hx D 0 0 hD (by simp) (by simp) ω hω 0 0 0 (fun j => if j = 64 then 1 else 0) (fun j => if j = 64 then 1 else 0)
    (by simp) trivial (fun j hj => by simp [hj.ne]) fun z => by simpa [row] using z 63 (by norm_num)
  obtain ⟨ρ, s⟩ := off_meet (by rw [cardK]; norm_num) this
  exact front0_excl (by rw [cardK]; norm_num) s.2 (false_row_rounds_complete 0 0 (modulus hx).1 hD (by simp) (by simp)
    (fun ω _ hi _ => ⟨⟨0, 0, 0, 0, 0, by simp [Holds], by simp [row]⟩, by simp [pack, lane1], by simp [pack, lane2]⟩) ρ).2

/-- Without P 0 = 0 false rows cancel, as x⁻¹ + 1 = x^63 + x^3 + x^2. -/
theorem no_bottom_false : ¬ FRB (fun _ => True) id := by
  intro h
  obtain ⟨x, hx⟩ := root_192
  obtain ⟨D, hD⟩ := exD
  obtain ⟨ω, hω⟩ : D.Nonempty := card_pos.1 (by omega)
  let v : Fin 8 → ℕ → K[X] := fun i k => if (i = 6 ∨ i = 7) ∧ k = 0 then 1 else 0
  let c : Fin 3 → ℕ → K[X] := fun i k => if i = 0 ∧ (k = 63 ∨ k = 3 ∨ k = 2) then 1 else 0
  have hv : ∀ i k, (v i k).natDegree ≤ 63 := fun i k => by simp only [v]; split_ifs <;> simp
  have hc : ∀ i k, (c i k).natDegree ≤ 63 := fun i k => by simp only [c]; split_ifs <;> simp
  have := h x hx D v c hD hv hc ω hω 0 0 (fun k => if k = 63 ∨ k = 3 ∨ k = 2 then 1 else 0) (fun j => if j = 0 then 1 else 0)
    (fun j => if j = 0 then 1 else 0) trivial (by simp) (fun j hj => by
      simp only [v, c]; refine ⟨by simp, by simp, ?_, ?_, ?_⟩ <;> simp <;> split_ifs <;> simp) fun z => by
      simpa [row] using z 0 (by norm_num)
  obtain ⟨ρ, s⟩ := off_meet (by rw [cardK]; norm_num) this
  obtain ⟨k, -, e⟩ := hstar_split (v := v) (c := c) 0 (modulus hx).1
  have x0 : x ≠ 0 := by rintro rfl; simp at hx
  refine front0_excl (by rw [cardK]; norm_num) s.2 (front_complete _ _ _ _ _ _ _ 0 hD hv (cL_deg hc _) fun u _ => ?_).2
  rw [e]
  have t : (2 : K) = 0 := CharTwo.two_eq_zero
  have p0 : pack x (lane0 x v c u) 0 = 0 := by
    have : ∀ j, x ^ j * lane0 x v c u (64 * 0 + j) = (if j = 0 then 1 + x⁻¹ else 0) + ((if j = 63 then x ^ 63 else 0) +
        (if j = 3 then x ^ 3 else 0) + if j = 2 then x ^ 2 else 0) := fun j => by
      simp only [lane0, v, c]
      by_cases a : j = 0 <;> by_cases b : j = 63 <;> by_cases d : j = 3 <;> by_cases f : j = 2 <;> simp_all
    simp only [pack, this, sum_add_distrib, sum_ite_eq', mem_range]
    norm_num
    field_simp
    linear_combination hx + (x ^ 4 + x ^ 3 + x + 1) * t
  simp [ext, eqw, p0, pack, lane1, lane2, v, c]
  right; simpa [pack] using p0

lemma meet [Fintype F] {d : ℕ} (hd : d < Fintype.card F) {p q : F → F → F → Prop} (h : cheat d p) (g : honest d q) :
    ∃ a b y, p a b y ∧ q a b y := let ⟨a, b, g⟩ := g; let ⟨y, h⟩ := off_meet hd (h a b); ⟨a, b, y, h, g y⟩
lemma sums_meet [Fintype F] (hd : 2 < Fintype.card F) (m : ℕ) : ∀ (c : F) (K K' : F → (ℕ → F) → Prop),
    sums cheat m c K → sums honest m c K' → ∃ c ys, K c ys ∧ K' c ys := by
  induction m with
  | zero => exact fun c K K' h g => ⟨_, _, h, g⟩
  | succ m ih =>
    intro c K K' h g
    obtain ⟨a, b, y, h, g⟩ := meet hd h g
    obtain ⟨c, ys, h, g⟩ := ih _ _ _ h g
    exact ⟨_, _, h, g⟩
lemma halves_meet [Fintype F] (hd : 2 < Fintype.card F) (v : F) (m : ℕ) : ∀ (c : F) (K K' : F → (ℕ → F) → Prop),
    halves cheat v m c K → halves honest v m c K' → ∃ c ys, K c ys ∧ K' c ys := by
  induction m with
  | zero => exact fun c K K' h g => ⟨_, _, h, g⟩
  | succ m ih =>
    intro c K K' h g
    obtain ⟨a, b, y, h, g⟩ := meet (by omega) h g
    obtain ⟨c, ys, h, g⟩ := ih _ _ _ h g
    exact ⟨_, _, h, g⟩

/-- `table_sound` is false if the coefficients need not be bits. -/
theorem no_bits_false : ¬ ∀ (β : Unit → ℕ → K) (x : K) (Hi : ℕ → ℕ → K) (ν : ℕ → K) (c : K), Dual 6 x Hi →
    c ≠ ∑ i ∈ range (2 ^ 6), ν i * ∑ p ∈ (univ : Finset Unit), 1 * β p i + 0 →
    stepR univ (fun _ => 1) β 6 x Hi ν 0 cheat (· ≠ ·) c := by
  intro h
  obtain ⟨x, hx⟩ := root_192
  obtain ⟨Hi, -, hD⟩ := (modulus hx).2
  have x0 : x ≠ 0 := by rintro rfl; simp at hx
  have s := h (fun _ i => if i = 0 then x else 0) x Hi (fun i => if i = 0 then 1 else 0) 0 hD (by simpa using x0.symm)
  have g := table_complete (univ : Finset Unit) (fun _ => (1 : K)) (fun _ i => if i = 1 then 1 else 0) 6 x Hi
    (fun i => if i = 0 then 1 else 0) 0 (fun _ i => by split_ifs <;> simp) hD
  rw [show (∑ i ∈ range (2 ^ 6), (if i = 0 then (1 : K) else 0) * ∑ p ∈ (univ : Finset Unit), 1 * (if i = 1 then (1 : K) else 0)) + 0 = 0 by simp] at g
  obtain ⟨_, _, s, g⟩ := sums_meet (by rw [cardK]; norm_num) _ _ _ _ s g
  obtain ⟨_, _, s, g⟩ := halves_meet (by rw [cardK]; norm_num) _ _ _ _ _ s g
  exact s (by simpa using g)
#print axioms blake3_empty
#print axioms blake3_abc
#print axioms frb_true
#print axioms no_top_false
#print axioms no_bottom_false
#print axioms no_bits_false
end HashRowRounds
