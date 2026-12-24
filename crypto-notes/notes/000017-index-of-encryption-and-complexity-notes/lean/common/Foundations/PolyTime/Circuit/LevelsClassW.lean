import Foundations.PolyTime.Circuit.Levels
import Foundations.PolyTime.Circuit.Simulation

/-! Threshold gates over polynomially many leaves belong to the class W, for any depth and fan-in: one gate
of the class covers as many levels as its fan-in permits, and a tree of adders simulates one further level. -/

noncomputable section

namespace Pke.Align.Levels

open Pke.Unif Filter

universe u

variable {α : Type u} {e : α → Tree} {N : α → Type} [∀ a, Coded (N a)] [∀ a, Fintype (N a)]
  {m b i k t : α → ℕ} {L : ∀ a, Levels (N a) (m a)} {v : ∀ a, N a} {c : ℕ}

/-- One level is simulated by a tree of adders. -/
theorem uW_climb_one (hL : Computed e L) (hb : PTime e b) (hi : PTime e i) (hv : PTime e v) (hk : PTime e k)
    (hc : 1 ≤ c) (pos : ∀ a, 0 < k a ^ c) (digits : ∀ a, k a * (Nat.log 2 (k a ^ c) + 1) ≤ t a) (le : ∀ a, i a ≤ 1)
    (fan : ∀ a, 0 < i a → m a ≤ k a ^ c) :
    UW e (fun a y => (L a).climb (b a) y (i a) (v a)) c (fun a => k a ^ c * (Nat.log 2 (k a ^ c) + 1)) t := by
  obtain ⟨hm, hθ, hchild⟩ := hL
  have hN := hθ.listed
  refine UW.branch (c := fun a => i a = 0) (by ptime) (by ptime)
    ((UAffine.uW (f := fun p y => y (v p.1)) (by ptime) (by ptime)).congr fun p y => by rw [p.2, climb]) ?_
  have top := uW_threshold (e := sub e fun a => ¬i a = 0) (ι := fun p => Fin (m p.1)) (k := fun p => k p.1)
    (m := fun p => t p.1) (by ptime) (by ptime) (fun p => by simpa using fan _ (Nat.pos_of_ne_zero p.2))
    (fun _ => pos _) (fun _ => digits _) hc (neg := fun _ => 0) (θ := fun p => (L p.1).θ (v p.1)) (by ptime) (by ptime)
  refine (top.comp_affine (f := fun p y l => y ((L p.1).child (b p.1) (v p.1) l)) (by ptime) (by ptime)).congr
    fun p y => ?_
  rw [show i p.1 = 1 by have := p.2; have := le p.1; omega]
  rfl

/-- One level is simulated by a tree of adders, and `l` further levels by a single gate. -/
theorem uW_climb_round (hL : Computed e L) (hb : PTime e b) (hi : PTime e i) (hv : PTime e v) {l : α → ℕ}
    (hl : PTime e l) (hk : PTime e k) (hc : 1 ≤ c) (pos : ∀ a, 0 < k a ^ c)
    (digits : ∀ a, k a * (Nat.log 2 (k a ^ c) + 1) ≤ t a) (le : ∀ a, i a ≤ l a + 1)
    (fan : ∀ a, 0 < i a → m a ≤ k a ^ c) (fan' : ∀ a, ∀ j ≤ l a, m a ^ j ≤ t a) (one : ∀ a, 1 ≤ t a) :
    UW e (fun a y => (L a).climb (b a) y (i a) (v a)) (c + 1)
      (fun a => t a * (k a ^ c * (Nat.log 2 (k a ^ c) + 1))) t := by
  classical
  have hN := hL.θ.listed
  let low (a) : ℕ := i a - l a
  let s (a) := (L a).below (b a + low a) (i a - low a) (v a)
  have hlow : PTime e low := hi.subNat hl
  have hs : PTime e s := .app _ _ (hL.below (hb.addNat hlow) (hi.subNat hlow)) hv
  have card (a) : (s a).card ≤ t a := (card_below_le ..).trans (fan' _ _ (by unfold low; omega))
  have args := UW.pi_finset (f := fun a w y => (L a).climb (b a) y (low a) w)
    (n := fun a => k a ^ c * (Nat.log 2 (k a ^ c) + 1)) (m := t) (by ptime) hs
    (uW_climb_one (hL.pull _ (by ptree)) (by ptime) (by ptime) (by ptime) (by ptime) hc (fun _ => pos _)
      (fun _ => digits _) (fun p => by have := le p.1.1; unfold low; omega)
      fun p h => fan _ (h.trans_le (Nat.sub_le ..)))
  refine ((args.mono le_rfl (fun a => Nat.mul_le_mul_right _ (card a)) fun _ => le_rfl).gate_cube
    (φ := fun a y => (L a).climb (b a + low a) (fun w => if h : w ∈ s a then y ⟨w, h⟩ else 0) (i a - low a) (v a))
    (.coeFinset hs) (.app _ _ ((hL.pull _ ptree_ext).climb (by ptime) (by ptime) (by ptime)) hv.weaken)
    (fun a => by simpa using card a) fun a => Nat.mul_pos (one a) (Nat.mul_pos (pos a) (Nat.succ_pos _))).congr
    fun a y => ?_
  have : i a = low a + (i a - low a) := by unfold low; omega
  conv_lhs => rw [this, climb_add]
  exact climb_congr _ fun w hw => by simp [show w ∈ s a from hw]

/-- The depth is at most `A` times the number of levels covered by one gate and one tree of adders. -/
private theorem depth_le {m d t A : ℕ} (h : (m + 2) ^ d ≤ t ^ A) : d ≤ A * (Nat.log (m + 2) t + 1) := by
  refine (Nat.pow_le_pow_iff_right (by omega : 1 < m + 2)).1 (h.trans ?_)
  rw [Nat.mul_comm]
  exact pow_le_pow_mul (Nat.lt_pow_succ_log_self (by omega) t).le A

/-- Levels of polynomial size belong to the class W. In each round, the values of the descendants of `v` at
one level are computed from the values at a lower level. -/
theorem exists_uW_climb (A : ℕ) : ∃ t₀ : ℕ, ∀ ⦃α : Type u⦄ ⦃e : α → Tree⦄ ⦃N : α → Type⦄ [∀ a, Coded (N a)]
    [∀ a, Fintype (N a)] ⦃m d t : α → ℕ⦄ ⦃L : ∀ a, Levels (N a) (m a)⦄ ⦃v : ∀ a, N a⦄, Computed e L → PTime e d →
    PTime e t → PTime e v → (∀ a, t₀ ≤ t a ∧ (m a + 2) ^ d a ≤ t a ^ A) →
    UW e (fun a y => (L a).climb 0 y (d a) (v a)) (A * (2 * A + 2)) (fun a => t a ^ (2 * A + 2)) t := by
  classical
  let c := 2 * A + 1
  have large : ∀ᶠ t : ℕ in atTop, 1 ≤ t ∧ t ^ A ≤ t.sqrt ^ c ∧ t.sqrt * (Nat.log 2 (t.sqrt ^ c) + 1) ≤ t ∧
      t.sqrt ^ c * (Nat.log 2 (t.sqrt ^ c) + 1) ≤ t ^ (A + 1) := by
    unfold c
    refine (eventually_ge_atTop 1).and (.and ?_ (.and ?_ ?_)) <;> growth
  obtain ⟨t₀, large⟩ := eventually_atTop.1 large
  refine ⟨t₀, fun α e N _ _ m d t L v hL hd ht hv h => ?_⟩
  have hm := hL.fanIn
  have hN := hL.θ.listed
  let k (a) := Nat.log (m a + 2) (t a)
  have hk : PTime e k := by unfold k; ptime
  choose one big digits width using fun a => large (t a) (h a).1
  have power (a) {j l n} (hj : j ≤ l) (hn : (m a + 2) ^ l ≤ n) : m a ^ j ≤ n :=
    ((Nat.pow_le_pow_left (Nat.le_add_right _ 2) j).trans (Nat.pow_le_pow_right (by omega) hj)).trans hn
  let lev (r a) := min (r * (k a + 1)) (d a)
  let s (r a) := (L a).below (lev r a) (d a - lev r a) (v a)
  have hlev (r) : PTime e (lev r) := by unfold lev; ptime
  have hs (r) : PTime e (s r) := .app _ _ (hL.below (hlev r) (hd.subNat (hlev r))) hv
  have stage (r : ℕ) : UW e (fun a y w => if w ∈ s r a then (L a).climb 0 y (lev r a) w else 0) (r * (c + 1))
      (fun a => t a ^ (c + 1)) t := by
    induction r with
    | zero =>
      have := hs 0
      exact (UAffine.uW (f := fun a y w => if w ∈ s 0 a then y w else 0) (by ptime) (by ptime)).congr
        fun a y => by simp [lev, climb]
    | succ r ih =>
      have low := hlev r
      have high := hlev (r + 1)
      have members := hs (r + 1)
      have step (a) : lev r a ≤ lev (r + 1) a ∧ lev (r + 1) a ≤ lev r a + (k a + 1) ∧ lev (r + 1) a ≤ d a := by
        simp only [lev, Nat.succ_mul]
        omega
      have round := UW.pi_finset (f := fun a w y => (L a).climb (lev r a) y (lev (r + 1) a - lev r a) w)
        (n := fun a => t a * ((t a).sqrt ^ c * (Nat.log 2 ((t a).sqrt ^ c) + 1))) (m := t) (by ptime) members
        (uW_climb_round (l := fun p => k p.1.1) (hL.pull _ (by ptree)) (by ptime) (by ptime) (by ptime) (by ptime)
          (by ptime) (Nat.le_add_left 1 _) (fun _ => (Nat.pow_pos (one _)).trans_le (big _)) (fun _ => digits _)
          (fun p => by have := step p.1.1; omega)
          (fun p pos => (pow_one _).ge.trans (power _ (by have := step p.1.1; omega) ((h _).2.trans (big _))))
          (fun p j hj => power _ hj (Nat.pow_log_le_self _ (Nat.ne_of_gt (one _)))) fun _ => one _)
      have spread : UAffine e fun a (y : s (r + 1) a → F2) w => if h : w ∈ s (r + 1) a then y ⟨w, h⟩ else 0 := by
        ptime
      rw [Nat.succ_mul, add_comm (r * _)]
      refine (((spread.comp_uW round).mono le_rfl (fun a => ?_) fun _ => le_rfl).comp ih).congr fun a y => ?_
      · exact (Nat.mul_le_mul ((card_below_le ..).trans (power a (Nat.sub_le ..) (h a).2))
          (Nat.mul_le_mul_left _ (width a))).trans_eq (by ring)
      · funext w
        obtain ⟨le, -, le'⟩ := step a
        split_ifs with hw
        · conv_lhs => rw [← Nat.add_sub_cancel' le, climb_add, Nat.zero_add]
          refine climb_congr _ fun u hu => (ite_eq_left ?_).symm
          have := below_subset _ (by rwa [Nat.add_sub_cancel' le]) hu
          rwa [show lev (r + 1) a - lev r a + (d a - lev (r + 1) a) = d a - lev r a by omega] at this
        · rfl
  refine (UAffine.comp_uW (g := fun a y => y (v a)) (by ptime) (stage A)).congr fun a y => ?_
  simp [s, lev, k, min_eq_right (depth_le (h a).2), below]

end Pke.Align.Levels
