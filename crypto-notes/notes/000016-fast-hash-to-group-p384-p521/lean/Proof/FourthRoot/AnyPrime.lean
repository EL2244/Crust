import Proof.FirstPoint
import Proof.FourthRoot.Inverse
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! # The fourth-root map for every p = 3 mod 4

The sign σ is 1 for p = 7 mod 8 and -1 for p = 3 mod 8, and c^2 = 2σ. The primitive is any function that gives z and
r with z^2 = s or -s and r^2 q = z. -/
namespace HashToGroup.Proof
open NistP Finset
open scoped Classical

variable {C : Curve}

/-- What the map asks of its primitive. -/
def IsNestedRoot (ρ : C.F → C.F → C.F × C.F) : Prop :=
  ∀ s q, s ≠ 0 → q ≠ 0 → ((ρ s q).1 ^ 2 = s ∨ (ρ s q).1 ^ 2 = -s) ∧ (ρ s q).2 ^ 2 * q = (ρ s q).1

/-- Constants of the fourth-root map for any p = 3 mod 4. -/
structure ConstsAny (C : Curve) extends Consts C where
  B : C.F
  Binv : C.F
  K : C.F
  σ : C.F
  c : C.F
  B_eq : 12 * B = C.b
  Binv_eq : B * Binv = 1
  K_eq : K = -3 * Binv ^ 2
  σ_eq : σ = 1 ∨ σ = -1
  c_sq : c ^ 2 = 2 * σ

namespace ConstsAny
variable (k : ConstsAny C) (ρ : C.F → C.F → C.F × C.F)

/-- Line 3. -/
def q (s : C.F) : C.F :=
  k.B * (((1 - s) ^ 2 + 16 * s) ^ 3 + k.K * s * (1 - s) * (1 - s) ^ 3)

/-- Line 5. -/
noncomputable def first (sq : Prop) (u v z : C.F) : C.F × C.F × C.F :=
  let x := if sq then k.x0 + k.eta * u ^ 2 else k.toConsts.x1 * u ^ 2 - k.eta
  let j := if sq then 1 else u
  (x * j * v, z, j ^ 3 * v)

/-- Lines 6 and 7. -/
noncomputable def second (sq : Prop) (s z r : C.F) : C.F × C.F × C.F :=
  let l := 1 - s
  let n := l ^ 2 + 16 * s
  let m := if sq then 1 else l + 4 * k.σ * z
  let d := if sq then 0 else k.K * s * l
  let e := (if sq then 1 + z else k.c * (1 - k.σ * z)) * m
  let f := r * e
  ((n * m ^ 2 + d * l) * f, m ^ 3 - d, k.Binv * z * e ^ 2 * f)

/-- Lines 1 to 7. -/
noncomputable def parts (u v : C.F) : (C.F × C.F × C.F) × (C.F × C.F × C.F) :=
  let v := if v = 0 then 1 else v
  let s := g C (k.x0 + k.eta * u ^ 2) * v ^ 2
  let zr := ρ s (k.q s)
  let sq := zr.1 ^ 2 = s
  let r := if odd u then -zr.2 else zr.2
  (k.first sq u v zr.1, k.second sq s zr.1 r)

/-- Lines 1 to 8. -/
noncomputable def code (u v : C.F) : C.F × C.F × C.F := addProj (k.parts ρ u v).1 (k.parts ρ u v).2

/-- The map. -/
noncomputable def map (uv : C.F × C.F) : C.Point :=
  toPt (k.parts ρ uv.1 uv.2).1 + toPt (k.parts ρ uv.1 uv.2).2

end ConstsAny

/-- The constants by rule: B = b / 12, K = -432 / b^2, c = 2^((p+1)/4). -/
noncomputable def Consts.toAny (k : Consts C) : ConstsAny C where
  toConsts := k
  B := C.b / 12
  Binv := 12 / C.b
  K := -432 / C.b ^ 2
  σ := if C.p % 8 = 7 then 1 else -1
  c := root 2
  B_eq := mul_div_cancel₀ _ (by
    rw [show (12 : C.F) = 2 * 2 * 3 by norm_num]
    exact mul_ne_zero (mul_ne_zero C.two_ne_zero' C.two_ne_zero') C.three_ne_zero')
  Binv_eq := by
    have hb : (C.b : C.F) ≠ 0 := by simpa [g] using g_ne_zero (C := C) 0
    have : (12 : C.F) ≠ 0 := by
      rw [show (12 : C.F) = 2 * 2 * 3 by norm_num]
      exact mul_ne_zero (mul_ne_zero C.two_ne_zero' C.two_ne_zero') C.three_ne_zero'
    field_simp
  K_eq := by ring
  σ_eq := by split_ifs <;> simp
  c_sq := by
    have h2 := ZMod.exists_sq_eq_two_iff (p := C.p) (by have := C.three_lt_p; omega)
    have := C.p_mod_four
    split_ifs with h
    · rw [root_sq_of_isSquare (h2.2 (.inr h)), mul_one]
    · rw [root_sq_of_not (by rw [h2]; omega), mul_neg_one]

namespace ConstsAny
variable (k : ConstsAny C) {ρ : C.F → C.F → C.F × C.F}

theorem B_ne_zero : k.B ≠ 0 := left_ne_zero_of_mul_eq_one k.Binv_eq
theorem Binv_ne_zero : k.Binv ≠ 0 := right_ne_zero_of_mul_eq_one k.Binv_eq
theorem σ_sq : k.σ ^ 2 = 1 := by rcases k.σ_eq with h | h <;> simp [h]
theorem c_ne_zero : k.c ≠ 0 := fun e => C.two_ne_zero' (by
  have := k.c_sq; rw [e] at this; linear_combination -k.σ * this - 2 * k.σ_sq)

theorem q_ne_zero (s : C.F) : k.q s ≠ 0 := by
  have h2 := C.two_ne_zero'
  by_cases hl : 1 - s = 0
  · have : k.q s = k.B * 2 ^ 12 := by
      have : s = 1 := by linear_combination -hl
      subst this; unfold q; ring
    rw [this]; exact mul_ne_zero k.B_ne_zero (pow_ne_zero _ h2)
  · intro hq
    obtain ⟨i, hi⟩ : ∃ i, i * (1 - s) = 1 := ⟨_, inv_mul_cancel₀ hl⟩
    have key : ∀ (n l : C.F), n = l ^ 2 + 16 * s → i * l = 1 →
        k.B * (n ^ 3 + k.K * s * l * l ^ 3) = 0 → g C (4 * k.B * n * i ^ 2) = 0 := by
      intro n l hn hi hq
      unfold g
      rw [← k.B_eq]
      rw [k.K_eq] at hq
      linear_combination 64 * k.B ^ 2 * i ^ 6 * hq
        + 192 * k.B * s * l ^ 4 * i ^ 6 * (k.B * k.Binv + 1) * k.Binv_eq
        - 12 * k.B * i ^ 2 * hn
        + (192 * k.B * s * i ^ 2 * ((i * l) ^ 3 + (i * l) ^ 2 + i * l + 1) - 12 * k.B * (i * l + 1)) * hi
    exact g_ne_zero _ (key _ _ rfl hi hq)

private theorem hom_of_key {X0 Z0 Y e r qq z i : C.F} (hZ : Z0 = i * z * e ^ 2) (hr : r ^ 2 * qq = z)
    (key : X0 ^ 3 - 3 * X0 * Z0 ^ 2 + C.b * Z0 ^ 3 = Y ^ 2 * (i * qq)) :
    Y ^ 2 * (Z0 * (r * e)) = (X0 * (r * e)) ^ 3 - 3 * (X0 * (r * e)) * (Z0 * (r * e)) ^ 2
      + C.b * (Z0 * (r * e)) ^ 3 := by
  linear_combination -(r * e) ^ 3 * key + Y ^ 2 * (r * e) * hZ - Y ^ 2 * i * r * e ^ 3 * hr

private theorem Binv_q (s : C.F) : k.Binv * k.q s
    = ((1 - s) ^ 2 + 16 * s) ^ 3 + -3 * k.Binv ^ 2 * s * (1 - s) * (1 - s) ^ 3 := by
  unfold q
  rw [k.K_eq]
  linear_combination (((1 - s) ^ 2 + 16 * s) ^ 3 + -3 * k.Binv ^ 2 * s * (1 - s) * (1 - s) ^ 3) * k.Binv_eq

private theorem b_Binv : (C.b : C.F) * k.Binv ^ 3 = 12 * k.Binv ^ 2 := by
  rw [← k.B_eq]; linear_combination 12 * k.Binv ^ 2 * k.Binv_eq

theorem second_reps {sq : Prop} {s z r : C.F} (hs : s ≠ 0) (hz : z ^ 2 = if sq then s else -s)
    (hr : r ^ 2 * k.q s = z) : Reps (toPt (k.second sq s z r)) (k.second sq s z r) := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    split_ifs at hz
    · exact hs (by linear_combination -hz)
    · exact hs (by linear_combination hz)
  have hr0 : r ≠ 0 := by rintro rfl; exact hz0 (by linear_combination -hr)
  by_cases h : sq
  · simp only [second, if_pos h] at hz ⊢
    refine reps_of_hom (hom_of_key rfl hr ?_) (fun _ => by simp)
    rw [k.Binv_q]
    subst hz
    linear_combination z ^ 3 * (1 + z) ^ 6 * k.b_Binv
  · simp only [second, if_neg h] at hz ⊢
    have hs' : s = -z ^ 2 := by linear_combination hz
    refine reps_of_hom (hom_of_key rfl hr ?_) ?_
    · rw [k.Binv_q, k.K_eq]
      have e2 : (k.c * (1 - k.σ * z) * (1 - s + 4 * k.σ * z)) ^ 2
          = 2 * k.σ * ((1 - k.σ * z) * (1 - s + 4 * k.σ * z)) ^ 2 := by
        linear_combination ((1 - k.σ * z) * (1 - s + 4 * k.σ * z)) ^ 2 * k.c_sq
      rw [e2]
      subst hs'
      rcases k.σ_eq with e | e <;> rw [e]
      · linear_combination (z * (2 * ((1 - z) * (1 - -z ^ 2 + 4 * z)) ^ 2)) ^ 3 * k.b_Binv
      · linear_combination (z * (-2 * ((1 + z) * (1 - -z ^ 2 - 4 * z)) ^ 2)) ^ 3 * k.b_Binv
    · intro hZ hY
      have he : k.c * (1 - k.σ * z) * (1 - s + 4 * k.σ * z) = 0 := by
        by_contra he
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero k.Binv_ne_zero hz0) (pow_ne_zero 2 he))
          (mul_ne_zero hr0 he) hZ
      rw [k.K_eq] at hY
      rcases mul_eq_zero.1 he with he | he
      · have h1 : k.σ * z = 1 := by
          have := (mul_eq_zero.1 he).resolve_left k.c_ne_zero
          linear_combination -this
        have h2 : s = -1 := by
          linear_combination hs' + z ^ 2 * k.σ_sq - (k.σ * z + 1) * h1
        rw [mul_assoc 4, h1, h2] at hY
        apply C.disc_ne
        rw [← k.B_eq]
        linear_combination 18 * k.B ^ 2 * hY + 108 * (k.B * k.Binv + 1) * k.Binv_eq
      · rw [he] at hY
        have hl : 1 - s ≠ 0 := fun e =>
          neg_one_not_isSquare (C := C) ⟨z, by linear_combination -hz - e⟩
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero C.three_ne_zero' (pow_ne_zero 2 k.Binv_ne_zero)) hs) hl
          (by linear_combination hY)

private theorem root_data (hρ : IsNestedRoot ρ) {s : C.F} (hs : s ≠ 0) :
    ((ρ s (k.q s)).1 ^ 2 = s) = IsSquare s ∧ (ρ s (k.q s)).1 ^ 2 = (if IsSquare s then s else -s) ∧
      (ρ s (k.q s)).1 ≠ 0 ∧ (ρ s (k.q s)).2 ≠ 0 ∧ (ρ s (k.q s)).2 ^ 2 * k.q s = (ρ s (k.q s)).1 := by
  obtain ⟨h1, h2⟩ := hρ s _ hs (k.q_ne_zero s)
  generalize ρ s (k.q s) = N at *
  have hz : N.1 ^ 2 = if IsSquare s then s else -s := by
    rcases h1 with h | h
    · rw [if_pos ⟨N.1, by rw [← sq, h]⟩, h]
    · rw [if_neg ((isSquare_neg_iff hs).1 ⟨N.1, by rw [← sq, h]⟩), h]
  have h0 : N.1 ≠ 0 := fun e => by rcases h1 with h | h <;> exact hs (by simpa [e] using h.symm)
  exact ⟨propext ⟨fun h => ⟨N.1, by rw [← sq, h]⟩, fun h => by rw [hz, if_pos h]⟩, hz, h0,
    fun e => h0 (by rw [← h2, e]; ring), h2⟩

private theorem first_spec {u v z : C.F} (hv : v ≠ 0)
    (hz : z ^ 2 = if IsSquare (g C (k.x0 + k.eta * u ^ 2)) then g C (k.x0 + k.eta * u ^ 2) * v ^ 2
      else -(g C (k.x0 + k.eta * u ^ 2) * v ^ 2)) :
    let T := k.first (IsSquare (g C (k.x0 + k.eta * u ^ 2))) u v z
    Reps (toPt T) T ∧ k.toConsts.IsFirst (toPt T) u v z := by
  simp only [first, Consts.IsFirst]
  split_ifs at hz ⊢ with h
  · have eX : (k.x0 + k.eta * u ^ 2) * 1 * v / (1 ^ 3 * v) = k.x0 + k.eta * u ^ 2 := by field_simp
    have eY : z / (1 ^ 3 * v) = z / v := by simp
    have := reps_of_eqn (X := (k.x0 + k.eta * u ^ 2) * 1 * v) (Y := z) (Z := 1 ^ 3 * v) (by simpa using hv)
      (by rw [eX, eY, div_pow, hz]; field_simp)
    rwa [eX, eY] at this
  · have hu := k.toConsts.ne_zero_of_not_isSquare u h
    have eX : (k.toConsts.x1 * u ^ 2 - k.eta) * u * v / (u ^ 3 * v) = k.toConsts.x1 - k.eta / u ^ 2 := by
      field_simp
    have hm := k.toConsts.moebius (pow_ne_zero 2 hu)
    have := reps_of_eqn (X := (k.toConsts.x1 * u ^ 2 - k.eta) * u * v) (Y := z) (Z := u ^ 3 * v)
      (mul_ne_zero (pow_ne_zero 3 hu) hv)
      (by
        rw [eX, div_pow, hz, div_eq_iff (pow_ne_zero 2 (mul_ne_zero (pow_ne_zero 3 hu) hv))]
        linear_combination -v ^ 2 * hm)
    rwa [eX, show z / (u ^ 3 * v) = z / (v * u ^ 3) by rw [mul_comm]] at this

/-- The second point as a function of s and of a sign. -/
noncomputable def secondPt (ρ : C.F → C.F → C.F × C.F) (s : C.F) (neg : Bool) : C.Point :=
  toPt (k.second (IsSquare s) s (ρ s (k.q s)).1 (if neg then -(ρ s (k.q s)).2 else (ρ s (k.q s)).2))

private theorem secondPt_reps (hρ : IsNestedRoot ρ) {s : C.F} (hs : s ≠ 0) (neg : Bool) :
    Reps (k.secondPt ρ s neg)
      (k.second (IsSquare s) s (ρ s (k.q s)).1 (if neg then -(ρ s (k.q s)).2 else (ρ s (k.q s)).2)) := by
  obtain ⟨-, h1, -, -, h2⟩ := k.root_data hρ hs
  refine k.second_reps hs (by convert h1) ?_
  split_ifs
  · rw [neg_sq, h2]
  · exact h2

private theorem parts_eq (hρ : IsNestedRoot ρ) (u : C.F) {v : C.F} (hv : v ≠ 0) :
    let s := g C (k.x0 + k.eta * u ^ 2) * v ^ 2
    k.parts ρ u v = (k.first (IsSquare (g C (k.x0 + k.eta * u ^ 2))) u v (ρ s (k.q s)).1,
      k.second (IsSquare s) s (ρ s (k.q s)).1 (if decide (odd u) then -(ρ s (k.q s)).2 else (ρ s (k.q s)).2)) := by
  have h := (k.root_data hρ (mul_ne_zero (g_ne_zero (k.x0 + k.eta * u ^ 2)) (pow_ne_zero 2 hv))).1
  simp only [parts, if_neg hv, h, decide_eq_true_eq, isSquare_mul_sq_iff hv]

theorem parts_reps (hρ : IsNestedRoot ρ) (u v : C.F) :
    Reps (toPt (k.parts ρ u v).1) (k.parts ρ u v).1 ∧ Reps (toPt (k.parts ρ u v).2) (k.parts ρ u v).2 := by
  wlog hv : v ≠ 0 generalizing v
  · obtain rfl := not_not.1 hv
    simpa [parts] using this 1 one_ne_zero
  have hs := mul_ne_zero (g_ne_zero (k.x0 + k.eta * u ^ 2)) (pow_ne_zero 2 hv)
  have h := (k.root_data hρ hs).2.1
  simp only [isSquare_mul_sq_iff hv] at h
  simp only [k.parts_eq hρ u hv]
  exact ⟨(k.first_spec hv h).1, k.secondPt_reps hρ hs _⟩

/-- On every input the code returns a valid triple of the point that the map names. -/
theorem code_reps (hρ : IsNestedRoot ρ) (u v : C.F) : Reps (k.map ρ (u, v)) (k.code ρ u v) :=
  addProj_reps (k.parts_reps hρ u v).1 (k.parts_reps hρ u v).2

private theorem card_roots_le (f : Polynomial C.F) (d : ℕ) (hd : f.natDegree ≤ d) (h0 : f.eval 0 ≠ 0) :
    #{z : C.F | f.eval z = 0} ≤ d := by
  have hf : f ≠ 0 := fun e => h0 (by simp [e])
  refine le_trans (card_le_card (t := f.roots.toFinset) fun z hz => ?_) ?_
  · simpa [hf] using hz
  · exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' f).trans hd)

open Polynomial in
/-- The second point has fibres of at most four and eight coins. -/
theorem fibre_secondPt_le (hρ : IsNestedRoot ρ) (e : Bool) (Q : C.Point) :
    fibre (fun c : Consts.Coin C e => k.secondPt ρ c.1 c.2) Q ≤ if e then 4 else 8 := by
  have hB := k.Binv_ne_zero
  let ζ (c : Consts.Coin C e) : C.F := (ρ c.1 (k.q c.1)).1
  have data (c : Consts.Coin C e) : ∃ r, r ≠ 0 ∧ ζ c ≠ 0 ∧ c.1.1 = (if e then ζ c ^ 2 else -ζ c ^ 2) ∧
      Reps (k.secondPt ρ c.1 c.2) (k.second (e = true) c.1 (ζ c) r) := by
    obtain ⟨-, h1, h2, h3, -⟩ := k.root_data hρ c.1.2.1
    have hR := k.secondPt_reps hρ c.1.2.1 c.2
    rw [propext c.1.2.2] at hR
    refine ⟨_, ?_, h2, ?_, hR⟩
    · split_ifs <;> simpa using h3
    · simp only [c.1.2.2] at h1
      split_ifs at h1 ⊢
      · exact h1.symm
      · linear_combination h1
  have inj {c c' : Consts.Coin C e} (h : ζ c = ζ c') : c.1 = c'.1 := by
    obtain ⟨-, -, -, a, -⟩ := data c
    obtain ⟨-, -, -, a', -⟩ := data c'
    exact Subtype.ext (by rw [a, a', h])
  rw [fibre_eq_card]
  by_cases hQ : Q = 0
  · subst hQ
    let f : C.F[X] := if e then 1 + X else (1 - Polynomial.C k.σ * X) * (1 + X ^ 2 + Polynomial.C (4 * k.σ) * X)
    have hf : #{z : C.F | f.eval z = 0} ≤ if e then 1 else 3 := by
      apply card_roots_le
      · cases e <;> simp only [f, ite_true, Bool.false_eq_true, ite_false] <;> compute_degree
      · cases e <;> simp [f]
    refine le_trans (card_le_card_of_injOn (t := ({z : C.F | f.eval z = 0} : Finset _) ×ˢ (univ : Finset Bool))
      (fun c => (ζ c, c.2)) (fun c hc => ?_) fun c _ c' _ h => ?_) ?_
    · obtain ⟨r, hr, hz, hs, hR⟩ := data c
      rw [(mem_filter.1 hc).2] at hR
      rcases hR with ⟨-, -, -, hZ⟩ | ⟨x, y, h, -⟩
      swap; · exact absurd rfl h.ne_zero
      simp only [coe_product, Set.mem_prod, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, coe_univ,
        Set.mem_univ, and_true]
      rw [hs] at hZ
      generalize ζ c = z at *
      have key {w : C.F} (h : k.Binv * z * w ^ 2 * (r * w) = 0) : w = 0 := by simpa [hB, hz, hr] using h
      cases e <;> simp only [second, Bool.false_eq_true, ite_false, ite_true] at hZ
      · simpa [f, k.c_ne_zero] using key hZ
      · simpa [f] using key hZ
    · exact Prod.ext (inj (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2
    · rw [card_product, card_univ, Fintype.card_bool]
      cases e <;> simp at hf ⊢ <;> omega
  · let c0 : C.F := xOf Q * k.Binv
    let f : C.F[X] := if e then (1 - X ^ 2) ^ 2 + 16 * X ^ 2 - Polynomial.C c0 * X * (1 + X) ^ 2
      else ((1 + X ^ 2) ^ 2 - 16 * X ^ 2) * (1 + X ^ 2 + Polynomial.C (4 * k.σ) * X) ^ 2
        - Polynomial.C k.K * X ^ 2 * (1 + X ^ 2) ^ 2 - Polynomial.C (2 * k.σ * c0) * X
          * ((1 - Polynomial.C k.σ * X) * (1 + X ^ 2 + Polynomial.C (4 * k.σ) * X)) ^ 2
    have hf : #{z : C.F | f.eval z = 0} ≤ if e then 4 else 8 := by
      apply card_roots_le
      · cases e <;> simp only [f, ite_true, Bool.false_eq_true, ite_false] <;> compute_degree
      · cases e <;> simp [f]
    refine le_trans (card_le_card_of_injOn ζ (fun c hc => ?_) ?_) hf
    · obtain ⟨r, hr, hz, hs, hR⟩ := data c
      rw [(mem_filter.1 hc).2] at hR
      rcases hR with ⟨h, -⟩ | ⟨x, y, h, hZ, hX, -⟩
      · exact absurd h hQ
      have hx : xOf Q = x := (IsAff.xOf_eq h).1
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      rw [hs] at hZ hX
      generalize ζ c = z at *
      cases e <;> simp only [second, Bool.false_eq_true, ite_false, ite_true] at hZ hX <;>
        simp only [f, c0, hx, Bool.false_eq_true, ite_false, ite_true, eval_mul, eval_sub, eval_add, eval_one,
          eval_X, eval_pow, eval_ofNat, eval_C] <;>
        apply mul_right_cancel₀ (right_ne_zero_of_mul hZ)
      · linear_combination hX + x * k.Binv * z * ((1 - k.σ * z) * (1 + z ^ 2 + 4 * k.σ * z)) ^ 2
          * (r * (k.c * (1 - k.σ * z) * (1 - -z ^ 2 + 4 * k.σ * z))) * k.c_sq
      · linear_combination hX
    · rintro ⟨s, b⟩ hc ⟨s', b'⟩ hc' h
      obtain rfl : s = s' := inj h
      have hn : k.secondPt ρ s true = -k.secondPt ρ s false := by
        simp only [secondPt, second, if_true, Bool.false_eq_true, if_false]
        rw [← toPt_neg]; congr 2
        · ring
        · congr 1; ring
      have ne : Q ≠ -Q := fun e => ne_neg_self' (yOf_ne_zero hQ)
        ((isAff_xOf_yOf hQ).unique (by simpa only [← e] using (isAff_xOf_yOf hQ).neg)).2
      have e1 := (mem_filter.1 hc).2
      have e2 := (mem_filter.1 hc').2
      cases b <;> cases b' <;> simp only at e1 e2
      · rfl
      · exact absurd (by rw [e1, e2] at hn; exact hn) ne
      · exact absurd (by rw [e1, e2] at hn; exact hn) ne
      · rfl

/-- The distance from uniform; the leading term is (sqrt 3 + sqrt 7) / (2 sqrt p). -/
theorem tv_map_le (hρ : IsNestedRoot ρ) :
    tv (k.map ρ) ≤ ((√(C.p : ℝ) + 2) * √(4 * C.n * (C.p - 1) - (C.p - 1) ^ 2)
        + (√(C.p : ℝ) + 1) * √(8 * C.n * (C.p - 1) - (C.p - 1) ^ 2)) / (2 * C.p ^ 2)
      + (2 * C.p - 1) / C.p ^ 2 := by
  have := k.toConsts.tv_first_add_le (k.map ρ) (fun s => (ρ s (k.q s)).1) (k.secondPt ρ)
    (fun s hs => (k.root_data hρ hs).2.1) (fun u v P hv hP => ?_) _ (k.fibre_secondPt_le hρ)
  · simpa using this
  · have h := (k.root_data hρ (mul_ne_zero (g_ne_zero (k.x0 + k.eta * u ^ 2)) (pow_ne_zero 2 hv))).2.1
    simp only [isSquare_mul_sq_iff hv] at h
    simp only [map, k.parts_eq hρ u hv]
    rw [(k.first_spec hv h).2.unique _ hP]
    rfl

end ConstsAny
end HashToGroup.Proof
