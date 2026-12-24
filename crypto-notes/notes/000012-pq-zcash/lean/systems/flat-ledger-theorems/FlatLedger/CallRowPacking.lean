import FlatLedger.BitGadgets
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Data.Fintype.Pi
/-! Packing of bit equations, monomials, chi, the rows of a call, Keccak's linear layer, degrees. -/
open Finset
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace FlatLedger.Gate

/-! ### Packing -/
section Pack
variable {K : Type} [CommRing K] [Algebra F K] {ι σ : Type} [Fintype ι]
/-- Binary symbols P_j, read over K on a bit row x and weighed by F2-independent ζ_j, with bit constants y_j:
the equation over K holds iff all bit equations do. -/
theorem pack_iff (ζ : ι → K) (hζ : LinearIndependent F ζ) (P : ι → MvPolynomial σ F) (x : σ → F) (y : ι → F) :
    ∑ j, ζ j * MvPolynomial.aeval (fun i => algebraMap F K (x i)) (P j) = ∑ j, ζ j * algebraMap F K (y j) ↔
      ∀ j, MvPolynomial.eval x (P j) = y j := by
  have e : ∀ j, MvPolynomial.aeval (fun i => algebraMap F K (x i)) (P j) = algebraMap F K (MvPolynomial.eval x (P j)) :=
    fun j => by
      induction P j using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p i hp => simp [hp]
  simp only [e]
  refine ⟨fun h j => ?_, fun h => by simp only [h]⟩
  have := Fintype.linearIndependent_iff.mp hζ (fun j => MvPolynomial.eval x (P j) - y j) (by
    simp only [Algebra.smul_def, mul_comm _ (ζ _), map_sub, mul_sub, sum_sub_distrib]; exact sub_eq_zero.mpr h) j
  exact sub_eq_zero.mp this
end Pack

/-- Addresses less j: local (four indices) or cross (two). Coin (k, i) is entry i of list k. -/
noncomputable def mon : (ℕ × ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ) → (Fin 6 × ℕ →₀ ℕ)
  | .inl (a, b, c, d) => .single (0, a) 1 + .single (1, b) 1 + .single (2, c) 1 + .single (3, d) 1
  | .inr (a, b) => .single (4, a) 1 + .single (5, b) 1
theorem mon_inj : Function.Injective mon := by
  rintro (⟨a, b, c, d⟩ | ⟨a, b⟩) (⟨a', b', c', d'⟩ | ⟨a', b'⟩) h
  · have h0 := DFunLike.congr_fun h (0, a); have h1 := DFunLike.congr_fun h (1, b)
    have h2 := DFunLike.congr_fun h (2, c); have h3 := DFunLike.congr_fun h (3, d)
    simp [mon, Finsupp.single_apply] at h0 h1 h2 h3
    simp [h0, h1, h2, h3]
  · have h0 := DFunLike.congr_fun h (0, a); simp [mon, Finsupp.single_apply] at h0
  · have h0 := DFunLike.congr_fun h (4, a); simp [mon, Finsupp.single_apply] at h0
  · have h0 := DFunLike.congr_fun h (4, a); have h1 := DFunLike.congr_fun h (5, b)
    simp [mon, Finsupp.single_apply] at h0 h1
    simp [h0, h1]
theorem mon_ne (e) : mon e ≠ 0 := by
  rcases e with ⟨a, b, c, d⟩ | ⟨a, b⟩ <;> intro h
  · have h0 := DFunLike.congr_fun h (0, a); simp [mon, Finsupp.single_apply] at h0
  · have h0 := DFunLike.congr_fun h (4, a); simp [mon, Finsupp.single_apply] at h0
theorem mon_deg (e) : (mon e).sum (fun _ n => n) ≤ 4 := by
  rcases e with ⟨a, b, c, d⟩ | ⟨a, b⟩ <;> simp [mon, Finsupp.sum_add_index']

/-! ### chi -/
section Chi
variable {R : Type} [CommRing R]
def chi (x : ZMod 5 → R) : ZMod 5 → R := fun i => x i + (x (i + 1) + 1) * x (i + 2)
/-- The formal inverse, of degree 3. -/
def chiInv (y : ZMod 5 → R) : ZMod 5 → R := fun i => y i + (y (i + 1) + 1) * chi y (i + 2)
/-- A selector times chi^-1 has depth 2. -/
theorem sel_chiInv (s : R) (y : ZMod 5 → R) (i : ZMod 5) :
    s * chiInv y i = s * y i + (s * (y (i + 1) + 1)) * (y (i + 2) + (y (i + 2 + 1) + 1) * y (i + 2 + 2)) := by
  simp only [chiInv, chi]; ring
end Chi
theorem five (a b c d e : F) :
    (a + (b + 1) * c + (b + (c + 1) * d + 1) * (c + (d + 1) * e + (d + (e + 1) * a + 1) * (e + (a + 1) * b)) = a) := by
  revert a b c d e; decide
theorem chiInv_chi (x : ZMod 5 → F) : chiInv (chi x) = x := by
  funext i
  have e5 : i + 2 + 1 + 2 = i ∧ i + 2 + 2 + 1 = i ∧ i + 2 + 2 + 2 = i + 1 ∧ i + 1 + 1 = i + 2 ∧ i + 1 + 2 = i + 2 + 1 ∧
      i + 2 + 1 + 1 = i + 2 + 2 := by revert i; decide
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := e5
  simp only [chiInv, chi, e1, e2, e3, e4, e5, e6]
  exact five _ _ _ _ _
theorem chi_chiInv (y : ZMod 5 → F) : chi (chiInv y) = y :=
  Function.rightInverse_of_injective_of_leftInverse
    (Finite.injective_iff_surjective.mpr (Function.LeftInverse.surjective chiInv_chi)) chiInv_chi y

/-! ### The rows of a call -/
section Call
variable {ι : Type}
abbrev St (ι R : Type) := ι → ZMod 5 → R
def chiS {R : Type} [CommRing R] (s : St ι R) : St ι R := fun r => chi (s r)
def chiInvS {R : Type} [CommRing R] (s : St ι R) : St ι R := fun r => chiInv (s r)
theorem chiInvS_chiS (s : St ι F) : chiInvS (chiS s) = s := funext fun r => chiInv_chi (s r)
theorem chiS_chiInvS (s : St ι F) : chiS (chiInvS s) = s := funext fun r => chi_chiInv (s r)
variable (L : St ι F ≃ St ι F) (RC : ℕ → St ι F)
def round (t : ℕ) (s : St ι F) : St ι F := chiS (L s) + RC t
/-- The state before round t. -/
def run (s : St ι F) : ℕ → St ι F
  | 0 => s
  | t+1 => round L RC t (run s t)
def Fw (o : ℕ) (r : St ι F) : St ι F := round L RC (3 * o + 2) (round L RC (3 * o + 1) (r + RC (3 * o)))
def In (r : St ι F) : St ι F := L.symm (chiInvS r)
def Junction (m : ℕ) (r : ℕ → St ι F) : Prop := ∀ o < m, L (Fw L RC o (r o)) = chiInvS (r (o + 1))
theorem Fw_run (s : St ι F) (o : ℕ) : Fw L RC o (chiS (L (run L RC s (3 * o)))) = run L RC s (3 * (o + 1)) := rfl
/-- Rows r_0 .. r_m meet the junctions iff they are the run from In. -/
theorem junction_iff (m : ℕ) (r : ℕ → St ι F) :
    Junction L RC m r ↔ ∀ o ≤ m, r o = chiS (L (run L RC (In L (r 0)) (3 * o))) := by
  constructor
  · intro h o
    induction o with
    | zero => intro _; simp [run, In, chiS_chiInvS]
    | succ o ih => intro ho; rw [← Fw_run, ← ih (by omega), h o ho, chiS_chiInvS]
  · intro h o ho
    rw [h (o + 1) ho, chiInvS_chiS, h o ho.le, Fw_run]
/-- A call on m + 1 rows (4 for twelve rounds, 8 for 24): In and Out are tied iff Out is the permutation of In. -/
theorem call_iff (m : ℕ) (a b : St ι F) :
    (∃ r, Junction L RC m r ∧ In L (r 0) = a ∧ Fw L RC m (r m) = b) ↔ b = run L RC a (3 * (m + 1)) := by
  constructor
  · rintro ⟨r, h, rfl, rfl⟩
    rw [(junction_iff L RC m r).mp h m le_rfl, Fw_run]
  · rintro rfl
    have e : In L (chiS (L (run L RC a (3 * 0)))) = a := by simp [In, chiInvS_chiS, run]
    exact ⟨fun o => chiS (L (run L RC a (3 * o))), (junction_iff L RC m _).mpr fun o _ => by rw [e], e, Fw_run L RC a m⟩
end Call

/-- Sponges: In_0 = block 0, In_(j+1) = block (j+1) + Out_j (squeezes: block 0). -/
def sponge {S : Type} [Add S] (p : S → S) (blk : ℕ → S) : ℕ → S
  | 0 => p (blk 0)
  | j+1 => p (blk (j + 1) + sponge p blk j)
theorem sponge_iff {S : Type} [Add S] (p : S → S) (blk out : ℕ → S) (m : ℕ) :
    (∃ inp : ℕ → S, inp 0 = blk 0 ∧ (∀ j < m, inp (j + 1) = blk (j + 1) + out j) ∧ ∀ j ≤ m, out j = p (inp j)) ↔
      ∀ j ≤ m, out j = sponge p blk j := by
  constructor
  · rintro ⟨inp, h0, h1, h2⟩ j
    induction j with
    | zero => intro h; rw [h2 0 h, h0]; rfl
    | succ j ih => intro h; rw [h2 _ h, h1 j h, ih (by omega)]; rfl
  · intro h
    refine ⟨fun j => match j with | 0 => blk 0 | j+1 => blk (j + 1) + out j, rfl, fun _ _ => rfl, ?_⟩
    rintro (_ | j) hj
    · exact h 0 hj
    · rw [h _ hj]; simp only [sponge]; rw [h j (by omega)]

/-! ### Keccak's linear layer is a bijection; a state is s (y, z) x -/
abbrev KI := ZMod 5 × ZMod 64
section Lin
variable {R : Type} [CommRing R]
def par (s : St KI R) (x : ZMod 5) (z : ZMod 64) : R := ∑ y, s (y, z) x
def theta (s : St KI R) : St KI R := fun r x => s r x + (par s (x - 1) r.2 + par s (x + 1) (r.2 - 1))
def rho (off : ZMod 5 → ZMod 5 → ZMod 64) (s : St KI R) : St KI R := fun r x => s (r.1, r.2 - off x r.1) x
def pi (s : St KI R) : St KI R := fun r x => s (x, r.2) (x + 3 * r.1)
def lin (off : ZMod 5 → ZMod 5 → ZMod 64) (s : St KI R) : St KI R := pi (rho off (theta s))
end Lin
theorem double {p : ZMod 5 → ZMod 64 → F} {a : ZMod 5} {c : ZMod 64} (a' c') (ha : a + a = a') (hc : c + c = c')
    (h : ∀ x z, p x z + (p (x - a) z + p (x + a) (z - c)) = 0) (x z) :
    p x z + (p (x - a') z + p (x + a') (z - c')) = 0 := by
  subst ha hc
  have h1 := h x z; have h2 := h (x - a) z; have h3 := h (x + a) (z - c)
  rw [sub_add_cancel, sub_sub] at h2
  rw [add_sub_cancel_right, sub_sub, add_assoc x] at h3
  have two : (2 : F) = 0 := by decide
  linear_combination h1 + h2 + h3 - (p (x - a) z + p (x + a) (z - c) + p x (z - c)) * two
theorem theta_inj : Function.Injective (theta (R := F)) := by
  intro s s' e
  let p : ZMod 5 → ZMod 64 → F := fun x z => par s x z - par s' x z
  have pt : ∀ (s : St KI F) x z, par (theta s) x z = par s x z + (par s (x - 1) z + par s (x + 1) (z - 1)) := by
    intro s x z
    have five : ∀ t : F, 5 • t = t := by decide
    simp only [par, theta]
    rw [sum_add_distrib, sum_const, card_univ, ZMod.card, five]
  have h0 : ∀ x z, p x z + (p (x - 1) z + p (x + 1) (z - 1)) = 0 := fun x z => by
    have := pt s x z; rw [e, pt] at this
    simp only [p]; linear_combination -this
  have h1 := double 2 2 (by decide) (by decide) h0
  have h2 := double 4 4 (by decide) (by decide) h1
  have h3 := double 3 8 (by decide) (by decide) h2
  have h4 := double 1 16 (by decide) (by decide) h3
  have h5 := double 2 32 (by decide) (by decide) h4
  have h6 := double 4 0 (by decide) (by decide) h5
  have p0 : ∀ x z, p x z = 0 := by
    intro x z
    have k : ∀ x, p x z + (p (x + 1) z + p (x + 4) z) = 0 := fun x => by
      have j : ∀ x : ZMod 5, x - 4 = x + 1 := by decide
      have := h6 x z
      rwa [j, sub_zero] at this
    have a := k x; have b := k (x + 2); have c := k (x + 3)
    have i : ∀ x : ZMod 5, x + 2 + 1 = x + 3 ∧ x + 2 + 4 = x + 1 ∧ x + 3 + 1 = x + 4 ∧ x + 3 + 4 = x + 2 := by decide
    rw [(i x).1, (i x).2.1] at b; rw [(i x).2.2.1, (i x).2.2.2] at c
    have two : (2 : F) = 0 := by decide
    linear_combination a + b + c - (p (x + 1) z + p (x + 2) z + p (x + 3) z + p (x + 4) z) * two
  funext r x
  have := congrFun (congrFun e r) x
  have a := p0 (x - 1) r.2; have b := p0 (x + 1) (r.2 - 1)
  simp only [theta, p] at this a b
  linear_combination this - a - b
theorem lin_bij (off : ZMod 5 → ZMod 5 → ZMod 64) : Function.Bijective (lin (R := F) off) := by
  refine Finite.injective_iff_bijective.mp fun s s' e => theta_inj (funext fun r => funext fun x => ?_)
  have := congrFun (congrFun e (2 * (x - r.1), r.2 + off x r.1)) r.1
  have i : ∀ x y : ZMod 5, y + 3 * (2 * (x - y)) = x := by decide
  simpa only [lin, pi, rho, i, add_sub_cancel_right] using this
/-- Keccak-p[1600] with any offsets and round constants: the rows of a call. -/
theorem keccak_call_iff (off : ZMod 5 → ZMod 5 → ZMod 64) (RC : ℕ → St KI F) (m : ℕ) (a b : St KI F) :
    let L := Equiv.ofBijective _ (lin_bij off)
    (∃ r, Junction L RC m r ∧ In L (r 0) = a ∧ Fw L RC m (r m) = b) ↔ b = run L RC a (3 * (m + 1)) :=
  call_iff _ RC m a b

/-! ### Degrees of the symbols, as formal polynomials in row bits and public bits -/
section Deg
open MvPolynomial
variable {σ ι : Type}
def Deg (d : ℕ) (s : St ι (MvPolynomial σ F)) : Prop := ∀ r x, (s r x).totalDegree ≤ d
theorem d_add {p q : MvPolynomial σ F} {d : ℕ} (a : p.totalDegree ≤ d) (b : q.totalDegree ≤ d) : (p + q).totalDegree ≤ d :=
  (totalDegree_add p q).trans (max_le a b)
theorem d_mul {p q : MvPolynomial σ F} {d e : ℕ} (a : p.totalDegree ≤ d) (b : q.totalDegree ≤ e) :
    (p * q).totalDegree ≤ d + e := (totalDegree_mul p q).trans (add_le_add a b)
theorem d_one {d : ℕ} : (1 : MvPolynomial σ F).totalDegree ≤ d := by simp
theorem Deg.chi {d : ℕ} {s : St ι (MvPolynomial σ F)} (h : Deg d s) : Deg (d + d) (chiS s) := fun r x =>
  d_add ((h r x).trans (by omega)) (d_mul (d_add (h r _) d_one) (h r _))
theorem Deg.chiInv {d : ℕ} {s : St ι (MvPolynomial σ F)} (h : Deg d s) : Deg (d + (d + d)) (chiInvS s) := fun r x =>
  d_add ((h r x).trans (by omega)) (d_mul (d_add (h r _) d_one) (h.chi r _))
theorem Deg.add {d e : ℕ} {s t : St ι (MvPolynomial σ F)} (h : Deg d s) (g : Deg e t) (le : e ≤ d) : Deg d (s + t) :=
  fun r x => d_add (h r x) ((g r x).trans le)
/-- A linear layer given by any binary matrix. -/
noncomputable def mat [Fintype ι] (M : ι → ZMod 5 → ι × ZMod 5 → F) (s : St ι (MvPolynomial σ F)) : St ι (MvPolynomial σ F) :=
  fun r x => ∑ j, M r x j • s j.1 j.2
theorem Deg.mat [Fintype ι] (M) {d : ℕ} {s : St ι (MvPolynomial σ F)} (h : Deg d s) : Deg d (mat M s) := fun _ _ =>
  totalDegree_finsetSum_le fun j _ => (totalDegree_smul_le _ _).trans (h j.1 j.2)
/-- L Fw has joint degree 4 in the row and the constants; In has degree 3; a selector times In has degree 4. -/
theorem symbol_degrees [Fintype ι] (M M' : ι → ZMod 5 → ι × ZMod 5 → F) (r c0 c1 c2 : St ι (MvPolynomial σ F))
    (sel : MvPolynomial σ F) (hr : Deg 1 r) (h0 : Deg 1 c0) (h1 : Deg 1 c1) (h2 : Deg 1 c2) (hs : sel.totalDegree ≤ 1) :
    Deg 4 (mat M (chiS (mat M (chiS (mat M (r + c0)) + c1)) + c2)) ∧ Deg 3 (mat M' (chiInvS r)) ∧
    ∀ a x b y, (sel * (mat M' (chiInvS r) a x + mat M' (chiInvS r) b y)).totalDegree ≤ 4 :=
  ⟨(((((hr.add h0 le_rfl).mat M).chi.add h1 (by norm_num)).mat M).chi.add h2 (by norm_num)).mat M, hr.chiInv.mat M',
    fun a x b y => d_mul hs (d_add (hr.chiInv.mat M' a x) (hr.chiInv.mat M' b y))⟩
end Deg
end FlatLedger.Gate
