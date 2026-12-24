import Join.CircuitToLayout
import Join.WireTests
/-! The closed forms lay the circuit: Rel ↔ Holds, for any Lin⁻¹ v = Σ la_j v^(2^j). -/
open Finset Polynomial Classical
set_option linter.unusedSectionVars false
namespace LoggedLedger.ApprovalProof
variable {E B L D I S J Je Gc Gs Gp V Wc Qc Tm : Type} {m : ℕ} [Field E] [Field B] [Field L] [Algebra B L] [Algebra E B]
  [Algebra E L] [Fintype E] [Fintype B] [Fintype L] [Fintype D] [Fintype I] [Fintype S] [Fintype J] [Fintype Je] [Fintype Gc]
  [Fintype Gs] [Fintype Gp] [Fintype V] [Fintype Wc] [Fintype Qc] [Fintype Tm]
/-- Any layout whose gates and claims take the circuit's values has the circuit's relation. -/
theorem rel_of_forms (hE : Fintype.card E = 256) {θ : B} (hθ : θ ∉ Set.range (algebraMap E B)) (Z : Circ E L V Gc m)
    (Y : Lay B L D I S J Je (Gc ⊕ Gs) Gp Wc Qc m) (w : Wc → B) (v : V → E)
    (hx : ∀ u, Y.gx w 0 (.inl (.inl u)) = algebraMap E B (Z.x u v))
    (hb : ∀ u, Y.gb w 0 (.inl (.inl u)) = algebraMap E B (Z.Lin.symm (v (Z.out u)) ^ 128) +
      θ * algebraMap E B (Z.Lin.symm (v (Z.out u)) ^ 2))
    (hc : ∀ u, Y.gc w 0 (.inl (.inl u)) = algebraMap E B (Z.x u v ^ 128) + θ * algebraMap E B (Z.Lin.symm (v (Z.out u))))
    (hs : ∀ g, Y.gx w 0 (.inl (.inr g)) * Y.gb w 0 (.inl (.inr g)) = Y.gc w 0 (.inl (.inr g)))
    (hl : ∀ i, Y.claim i w = Z.c0 i + ∑ a, v a • Z.ca i a) : Y.Rel w ↔ Z.Holds v := by
  refine and_congr ?_ (forall_congr' fun i => Eq.congr_left (hl i))
  rw [Sum.forall, and_iff_left hs]
  exact forall_congr' fun u => by rw [hx, hb, hc, formZ hE hθ]; exact Z.Lin.symm_apply_eq

theorem lin_pows [CharP E 2] (hE : Fintype.card E = 256) (la : ℕ → E) (v : E) :
    (∑ j ∈ range 8, la j * v ^ 2 ^ j) ^ 128 = ∑ j ∈ range 8, la ((j + 1) % 8) ^ 128 * v ^ 2 ^ j ∧
    (∑ j ∈ range 8, la j * v ^ 2 ^ j) ^ 2 = ∑ j ∈ range 8, la ((j + 7) % 8) ^ 2 * v ^ 2 ^ j := by
  have p : ∀ j, v ^ 2 ^ (j + 8) = v ^ 2 ^ j := fun j => by
    rw [pow_add, pow_mul, show 2 ^ 8 = Fintype.card E from hE.symm, FiniteField.pow_card]
  constructor
  · rw [show 128 = 2 ^ 7 from rfl, sum_pow_char_pow, sum_range_succ', sum_range_succ _ 7]
    refine congrArg₂ _ (sum_congr rfl fun j hj => ?_) (by rw [mul_pow, pow_zero, pow_one])
    rw [mul_pow, ← pow_mul, ← pow_add, p, Nat.mod_eq_of_lt (by have := mem_range.1 hj; omega)]
  · rw [sum_pow_char, sum_range_succ, sum_range_succ' _ 7]
    refine congrArg₂ _ (sum_congr rfl fun j hj => ?_) (by rw [mul_pow, ← pow_mul, ← pow_succ, p 0])
    rw [mul_pow, ← pow_mul, ← pow_succ, show (j + 1 + 7) % 8 = j by have := mem_range.1 hj; omega]

/-- The data of the closed forms: n numbers the classes, c and θ = y1 give bytes, wire a lifts to mu a · cell; the
claims sum wt i q · (form q), wt i q = μ τ_p on the groups of claim i. -/
structure Forms (E B L J V Wc Tm : Type) (m : ℕ) where
  n : J ≃ Fin 16
  (c θ : B)
  la : ℕ → E
  cel : V → Wc
  mu : V → B
  wt : Fin m → Tm → L
  f0 : Tm → E
  fa : Tm → V → E
  port : Fin m → L
namespace Forms
variable (F : Forms E B L J V Wc Tm m) (Z : Circ E L V Gc m) (Y : Lay B L D I S J (Fin 2) (Gc ⊕ Gs) Gp Wc Qc m)
def al (j : ℕ) : B := F.c ^ 2 ^ j * (algebraMap E B (F.la ((j + 1) % 8) ^ 128) + F.θ * algebraMap E B (F.la ((j + 7) % 8) ^ 2))
def ga (j : ℕ) : B := F.c ^ 2 ^ j * (F.θ * algebraMap E B (F.la j))
/-- φ^i(c) on the classes i and i + 8, else 0. -/
def two (i : ℕ) (j : J) : B := if (F.n j : ℕ) % 8 = i then F.c ^ 2 ^ i else 0
/-- The coefficient of a cell in the lift of a form, and in the lift of one wire. -/
noncomputable def lf (f : V → E) (a : Wc) : B := ∑ v with F.cel v = a, algebraMap E B (f v) * F.mu v
noncomputable def one (v : V) (a : Wc) : B := if F.cel v = a then F.mu v else 0
noncomputable def co : Cl (Fin 2) J → Gc → Wc → B :=
  Sum.elim (fun j u a => F.c * Y.τ.φ (Y.je j) (F.lf (Z.xa u) a)) (Sum.elim
    (fun j u a => F.al (F.n j % 8) * Y.τ.φ j (F.one (Z.out u) a))
    fun j u a => F.ga (F.n j % 8) * Y.τ.φ j (F.one (Z.out u) a) + F.two 7 j * Y.τ.φ j (F.lf (Z.xa u) a))
noncomputable def kq (q : Cl (Fin 2) J) : (Gc ⊕ Gs) ⊕ Gp → B := Sum.elim (Sum.elim (fun u =>
  Sum.elim (fun _ => F.c) (Sum.elim 0 (F.two 7)) q * Y.τ.φ (Y.tw q) (F.θ * algebraMap E B (Z.x0 u))) 0) 0
noncomputable def cq (i : Fin m) (j : J) : L :=
  ∑ q, F.wt i q * algebraMap B L (F.two 0 j * Y.τ.φ j (F.θ * algebraMap E B (F.f0 q)))
noncomputable def lay : Lay B L D I S J (Fin 2) (Gc ⊕ Gs) Gp Wc Qc m :=
  { Y with
    co := fun q => Sum.elim (F.co Z Y q) 0
    kx := fun g => ∑ j, F.kq Z Y (.inl j) g
    kb := fun g => ∑ j, F.kq Z Y (.inr (.inl j)) g
    kc := fun g => ∑ j, F.kq Z Y (.inr (.inr j)) g
    cc := fun i j a => ∑ q, F.wt i q * algebraMap B L (F.two 0 j * Y.τ.φ j (F.lf (F.fa q) a))
    c0 := fun i => ∑ j, F.cq Y i j - F.port i }
theorem split : (F.lay Z Y).Split (F.kq Z Y) (F.cq Y) F.port := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
structure OK (β : B →ₗ[E] E) : Prop where
  pow : ∀ j t, Y.τ.φ j t = t ^ 2 ^ (F.n j : ℕ)
  je : ∀ j, (F.n (Y.je j) : ℕ) = 8 * j
  byte : ∀ t, algebraMap E B (β t) = F.c * (t + t ^ 256)
  top : β F.θ = 1
  lin : ∀ v, Z.Lin.symm v = ∑ j ∈ range 8, F.la j * v ^ 2 ^ j
  c0 : ∀ i, Z.c0 i = ∑ q, F.f0 q • F.wt i q - F.port i
  ca : ∀ i v, Z.ca i v = ∑ q, F.fa q v • F.wt i q
variable {F Z Y} {β : B →ₗ[E] E} (h : F.OK Z Y β) [CharP B 2]
include h
theorem OK.fold (K : ℕ → B) (t : B) : ∑ j, F.c ^ 2 ^ ((F.n j : ℕ) % 8) * K (F.n j % 8) * Y.τ.φ j t =
    ∑ j ∈ range 8, K j * algebraMap E B (β t) ^ 2 ^ j := by
  simp only [h.pow]
  rw [F.n.sum_comp fun j : Fin 16 => F.c ^ 2 ^ ((j : ℕ) % 8) * K (j % 8) * t ^ 2 ^ (j : ℕ),
    Fin.sum_univ_eq_sum_range (fun j => F.c ^ 2 ^ (j % 8) * K (j % 8) * t ^ 2 ^ j) (8 + 8), sum_range_add, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [Nat.add_mod_left, Nat.mod_eq_of_lt (mem_range.1 hj), h.byte, mul_pow, add_pow_char_pow, pow_add 2 8, pow_mul]
  ring
theorem OK.fold2 {i : ℕ} (hi : i < 8) (t : B) : ∑ j, F.two i j * Y.τ.φ j t = algebraMap E B (β t) ^ 2 ^ i := by
  have := h.fold (fun j => if j = i then 1 else 0) t
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_range, hi, ite_true] at this
  rw [← this]
  exact sum_congr rfl fun j _ => by rw [two]; split_ifs with e <;> simp [*]
theorem OK.lift (f0 : E) (f : V → E) (w : Wc → B) :
    β (F.θ * algebraMap E B f0 + ∑ a, F.lf f a * w a) = f0 + ∑ a, f a * bytes β F.cel F.mu w a := by
  rw [map_add, mul_comm, ← Algebra.smul_def, map_smul, h.top, smul_eq_mul, mul_one,
    ← sum_fiberwise univ F.cel fun v => f v * bytes β F.cel F.mu w v, map_sum]
  refine congrArg _ (sum_congr rfl fun a _ => ?_)
  rw [lf, sum_mul, map_sum]
  exact sum_congr rfl fun v hv => by rw [mul_assoc, ← Algebra.smul_def, map_smul, ← (mem_filter.1 hv).2]; rfl
/-- The closed forms give the circuit's relation on the bytes. -/
theorem OK.rel [IsScalarTower E B L] (hE : Fintype.card E = 256) (w : Wc → B) :
    (F.lay Z Y).Rel w ↔ Z.Holds (bytes β F.cel F.mu w) := by
  have : CharP E 2 := (algebraMap E B).charP (algebraMap E B).injective 2
  have pull : ∀ (k : B) j (s : Wc → B), ∑ a, k * Y.τ.φ j (s a) * Y.τ.φ j (w a) = k * Y.τ.φ j (∑ a, s a * w a) :=
    fun k j s => by simp only [map_sum, map_mul, mul_sum, mul_assoc]
  have one : ∀ v, β (∑ a, F.one v a * w a) = bytes β F.cel F.mu w v := fun v => by simp [one, bytes]
  refine rel_of_forms hE (θ := F.θ) ?_ Z _ w _ (fun u => ?_) (fun u => ?_) (fun u => ?_) (fun g => ?_) fun i => ?_
  · rintro ⟨a, e⟩
    have := h.byte F.θ
    rw [h.top, ← e, ← map_pow, ← hE, FiniteField.pow_card, CharTwo.add_self_eq_zero, mul_zero, map_one] at this
    exact one_ne_zero this
  · simp only [Lay.gx, Lay.pc, Lay.tw, lay, co, kq, Sum.elim_inl, pull, ← sum_add_distrib, ← mul_add, ← map_add]
    rw [Circ.x, ← h.lift, h.byte, Fin.sum_univ_two, h.pow, h.pow, h.je, h.je, mul_add F.c]
    norm_num
  · simp only [Lay.gb, Lay.pc, Lay.tw, lay, co, kq, Sum.elim_inl, Sum.elim_inr, id, pull, Pi.zero_apply, zero_mul,
      sum_const_zero, zero_add, al]
    rw [h.fold fun j => algebraMap E B (F.la ((j + 1) % 8) ^ 128) + F.θ * algebraMap E B (F.la ((j + 7) % 8) ^ 2), one, h.lin,
      (lin_pows hE _ _).1, (lin_pows hE _ _).2]
    simp only [map_sum, map_mul, map_pow, mul_sum, ← sum_add_distrib, add_mul, mul_assoc]
  · simp only [Lay.gc, Lay.pc, Lay.tw, lay, co, kq, Sum.elim_inl, Sum.elim_inr, id, add_mul, sum_add_distrib, pull, ga]
    rw [h.fold fun j => F.θ * algebraMap E B (F.la j), one, h.lin, add_left_comm, add_comm, ← sum_add_distrib]
    simp only [← mul_add, ← map_add]
    rw [h.fold2 (by norm_num), h.lift, Circ.x]
    simp only [map_sum, map_mul, map_pow, mul_sum, mul_assoc]
    norm_num
  · simp [Lay.gb, Lay.gc, Lay.pc, lay, kq]
  · have k : ∀ q, ∑ j, (F.two 0 j * Y.τ.φ j (F.θ * algebraMap E B (F.f0 q)) + ∑ a, F.two 0 j * Y.τ.φ j (F.lf (F.fa q) a) *
        Y.τ.φ j (w a)) = algebraMap E B (F.f0 q + ∑ a, F.fa q a * bytes β F.cel F.mu w a) := fun q => by
      simp only [pull, ← mul_add, ← map_add]
      rw [h.fold2 (by norm_num), h.lift, pow_zero, pow_one]
    have l : (F.lay Z Y).claim i w = ∑ q, F.wt i q * algebraMap B L (∑ j, (F.two 0 j * Y.τ.φ j (F.θ * algebraMap E B (F.f0 q)) +
        ∑ a, F.two 0 j * Y.τ.φ j (F.lf (F.fa q) a) * Y.τ.φ j (w a))) - F.port i := by
      simp only [Lay.claim, lay, cq, map_sum, map_add, mul_sum, mul_add, sum_add_distrib, sum_mul]
      rw [sub_add_eq_add_sub, sum_comm]
      refine congrArg (· - _) (congrArg _ (((sum_congr rfl fun j _ => sum_comm).trans sum_comm).trans ?_))
      simp only [map_mul, mul_assoc]
    simp only [l, k, h.c0, h.ca, ← IsScalarTower.algebraMap_apply, mul_comm (F.wt i _), ← Algebra.smul_def, add_smul, sum_smul,
      smul_sum, smul_smul, sum_add_distrib, mul_comm (F.fa _ _)]
    rw [sub_add_eq_add_sub, sum_comm]
end Forms
end LoggedLedger.ApprovalProof
