import Reproof.AttemptsFixedKey
import Reproof.FiveMoveInstance
/-! The Ligero variant is complete, has (PWI) and has uniform leaves (Theorem 14(a)). -/
open Finset Classical Polynomial
noncomputable section
namespace Reproofs
open Law

theorem unifOn_supp {α : Type} [Inhabited α] {S : Set α} (h : S.Finite ∧ S.Nonempty) {a : α}
    (ha : (unifOn S).w a ≠ 0) : a ∈ S := by
  simp only [unifOn, h, and_self, dite_true] at ha
  obtain ⟨b, -, rfl⟩ := supp_map ha; exact b.2
theorem unifOn_bij {α : Type} [Inhabited α] {S S' : Set α} (h : S.Finite ∧ S.Nonempty)
    (h' : S'.Finite ∧ S'.Nonempty) (e e' : α → α) (l : ∀ a, e' (e a) = a) (r : ∀ a, e (e' a) = a)
    (m : ∀ a ∈ S, e a ∈ S') (m' : ∀ a ∈ S', e' a ∈ S) (f : α → ℝ) :
    ((unifOn S).E fun a => f (e a)) = (unifOn S').E f := by
  simp only [unifOn, h, h', and_self, dite_true, E_map]
  exact @E_unif_equiv S S' h.1.to_subtype h.2.to_subtype h'.1.to_subtype h'.2.to_subtype
    ⟨fun a => ⟨e a, m a a.2⟩, fun a => ⟨e' a, m' a a.2⟩, fun a => Subtype.ext (l a),
      fun a => Subtype.ext (r a)⟩ fun a => f a

namespace Inst
variable {F κ : Type} [Field F] [Fintype κ] (S : Inst F κ)
set_option linter.unusedSectionVars false

theorem dn {p : F[X]} {n : ℕ} (h : p.degree < n) : p.natDegree ≤ n - 1 := by
  by_cases e : p = 0
  · simp [e]
  · have := (natDegree_lt_iff_degree_lt e).mpr h; omega
theorem nd {p : F[X]} {n : ℕ} (h : p.natDegree < n) : p.degree < n :=
  degree_le_natDegree.trans_lt (by exact_mod_cast h)
theorem dmono {p : F[X]} {n m : ℕ} (h : p.degree < n) (hm : n ≤ m) : p.degree < m :=
  h.trans_le (by exact_mod_cast hm)
theorem dadd {p q : F[X]} {n : ℕ} (h : p.degree < n) (h' : q.degree < n) : (p + q).degree < n :=
  (degree_add_le p q).trans_lt (max_lt h h')
theorem dsub {p q : F[X]} {n : ℕ} (h : p.degree < n) (h' : q.degree < n) : (p - q).degree < n :=
  (degree_sub_le p q).trans_lt (max_lt h h')
theorem dC {p : F[X]} {n : ℕ} (a : F) (h : p.degree < n) : (C a * p).degree < n := by
  rw [← smul_eq_C_mul]; exact (degree_smul_le a p).trans_lt h
theorem dsum {ι : Type} [Fintype ι] {p : ι → F[X]} {n : ℕ} (h : ∀ i, (p i).degree < n) :
    (∑ i, p i).degree < n :=
  mem_degreeLT.mp (Submodule.sum_mem _ fun i _ => mem_degreeLT.mpr (h i))

theorem coins_ok [Finite F] (w) : (S.coinSet w).Finite ∧ (S.coinSet w).Nonempty := by
  have D : ∀ n : ℕ, {p : F[X] | p.degree < n}.Finite := fun n => by
    have : Finite (degreeLT F n) := Finite.of_equiv _ (degreeLTEquiv F n).toEquiv.symm
    exact (Set.toFinite (degreeLT F n : Set F[X])).subset fun p hp => mem_degreeLT.mpr hp
  constructor
  · refine ((Set.Finite.pi' fun _ : Fin 2 × κ => D S.lam0).prod ((D S.lam0).prod (D S.lam1))).subset ?_
    exact fun r hr => ⟨fun i => (hr.1 i).1, hr.2.1, hr.2.2.1⟩
  · refine ⟨(fun i => Lagrange.interpolate S.I id (w i), 0, 0), fun i => ⟨?_, fun a ha => ?_⟩,
      by simp, by simp, by simp⟩
    · exact dmono (Lagrange.degree_interpolate_lt _ (Set.injOn_id _)) (Nat.le_add_right _ _)
    · exact Lagrange.eval_interpolate_at_node (w i) (Set.injOn_id _) ha

theorem eval_ext3 (r : Fin 2 × κ → F[X]) (p a) :
    (ext3 r p).eval a = ext3 (fun i => (r i).eval a) p := by
  obtain ⟨b, i⟩ := p; fin_cases b <;> simp [ext3]
theorem ext3_apply (w : Fin 2 × κ → F → F) (p a) : ext3 w p a = ext3 (fun i => w i a) p := by
  obtain ⟨b, i⟩ := p; fin_cases b <;> simp [ext3]

def corr (r : Fin 2 × κ → F[X]) (ξ : F) : F[X] := ∑ p, S.Mhat ξ p * ext3 r p
theorem corr_eval (r ξ a) :
    (S.corr r ξ).eval a = ∑ p, (S.Mhat ξ p).eval a * ext3 (fun i => (r i).eval a) p := by
  simp only [corr, eval_finsetSum, eval_mul, eval_ext3]
theorem corr_deg (hI : S.I.Nonempty) {r : Fin 2 × κ → F[X]} (h : ∀ i, (r i).degree < S.lam0) (ξ) :
    (S.corr r ξ).degree < S.lam1 := by
  refine dsum fun p => nd (natDegree_mul_le.trans_lt ?_)
  have a : (S.Mhat ξ p).natDegree ≤ S.I.card - 1 :=
    dn (Lagrange.degree_interpolate_lt _ (Set.injOn_id _))
  have b : (ext3 r p).natDegree ≤ 2 * (S.lam0 - 1) := by
    obtain ⟨b, i⟩ := p
    have h0 := dn (h (0, i)); have h1 := dn (h (1, i))
    have := natDegree_mul_le (p := r (0, i)) (q := r (1, i))
    fin_cases b <;> simp [ext3] <;> omega
  have := hI.card_pos
  unfold lam1 lam0 at *; omega
theorem corr_sum {r : Fin 2 × κ → F[X]} {w : Fin 2 × κ → F → F}
    (h : ∀ i, ∀ a ∈ S.I, (r i).eval a = w i a) (ξ) : ∑ a ∈ S.I, (S.corr r ξ).eval a
      = ∑ ρ : Fin S.nM, ξ ^ ((ρ : ℕ) + 1) * ∑ p, ∑ a ∈ S.I, S.M ρ p a * ext3 w p a := by
  have e : ∀ a ∈ S.I, (S.corr r ξ).eval a
      = ∑ ρ : Fin S.nM, ∑ p, ξ ^ ((ρ : ℕ) + 1) * (S.M ρ p a * ext3 w p a) := fun a ha => by
    rw [corr_eval, sum_comm]
    refine sum_congr rfl fun p _ => ?_
    have := Lagrange.eval_interpolate_at_node
      (fun a => ∑ ρ : Fin S.nM, ξ ^ ((ρ : ℕ) + 1) * S.M ρ p a) (Set.injOn_id _) ha
    simp only [id] at this
    simp only [Mhat, this, sum_mul, mul_assoc, ext3_apply, h _ a ha]
  rw [sum_congr rfl e, sum_comm]
  simp only [mul_sum]
  exact sum_congr rfl fun ρ _ => sum_comm

theorem complete (hI : S.I.Nonempty) {x w} (hw : S.Rel x w) {r} (hr : r ∈ S.coinSet w) (c₁ c₂) :
    S.Accept x c₁ c₂ (S.msg r [c₁]).1 (S.msg r [c₂, c₁]).2 := by
  refine ⟨dadd hr.2.1 (dsum fun i => dC _ (hr.1 i).1),
    dadd hr.2.2.1 (S.corr_deg hI (fun i => (hr.1 i).1) _), ?_, fun ζ h => ?_⟩
  · have := S.corr_sum (fun i => (hr.1 i).2) c₁.1.2
    simp only [hw _] at this
    simp only [msg, psi1, eval_add, sum_add_distrib, hr.2.2.2, zero_add]
    exact this
  · simp only [msg, h, ite_true, psi0, psi1, col, eval_add, eval_finsetSum, eval_mul, eval_C,
      eval_ext3, and_self]

def shift (Δ : Fin 2 × κ → F[X]) (α : Fin 2 × κ → F) (ξ : F) (r : Coins F κ) : Coins F κ :=
  (r.1 + Δ, r.2.1 - ∑ i, C (α i) * Δ i, r.2.2 + S.corr r.1 ξ - S.corr (r.1 + Δ) ξ)
theorem shift_neg (Δ α ξ r) : S.shift (-Δ) α ξ (S.shift Δ α ξ r) = r := by
  simp [shift]
theorem shift_mem (hI : S.I.Nonempty) {x w w'} (hw : S.Rel x w) (hw' : S.Rel x w')
    {Δ : Fin 2 × κ → F[X]} (hd : ∀ i, (Δ i).degree < S.lam0)
    (hv : ∀ i, ∀ a ∈ S.I, (Δ i).eval a = w' i a - w i a) (α ξ) :
    ∀ r ∈ S.coinSet w, S.shift Δ α ξ r ∈ S.coinSet w' := by
  intro r hr
  have d1 : ∀ i, ((r.1 + Δ) i).degree < S.lam0 := fun i => dadd (hr.1 i).1 (hd i)
  have v1 : ∀ i, ∀ a ∈ S.I, ((r.1 + Δ) i).eval a = w' i a := fun i a ha => by
    simp [(hr.1 i).2 a ha, hv i a ha]
  refine ⟨fun i => ⟨d1 i, v1 i⟩, dsub hr.2.1 (dsum fun i => dC _ (hd i)),
    dsub (dadd hr.2.2.1 (S.corr_deg hI (fun i => (hr.1 i).1) _)) (S.corr_deg hI d1 _), ?_⟩
  simp only [shift, eval_sub, eval_add, sum_sub_distrib, sum_add_distrib, hr.2.2.2,
    S.corr_sum (fun i => (hr.1 i).2), S.corr_sum v1, hw _, hw' _, zero_add, sub_self]

theorem exists_delta (hL : Disjoint S.I S.L) (c₃ c₂ c₁ : S.Chal) (w w' : Fin 2 × κ → F → F) :
    ∃ Δ : Fin 2 × κ → F[X], (∀ i, (Δ i).degree < S.lam0) ∧
      (∀ i, ∀ a ∈ S.I, (Δ i).eval a = w' i a - w i a) ∧
      ∀ r, fed (S.msg (S.shift Δ c₁.1.1 c₁.1.2 r)) [c₃, c₂, c₁] = fed (S.msg r) [c₃, c₂, c₁] := by
  let Q : Finset F := S.I ∪ univ.image fun q => (c₂.2 q).1
  let Δ : Fin 2 × κ → F[X] := fun i =>
    Lagrange.interpolate Q id fun a => if a ∈ S.I then w' i a - w i a else 0
  have hd : ∀ i, (Δ i).degree < S.lam0 := fun i =>
    dmono (Lagrange.degree_interpolate_lt _ (Set.injOn_id _))
      ((card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans (by simp)) _))
  have ev : ∀ i, ∀ a ∈ Q, (Δ i).eval a = if a ∈ S.I then w' i a - w i a else 0 := fun i a ha =>
    Lagrange.eval_interpolate_at_node _ (Set.injOn_id _) ha
  have hv : ∀ i, ∀ a ∈ S.I, (Δ i).eval a = w' i a - w i a := fun i a ha => by
    rw [ev i a (mem_union_left _ ha)]; simp [ha]
  have h0 : ∀ i q, (Δ i).eval (c₂.2 q).1 = 0 := fun i q => by
    rw [ev i _ (mem_union_right _ (mem_image_of_mem _ (mem_univ q)))]
    simp [disjoint_right.mp hL (c₂.2 q).2]
  have e : ∀ r, fed (S.msg (S.shift Δ c₁.1.1 c₁.1.2 r)) [c₃, c₂, c₁] = fed (S.msg r) [c₃, c₂, c₁] := by
    intro r
    simp only [fed, msg, List.cons.injEq, Prod.mk.injEq, true_and, and_true]
    refine ⟨funext fun ζ => ?_, ?_, ?_⟩
    · split_ifs with h
      · obtain ⟨q, rfl⟩ := h
        simp [col, shift, h0, eval_finsetSum, corr_eval]
      · rfl
    · simp [psi0, shift, mul_add, sum_add_distrib]
    · simp only [psi1, shift, corr]; ring
  exact ⟨Δ, hd, hv, e⟩

theorem pwi [Finite F] (hI : S.I.Nonempty) (hL : Disjoint S.I S.L) :
    S.iop.PWI fun _ _ => True := by
  rintro x w w' ⟨m, c⟩ hw hw' hc -
  obtain ⟨c₃, c₂, c₁, rfl⟩ := List.length_eq_three.mp hc
  obtain ⟨Δ, hd, hv, e⟩ := S.exists_delta hL c₃ c₂ c₁ w w'
  have := unifOn_bij (S.coins_ok w) (S.coins_ok w') (S.shift Δ c₁.1.1 c₁.1.2)
    (S.shift (-Δ) c₁.1.1 c₁.1.2) (S.shift_neg _ _ _) (by simpa using S.shift_neg (-Δ) _ _)
    (S.shift_mem hI hw hw' hd hv _ _)
    (S.shift_mem hI hw' hw (by simpa using hd) (fun i a ha => by simp [hv i a ha]) _ _)
    fun r => @ite ℝ (fed (S.msg r) [c₃, c₂, c₁] = m) (propDecidable _) 1 0
  exact (E_congr _ fun r => by rw [e]; rfl).trans this

theorem leaf_unif [Finite F] (hI : S.I.Nonempty) (hL : Disjoint S.I S.L) (ht : 1 ≤ S.t) (w) (ζ : S.L) :
    (unifOn (S.coinSet w)).map (fun r => col r ζ) = unif (Col F κ) := by
  let Z : F[X] := C ((Lagrange.nodal S.I id).eval ζ.1)⁻¹ * Lagrange.nodal S.I id
  have z1 : Z.eval ζ.1 = 1 := by
    simp only [Z, eval_mul, eval_C]
    exact inv_mul_cancel₀ (Lagrange.eval_nodal_not_at_node fun a ha e =>
      disjoint_right.mp hL ζ.2 (by rw [e]; exact ha))
  have z0 : ∀ a ∈ S.I, Z.eval a = 0 := fun a ha => by
    have := Lagrange.eval_nodal_at_node (v := id) ha
    simp only [id] at this
    simp only [Z, eval_mul, this, mul_zero]
  have zd : Z.degree < (S.I.card + 1 : ℕ) := dC _ (nd (by simp))
  have := hI.card_pos
  have zd0 : Z.degree < S.lam0 := dmono zd (by unfold lam0; omega)
  have zd1 : Z.degree < S.lam1 := dmono zd (by unfold lam1 lam0; omega)
  let tr : Col F κ → Coins F κ → Coins F κ := fun a r =>
    (fun i => r.1 i + C (a.1 i) * Z, r.2.1 + C a.2.1 * Z, r.2.2 + C a.2.2 * Z)
  have mem : ∀ a, ∀ r ∈ S.coinSet w, tr a r ∈ S.coinSet w := fun a r hr =>
    ⟨fun i => ⟨dadd (hr.1 i).1 (dC _ zd0), fun b hb => by simp [tr, z0 b hb, (hr.1 i).2 b hb]⟩,
      dadd hr.2.1 (dC _ zd0), dadd hr.2.2.1 (dC _ zd1), by
        rw [← hr.2.2.2]; exact sum_congr rfl fun b hb => by simp [tr, z0 b hb]⟩
  refine eq_unif_of_inv _ fun a f => ?_
  rw [E_map, E_map, ← unifOn_bij (S.coins_ok w) (S.coins_ok w) (tr a) (tr (-a))
    (fun r => by simp [tr]) (fun r => by simp [tr]) (mem a) (mem (-a)) fun r => f (col r ζ)]
  refine E_congr _ fun r => congrArg f ?_
  simp only [col, tr, eval_add, eval_mul, eval_C, z1, mul_one]; rfl
end Inst
end Reproofs
