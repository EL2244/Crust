import Join.LaidKnowledgeHiding
import Join.VanishingPolynomial
/-! The body as coefficient vectors and the four tests: they are AccT of the parsed prefix; what the
wire omits is determined. Algebra only. -/
open Finset Polynomial Classical
set_option linter.unusedSectionVars false
namespace LoggedLedger.ApprovalProof
open ClaimLayer

section
variable {B : Type} [Field B]
/-- The polynomial with coefficients v 0, …, v (n-1) on the basis N. -/
noncomputable def nv (n : ℕ) (v : ℕ → B) : B[X] := ∑ i ∈ range n, C (v i) * nov B i
theorem nv_deg (d : ℕ) (v : ℕ → B) : (nv (d + 1) v).natDegree ≤ d :=
  natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_C_mul_le _ _).trans
    ((nov_monic i).2.trans_le (Nat.lt_succ_iff.1 (mem_range.1 hi)))
theorem nv_eval (n : ℕ) (v : ℕ → B) (a : B) : (nv n v).eval a = ∑ i ∈ range n, v i * (nov B i).eval a := by
  simp [nv, eval_finsetSum]
theorem nv_onto {d : ℕ} {p : B[X]} (h : p.natDegree ≤ d) : ∃ v, nv (d + 1) v = p := by
  obtain ⟨u, e⟩ := (Submodule.mem_span_range_iff_exists_fun B).1 ((spans_graded (fun g : Fin (d + 1) => nov B g) fun g => by
    rw [degree_eq_natDegree (nov_monic _).1.ne_zero, (nov_monic _).2]).2 p ((deg_lt_iff _ _).2 (.inr (by omega))))
  refine ⟨fun i => if h : i < d + 1 then u ⟨i, h⟩ else 0, ?_⟩
  rw [← e, nv, sum_range]
  exact sum_congr rfl fun i _ => by rw [dite_eq_left i.2, C_mul']
theorem interp_L {L I : Type} [Field L] [Algebra B L] [Fintype I] [DecidableEq I] (x : I → B) (w : I → L) (a : B) :
    (Lagrange.interpolate univ (fun ω => algebraMap B L (x ω)) w).eval (algebraMap B L a) =
      ∑ ω, (Lagrange.basis univ x ω).eval a • w ω := by
  simp [Lagrange.interpolate_apply, eval_finsetSum, Lagrange.basis, Lagrange.basisDivisor, eval_prod, Algebra.smul_def,
    mul_comm]
end

/-- Messages 2 and 3: R[i][e], the parts as sent, the tail (e, f, values of H), V[i]. -/
structure Msgs (B L H P S Hn : Type) where
  R : ℕ → H → B
  y : P → L
  (e f : S → L)
  h : Hn → L
  V : ℕ → L

namespace Lay
variable {B L H D U I S J Je G0 Gp Wc Qc G St Pt Ω Hn : Type} {m : ℕ} [Field B] [Field L] [Algebra B L] [Fintype B]
  [Fintype L] [Fintype H] [Fintype D] [Fintype U] [Fintype I] [Fintype S] [Fintype J] [Fintype Je] [Fintype G0]
  [Fintype Gp] [Fintype Wc] [Fintype Qc] [Fintype G] [Fintype St] [Fintype Pt] [Fintype Ω] [Fintype Hn] [Nonempty (G0 ⊕ Gp)]
  (Y : Lay B L D I S J Je G0 Gp Wc Qc m) (κ : Module.Basis U B L) (x : I → B) (Γ : G → (Rw D U → B) →ₗ[B] (H → B))
  (k d : ℕ) (ν : Hn ↪ L) (ι : S ↪ Hn) (kq : Cl Je J → G0 ⊕ Gp → B) (cq : Fin m → J → L) (c : Fin m → L)
  (g : G) (r : ∀ σ, Y.gates.Rs σ) (θ : Coin2 L S J Je) (b : Msgs B L H (Cl Je J × S) S Hn)
noncomputable def se (y : Cl Je J × S → L) (σ : S) : L := ∑ j, Y.τ.ψ (Y.je j) (y (.inl j, σ))
noncomputable def sf (y : Cl Je J × S → L) (σ : S) : L := ∑ j, Y.τ.ψ j (y (.inr (.inl j), σ))
/-- Σ φ^j v_j + Σ ρ_i c_i -/
noncomputable def sv (y : Cl Je J × S → L) (σ : S) : L :=
  ∑ j, Y.τ.ψ j (y (.inr (.inr j), σ)) + ∑ i : Fin m, Y.Z (r σ) ^ 2 * (r σ : L) ^ (i : ℕ) * c i
def T1 : Prop := ∑ σ, (θ.2.1 (.inl σ) * (b.e σ + Y.se b.y σ) + θ.2.1 (.inr (.inl σ)) * (b.f σ + Y.sf b.y σ) +
  θ.2.1 (.inr (.inr σ)) * (b.h (ι σ) + Y.sv c r b.y σ)) = 0
def T2 : Prop := (Lagrange.interpolate univ (ι.trans ν) b.e).eval θ.2.2 * (Lagrange.interpolate univ (ι.trans ν) b.f).eval θ.2.2 =
  (Lagrange.interpolate univ ν b.h).eval θ.2.2
def T3 : Prop := b.V (k - 1) = ∑ p, Y.dl θ p * Y.shift kq cq r p + ∑ p, Y.dl θ p * b.y p
/-- W_ka M1 + Σ w_r P_r at the point a. -/
noncomputable def vrest (a : B) (v : Rw D U → B) : L := (nov B k).eval a • ∑ u, v (.inr (1, u)) • κ u +
  ∑ i, v (.inl i) • (Lagrange.interpolate univ (fun ω => algebraMap B L (x ω)) fun ω =>
    ∑ p, Y.dl θ p * Y.a r p i ω).eval (algebraMap B L a)
def T4 (a : B) (v : Col B H D U) : Prop :=
  (∀ e, ∑ i ∈ range (d + 1), b.R i e * (nov B i).eval a = v.1 e + Γ g v.2 e) ∧
  ∑ i ∈ range (d + k + 1), (nov B i).eval a • b.V i = ∑ u, v.2 (.inr (0, u)) • κ u + Y.vrest κ x k r θ a v.2
noncomputable def parse : Pre B L H U (Cl Je J × S) (∀ σ, Y.gates.Rs σ) G :=
  ⟨g, r, fun e => nv (d + 1) (b.R · e), b.y - Y.shift kq cq r, Y.dl θ, fun u => nv (d + k + 1) fun i => κ.repr (b.V i) u⟩
omit Y in
noncomputable def ptail : Tail L S := (b.e, b.f, Lagrange.interpolate univ ν b.h)
/-- The public constants, split by class; c are the ports. -/
structure Split : Prop where
  hx : ∀ g, Y.kx g = ∑ j, kq (.inl j) g
  hb : ∀ g, Y.kb g = ∑ j, kq (.inr (.inl j)) g
  hc : ∀ g, Y.kc g = ∑ j, kq (.inr (.inr j)) g
  h0 : ∀ i, Y.c0 i = ∑ j, cq i j - c i

theorem T4_iff (a v) : Y.T4 κ x Γ k d g r θ b a v ↔ Fits Y.inner κ x (nov B k) Γ (Y.parse κ k d kq cq g r θ b) a v := by
  refine and_congr (forall_congr' fun e => by rw [← nv_eval]; rfl) (κ.ext_elem_iff.trans (forall_congr' fun u => Eq.congr ?_ ?_))
  · simp [parse, nv_eval, mul_comm]
  · simp only [vrest, interp_L, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, κ.repr_sum_self, smul_eq_mul,
      add_assoc, map_sum (s := (univ : Finset D)), map_sum (s := (univ : Finset I)), Finsupp.finsetSum_apply]
    refine congrArg _ (congrArg _ (sum_congr rfl fun i _ => ?_))
    rw [mul_comm, wt, Lagrange.interpolate_apply, eval_finsetSum]
    exact congrArg (· * _) (sum_congr rfl fun ω _ => by rw [eval_mul, eval_C, mul_comm]; rfl)
variable {Y kq cq c} [CharP B 2] (sp : Y.Split kq cq c)
include sp
theorem sums (y : Cl Je J × S → L) : Y.gates.e r (y - Y.shift kq cq r) = Y.se y ∧ Y.gates.f r (y - Y.shift kq cq r) = Y.sf y ∧
    Y.gates.v r (y - Y.shift kq cq r) = Y.sv c r y := by
  have : CharP L 2 := charP_of_injective_algebraMap (algebraMap B L).injective 2
  have a := Y.affine_parts sp.hx sp.hb sp.hc sp.h0 r (y - Y.shift kq cq r)
  rw [sub_add_cancel] at a
  exact ⟨funext fun σ => (a σ).1, funext fun σ => (a σ).2.1, funext fun σ => (a σ).2.2.trans (by
    simp only [sv, CharTwo.sub_eq_add, mul_sum, mul_assoc])⟩
theorem chk_iff (hn : Fintype.card Hn ≤ 2 * Fintype.card S - 1) : Y.T1 ι c r θ b ∧ T2 ν ι θ b ↔
    Y.chk (ι.trans ν) r (b.y - Y.shift kq cq r) (ptail ν b) θ := by
  have : CharP L 2 := charP_of_injective_algebraMap (algebraMap B L).injective 2
  obtain ⟨e1, e2, e3⟩ := sums r sp b.y
  rw [chk, e1, e2, e3, tests]
  refine .trans (and_congr (Eq.congr_left ?_) Iff.rfl) (and_iff_right
    (Hide.nd (Lagrange.degree_interpolate_lt _ ν.injective.injOn) (by rw [card_univ]; omega))).symm
  simp only [Fintype.sum_sum_type, brk, ptail, Sum.elim_inl, Sum.elim_inr, Pi.sub_apply, CharTwo.sub_eq_add, sum_add_distrib,
    add_assoc, Function.Embedding.trans_apply, Lagrange.eval_interpolate_at_node _ ν.injective.injOn (mem_univ _)]
/-- The four tests are AccT of the parsed prefix (cells om 0..k-1, k = 2^ka, mask factor W_ka). -/
theorem check_iff {om : ℕ → B} {n ka l : ℕ} (ho : Cantor om n) (hk : 2 ^ ka ≤ n) (e : I ≃ Fin (2 ^ ka))
    (hn : Fintype.card Hn ≤ 2 * Fintype.card S - 1) (pt : St × Pt ↪ B) (draw : Ω → Coin7 St Pt l) (O 𝒜 ω) :
    (Y.T1 ι c r θ b ∧ T2 ν ι θ b ∧ Y.T3 (2 ^ ka) kq cq r θ b ∧ Opens pt (draw ω) fun a => a ∈ 𝒜 ∧
      Y.T4 κ (fun ω => om (e ω)) Γ (2 ^ ka) d g r θ b a (O a)) ↔
    AccT Y.inner κ (fun ω => om (e ω)) (nov B (2 ^ ka)) Γ d pt draw
      (Y.chk (ι.trans ν) r (b.y - Y.shift kq cq r) (ptail ν b) θ) (Y.parse κ (2 ^ ka) d kq cq g r θ b) O 𝒜 ω := by
  have : CharP L 2 := charP_of_injective_algebraMap (algebraMap B L).injective 2
  rw [← and_assoc, chk_iff ν ι r θ b sp hn]
  refine and_congr Iff.rfl (and_congr ?_ (forall₂_congr fun a _ => and_congr Iff.rfl (Y.T4_iff κ _ Γ _ d kq cq g r θ b _ _)))
  rw [Clear, Fintype.card_congr e, Fintype.card_fin]
  refine .trans ?_ ((and_iff_right fun _ => nv_deg _ _).trans ((and_iff_right trivial).trans
    (and_iff_right fun _ => nv_deg _ _))).symm
  refine κ.ext_elem_iff.trans (forall_congr' fun u => Eq.congr ?_ (congrArg (κ.repr · u) ?_))
  · rw [← ho.cell_sum_last ka hk (A := d + 2 ^ ka + 1) (by omega) fun i => κ.repr (b.V i) u, sum_range, ← e.sum_comp]; rfl
  · simp only [parse, Pi.sub_apply, CharTwo.sub_eq_add, mul_add, sum_add_distrib, add_comm]
omit sp
/-- Every prefix within the degrees, with any tail within its degree, is parsed from some body. -/
theorem parse_onto (hn : 2 * Fintype.card S - 2 < Fintype.card Hn) {R : H → B[X]} {W : U → B[X]} (hR : Low d R)
    (hW : Low (d + k) W) (y) {tl : Tail L S} (ht : tl.2.2.natDegree ≤ 2 * Fintype.card S - 2) :
    ∃ b, Y.parse κ k d kq cq g r θ b = ⟨g, r, R, y, Y.dl θ, W⟩ ∧ ptail ν b = tl := by
  choose u hu using fun e => nv_onto (hR e)
  choose w hw using fun e => nv_onto (hW e)
  refine ⟨⟨fun i e => u e i, y + Y.shift kq cq r, tl.1, tl.2.1, fun a => tl.2.2.eval (ν a), fun i => ∑ e, w e i • κ e⟩, ?_, ?_⟩
  · simp only [parse, κ.repr_sum_self, hu, hw, add_sub_cancel_right]
  · rw [ptail, ← Lagrange.eq_interpolate ν.injective.injOn ((deg_lt_iff _ _).2 (.inr (ht.trans_lt hn)))]

variable (Y c)
/-- The brackets of the first test vanish and H = E F. -/
def Exact : Prop := b.e = Y.se b.y ∧ b.f = Y.sf b.y ∧ (∀ σ, b.e σ * b.f σ = Y.sv c r b.y σ) ∧
  ∀ a, b.h a = (Lagrange.interpolate univ (ι.trans ν) b.e * Lagrange.interpolate univ (ι.trans ν) b.f).eval (ν a)
end Lay
end LoggedLedger.ApprovalProof
