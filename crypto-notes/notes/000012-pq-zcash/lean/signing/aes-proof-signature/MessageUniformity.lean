import HonestProver
/-! Uniformity of the honest prover's messages. Rows: Rw (wires, pads, extra coefficients), Y (public),
(true, i) the rows of pi, (false, i) the rows of M. -/
open Finset Polynomial
namespace AesProofSig

abbrev Rows (Rw Y Dd : Type) := (Rw ⊕ Y) ⊕ Bool × Dd
/-- Extra coefficients, zeta, a, descent pads. -/
abbrev Front (L Sp : Type) (a m q n1 n2 : ℕ) :=
  ((Sp × ((Fin q → L) × (Fin m → L × L))) × (Cube a → L)) × ((Fin n1 → L) × (Fin n2 → L))

/-- Public data and layout. theta comes after n1 descent rounds; n2 more follow. A pad in L is read
off the front rows by weights k (its coordinates times the basis). tbl fills the front rows from a
fixed assignment of wires and from the pads and extra coefficients; Wc is the set of wire and public cells. -/
structure Lay (S L ι X Rw Y Dd Sp : Type) [Field S] [Field L] [Fintype L] [Algebra S L] [Fintype Rw] [Fintype Y]
    [Fintype Dd] (κ a m q n1 n2 : ℕ) where
  hp : ι → L
  φ : L ≃+* L
  Wb : Module.Basis Dd S L
  γ : Fin κ → L
  pubv : Y → Cube κ → L
  A : Cube a → Cube m → ι → Form L (Rows Rw Y Dd × Cube κ)
  B : Cube a → Cube m → ι → Form L (Rows Rw Y Dd × Cube κ)
  C : Cube a → Cube m → ι → Form L (Rows Rw Y Dd × Cube κ)
  Lin : X → Form L (Rows Rw Y Dd × Cube κ)
  kq : Fin q → Rw → Cube κ → L
  kz : Fin m → (Rw → Cube κ → L) × (Rw → Cube κ → L)
  ka : Cube a → Rw → Cube κ → L
  k1 : Fin n1 → Rw → Cube κ → L
  k2 : Fin n2 → Rw → Cube κ → L
  tbl : Front L Sp a m q n1 n2 → Rw → Cube κ → S
  Wc : Set (Rows Rw Y Dd × Cube κ)
  hγ : ∀ i, γ i ≠ 0
  Wc_front : ∀ bi j, (Sum.inr bi, j) ∉ Wc
  Wc_fixed : ∀ r j, (Sum.inl (Sum.inl r), j) ∈ Wc → ∀ f f', tbl f r j = tbl f' r j
  sA : ∀ t b h, (A t b h).1 ∈ supp Wc
  sB : ∀ t b h, (B t b h).1 ∈ supp Wc
  sC : ∀ t b h, (C t b h).1 ∈ supp Wc
  sL : ∀ x, (Lin x).1 ∈ supp Wc
  rq : ∀ f i, ip (kq i) (fun r j => algebraMap S L (tbl f r j)) = f.1.1.2.1 i
  rz1 : ∀ f i, ip (kz i).1 (fun r j => algebraMap S L (tbl f r j)) = (f.1.1.2.2 i).1
  rz2 : ∀ f i, ip (kz i).2 (fun r j => algebraMap S L (tbl f r j)) = (f.1.1.2.2 i).2
  ra : ∀ f t, ip (ka t) (fun r j => algebraMap S L (tbl f r j)) = f.1.2 t
  r1 : ∀ f s, ip (k1 s) (fun r j => algebraMap S L (tbl f r j)) = f.2.1 s
  r2 : ∀ f s, ip (k2 s) (fun r j => algebraMap S L (tbl f r j)) = f.2.2 s

structure Coins (S L P X Rw Dd : Type) (κ a m n1 n2 η l : ℕ) where
  Γ : Fin η → Rw ⊕ Bool × Dd → S
  τ1 : Fin m → L
  τ2 : Fin a → L
  r : L
  c : Fin m → L
  χ : L
  δ1 : Fin n1 → L
  θ : Cube a → L
  θ' : X → L
  δ2 : Fin n2 → L
  ρ : Fin κ → L
  J : Fin l ↪ P

variable {S L P ι X Rw Y Dd Sp : Type} [Field S] [Fintype S] [Field L] [Fintype L] [Algebra S L] [DecidableEq P]
  [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Rw] [DecidableEq Rw] [Fintype Y] [Fintype Dd] [DecidableEq Dd]
  [Fintype Sp] {κ a m q n1 n2 η l : ℕ}

/-- Phi(X), from the values of A, B, C. -/
noncomputable def Phi (hp : ι → L) (e : Cube a → L) (τ : Fin m → L) (A B C' : Cube a → Cube m → ι → L) : L[X] :=
  ∑ t, C (e t) * ∑ b, C (eqv τ b) * (Lagrange.interpolate univ hp (A t b) * Lagrange.interpolate univ hp (B t b) -
    Lagrange.interpolate univ hp (C' t b))
/-- Coefficients 1 and 2 of the round polynomials of the zerocheck rounds. -/
def zcM (e : Cube a → L) : (m : ℕ) → (τ c : Fin m → L) → (A B C : Cube a → Cube m → L) → Fin m → L × L
  | 0, _, _, _, _, _ => default
  | m + 1, τ, c, A, B, C => Fin.cons
      (∑ t, e t * ∑ b, eqv (Fin.tail τ) b *
        (A t (Fin.cons false b) * (B t (Fin.cons true b) - B t (Fin.cons false b)) +
         (A t (Fin.cons true b) - A t (Fin.cons false b)) * B t (Fin.cons false b) -
         (C t (Fin.cons true b) - C t (Fin.cons false b))),
       ∑ t, e t * ∑ b, eqv (Fin.tail τ) b * ((A t (Fin.cons true b) - A t (Fin.cons false b)) *
         (B t (Fin.cons true b) - B t (Fin.cons false b))))
      (zcM e m (Fin.tail τ) (Fin.tail c) (fun t => fold (c 0) (A t)) (fun t => fold (c 0) (B t)) fun t => fold (c 0) (C t))

/-- Weights on front rows, zero elsewhere. -/
def ex0 : (Rw → Cube κ → L) →ₗ[L] (Rows Rw Y Dd × Cube κ → L) where
  toFun k u := Sum.elim (Sum.elim k 0) 0 u.1 u.2
  map_add' a b := by funext ⟨w, j⟩; rcases w with (w | w) | w <;> simp
  map_smul' c a := by funext ⟨w, j⟩; rcases w with (w | w) | w <;> simp

namespace Lay
variable (z : Lay S L ι X Rw Y Dd Sp κ a m q n1 n2) (k : Coins S L P X Rw Dd κ a m n1 n2 η l)
  (v : Rows Rw Y Dd × Cube κ → L)
def pad (w : Rw → Cube κ → L) : Form L (Rows Rw Y Dd × Cube κ) := (pad0 (ex0 w), 0)
noncomputable def Pi : Form L (Rows Rw Y Dd × Cube κ) :=
  (pad0 (fun u => wtsD z.Wb z.γ 0 u.1 u.2) + ∑ s, padAt z.φ s.1 (ex0 (z.k1 s)) + ∑ s, padAt z.φ (s.1 + n1) (ex0 (z.k2 s)), 0)
def ev := evF v z.φ (n2 + n1)
def ew := evF v (z.φ ^ 2 ^ n1) n2
noncomputable def fd (A : Cube m → ι → Form L (Rows Rw Y Dd × Cube κ)) := ∑ b, eqv k.c b • atr z.hp k.r (A b)
noncomputable def kpw : Rw → Cube κ → L := (Lagrange.nodal univ z.hp).eval k.r • ∑ i, k.r ^ i.1 • z.kq i +
  ∑ i, ((k.c i - k.τ1 i) • (z.kz i).1 + (k.c i ^ 2 - k.τ1 i) • (z.kz i).2)
/-! The messages, as functions of the symbols v. -/
noncomputable def q0 (i : Fin q) : L := (Phi z.hp (eqv k.τ2) k.τ1 (fun t b h => z.ew v (z.A t b h))
  (fun t b h => z.ev v (z.B t b h)) (fun t b h => z.ev v (z.C t b h)) /ₘ Lagrange.nodal univ z.hp).coeff i
noncomputable def z0 : Fin m → L × L := zcM (eqv k.τ2) m k.τ1 k.c (fun t b => atr z.hp k.r fun h => z.ew v (z.A t b h))
  (fun t b => atr z.hp k.r fun h => z.ev v (z.B t b h)) fun t b => atr z.hp k.r fun h => z.ev v (z.C t b h)
noncomputable def mbar : (Fin q → L) × (Fin m → L × L) :=
  (fun i => z.q0 k v i + z.ev v (pad (z.kq i)), fun i => z.z0 k v i + (z.ev v (pad (z.kz i).1), z.ev v (pad (z.kz i).2)))
noncomputable def c' : L := ∑ t, z.ew v (pad (z.ka t)) * z.ev v (z.fd k (z.B t)) + z.ev v z.Pi
noncomputable def G (t : Cube a) := (k.χ * eqv k.τ2 t) • z.fd k (z.A t) + pad (z.ka t)
noncomputable def eps (t : Cube a) : L := z.ew v (z.G k t)
noncomputable def f0 (ε : Cube a → L) :=
  ∑ t, ε t • z.fd k (z.B t) + k.χ • (pad (z.kpw k) - ∑ t, eqv k.τ2 t • z.fd k (z.C t)) + z.Pi
noncomputable def f1 (ε : Cube a → L) :=
  dC n1 z.φ k.δ1 (z.f0 k ε).1 + (∑ t, k.θ t • (z.G k t).1 + ∑ x, k.θ' x • (z.Lin x).1)
noncomputable def o : (Fin n1 → L) × (Fin n2 → L) :=
  (dM v n2 n1 z.φ k.δ1 (z.f0 k (z.eps k v)).1, dM v 0 n2 (z.φ ^ 2 ^ n1) k.δ2 (z.f1 k (z.eps k v)))
noncomputable def g (ε : Cube a → L) (w : Rows Rw Y Dd) (j : Cube κ) : L :=
  dC n2 (z.φ ^ 2 ^ n1) k.δ2 (z.f1 k ε) (w, j) 0
def com : Rw ⊕ Bool × Dd → Rows Rw Y Dd := Sum.map Sum.inl id
/-- c', the column messages, and the top coefficients of V but the one at j0. -/
noncomputable def back (j0 : Cube κ) : L × (Fin κ → L × L) × ({j // j ≠ j0} → L) :=
  (z.c' k v, tr κ k.ρ (z.g k (z.eps k v)) (fun w j => v (w, j)),
    fun j => ∑ w, mle k.ρ (z.g k (z.eps k v) (com w)) * v (com w, j))

abbrev Tape (S L Rw Dd Sp : Type) (κ a m q n1 n2 η l : ℕ) :=
  (((Front L Sp a m q n1 n2 × ((Cube κ → L) × (Cube κ → L))) × (Rw ⊕ Dd → Fin l → S)) × (Fin l → L)) ×
    (Fin η → Fin l ⊕ Cube κ → S)
noncomputable def top (T : Front L Sp a m q n1 n2 × ((Cube κ → L) × (Cube κ → L))) : Rw ⊕ Bool × Dd → Cube κ → S :=
  Sum.elim (z.tbl T.1) fun bi j => z.Wb.repr ((if bi.1 then T.2.1 else T.2.2) j) bi.2
noncomputable def low (u : Rw ⊕ Dd → Fin l → S) (M : Fin l → L) : Rw ⊕ Bool × Dd → Fin l → S :=
  Sum.elim (fun r => u (.inl r)) fun bi i => if bi.1 then u (.inr bi.2) i else z.Wb.repr (M i) bi.2
noncomputable def tf (f : Front L Sp a m q n1 n2) : Rw ⊕ Y → Cube κ → L :=
  Sum.elim (fun r j => algebraMap S L (z.tbl f r j)) z.pubv
noncomputable def sy (T : Front L Sp a m q n1 n2 × ((Cube κ → L) × (Cube κ → L))) (u : Rows Rw Y Dd × Cube κ) : L :=
  tabD z.Wb (z.tf T.1) T.2 u.1 u.2
/-- The extra coefficients, and all that is sent: mbar, eps, o, (c', column messages, top of V), the rows at J,
the low part of V, and R; rows, V and R in coefficients for the basis (N, N'). -/
noncomputable def view (x : P → S) (N : Fin l → S[X]) (N' : Cube κ → S[X]) (j0 : Cube κ)
    (T : Tape S L Rw Dd Sp κ a m q n1 n2 η l) :=
  (((((((T.1.1.1.1.1.1.1, z.mbar k (z.sy T.1.1.1)), z.eps k (z.sy T.1.1.1)), z.o k (z.sy T.1.1.1)),
    z.back k (z.sy T.1.1.1) j0),
    fun (w : Rw ⊕ Dd) i => (∑ j, z.top T.1.1.1 (w.map id (true, ·)) j • N' j + ∑ i, T.1.1.2 w i • N i).eval (x (k.J i))),
    fun i => ∑ w, mle k.ρ (z.g k (z.eps k (z.sy T.1.1.1)) (com w)) * algebraMap S L (z.low T.1.1.2 T.1.2 w i)),
    fun e i => ∑ w, k.Γ e w * Sum.elim (z.low T.1.1.2 T.1.2 w) (z.top T.1.1.1 w) i + T.2 e i)

lemma sy_fix (T T') : ∀ u ∈ z.Wc, z.sy T u = z.sy T' u := by
  rintro ⟨(r | y) | bi, j⟩ h
  · exact congrArg (algebraMap S L) (z.Wc_fixed r j h _ _)
  · rfl
  · exact (z.Wc_front _ _ h).elim
lemma dot (T) (w : Rw → Cube κ → L) :
    ∑ u, ex0 w u * z.sy T u = ip w fun r j => algebraMap S L (z.tbl T.1 r j) := by
  simp [ex0, sy, tabD, tf, ip, Fintype.sum_prod_type]
lemma ev_pad (T ψ n) (w : Rw → Cube κ → L) :
    evF (z.sy T) ψ n (pad w) = ip w fun r j => algebraMap S L (z.tbl T.1 r j) := by
  rw [← dot, ← lin_pad0 _ ψ n]; exact add_zero _
lemma fd_supp {A : Cube m → ι → Form L (Rows Rw Y Dd × Cube κ)} (h : ∀ b i, (A b i).1 ∈ supp z.Wc) :
    (z.fd k A).1 ∈ supp z.Wc := by
  simp only [fd, atr, Prod.fst_sum, Prod.smul_fst]
  exact sum_mem fun b _ => Submodule.smul_mem _ _ (sum_mem fun i _ => Submodule.smul_mem _ _ (h b i))
lemma mbar_eq (T T') : z.mbar k (z.sy T) = (z.q0 k (z.sy T'), z.z0 k (z.sy T')) + T.1.1.1.2 := by
  have a : ∀ t b h, z.ew (z.sy T) (z.A t b h) = z.ew (z.sy T') (z.A t b h) := fun t b h => evF_supp (z.sy_fix _ _) _ _ (z.sA t b h)
  have b : ∀ t b h, z.ev (z.sy T) (z.B t b h) = z.ev (z.sy T') (z.B t b h) := fun t b h => evF_supp (z.sy_fix _ _) _ _ (z.sB t b h)
  have c : ∀ t b h, z.ev (z.sy T) (z.C t b h) = z.ev (z.sy T') (z.C t b h) := fun t b h => evF_supp (z.sy_fix _ _) _ _ (z.sC t b h)
  unfold mbar q0 z0
  simp only [a, b, c]
  simp only [ev, ev_pad, z.rq, z.rz1, z.rz2]; rfl
lemma eps_eq (T T') : z.eps k (z.sy T) =
    (fun t => k.χ * eqv k.τ2 t * z.ew (z.sy T') (z.fd k (z.A t))) + T.1.1.2 := by
  funext t
  simp only [eps, G, map_add, map_smul, ew, ev_pad, z.ra, smul_eq_mul, Pi.add_apply,
    evF_supp (z.sy_fix T T') _ _ (z.fd_supp k (z.sA t))]
noncomputable def w0 (ε : Cube a → L) := ∑ t, ε t • (z.fd k (z.B t)).1 - k.χ • ∑ t, eqv k.τ2 t • (z.fd k (z.C t)).1
noncomputable def w1 (ε : Cube a → L) := dC n1 z.φ k.δ1 (z.w0 k ε) +
  (∑ t, k.θ t • (k.χ * eqv k.τ2 t) • (z.fd k (z.A t)).1 + ∑ x, k.θ' x • (z.Lin x).1)
lemma w0_supp (ε) : z.w0 k ε ∈ supp z.Wc := sub_mem (sum_mem fun t _ => Submodule.smul_mem _ _ (z.fd_supp k (z.sB t)))
  (Submodule.smul_mem _ _ (sum_mem fun t _ => Submodule.smul_mem _ _ (z.fd_supp k (z.sC t))))
lemma w1_supp (ε) : z.w1 k ε ∈ supp z.Wc := add_mem (dC_supp _ _ _ (z.w0_supp k ε)) (add_mem
  (sum_mem fun t _ => Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (z.fd_supp k (z.sA t))))
  (sum_mem fun x _ => Submodule.smul_mem _ _ (z.sL x)))
lemma f0_eq (ε) : (z.f0 k ε).1 = z.w0 k ε + pad0 (k.χ • ex0 (z.kpw k) + fun u => wtsD z.Wb z.γ 0 u.1 u.2) +
    ∑ s, padAt z.φ s.1 (ex0 (z.k1 s)) + ∑ s, padAt z.φ (s.1 + n1) (ex0 (z.k2 s)) := by
  simp only [f0, w0, Pi, pad, Prod.fst_add, Prod.fst_sub, Prod.fst_sum, Prod.smul_fst, map_add, map_smul, smul_sub]
  abel
lemma f1_eq (ε) : z.f1 k ε = z.w1 k ε + pad0 (ex0 (k.χ • z.kpw k + ∑ s, k.δ1 s • z.k1 s + ∑ t, k.θ t • z.ka t) +
    fun u => wtsD z.Wb z.γ 0 u.1 u.2) + ∑ s, padAt (z.φ ^ 2 ^ n1) s.1 (ex0 (z.k2 s)) +
    ∑ s : Fin 0, padAt (z.φ ^ 2 ^ n1) (s.1 + n2) 0 := by
  rw [f1, f0_eq, (desc_pads 0 0 _ _ _ _ _ _ _ _).2]
  simp only [w1, G, pad, Prod.fst_add, Prod.smul_fst, map_add, map_smul, map_sum, smul_add, sum_add_distrib,
    Finset.univ_eq_empty, sum_empty]
  abel
lemma o_eq (T T') : z.o k (z.sy T) = (dM (z.sy T') n2 n1 z.φ k.δ1 (z.w0 k (z.eps k (z.sy T))),
    dM (z.sy T') 0 n2 (z.φ ^ 2 ^ n1) k.δ2 (z.w1 k (z.eps k (z.sy T)))) + T.1.2 := by
  rw [o, f0_eq, f1_eq, (desc_pads _ _ _ _ _ _ _ _ _ _).1, (desc_pads _ _ _ (fun _ => 0) _ _ _ _ _ _).1,
    dM_supp (z.sy_fix T T') _ _ _ _ (z.w0_supp k _), dM_supp (z.sy_fix T T') _ _ _ _ (z.w1_supp k _)]
  simp only [dot, z.r1, z.r2]; rfl
lemma g_eq (ε) : z.g k ε = wtsD z.Wb z.γ fun w => z.g k ε (.inl w) := by
  funext w j
  rcases w with w | bi
  · rfl
  have : dC n2 (z.φ ^ 2 ^ n1) k.δ2 (z.w1 k ε) (.inr bi, j) = 0 := dC_supp _ _ _ (z.w1_supp k ε) _ (z.Wc_front _ _)
  rw [g, f1_eq, (desc_pads 0 0 _ (fun _ => 0) _ _ _ _ _ _).2]
  simp [this, pad0, ex0, wtsD]

lemma back_unif (j0) (h0 : eqv k.ρ j0 ≠ 0) (f : Front L Sp a m q n1 n2) : Unif fun p => z.back k (z.sy (f, p)) j0 := by
  set ε := z.eps k (z.sy (f, 0))
  have hε : ∀ p, z.eps k (z.sy (f, p)) = ε := fun p => by rw [eps_eq _ _ _ (f, 0)]; exact (eps_eq _ _ (f, 0) (f, 0)).symm
  set a' := fun w => z.g k ε (.inl w)
  have key : ∀ p, z.back k (z.sy (f, p)) j0 = (z.c' k (z.sy (f, 0)) - ip a' (z.tf f), 0,
      fun j => -∑ y, mle k.ρ (a' (.inr y)) * z.pubv y j.1) + shown k.ρ j0 (wts z.γ a') (tab (z.tf f) p) := fun p => by
    rw [← shown_D z.Wb, back, hε, g_eq]
    refine Prod.ext ?_ (Prod.ext (zero_add _).symm ?_)
    · have pi : ∀ p, z.ev (z.sy (f, p)) z.Pi = ∑ u : Rows Rw Y Dd × Cube κ, wtsD z.Wb z.γ 0 u.1 u.2 * z.sy (f, p) u +
          ∑ s, (z.φ ^ 2 ^ s.1) (f.2.1 s) + ∑ s, (z.φ ^ 2 ^ (s.1 + n1)) (f.2.2 s) := fun p => by
        show linL (z.sy (f, p)) z.φ (n2 + n1) z.Pi.1 + (0 : L) = _
        simp only [Pi, map_add, map_sum, add_zero]
        refine congrArg₂ _ (congrArg₂ _ (lin_pad0 _ _ _ _) (sum_congr rfl fun s _ => ?_)) (sum_congr rfl fun s _ => ?_)
        · exact (lin_padAt _ _ _ _ _ (by omega)).trans (by rw [dot, z.r1])
        · exact (lin_padAt _ _ _ _ _ (by omega)).trans (by rw [dot, z.r2])
      have b : ∀ t, z.ev (z.sy (f, p)) (z.fd k (z.B t)) = z.ev (z.sy (f, 0)) (z.fd k (z.B t)) :=
        fun t => evF_supp (z.sy_fix _ _) _ _ (z.fd_supp k (z.sB t))
      simp only [c', pi, b, ew, ev_pad, Prod.fst_add, shown, AddMonoidHom.mk'_apply]
      simp only [ip, Fintype.sum_prod_type, Fintype.sum_sum_type (α₁ := Rw ⊕ Y), sy, wtsD, tabD, Sum.elim_inl, Sum.elim_inr]
      simp; ring
    · funext j
      simp [shown, com, sy, wtsD, tabD, tf, a']
      ring
  intro y
  simp only [key, ← eq_sub_iff_add_eq']
  exact shown_unif z.γ k.ρ z.hγ j0 h0 _ _ _

/-- UNIFORMITY, fixed coins: for any wires, any coins with eq(rho, j0) nonzero, the extra coefficients and everything
the honest prover sends are jointly uniform over the tape. -/
theorem view_unif (x : P → S) (hx : Function.Injective x) (N : Fin l → S[X]) (hN : LinearIndependent S N)
    (hd : ∀ i, (N i).natDegree < l) (N' : Cube κ → S[X]) (j0) (h0 : eqv k.ρ j0 ≠ 0) :
    Unif (z.view k x N N' j0) := by
  have u0 : Unif fun s : Sp => s := Unif.bij Function.bijective_id
  let T0 : Sp → Front L Sp a m q n1 n2 × ((Cube κ → L) × (Cube κ → L)) := fun s => ((((s, 0), 0), 0), 0)
  let e0 := fun s t => k.χ * eqv k.τ2 t * z.ew (z.sy (T0 s)) (z.fd k (z.A t))
  have u3 := ((u0.tri fun s => Unif.pad (z.q0 k (z.sy (T0 s)), z.z0 k (z.sy (T0 s)))).tri
    fun s => Unif.pad (e0 s.1)).tri fun s => Unif.pad (dM (z.sy (T0 s.1.1)) n2 n1 z.φ k.δ1 (z.w0 k (e0 s.1.1 + s.2)),
      dM (z.sy (T0 s.1.1)) 0 n2 (z.φ ^ 2 ^ n1) k.δ2 (z.w1 k (e0 s.1.1 + s.2)))
  have v5 : ∀ T, Unif fun (u : Rw ⊕ Dd → Fin l → S) w i =>
      (∑ j, z.top T (w.map id (true, ·)) j • N' j + ∑ i, u w i • N i).eval (x (k.J i)) := fun T =>
    Unif.bij (Function.Bijective.piMap fun r => open_bij x hx k.J N hN hd _)
  have v6 : ∀ (ε) (u : Rw ⊕ Dd → Fin l → S), Unif fun (M : Fin l → L) i =>
      ∑ w, mle k.ρ (z.g k ε (com w)) * algebraMap S L (z.low u M w i) := fun ε u => by
    convert Unif.pad (fun i => ∑ w, mle k.ρ (z.g k ε (com w)) * algebraMap S L (z.low u 0 w i)) using 2 with M
    funext i
    have m1 : ∀ d, mle k.ρ (z.g k ε (.inr (false, d))) = z.Wb d := fun d => by
      have := mle_one κ k.ρ
      rw [g_eq]; simp only [mle, wtsD, Pi.one_apply, mul_one] at this ⊢
      simp [← sum_mul, this]
    have r := z.Wb.sum_repr (M i)
    simp only [Algebra.smul_def] at r
    simp [com, low, Fintype.sum_prod_type, m1, sum_add_distrib]
    rw [add_assoc]; congr 2; simpa only [mul_comm] using r
  have := (((u3.tri (z.back_unif k j0 h0)).tri v5).tri fun T => v6 (z.eps k (z.sy T.1)) T.2).tri fun T =>
    Unif.pad (A := Fin η → Fin l ⊕ Cube κ → S) fun e i => ∑ w, k.Γ e w * Sum.elim (z.low T.1.2 T.2 w) (z.top T.1.1 w) i
  convert this using 2 with T
  unfold view
  rw [mbar_eq _ _ _ (T0 T.1.1.1.1.1.1.1), o_eq _ _ _ (T0 T.1.1.1.1.1.1.1)]
  refine Prod.ext (Prod.ext (Prod.ext (Prod.ext ?_ rfl) rfl) rfl) rfl
  simp only [eps_eq _ _ _ (T0 T.1.1.1.1.1.1.1)]; rfl
end Lay
end AesProofSig
#print axioms AesProofSig.Lay.view_unif
