import DescentForms
/-! The byte format's forms, weights and descent messages, for any relation. -/
open Finset Polynomial
namespace AesProofSig
open AesBytes
attribute [local irreducible] eL linInv wL frob unpack wd

noncomputable def duL (j : Fin 8) : LL := algebraMap K LL (wd (duN j))
noncomputable def nB (i : ℕ) : LL := eL (la (Fin.ofNat 8 i + 1) ^ 128) + wL * eL (la (Fin.ofNat 8 i - 1) ^ 2)
noncomputable def nC (i : ℕ) : LL := wL * eL (la (Fin.ofNat 8 i))
lemma Tr_byte (t : K) (j) : Tr (frob ^ 2 ^ 3) 3 (duL j * algebraMap K LL t) = eL (unpack t j) := by
  simp only [Tr, ← pow_mul, frob_pow, eL, RingHom.comp_apply, unpack_tr, tr3, duL, ← map_mul, map_sum, map_pow]
  rfl

section forms
variable {U : Type} [Fintype U] [DecidableEq U]
/-- A form that is linear in the bytes, with coefficients c. -/
noncomputable def fL' (c : U × Fin 8 → LL) : Form LL U := (Ex duL (frob ^ 2 ^ 3) 0 fun b _ => c b, 0)
noncomputable def fB (w : U × Fin 8) : Form LL U := (Ex duL frob 3 fun b i => if w = b then nB i else 0, 0)
noncomputable def fC (w : U × Fin 8) (x : U × Fin 8 → B) : Form LL U :=
  (Ex duL frob 3 fun b i => (if w = b then nC i else 0) + if i = 7 then (frob ^ i) (eL (x b)) else 0, 0)
variable (t : U → K)
theorem ev_fL (c) : evF (fun u => algebraMap K LL (t u)) (frob ^ 2 ^ 3) 3 (fL' c) = ∑ b, c b * eL (unpack (t b.1) b.2) := by
  have := lin_Ex duL (fun u => algebraMap K LL (t u)) 3 0 (frob ^ 2 ^ 3) fun b _ => c b
  refine (add_zero _).trans (this.trans ?_)
  simp only [pow_zero, pow_one, Tr_byte, lin, range_one, sum_singleton, RingAut.one_apply]
lemma ev_arr (w : U × Fin 8) (x : U × Fin 8 → B) (n : ℕ → LL) (mx : LL) : lin (fun u => algebraMap K LL (t u)) frob 6
    (Ex duL frob 3 (arr (fun _ : Unit => w) (fun _ b => eL (x b)) frob 3 (fun _ => n) fun _ => mx)) =
    ∑ i : Fin 8, n i * eL (unpack (t w.1) w.2) ^ 2 ^ i.1 + mx * eL ((∑ b, x b * unpack (t b.1) b.2) ^ 128) := by
  rw [lin_Ex duL _ 3 3, lin_arr, Fintype.sum_unique, Finset.sum_range]
  simp only [Tr_byte, frob_pow, map_pow eL, map_sum eL, map_mul eL, show 2 ^ (2 ^ 3 - 1) = 128 from rfl]
  rfl
theorem ev_fB (w) : evF (fun u => algebraMap K LL (t u)) frob 6 (fB w) =
    eL (linInv (unpack (t w.1) w.2) ^ 128) + wL * eL (linInv (unpack (t w.1) w.2) ^ 2) := by
  have h := ev_arr t w 0 nB 0
  have f := fmt_n 1 0 (unpack (t w.1) w.2)
  simp only [one_mul, zero_mul, add_zero] at f h
  rw [f]
  have e : arr (fun _ : Unit => w) (fun _ b => eL ((0 : U × Fin 8 → B) b)) frob 3 (fun _ => nB) (fun _ => 0) =
      fun b i => if w = b then nB i else 0 := by funext b i; simp [arr]
  rw [e] at h
  refine (add_zero _).trans (h.trans ?_)
  simp only [nB, Fin.ofNat_val_eq_self]
theorem ev_fC (w x) : evF (fun u => algebraMap K LL (t u)) frob 6 (fC w x) =
    eL ((∑ b, x b * unpack (t b.1) b.2) ^ 128) + wL * eL (linInv (unpack (t w.1) w.2)) := by
  have h := ev_arr t w x nC 1
  have f := fmt_n 0 1 (unpack (t w.1) w.2)
  simp only [one_mul, zero_mul, zero_add] at f h
  rw [f, add_comm]
  have e : arr (fun _ : Unit => w) (fun _ b => eL (x b)) frob 3 (fun _ => nC) (fun _ => 1) =
      fun b i => (if w = b then nC i else 0) + if i = 7 then (frob ^ i) (eL (x b)) else 0 := by
    funext b i; simp only [arr, Fintype.sum_unique, one_mul, show 2 ^ 3 - 1 = 7 from rfl]
  rw [e] at h
  refine (add_zero _).trans (h.trans ?_)
  simp only [nC, Fin.ofNat_val_eq_self]
lemma Ex_supp {Wc : Set U} (ψ k) (n : U × Fin 8 → ℕ → LL) (h : ∀ b, b.1 ∉ Wc → ∀ i, n b i = 0) : Ex duL ψ k n ∈ supp Wc :=
  fun u hu => _root_.funext fun J => (Ex_apply duL ψ k n u J).trans <| sum_eq_zero fun j _ => by rw [h (u, j) hu, zero_mul]
end forms

variable {P ι X Rw Y Dd Sp : Type} [DecidableEq P] [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Rw] [DecidableEq Rw]
  [Fintype Y] [DecidableEq Y] [Fintype Dd] [DecidableEq Dd] [Fintype Sp] {κ a m q η l : ℕ}

/-- The weight recursions of the byte format. Gate u = (t, b, h) has wire byte wb u, input coefficients xc u on the bytes
of all words (public words included), and lv u = 1, or 0 if the index is unused; cc are the claims.
Then the prover's o_s and the simulator's weights a(cell) are those of the recursions. -/
theorem fmt_weights (z : Lay K LL ι X Rw Y Dd Sp κ a m q 3 3) (k : Coins K LL P X Rw Dd κ a m 3 3 η l)
    (lv : Cube a × Cube m × ι → LL) (wb : Cube a × Cube m × ι → (Rows Rw Y Dd × Cube κ) × Fin 8)
    (xc : Cube a × Cube m × ι → (Rows Rw Y Dd × Cube κ) × Fin 8 → B) (cc : X → (Rows Rw Y Dd × Cube κ) × Fin 8 → LL)
    (hφ : z.φ = frob) (hA : ∀ t b h, z.A t b h = lv (t, b, h) • fL' fun β => eL (xc (t, b, h) β))
    (hB : ∀ t b h, z.B t b h = lv (t, b, h) • fB (wb (t, b, h)))
    (hC : ∀ t b h, z.C t b h = lv (t, b, h) • fC (wb (t, b, h)) (xc (t, b, h))) (hL : ∀ x, z.Lin x = fL' (cc x))
    (ε : Cube a → LL) (tw : Rows Rw Y Dd × Cube κ → K) :
    let v := fun u => algebraMap K LL (tw u)
    let ce := fun t => k.χ * eqv k.τ2 t
    let lam := fun u : Cube a × Cube m × ι => lv u * ((Lagrange.basis univ z.hp u.2.2).eval k.r * eqv k.c u.2.1)
    let n0 := fun u i => lam u * (ε u.1 * nB i + ce u.1 * nC i)
    let m0 := fun u => lam u * ce u.1
    let n1 := nUp frob 1 (k.δ1 0) n0
    let m1 := mUp frob 1 (k.δ1 0) m0
    let n2 := nUp frob 2 (k.δ1 1) n1
    let m2 := mUp frob 2 (k.δ1 1) m1
    let ga := fun β => ∑ u, ((if wb u = β then nUp frob 4 (k.δ1 2) n2 u 0 else 0) +
      (k.θ u.1 * ce u.1 * lam u + mUp frob 4 (k.δ1 2) m2 u) * eL (xc u β)) + ∑ x, k.θ' x * cc x β
    let vb := fun u => eL (unpack (tw (wb u).1) (wb u).2)
    let xb := fun u => eL (∑ β, xc u β * unpack (tw β.1) β.2)
    (z.f0 k ε).2 = 0 ∧ (∀ t, (z.G k t).2 = 0) ∧
    dM v 3 3 z.φ k.δ1 (z.f0 k ε).1 = ![oOf frob 1 vb xb n0 m0, oOf frob 2 vb xb n1 m1, oOf frob 4 vb xb n2 m2] +
      (fun s => ∑ u, ex0 (z.k1 s) u * v u) ∧
    dM v 0 3 (z.φ ^ 2 ^ 3) k.δ2 (z.f1 k ε) = gaM duL v 3 (frob ^ 2 ^ 3) k.δ2 ga + (fun s => ∑ u, ex0 (z.k2 s) u * v u) ∧
    ∀ w j, z.g k ε w j = ∑ i, gaC 3 (frob ^ 2 ^ 3) k.δ2 ga ((w, j), i) * duL i +
      (ex0 (k.χ • z.kpw k + ∑ s, k.δ1 s • z.k1 s + ∑ t, k.θ t • z.ka t + ∑ s, k.δ2 s • z.k2 s) (w, j) +
        wtsD z.Wb z.γ 0 w j) := by
  intro v ce lam n0 m0 n1 m1 n2 m2 ga vb xb
  have t2 : (2 : LL) = 0 := CharTwo.two_eq_zero
  have w0 : z.w0 k ε = Ex duL frob 3 (arr wb (fun u β => eL (xc u β)) frob 3 n0 m0) := by
    simp only [Lay.w0, Lay.fd, atr, hB, hC, fB, fC, Prod.fst_sum, Prod.smul_fst, ← map_smul, ← map_sum, ← map_sub]
    congr 1
    funext β i
    simp only [arr, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type, mul_sum,
      ← sum_sub_distrib, n0, m0, lam, ce, show 2 ^ 3 - 1 = 7 from rfl, CharTwo.sub_eq_add, ← sum_add_distrib]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    split_ifs <;> ring
  have y : (fun b : (Rows Rw Y Dd × Cube κ) × Fin 8 => Tr (frob ^ 2 ^ 3) 3 (duL b.2 * v b.1)) =
      fun b => eL (unpack (tw b.1) b.2) := funext fun b => Tr_byte _ _
  obtain ⟨s1, s2⟩ := stepDescentWeights wb (fun u β => eL (xc u β)) frob k.δ1 (fun b => eL (unpack (tw b.1) b.2)) n0 m0
  obtain ⟨N, w1, hN⟩ : ∃ N, z.w1 k ε = Ex duL (frob ^ 2 ^ 3) 0 N ∧ (fun b => N b 0) = ga := by
    refine ⟨?_, ?_, ?_⟩
    swap
    · simp only [Lay.w1, w0, hφ, (Ex_desc duL v 3 3 frob k.δ1 _).1, Lay.fd, atr, hA, hL, fL', Prod.fst_sum, Prod.smul_fst,
        ← map_smul, ← map_sum, ← map_add]
      rfl
    · funext β
      simp only [Pi.add_apply, s1, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ga, ← add_assoc]
      congr 1
      simp only [Fintype.sum_prod_type, mul_sum, ← sum_add_distrib, lam, ce]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  refine ⟨?_, fun t => ?_, ?_, ?_, fun w j => ?_⟩
  · simp [Lay.f0, Lay.fd, atr, hB, hC, fB, fC, Lay.pad, Lay.Pi, Prod.snd_sum]
  · simp [Lay.G, Lay.fd, atr, hA, fL', Lay.pad, Prod.snd_sum]
  · rw [Lay.f0_eq, (desc_pads _ _ _ _ _ _ _ _ _ _).1, w0, hφ, (Ex_desc duL v 3 3 frob k.δ1 _).2, y, s2]
    simp only [xb, map_sum, map_mul]; rfl
  · rw [Lay.f1_eq, (desc_pads _ _ _ (fun _ => 0) _ _ _ _ _ _).1, w1, hφ, (Ex0_desc duL v 3 _ _ _).2, hN]
  · rw [Lay.g, Lay.f1_eq, (desc_pads v 0 _ (fun _ => 0) _ _ _ _ _ _).2, w1, hφ]
    simp only [Pi.add_apply, (Ex0_desc duL v 3 _ _ _).1, hN, Finset.univ_eq_empty, sum_empty, Pi.zero_apply, add_zero]
    congr 1
    simp only [map_add ex0 _ (∑ s, k.δ2 s • z.k2 s), map_sum ex0 (fun s => k.δ2 s • z.k2 s), map_smul]
    have p0 : ∀ (c : Rows Rw Y Dd × Cube κ → LL) u, pad0 c u 0 = c u := fun c u => Pi.single_eq_same (M := fun _ : ℕ => LL) 0 (c u)
    rw [p0]; simp only [Pi.add_apply]; ring
end AesProofSig
#print axioms AesProofSig.ev_fL
#print axioms AesProofSig.ev_fB
#print axioms AesProofSig.ev_fC
#print axioms AesProofSig.fmt_weights
