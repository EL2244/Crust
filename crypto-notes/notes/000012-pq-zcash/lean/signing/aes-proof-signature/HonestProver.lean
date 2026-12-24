import ProofForm
import PadDescent
/-! The honest prover, written out for fixed coins; MessageUniformity proves the uniformity of what it sends. -/
open Finset Polynomial
namespace AesProofSig
variable {L : Type} [Field L] [Fintype L]

section desc
variable {U : Type} [Fintype U]
/-- Honest descent messages o_s = Od(v), and the coefficients left after n rounds. -/
def dM (v : U → L) (r : ℕ) : (n : ℕ) → (L ≃+* L) → (Fin n → L) → (U → ℕ → L) → Fin n → L
  | 0, _, _, _ => default
  | n + 1, ψ, δ, c => Fin.cons (lin v (ψ ^ 2) (r + n) (odd ψ c)) (dM v r n (ψ ^ 2) (Fin.tail δ) (evn c + δ 0 • odd ψ c))
def dC : (n : ℕ) → (L ≃+* L) → (Fin n → L) → (U → ℕ → L) → U → ℕ → L
  | 0, _, _, c => c
  | n + 1, ψ, δ, c => dC n (ψ ^ 2) (Fin.tail δ) (evn c + δ 0 • odd ψ c)
/-- The form sum k(u) v_u, and psi^(2^s) of it. -/
def pad0 : (U → L) →ₗ[L] (U → ℕ → L) where
  toFun k u := Pi.single 0 (k u)
  map_add' a b := by funext u; simp [Pi.single_add]
  map_smul' c a := by funext u; simp [← Pi.single_smul]
def padAt (ψ : L ≃+* L) (s : ℕ) (k : U → L) : U → ℕ → L := fun u => Pi.single (2 ^ s) ((ψ ^ 2 ^ s) (k u))
def evnH : (U → ℕ → L) →+ (U → ℕ → L) := AddMonoidHom.mk' evn fun _ _ => rfl
def oddH (ψ : L ≃+* L) : (U → ℕ → L) →+ (U → ℕ → L) := AddMonoidHom.mk' (odd ψ) fun a b => by
  funext u i; simp [odd]
lemma evnH_eq (c : U → ℕ → L) : evnH c = evn c := rfl
lemma e0 (k : U → L) : evnH (pad0 k) = pad0 k := by funext u i; rw [evnH_eq]; simp [evn, pad0, Pi.single_apply]
lemma o0 (ψ) (k : U → L) : oddH ψ (pad0 k) = 0 := by funext u i; simp [oddH, odd, pad0, Pi.single_apply]
lemma e1 (ψ) (k : U → L) : evnH (padAt ψ 0 k) = 0 := by funext u i; rw [evnH_eq]; simp [evn, padAt, Pi.single_apply]
lemma o1 (ψ) (k : U → L) : oddH ψ (padAt ψ 0 k) = pad0 k := by
  funext u i; by_cases z : i = 0 <;> simp [oddH, odd, padAt, pad0, Pi.single_apply, z]
lemma e2 (ψ s) (k : U → L) : evnH (padAt ψ (s + 1) k) = padAt (ψ ^ 2) s k := by
  funext u i; rw [evnH_eq]; simp [evn, padAt, Pi.single_apply, pow_succ' 2 s, pow_mul]
lemma o2 (ψ s) (k : U → L) : oddH ψ (padAt ψ (s + 1) k) = 0 := by
  have : ∀ i, 2 * i + 1 ≠ 2 * 2 ^ s := fun i => by omega
  funext u i; simp [oddH, odd, padAt, Pi.single_apply, pow_succ' 2 s, this]
lemma lin_pad0 (v : U → L) (ψ n k) : lin v ψ n (pad0 k) = ∑ u, k u * v u := by
  simp [lin, pad0, Pi.single_apply]
lemma lin_padAt (v : U → L) (ψ n s k) (h : s < n) : lin v ψ n (padAt ψ s k) = (ψ ^ 2 ^ s) (∑ u, k u * v u) := by
  have : 2 ^ s < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) h
  simp [lin, padAt, Pi.single_apply, this]

lemma desc_pads (v : U → L) (r n' : ℕ) (k2 : Fin n' → U → L) : ∀ (n : ℕ) (ψ : L ≃+* L) (δ : Fin n → L) (w k') (k : Fin n → U → L),
    dM v r n ψ δ (w + pad0 k' + ∑ s, padAt ψ s.1 (k s) + ∑ s, padAt ψ (s.1 + n) (k2 s)) =
      dM v r n ψ δ w + (fun s => ∑ u, k s u * v u) ∧
    dC n ψ δ (w + pad0 k' + ∑ s, padAt ψ s.1 (k s) + ∑ s, padAt ψ (s.1 + n) (k2 s)) =
      dC n ψ δ w + pad0 (k' + ∑ s, δ s • k s) + ∑ s, padAt (ψ ^ 2 ^ n) s.1 (k2 s)
  | 0, ψ, δ, w, k', k => ⟨Subsingleton.elim _ _, by simp [dC]⟩
  | n + 1, ψ, δ, w, k', k => by
    set c := w + pad0 k' + ∑ s, padAt ψ s.1 (k s) + ∑ s, padAt ψ (s.1 + (n + 1)) (k2 s) with hc
    have ho : odd ψ c = odd ψ w + pad0 (k 0) := by
      show oddH ψ c = oddH ψ w + _
      simp only [hc, map_add, map_sum, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, ← add_assoc, o0, o1, o2]; simp
    have he : evn c + δ 0 • odd ψ c = (evn w + δ 0 • odd ψ w) + pad0 (k' + δ 0 • k 0) +
        ∑ s, padAt (ψ ^ 2) s.1 (Fin.tail k s) + ∑ s, padAt (ψ ^ 2) (s.1 + n) (k2 s) := by
      rw [ho]
      show evnH c + _ = evnH w + _ + _ + _ + _
      simp only [hc, map_add, map_sum, map_smul, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, ← add_assoc, e0, e1, e2,
        smul_add, Fin.tail]
      abel
    obtain ⟨i1, i2⟩ := desc_pads v r n' k2 n (ψ ^ 2) (Fin.tail δ) (evn w + δ 0 • odd ψ w) (k' + δ 0 • k 0) (Fin.tail k)
    constructor
    · rw [dM, he, i1, ho, lin_add, lin_pad0]
      funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp [dM, Fin.tail]
    · rw [dC, he, i2, dC, ← pow_mul, ← pow_succ', Fin.sum_univ_succ, add_assoc k']; rfl

/-- Coefficients that vanish off a set of cells. -/
def supp (Wc : Set U) : Submodule L (U → ℕ → L) := Submodule.pi Wcᶜ fun _ => ⊥
variable {Wc : Set U}
lemma odd_supp (ψ) {c : U → ℕ → L} (h : c ∈ supp Wc) : odd ψ c ∈ supp Wc := fun u hu => by
  have : c u = 0 := h u hu
  show odd ψ c u = 0
  funext i; simp [odd, this]
lemma step_supp (ψ) (δ : L) {c : U → ℕ → L} (h : c ∈ supp Wc) : evn c + δ • odd ψ c ∈ supp Wc :=
  add_mem (fun u hu => by
    have : c u = 0 := h u hu
    show evn c u = 0
    funext i; simp [evn, this]) (Submodule.smul_mem _ _ (odd_supp ψ h))
lemma dC_supp : ∀ (n : ℕ) (ψ : L ≃+* L) δ {c : U → ℕ → L}, c ∈ supp Wc → dC n ψ δ c ∈ supp Wc
  | 0, _, _, _, h => h
  | n + 1, ψ, _, _, h => dC_supp n _ _ (step_supp ψ _ h)
lemma lin_supp {v v' : U → L} (hv : ∀ u ∈ Wc, v u = v' u) (ψ n) {c : U → ℕ → L} (h : c ∈ supp Wc) :
    lin v ψ n c = lin v' ψ n c := sum_congr rfl fun u _ => by
  by_cases hu : u ∈ Wc
  · rw [hv u hu]
  · have : c u = 0 := h u hu
    simp [this]
lemma dM_supp {v v' : U → L} (hv : ∀ u ∈ Wc, v u = v' u) (r) : ∀ (n : ℕ) (ψ : L ≃+* L) δ {c : U → ℕ → L},
    c ∈ supp Wc → dM v r n ψ δ c = dM v' r n ψ δ c
  | 0, _, _, _, _ => rfl
  | n + 1, ψ, _, _, h => by rw [dM, dM, lin_supp hv _ _ (odd_supp ψ h), dM_supp hv r n _ _ (step_supp ψ _ h)]
lemma evF_supp {v v' : U → L} (hv : ∀ u ∈ Wc, v u = v' u) (ψ n) {f : Form L U} (h : f.1 ∈ supp Wc) :
    evF v ψ n f = evF v' ψ n f := congrArg (· + f.2) (lin_supp hv ψ n h)
end desc

section rows
variable {W S Dd : Type} [Fintype W] [Field S] [Algebra S L] [Fintype Dd] {κ : ℕ}
lemma shown_sum (ρ : Fin κ → L) (j0) (a t : W → Cube κ → L) :
    shown ρ j0 a t = ∑ w, shown ρ j0 (fun _ : Unit => a w) (fun _ => t w) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [shown, ip, Prod.fst_sum]
  · simp only [shown, Prod.snd_sum, Prod.fst_sum, AddMonoidHom.mk'_apply]; exact tr_sum κ ρ a t
  · funext j; simp [shown, Prod.snd_sum]
lemma shown_smul (ρ : Fin κ → L) (j0) (c : L) (a t : W → Cube κ → L) :
    shown ρ j0 (c • a) t = shown ρ j0 a (c • t) := by
  refine Prod.ext ?_ (Prod.ext (tr_smul κ ρ c a t).symm ?_)
  · simp [shown, ip, mul_assoc, mul_left_comm]
  · funext j; simp [shown, mle, mul_sum, sum_mul, mul_assoc, mul_left_comm]
/-- pi and M as D rows of symbols each, with weights alpha(j) W_i and W_i. -/
noncomputable def wtsD (Wb : Module.Basis Dd S L) (γ : Fin κ → L) (a : W → Cube κ → L) : W ⊕ Bool × Dd → Cube κ → L :=
  Sum.elim a fun bi => Wb bi.2 • if bi.1 then alw γ 0 else 1
noncomputable def tabD (Wb : Module.Basis Dd S L) (t : W → Cube κ → L) (p : (Cube κ → L) × (Cube κ → L)) :
    W ⊕ Bool × Dd → Cube κ → L :=
  Sum.elim t fun bi j => algebraMap S L (Wb.repr ((if bi.1 then p.1 else p.2) j) bi.2)
lemma shown_D (Wb : Module.Basis Dd S L) (γ ρ : Fin κ → L) (j0) (a t : W → Cube κ → L) (p) :
    shown ρ j0 (wtsD Wb γ a) (tabD Wb t p) = shown ρ j0 (wts γ a) (tab t p) := by
  rw [shown_sum, shown_sum ρ j0 (wts γ a), Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  refine sum_congr rfl fun b _ => ?_
  have := fun i => shown_smul ρ j0 (Wb i) (fun _ : Unit => if b then alw γ 0 else 1)
    fun _ j => algebraMap S L (Wb.repr ((if b then p.1 else p.2) j) i)
  refine (sum_congr rfl fun i _ => this i).trans ?_
  rw [← map_sum]
  congr 1
  funext _ j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tab, Sum.elim_inr]
  conv_rhs => rw [← Wb.sum_repr ((if b then p.1 else p.2) j)]
  simp only [Algebra.smul_def, mul_comm]
end rows
end AesProofSig
