import Mathlib
/-! Line signature: merge, twisted VOLE identity, Z, completeness. -/
open Polynomial Finset
namespace Line
set_option linter.unusedSectionVars false

section Hom
variable {E I : Type} [Field E] [CharP E 2]

/-- Frobenius-twisted VOLE identity -/
theorem twist (r u D : E) (i : ℕ) : (r + D * u) ^ 2 ^ i = r ^ 2 ^ i + D ^ 2 ^ i * u ^ 2 ^ i := by
  rw [add_pow_char_pow, mul_pow]

/-- f(D) = sum over j in J of a_j D^(d-j) -/
def Lo (J : Finset ℕ) (d : ℕ) (f : E → E) : Prop := ∃ a : ℕ → E, ∀ D, f D = ∑ j ∈ J, a j * D ^ (d - j)

variable {J : Finset ℕ} {d : ℕ}
lemma Lo.zero : Lo J d fun _ : E => 0 := ⟨0, by simp⟩
lemma Lo.add {f g : E → E} : Lo J d f → Lo J d g → Lo J d fun D => f D + g D :=
  fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, fun D => by simp [ha, hb, add_mul, sum_add_distrib]⟩
lemma Lo.mul {f : E → E} (c : E) : Lo J d f → Lo J d fun D => c * f D :=
  fun ⟨a, ha⟩ => ⟨fun j => c * a j, fun D => by simp [ha, mul_sum, mul_assoc]⟩
lemma Lo.one {j : ℕ} (h : j ∈ J) : Lo J d fun D : E => D ^ (d - j) :=
  ⟨fun i => if i = j then 1 else 0, fun D => by simp [h]⟩
lemma Lo.sum {ι : Type} (s : Finset ι) (f : ι → E → E) (h : ∀ i ∈ s, Lo J d (f i)) :
    Lo J d fun D => ∑ i ∈ s, f i D := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Lo.zero
  | insert i s hi ih =>
    simpa [sum_insert hi] using (h i (by simp)).add (ih fun i hi => h i (by simp [hi]))
lemma Lo.congr {f g : E → E} (h : Lo J d f) (e : ∀ D, g D = f D) : Lo J d g := by
  rwa [funext e]

/-- a twisted monomial: product of (linear form)^(2^i) -/
abbrev Mon (I E : Type) [Field E] := List (((I → E) →ₗ[E] E) × ℕ)
def Mon.deg (m : Mon I E) : ℕ := (m.map fun f => 2 ^ f.2).sum
def Mon.ev (m : Mon I E) (q : I → E) : E := (m.map fun f => f.1 q ^ 2 ^ f.2).prod
/-- nonzero subset sums of the 2^i -/
def sums : List ℕ → Finset ℕ
  | [] => ∅
  | i :: l => insert (2 ^ i) (sums l ∪ (sums l).image (· + 2 ^ i))

/-- z is the degree-d homogenisation of c, with lower terms only at D^(d-j), j in J -/
def IsHom (J : Finset ℕ) (d : ℕ) (z : (I → E) → E → E) (c : (I → E) → E) : Prop :=
  ∀ r U, Lo J d fun D => z (r + D • U) D - c U * D ^ d

theorem hom_mon (m : Mon I E) : ∀ (J d), m.deg ≤ d → sums (m.map (·.2)) ⊆ J →
    IsHom J d (fun q D => m.ev q * D ^ (d - m.deg)) m.ev := by
  induction m with
  | nil => intro J d _ _ r U; exact Lo.zero.congr fun D => by simp [Mon.deg, Mon.ev]
  | cons f m ih =>
    intro J d hd hJ r U
    have e1 : Mon.deg (f :: m) = 2 ^ f.2 + Mon.deg m := by simp [Mon.deg]
    have e2 : ∀ q, Mon.ev (f :: m) q = f.1 q ^ 2 ^ f.2 * Mon.ev m q := by simp [Mon.ev]
    rw [e1] at hd
    simp only [List.map_cons, sums, insert_subset_iff, union_subset_iff, image_subset_iff] at hJ
    obtain ⟨a, ha⟩ := ih _ (d - 2 ^ f.2) (by omega) subset_rfl r U
    have h1 := (ih J d (le_trans (Nat.le_add_left _ _) hd) hJ.2.1 r U).mul (f.1 U ^ 2 ^ f.2)
    have h2 := (((Lo.one (d := d) hJ.1).mul (Mon.ev m U)).add (Lo.sum _ _ fun j hj =>
      (Lo.one (d := d) (hJ.2.2 j hj)).mul (a j))).mul (f.1 r ^ 2 ^ f.2)
    refine (h1.add h2).congr fun D => ?_
    have h3 := ha D
    simp only [Nat.sub_sub, add_comm (2 ^ f.2)] at h3
    have h4 : D ^ (d - Mon.deg m) = D ^ 2 ^ f.2 * D ^ (d - (Mon.deg m + 2 ^ f.2)) := by
      rw [← pow_add]; congr 1; clear e1; generalize 2 ^ f.2 = t at *; omega
    simp only [e1, e2, map_add, map_smul, smul_eq_mul, twist, ← h3, h4, add_comm (2 ^ f.2)]
    ring

lemma IsHom.add {z z' : (I → E) → E → E} {c c'} (h : IsHom J d z c) (h' : IsHom J d z' c') :
    IsHom J d (fun q D => z q D + z' q D) fun U => c U + c' U :=
  fun r U => ((h r U).add (h' r U)).congr fun D => by ring
lemma IsHom.mul {z : (I → E) → E → E} {c} (k : E) (h : IsHom J d z c) :
    IsHom J d (fun q D => k * z q D) fun U => k * c U :=
  fun r U => ((h r U).mul k).congr fun D => by ring
lemma IsHom.sum {ι : Type} (s : Finset ι) (z : ι → (I → E) → E → E) (c : ι → (I → E) → E)
    (h : ∀ i ∈ s, IsHom J d (z i) (c i)) :
    IsHom J d (fun q D => ∑ i ∈ s, z i q D) fun U => ∑ i ∈ s, c i U :=
  fun r U => (Lo.sum s _ fun i hi => h i hi r U).congr fun D => by simp [sum_mul, sum_sub_distrib]
end Hom

/-- leaf content: bytes, masks, mu -/
abbrev Cont (F E I Mk : Type) := ((I → F) × (Mk → E)) × (E × E)

/-- parameters. τ trees, I byte rows, Mk masks (edge lo m → lo m + 2^tw m), κ packed constraints -/
structure Par (F E L I Mk κ τ : Type) [Field F] [Field E] [AddCommGroup L] [Algebra F E] where
  b : τ → E
  hb : LinearIndependent F b
  n : ℕ
  Y : ((I → F) × (Mk → E)) →ₗ[F] (Fin n → E)
  hY : Function.Injective Y
  /-- the second hash of the test for lines: a nonzero value vanishes under at most one key -/
  G' : L → (E × E →+ L)
  hG' : ∀ w ≠ 0, ∀ γ γ', G' γ w = 0 → G' γ' w = 0 → γ = γ'
  d : ℕ
  J : Finset ℕ
  hJ : ∀ j ∈ J, 0 < j ∧ j ≤ d
  hd : d ∈ J
  lo : Mk → ℕ
  tw : Mk → ℕ
  hlo : ∀ m, lo m ∈ J
  hhi : ∀ m, lo m + 2 ^ tw m ∈ J
  s : ℕ
  ex : κ → ℕ
  hex : Function.Injective ex
  hs : ∀ k, ex k < s

variable {F E L I Mk κ τ : Type} [Field F] [Field E] [AddCommGroup L] [Algebra F E]
  [CharP F 2] [CharP E 2] [Fintype Mk] [Fintype κ] [Fintype τ]

/-- statement: packed constraints c_k with homogenisations z_k -/
structure Rel (S : Par F E L I Mk κ τ) where
  z : κ → (I → E) → E → E
  c : κ → (I → E) → E
  hom : ∀ k, IsHom S.J S.d (z k) (c k)

namespace Par
variable (S : Par F E L I Mk κ τ)
local notation "V" => Cont F E I Mk

def Dx (x : τ → F) : E := ∑ e, x e • S.b e
def mB (v : τ → V) (j : I) : E := ∑ e, (v e).1.1 j • S.b e
def mM (v : τ → V) (m : Mk) : E := ∑ e, S.b e * (v e).1.2 m
def emb (W : I → F) (j : I) : E := algebraMap F E (W j)

theorem Dx_inj : Function.Injective S.Dx := fun x y h =>
  funext (Fintype.linearIndependent_iffₛ.1 S.hb x y h)

/-- merge lemma: τ lines over F with a common slope are one line over E -/
theorem merge_B (r : τ → V) (U : V) (x : τ → F) :
    S.mB (fun e => r e + x e • U) = S.mB r + S.Dx x • emb (E := E) U.1.1 := by
  funext j
  simp only [mB, Dx, emb, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    add_smul, sum_add_distrib, sum_mul]
  congr 1; exact sum_congr rfl fun e _ => by simp only [Algebra.smul_def, map_mul]; ring
theorem merge_M (r : τ → V) (U : V) (x : τ → F) (m : Mk) :
    S.mM (fun e => r e + x e • U) m = S.mM r m + S.Dx x * U.1.2 m := by
  simp only [mM, Dx, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, Pi.add_apply,
    Pi.smul_apply, mul_add, sum_add_distrib, sum_mul]
  congr 1; exact sum_congr rfl fun e _ => by simp only [Algebra.smul_def]; ring

def uh (g : E) : (Fin S.n → E) →ₗ[F] E where
  toFun y := ∑ k : Fin S.n, g ^ (k.1 + 1) * y k
  map_add' := by simp [mul_add, sum_add_distrib]
  map_smul' := by simp [smul_sum]
/-- G(v) = (mu_h + sum g_h^k Y_k)_h -/
def G (g : E × E) : V →ₗ[F] E × E :=
  LinearMap.snd F _ _ + ((S.uh g.1).prod (S.uh g.2)) ∘ₗ S.Y ∘ₗ LinearMap.fst F _ _
lemma G_apply (g : E × E) (v : V) :
    S.G g v = v.2 + (∑ k : Fin S.n, g.1 ^ (k.1 + 1) * S.Y v.1 k,
      ∑ k : Fin S.n, g.2 ^ (k.1 + 1) * S.Y v.1 k) := rfl

variable {S} (ρ : Rel S)
def Z (al : E) (q : I → E) (u : Mk → E) (D : E) : E :=
  ∑ k, al ^ S.ex k * ρ.z k q D + ∑ m, u m ^ 2 ^ S.tw m * D ^ (S.d - (S.lo m + 2 ^ S.tw m))
def Cs (al : E) (W : I → F) : E := ∑ k, al ^ S.ex k * ρ.c k (emb W)
def Valid (W : I → F) : Prop := ∀ k, ρ.c k (emb W) = 0
/-- honest A_j from merged intercepts (q,p) and slope (W,u) -/
noncomputable def A (al : E) (q : I → E) (p : Mk → E) (W : I → F) (u : Mk → E) (j : ℕ) : E :=
  ∑ k, al ^ S.ex k * (ρ.hom k q (emb W)).choose j +
    (∑ m with S.lo m = j, u m ^ 2 ^ S.tw m + ∑ m with S.lo m + 2 ^ S.tw m = j, p m ^ 2 ^ S.tw m)

theorem Z_line (al : E) (q : I → E) (p : Mk → E) (W : I → F) (u : Mk → E) (D : E) :
    Z ρ al (q + D • emb W) (fun m => p m + D * u m) D =
      Cs ρ al W * D ^ S.d + ∑ j ∈ S.J, A ρ al q p W u j * D ^ (S.d - j) := by
  have h1 : ∀ k, ρ.z k (q + D • emb W) D = ρ.c k (emb W) * D ^ S.d +
      ∑ j ∈ S.J, (ρ.hom k q (emb W)).choose j * D ^ (S.d - j) := fun k => by
    rw [← (ρ.hom k q (emb W)).choose_spec D]; ring
  have h2 : ∀ (f : Mk → ℕ) (t : Mk → E), (∀ m, f m ∈ S.J) →
      ∑ j ∈ S.J, (∑ m with f m = j, t m) * D ^ (S.d - j) = ∑ m, t m * D ^ (S.d - f m) := by
    intro f t hf
    rw [← sum_fiberwise_of_maps_to (s := univ) (g := f) fun m _ => hf m]
    exact sum_congr rfl fun j _ => by
      rw [sum_mul]; exact sum_congr rfl fun m hm => by rw [(mem_filter.1 hm).2]
  simp only [Z, Cs, A, h1, add_mul, mul_add, sum_add_distrib, h2 _ _ S.hlo, h2 _ _ S.hhi, twist]
  rw [add_assoc]
  congr 1
  · simp only [sum_mul, mul_assoc]
  congr 1
  · simp only [sum_mul, mul_sum, mul_assoc]; exact sum_comm
  rw [add_comm]
  congr 1
  refine sum_congr rfl fun m _ => ?_
  have := (S.hJ _ (S.hhi m)).2
  rw [show S.d - S.lo m = 2 ^ S.tw m + (S.d - (S.lo m + 2 ^ S.tw m)) by
    generalize 2 ^ S.tw m = t at *; omega, pow_add]; ring

/-- the verifier's equations (A_d and P_e are recomputed in the wire format) -/
def Acc (g : E × E) (al : E) (γ : L) (x : τ → F) (R : E × E) (P : τ → L) (Ac : ℕ → E) (v : τ → V) : Prop :=
  (∀ e, S.G' γ (S.G g (v e) + x e • R) = P e) ∧
    Z ρ al (S.mB v) (S.mM v) (S.Dx x) = ∑ j ∈ S.J, Ac j * S.Dx x ^ (S.d - j)

lemma two {M : Type} (F : Type) [Field F] [CharP F 2] [AddCommGroup M] [Module F M] (v : M) : v + v = 0 := by
  rw [← two_smul F, CharTwo.two_eq_zero, zero_smul]

lemma Z_merge (al : E) (r : τ → V) (U : V) (x : τ → F) :
    Z ρ al (S.mB fun e => r e + x e • U) (S.mM fun e => r e + x e • U) (S.Dx x) =
      Cs ρ al U.1.1 * S.Dx x ^ S.d +
        ∑ j ∈ S.J, A ρ al (S.mB r) (S.mM r) U.1.1 U.1.2 j * S.Dx x ^ (S.d - j) := by
  rw [merge_B, funext (S.merge_M r U x), Z_line]

/-- perfect completeness, for every challenge and any set of mask edges inside J -/
theorem complete (g al γ x) (r : τ → V) (U : V) (hU : Valid ρ U.1.1) :
    Acc ρ g al γ x (S.G g U) (fun e => S.G' γ (S.G g (r e)))
      (A ρ al (S.mB r) (S.mM r) U.1.1 U.1.2) fun e => r e + x e • U := by
  refine ⟨fun e => by rw [map_add (S.G g), map_smul, add_assoc, two F, add_zero], ?_⟩
  rw [Z_merge]; simp [Cs, hU _]
end Par

/-- packing by an F-basis: the packed constraint vanishes iff every byte constraint does -/
theorem pack_zero {ι : Type} [Fintype ι] (be : ι → E) (h : LinearIndependent F be) (c : ι → F) :
    ∑ p, be p * algebraMap F E (c p) = 0 ↔ ∀ p, c p = 0 := by
  refine ⟨fun e => Fintype.linearIndependent_iff.1 h c (by simpa [Algebra.smul_def, mul_comm] using e),
    fun e => by simp [e]⟩
#print axioms Par.complete
#print axioms Par.Dx_inj
end Line
