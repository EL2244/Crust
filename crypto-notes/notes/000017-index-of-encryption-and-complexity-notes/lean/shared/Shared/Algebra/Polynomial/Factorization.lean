import Mathlib
import Shared.Algebra.Polynomial.Roots

/-! Factorization into monic irreducible polynomials, squarefree polynomials, and the Chinese remainder theorem. -/

noncomputable section

open Finset Polynomial

/-- The Chinese remainder theorem in a commutative ring. -/
theorem exists_forall_dvd_sub_of_isCoprime {R ι : Type*} [CommRing R] {s : Finset ι} {m : ι → R}
    (h : (s : Set ι).Pairwise fun i j => IsCoprime (m i) (m j)) (r : ι → R) : ∃ x, ∀ i ∈ s, m i ∣ x - r i := by
  obtain ⟨x, hx⟩ := Ideal.exists_forall_sub_mem_ideal (I := fun i : s => Ideal.span {m i})
    (fun i j k => (Ideal.isCoprime_span_singleton_iff _ _).2 (h i.2 j.2 (Subtype.coe_ne_coe.2 k))) fun i => r i
  exact ⟨x, fun i hi => Ideal.mem_span_singleton.1 (hx ⟨i, hi⟩)⟩

namespace Polynomial

variable {K : Type*} [Field K] {f g : K[X]}

theorem Monic.exists_prod_eq (hf : f.Monic) : ∃ m : Multiset K[X], (∀ g ∈ m, g.Monic ∧ Irreducible g) ∧ m.prod = f := by
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
  | _ n ih =>
  by_cases hu : IsUnit f
  · exact ⟨0, by simp, (hf.eq_one_of_isUnit hu).symm⟩
  obtain ⟨g, hm, hg, k, rfl⟩ := exists_monic_irreducible_factor f hu
  have hk := hm.of_mul_monic_left hf
  rw [hm.natDegree_mul hk] at hn
  obtain ⟨m, h, rfl⟩ := ih _ (by have := hg.natDegree_pos; omega) hk rfl
  exact ⟨g ::ₘ m, Multiset.forall_mem_cons.2 ⟨⟨hm, hg⟩, h⟩, Multiset.prod_cons _ _⟩

theorem isCoprime_of_monic_irreducible (hf : f.Monic ∧ Irreducible f) (hg : g.Monic ∧ Irreducible g) (h : f ≠ g) : IsCoprime f g :=
  hf.2.coprime_iff_not_dvd.2 fun hd => h (eq_of_monic_of_associated hf.1 hg.1 (hf.2.associated_of_dvd hg.2 hd))

theorem prod_dvd_of_monic_irreducible {s : Finset K[X]} (hs : ∀ g ∈ s, g.Monic ∧ Irreducible g) (h : ∀ g ∈ s, g ∣ f) :
    ∏ g ∈ s, g ∣ f := prod_dvd_of_coprime (fun a ha b hb => isCoprime_of_monic_irreducible (hs a ha) (hs b hb)) h

/-- The degrees of distinct irreducible factors add up to at most the degree. -/
theorem sum_natDegree_le_of_dvd {s : Finset K[X]} (hf : f ≠ 0) (hs : ∀ g ∈ s, g.Monic ∧ Irreducible g) (h : ∀ g ∈ s, g ∣ f) :
    ∑ g ∈ s, g.natDegree ≤ f.natDegree :=
  (natDegree_prod_of_monic s (fun g => g) fun g hg => (hs g hg).1).ge.trans (natDegree_le_of_dvd (prod_dvd_of_monic_irreducible hs h) hf)

theorem squarefree_X_pow_sub_one {n : ℕ} (hn : (n : K) ≠ 0) : Squarefree (X ^ n - 1 : K[X]) :=
  (X_pow_sub_one_separable_iff.2 hn).squarefree

theorem Monic.exists_finset_prod_eq (hf : f.Monic) (hs : Squarefree f) :
    ∃ s : Finset K[X], (∀ g ∈ s, g.Monic ∧ Irreducible g) ∧ ∏ g ∈ s, g = f := by
  obtain ⟨m, h, rfl⟩ := hf.exists_prod_eq
  refine ⟨⟨m, Multiset.nodup_iff_le.2 fun g hg => ?_⟩, h, congrArg Multiset.prod m.map_id'⟩
  exact (h g (Multiset.mem_of_le hg (Multiset.mem_cons_self _ _))).2.not_isUnit
    (hs g (by simpa using Multiset.prod_dvd_prod_of_le hg))

end Polynomial

/-- The Chinese remainder theorem: a residue modulo a product of coprime polynomials is a list of residues. -/
theorem AdjoinRoot.exists_algEquiv_pi {R ι : Type*} [CommRing R] [Fintype ι] {g : ι → R[X]} {f : R[X]}
    (h : Pairwise fun i j => IsCoprime (g i) (g j)) (hf : ∏ i, g i = f) :
    ∃ e : AdjoinRoot f ≃ₐ[R] ∀ i, AdjoinRoot (g i), ∀ p i, e (mk f p) i = mk (g i) p := by
  have hφ (i : ι) : ∃ φ : AdjoinRoot f →ₐ[R] AdjoinRoot (g i), ∀ p, φ (mk f p) = mk (g i) p :=
    have h0 : aeval (root (g i)) f = 0 := by rw [aeval_eq, mk_eq_zero, ← hf]; exact dvd_prod_of_mem g (mem_univ i)
    ⟨liftAlgHom f (Algebra.ofId R _) (root (g i)) h0, fun p => (liftAlgHom_mk ..).trans (aeval_eq p)⟩
  choose φ hφ using hφ
  refine ⟨.ofBijective (AlgHom.pi φ) ⟨fun x y e => ?_, fun y => ?_⟩, fun p i => hφ i p⟩
  · obtain ⟨p, rfl⟩ := mk_surjective x
    obtain ⟨q, rfl⟩ := mk_surjective y
    rw [mk_eq_mk, ← hf]
    exact prod_dvd_of_coprime (fun i _ j _ k => h k) fun i _ => mk_eq_mk.1 ((hφ i p).symm.trans ((congrFun e i).trans (hφ i q)))
  · choose r hr using fun i => mk_surjective (y i)
    obtain ⟨p, hp⟩ := exists_forall_dvd_sub_of_isCoprime (s := univ) (fun i _ j _ k => h k) r
    exact ⟨mk f p, _root_.funext fun i => (hφ i p).trans ((mk_eq_mk.2 (hp i (mem_univ i))).trans (hr i))⟩
