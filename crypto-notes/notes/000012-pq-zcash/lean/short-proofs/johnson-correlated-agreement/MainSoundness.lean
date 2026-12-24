import CorrelatedAgreementBound
import BenchmarkShapeBudgets
import NovelBasisSoundness
/-! MutualAgreement as a theorem; the main soundness theorem without the coding-theory hypothesis. -/
open Finset Classical Polynomial LeafProofGame
namespace CorrAgreeCount
variable {F : Type} [Field F] [Fintype F] [CharP F 2]

theorem mutualAgreement_of_cert {ι : Type} [Fintype ι] (w : ι → F) (hw : Function.Injective w) {D A m B H N : ℕ} (hD : D < A)
    (hA : A ≤ Fintype.card ι) (c : Cert (Fintype.card ι) D A m B H) (hN : bound (Fintype.card ι) D A B H ≤ N) :
    MutualAgreement w D A N := fun f g =>
  ⟨univ.filter fun z => ∃ q, Bad w f g D A z q,
    (bad_count hw hD hA 2 m B H _ le_rfl c.count _ fun z hz => (mem_filter.1 hz).2).trans hN,
    fun z hz p d a => by
      by_contra h
      exact hz (mem_filter.2 ⟨mem_univ _, p, d, by convert a, h⟩)⟩

/-- Par.Good with the MCA hypothesis replaced by an integer certificate. -/
structure Arith (a : Par F) (D : ℕ) : Prop where
  inj : Function.Injective a.w
  hA : a.A ≤ a.t * a.s
  hA2 : 2 ≤ a.A
  hD : D < a.A
  john : a.t * a.s * D < a.A ^ 2
  cert : ∃ m B H, Cert (a.t * a.s) D a.A m B H ∧ bound (a.t * a.s) D a.A B H ≤ a.N

theorem Arith.good {a : Par F} {D} (h : Arith a D) : a.Good D := by
  obtain ⟨m, B, H, c, n⟩ := h.cert
  exact ⟨h.inj, h.hA, h.hA2, h.hD, h.john,
    mutualAgreement_of_cert a.w h.inj h.hD (by simpa using h.hA) (m := m) (B := B) (H := H) (by simpa using c) (by simpa using n)⟩

/-- the parameters of a certified level -/
def Lv.par (v : Lv) (D : ℕ) (w : Fin v.t × Fin (2 ^ v.d) → F) : Par F :=
  ⟨v.t, 2 ^ v.d, v.g, v.A, bound v.n D v.A v.B v.H, w⟩
theorem LevelOK.arith {lam v D L L' mm} (h : LevelOK lam v D L L' mm) (w : _ → F) (hw : Function.Injective w) :
    Arith (v.par D w) D :=
  ⟨hw, h.2.2.2.1, h.2.2.1, h.2.1, h.2.2.2.2.1, v.m, v.B, v.H, h.1, le_rfl⟩

variable {m k0 : ℕ} (ks : List ℕ) (R : Rel F (Idx m ks) k0)
theorem mca_soundness_zk_cert {nf : ℕ} (h1 : 1 ≤ nf) (hn : nf ≤ 2 ^ m) (par : List ℕ → Par F)
    (hp : ∀ ks', ks' <:+ ks → Arith (par ks') (nf * 2 ^ ks'.sum - 1)) (hR : R.Good) (K : Subfield F)
    (hK : ∀ w ∈ K, ∑ i, R.bits w i * R.β i = w) (hw : ∀ x, (par ks).w x ∈ K)
    (pad pad8 u uG) (hu : ∀ r x, u r x ∈ K) (h : AcceptNoBad (iopZK (rs m nf par) ks R pad pad8 u uG)) :
    ∃ W G, ((rs m nf par).code ks).In (Sum.elim u fun _ : Unit => uG) (Sum.elim W fun _ => G) ∧ R.Valid W ∧
      (∀ r p, W r p ∈ K) ∧ ∀ r, u r = 0 → W r = 0 :=
  mca_soundness_zk ks R h1 hn par (fun k hk => (hp k hk).good) hR K hK hw pad pad8 u uG hu h

theorem mca_soundness_plain_cert {nf : ℕ} (h1 : 1 ≤ nf) (hn : nf ≤ 2 ^ m) (par : List ℕ → Par F)
    (hp : ∀ ks', ks' <:+ ks → Arith (par ks') (nf * 2 ^ ks'.sum - 1)) (hR : R.Good) (K : Subfield F)
    (hK : ∀ w ∈ K, ∑ i, R.bits w i * R.β i = w) (hw : ∀ x, (par ks).w x ∈ K)
    (u) (hu : ∀ r x, u r x ∈ K) (h : AcceptNoBad (iop0 (rs m nf par) ks R u)) :
    ∃ W, ((rs m nf par).code ks).In u W ∧ R.Valid W ∧ (∀ r p, W r p ∈ K) ∧ ∀ r, u r = 0 → W r = 0 :=
  mca_soundness_plain ks R h1 hn par (fun k hk => (hp k hk).good) hR K hK hw u hu h

/-- Example: both levels of the leaf shape shape9 (full cube, D = 2^13-1 and 2^9-1), any injective points. -/
theorem shape9_good (w0 : _ → F) (w1 : _ → F) (h0 : Function.Injective w0) (h1 : Function.Injective w1) :
    (Lv.par ⟨6,12,48,18,40135,4845,23739,73756337⟩ 8191 w0).Good 8191 ∧
    (Lv.par ⟨4,12,28,19,7657,3453,51740,114505573⟩ 511 w1).Good 511 :=
  ⟨(shape9.2.2.2.2.2.2.2.2.1.arith w0 h0).good, (shape9.2.2.2.2.2.2.2.2.2.1.arith w1 h1).good⟩
#print axioms mutualAgreement_of_cert
#print axioms mca_soundness_zk_cert
#print axioms mca_soundness_plain_cert
#print axioms shape9_good
end CorrAgreeCount
