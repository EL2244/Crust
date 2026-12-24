import TowerBytes.IdealPlay
/-! Real BLAKE3 is a point of the ideal world: for a fixed block its rounds permute the states. -/
namespace TowerProofs.ByteImages
open Rows BlakeCipher BlakeCompression
theorem ror_inj {a b : BitVec 32} {k} (l : k < 32) (h : a.rotateRight k = b.rotateRight k) : a = b := BitVec.eq_of_getLsbD_eq fun i u => by
  have := congrArg (·.getLsbD ((i + 32 - k) % 32)) h
  simp only [BitVec.getLsbD_rotateRight, Nat.mod_eq_of_lt l] at this
  by_cases c : i < k
  · rwa [if_neg (by omega), if_neg (by omega), decide_eq_true (Nat.mod_lt _ (by omega)), Bool.true_and, Bool.true_and, show (i + 32 - k) % 32 - (32 - k) = i by omega] at this
  · rwa [if_pos (by omega), if_pos (by omega), show k + (i + 32 - k) % 32 = i by omega] at this
theorem half {a b c d a' b' c' d' x : BitVec 32} {j k} (u : j < 32) (v : k < 32) (h1 : a + b + x = a' + b' + x) (h4 : (d ^^^ (a + b + x)).rotateRight j = (d' ^^^ (a' + b' + x)).rotateRight j)
    (h3 : c + (d ^^^ (a + b + x)).rotateRight j = c' + (d' ^^^ (a' + b' + x)).rotateRight j) (h2 : (b ^^^ (c + (d ^^^ (a + b + x)).rotateRight j)).rotateRight k = (b' ^^^ (c' + (d' ^^^ (a' + b' + x)).rotateRight j)).rotateRight k) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  rw [h3] at h2; cases (BitVec.xor_left_inj _).1 (ror_inj v h2); rw [h4] at h3; rw [h1] at h4
  exact ⟨(BitVec.add_left_inj _).1 ((BitVec.add_left_inj _).1 h1), rfl, (BitVec.add_left_inj _).1 h3, (BitVec.xor_left_inj _).1 (ror_inj u h4)⟩
theorem gU_inj {a b c d a' b' c' d' x y} (h1 : (gU a b c d x y).1 = (gU a' b' c' d' x y).1) (h2 : (gU a b c d x y).2.1 = (gU a' b' c' d' x y).2.1) (h3 : (gU a b c d x y).2.2.1 = (gU a' b' c' d' x y).2.2.1)
    (h4 : (gU a b c d x y).2.2.2 = (gU a' b' c' d' x y).2.2.2) : a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  simp only [← UInt32.toBitVec_inj, (gU_eq _ _ _ _ _ _).1, (gU_eq _ _ _ _ _ _).2.1, (gU_eq _ _ _ _ _ _).2.2.1, (gU_eq _ _ _ _ _ _).2.2.2, Rows.G] at *
  have := half (by omega) (by omega) h1 h4 h3 h2
  exact half (by omega) (by omega) this.1 this.2.2.2 this.2.2.1 this.2.1
attribute [local irreducible] gU in
theorem rnd_inj {s s' m} (h : rnd s m = rnd s' m) : s = s' := by
  simp only [rnd, S.mk.injEq] at h
  obtain ⟨e1, f1, g1, h1, h2, e2, f2, g2, g3, h3, e3, f3, f4, g4, h4, e4⟩ := h
  have e := gU_inj e1 e2 e3 e4; have f := gU_inj f1 f2 f3 f4; have g := gU_inj g1 g2 g3 g4; have h := gU_inj h1 h2 h3 h4
  have a := gU_inj e.1 h.2.1 g.2.2.1 f.2.2.2; have b := gU_inj f.1 e.2.1 h.2.2.1 g.2.2.2; have c := gU_inj g.1 f.2.1 e.2.2.1 h.2.2.2; have d := gU_inj h.1 g.2.1 f.2.2.1 e.2.2.2
  cases s; cases s'; simp only [S.mk.injEq]; exact ⟨a.1, b.1, c.1, d.1, a.2.1, b.2.1, c.2.1, d.2.1, a.2.2.1, b.2.2.1, c.2.2.1, d.2.2.1, a.2.2.2, b.2.2.2, c.2.2.2, d.2.2.2⟩
theorem rnds_inj : ∀ n {s s' m}, rnds n s m = rnds n s' m → s = s'
  | 0, _, _, _, h => h
  | n + 1, _, _, _, h => rnd_inj (rnds_inj n h)
def pack (s : S) : Out := ⟨⟨pk s.v0 s.v1, pk s.v2 s.v3, pk s.v4 s.v5, pk s.v6 s.v7⟩, ⟨pk s.v8 s.v9, pk s.v10 s.v11, pk s.v12 s.v13, pk s.v14 s.v15⟩⟩
theorem pk_un (x : TowerField.K) : pk (lo ⟨x⟩) (hi ⟨x⟩) = x := by
  rw [pk_eq, lo_eq, hi_eq]; refine BitVec.eq_of_getLsbD_eq fun i u => (BitVec.getLsbD_append (n := 32) (m := 32)).trans ?_
  split <;> simp only [BitVec.getLsbD_extractLsb']
  · rw [decide_eq_true ‹_›, Bool.true_and, zero_add]
  · rw [decide_eq_true (by omega), Bool.true_and, show 32 + (i - 32) = i by omega]
theorem un_pk (l h) : lo ⟨pk l h⟩ = l ∧ hi ⟨pk l h⟩ = h := by
  constructor <;> apply UInt32.toBitVec_inj.1 <;> simp only [lo_eq, hi_eq, pk_eq] <;> refine BitVec.eq_of_getLsbD_eq fun i u => ?_ <;> rw [BitVec.getLsbD_extractLsb', decide_eq_true u, Bool.true_and] <;> refine (BitVec.getLsbD_append (n := 32) (m := 32)).trans ?_
  · rw [zero_add, if_pos u]
  · rw [if_neg (by omega), Nat.add_sub_cancel_left]
theorem E_inj (k : D × D) : Function.Injective fun y : Out => Rows.E ⟨y.lo, y.hi, k.1, k.2⟩ := fun y y' h => by
  have a : ∀ s, un (pack s).lo (pack s).hi = s := fun s => by simp only [un, pack, (un_pk _ _).1, (un_pk _ _).2]
  have b : ∀ y : Out, pack (un y.lo y.hi) = y := fun y => by simp only [un, pack, pk_un]
  rw [E_fast] at h
  exact (b y).symm.trans ((congrArg pack (rnds_inj 7 ((a _).symm.trans ((congrArg (fun o : Out => un o.lo o.hi) h).trans (a _))))).trans (b y'))
/-- a cipher whose forward calls are BLAKE3's, and a point of every ideal world that carries it -/
theorem realC : ∃ C : Cph, fwd C = Rows.E ∧ ∀ π hJ, ∃ ω, cph π hJ ω = C :=
  ⟨fun k => .ofBijective _ (Finite.injective_iff_bijective.1 (E_inj k)), rfl, fun _ _ => ⟨Sum.elim _ fun _ => 1, rfl⟩⟩
#print axioms realC
end TowerProofs.ByteImages
