import Standards.Basic.Lemmas
import Standards.Sp80038c
import Standards.Sp80038cSecond

/-! The two texts of SP 800-38C define the same functions. Each theorem has the name of the definition of the second
text, which stands on the right. `first` carries a value of the second text to the type of the first. -/
namespace Standards.Sp80038cSecond
variable {Tlen : Nat}

def Formatted.first (B : Formatted) : (r : Nat) × Vector Sp80038c.Block (r + 1) := ⟨B.r, B.B⟩

def Functions.first (F : Functions Tlen) : Sp80038c.Formatting Tlen :=
  { F with format N A P h := (F.format N A P h).first, enough N P h := F.enough N P h.1 h.2 }

namespace Agree

theorem Block : Sp80038c.Block = Block := rfl

/-- The two types of formatting functions have the same values. -/
theorem Functions (F' : Sp80038c.Formatting Tlen) :
    ∃ F : Functions Tlen, F.first = F' ∧ ∀ G : Functions Tlen, G.first = F' → G = F := by
  refine ⟨{ F' with format N A P h := ⟨_, (F'.format N A P h).2⟩, enough N P h h' := F'.enough N P ⟨h, h'⟩ }, rfl, ?_⟩
  rintro G rfl; rfl

/-- The first text also states the first clause of property 2, which follows from the second and property 1. -/
theorem Properties (F : Sp80038cSecond.Functions Tlen) : F.first.Properties ↔
    F.DistinctCounters ∧ F.DeterminesNonce ∧ F.DeterminesData ∧ F.AvoidsCounters := by
  have swap {A P A' P' : Bits} : (A, P) ≠ (A', P') ↔ (P, A) ≠ (P', A') := by simp [and_comm]
  have same {B B' : Formatted} (e : B = B') (i : Nat) (h h') : B.B[i]'h = B'.B[i]'h' := by subst e; rfl
  constructor
  · intro p
    refine ⟨fun N m C N' m' C' => p.distinctCounters N N' m m' C C', p.determinesN,
      fun N A P h A' P' h' ne => ?_, p.notCounter⟩
    have ⟨i, hi, ne⟩ := p.differs N A P h A' P' h' (swap.1 ne)
    exact ⟨i, hi.1, hi.2, ne⟩
  · intro ⟨p₀, p₁, p₂, p₃⟩
    refine ⟨fun N N' m m' C C' => p₀ N m C N' m' C', p₁, fun N A P h N' A' P' h' e => ?_,
      fun N A P h A' P' h' ne => ?_, p₃⟩
    · have e : F.format N A P h = F.format N' A' P' h' := congrArg (fun B => (⟨B.1, B.2⟩ : Formatted)) e
      obtain rfl := p₁ N A P h N' A' P' h' (same e _ (by omega) (by omega))
      refine Decidable.byContradiction fun ne => ?_
      have ⟨i, hi, hi', ne⟩ := p₂ N A P h A' P' h' (by simpa [and_comm] using ne)
      exact ne (same e i (by omega) (by omega))
    · have ⟨i, hi, hi', ne⟩ := p₂ N A P h A' P' h' (swap.2 ne)
      exact ⟨i, ⟨hi, hi'⟩, ne⟩

theorem generationEncryption (CIPH_K) (F : Sp80038cSecond.Functions Tlen) (N A) {Plen} (P : Vector Bool Plen) (h) :
    (Sp80038c.generationEncryption CIPH_K F.first N P A h).toList = generationEncryption CIPH_K F N P A h := by
  obtain ⟨⟨P⟩, rfl⟩ := P
  have : first len(P) P = ⟨⟨P⟩, rfl⟩ := by simp [first]
  simp only [Sp80038c.generationEncryption, Sp80038cSecond.generationEncryption, Fin.getElem_fin, Vector.getElem_ofFn,
    Vector.toList_mk, this]
  rfl

/-- Steps 7 to 10 of 6.2, on any `P` and `T`. -/
def verify (CIPH_K : Sp80038cSecond.Block → Sp80038cSecond.Block) (F : Sp80038cSecond.Functions Tlen)
    (N A : Bits) {k : Nat} (P : Vector Bool k) (T : Vector Bool Tlen) : Option (Vector Bool k) := Id.run do
  have := F.validTlen
  if h : ¬(F.validN N ∧ F.validA A ∧ F.validP P) then return none else
  let ⟨r, B⟩ := F.format N A P (Decidable.not_not.1 h)
  let mut Y := CIPH_K B[0]
  for ⟨i, _⟩ in between 1 r do
    Y := CIPH_K (B[i] ^^^ Y)
  if T ≠ MSB Tlen Y then return none else return some P

theorem verify_eq (CIPH_K) (F : Sp80038cSecond.Functions Tlen) (N A) {k} (P : Vector Bool k) (T) :
    verify CIPH_K F N A P T = if h : ¬(F.validN N ∧ F.validA A ∧ F.validP P) then none else
      let B := F.format N A P (Decidable.not_not.1 h)
      let Y := (between 1 B.r).foldl (fun Y i => CIPH_K (B.B[i.val]'(Nat.lt_succ_of_le i.2.2) ^^^ Y)) (CIPH_K B.B[0])
      if T ≠ MSB Tlen Y (by simpa using F.validTlen.2) then none else some P := by
  simp only [verify, List.forIn_pure_yield_eq_foldl, pure_bind]; rfl

theorem decryptionVerification (CIPH_K) (F : Sp80038cSecond.Functions Tlen) (N A) {Clen} (C : Vector Bool Clen) :
    (Sp80038c.decryptionVerification CIPH_K F.first N A C).map (·.toList) =
      (decryptionVerification CIPH_K F N A C).map (·.toList) := by
  obtain ⟨⟨C⟩, rfl⟩ := C
  congr 1
  simp only [Sp80038c.decryptionVerification, Sp80038cSecond.decryptionVerification, List.forIn_pure_yield_eq_foldl,
    pure_bind, Vector.toList_mk, Functions.first, List.size_toArray]
  split
  · rfl
  cases F.counters N (ceilDiv (len(C) - Tlen) 128) with
  | none => rfl
  | some Ctr =>
    refine .trans (rfl : _ = verify CIPH_K F N A _ _) (.trans ?_ (verify_eq ..))
    simp; rfl

/-- The first text takes `n` from `q`. -/
theorem A.Lengths (t q n) : Sp80038c.Parameters t q ∧ n + q = 15 ↔ A.Lengths t q n :=
  ⟨fun ⟨p, e⟩ => ⟨p.t_mem, p.q_mem, by have := Sp80038c.Parameters.bounds t q; simp; omega, e⟩,
   fun L => ⟨⟨L.t_mem, L.q_mem⟩, L.sum⟩⟩

theorem A.ValidA (X) : Sp80038c.validAlen len(X) ↔ A.ValidA X := decide_eq_true_iff
theorem A.ValidP (q P) : Sp80038c.validPlen q len(P) ↔ A.ValidP q P := decide_eq_true_iff

theorem A.encode : @Sp80038c.encoding = @A.encode := rfl
theorem A.partition : Sp80038c.padded = A.partition := rfl

theorem A.formatA (X h h') : (Sp80038c.blocksA X h).2.toList = A.formatA X h' := by
  by_cases e : len(X) / 8 = 0
  · rw [Sp80038c.blocksA, Sp80038cSecond.A.formatA, dif_yes e, dif_yes e]; rfl
  · rw [Sp80038c.blocksA, Sp80038cSecond.A.formatA, dif_no e, dif_no e]; rfl

variable (t q n : Nat) [L : Sp80038cSecond.A.Lengths t q n]

include L in
theorem A.ValidN (N) : Sp80038c.validNlen q len(N) ↔ A.ValidN n N := by
  have := Sp80038cSecond.A.Lengths.bounds t q n
  simp [Sp80038c.validNlen, Sp80038cSecond.A.ValidN, A.octets]; omega

theorem A.flagsCtr (h) : Sp80038c.flagsCtr q h = A.flagsCtr t q n := rfl
theorem A.Ctr (N i h h') : Sp80038c.Ctr q N i h = A.Ctr t q n N i h' := rfl

theorem A.counters : Sp80038c.counters q = A.counters t q n := by
  funext N m
  simp only [Sp80038c.counters, Sp80038cSecond.A.counters, A.ValidN t q n]; rfl

variable [Sp80038c.Parameters t q]

theorem A.flagsB₀ : Sp80038c.flagsB t q = A.flagsB₀ t q n := rfl
theorem A.B₀ (N X P h h') : Sp80038c.B₀ t q N X P h = A.B₀ t q n N (A.octets X) (A.octets P) h' := rfl

theorem A.format (N X P h h') : Sp80038c.format t q N X P h = (A.format t q n N X P h').first := by
  have ext {r r'} {B : Vector Sp80038c.Block (r + 1)} {B' : Vector Sp80038c.Block (r' + 1)} (e : B.toList = B'.toList) :
      (⟨r, B⟩ : (r : Nat) × Vector Sp80038c.Block (r + 1)) = ⟨r', B'⟩ := by
    obtain rfl : r = r' := by simpa using congrArg List.length e
    rw [Vector.toList_inj.1 e]
  simp only [Sp80038c.format, Sp80038cSecond.A.format, Formatted.first]
  refine ext ?_
  have : ceilDiv len(P) 128 = ceilDiv (A.octets P) 16 := by have := h'.2.2.1; simp only [ceilDiv, A.octets]; omega
  rw [toList_first, List.take_of_length_le (by simp; omega), ← A.formatA X h.2.1, ← A.B₀ t q n N X P ⟨h.1, h.2.2⟩]
  simp [Vector.toList_cast, A.partition]

theorem A.functions : Sp80038c.appendixA t q = (A.functions t q n).first := by
  have ext {F G : Sp80038c.Formatting (8 * t)} (n : F.validN = G.validN) (a : F.validA = G.validA)
      (p : F.validP = G.validP) (f : ∀ N A P h h', F.format N A P h = G.format N A P h')
      (c : F.counters = G.counters) : F = G := by
    cases F; cases G; dsimp only at *; subst n a p c; congr; funext N A P h; exact f ..
  refine ext (funext fun N => ?_) rfl rfl (fun N X P h h' => A.format t q n N X P h
    (by simpa only [Functions.first, Sp80038cSecond.A.functions, decide_eq_true_eq] using h')) (A.counters ..)
  exact Bool.eq_iff_iff.2 ((A.ValidN t q n N).trans decide_eq_true_iff.symm)

end Agree
end Standards.Sp80038cSecond
