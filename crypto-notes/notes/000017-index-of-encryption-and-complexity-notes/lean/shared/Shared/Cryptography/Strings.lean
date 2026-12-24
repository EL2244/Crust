import Shared.Cryptography.Monotonic
import Shared.Cryptography.Spaces
import Shared.Cryptography.Writing

/-! # From schemes on natural types to schemes on strings

The claims that encryption or key agreement exists are about bit strings. A scheme whose keys are, say, matrices gives
such a scheme with the same error and the same security. -/

noncomputable section
namespace Cryptography
open Complexity Filter

/-! ## Encryption -/

section
variable {PK SK C : ℕ → Type} [∀ n, Bits (PK n)] [∀ n, Coded (PK n)] [∀ n, Coded (Idx (PK n))] [∀ n, Coded (SK n)]
  [∀ n, Bits (C n)] [∀ n, Coded (C n)] [∀ n, Coded (Idx (C n))] {E : ∀ n, Encryption (PK n) (SK n) F2 (C n)}

/-- The new secret key is the string of coins of the key generator. -/
theorem Encryption.IsEfficient.on_strings (h : Encryption.IsEfficient E) (hPK : PSpace Coded.enc PK)
    (hC : PSpace Coded.enc C) (short : Bounded Coded.enc PK) :
    ∃ (p s c : ℕ → ℕ) (E' : ∀ n, Encryption (Str (p n)) (Str (s n)) F2 (Str (c n))), Encryption.IsEfficient E' ∧ ∀ n S ε,
      ((E n).Correct ε → (E' n).Correct ε) ∧ ((E n).CorrectForMostKeys ε → (E' n).CorrectForMostKeys ε) ∧
      ((E n).Hides S ε → (E' n).Hides S ε) := by
  obtain ⟨P⟩ := exists_writing hPK
  obtain ⟨W⟩ := exists_writing hC
  obtain ⟨s, gen, hs, hgen, gen_eq⟩ := samplable_iff.1 h.gen
  obtain ⟨r, g, hr, hg, enc_eq⟩ := PSample.common (e := Coded.enc) (X := fun n => PK n × F2) (Z := fun n _ => C n)
    (f := fun n p => (E n).enc p.1 p.2) (ppt_iff.1 h.enc) (by ptime)
  have hP := P.ptime_write
  have hW := W.ptime_write
  obtain ⟨G, hG, G_eq⟩ := Readable.extend
    ((P.readable.prod (Readable.id (X := fun _ => F2))).prod (Readable.id (X := fun n => Str (r n))))
    W.ptime_length (f := fun n (p : (PK n × F2) × Str (r n)) => W.write n (g n p.1 p.2)) (by efficient)
  obtain ⟨D, hD, D_eq⟩ := Readable.extend_bit ((Readable.id (X := fun n => Str (s n))).prod W.readable)
    (f := fun n (p : Str (s n) × C n) => ((E n).dec (gen n p.1).2 p.2).elim 0 fun m => m) (by efficient [h.dec.call₂])
  let E' (n : ℕ) : Encryption (Str (P.length n)) (Str (s n)) F2 (Str (W.length n)) :=
    ⟨law fun ρ => (P.write n (gen n ρ).1, ρ), fun pk m => law fun ρ => G n ((pk, m), ρ), fun ρ c => some (D n (ρ, c))⟩
  have enc' (n pk m) : (E' n).enc (P.write n pk) m = ((E n).enc pk m).map (W.write n) :=
    (law_congr fun ρ => G_eq n ((pk, m), ρ)).trans (congrArg (·.map (W.write n)) (enc_eq n (pk, m)).symm)
  have error (n ρ m) : (E' n).error (P.write n (gen n ρ).1, ρ) m ≤ (E n).error (gen n ρ) m := by
    simp only [Encryption.error, enc', Law.pr_map]
    exact Law.pr_mono _ fun c ne eq => ne (congrArg some ((D_eq n (ρ, c)).trans (by simp [eq])))
  have view (n m) : (E' n).view (fun _ => m) = ((E n).view fun _ => m).map fun v => (P.write n v.1, W.write n v.2) := by
    simp only [Encryption.view, gen_eq n]
    exact Law.bind_congr (unif _) fun ρ => congrArg (·.map fun c => (P.write n (gen n ρ).1, c)) (enc' n _ m)
  have hG := efficient_iff.1 hG
  have hD := efficient_iff.1 hD
  refine ⟨_, _, _, E', ⟨by simp only [E']; efficient, by simp only [E']; efficient, by simp only [E']; efficient⟩,
    fun n S ε => ⟨fun correct m => le_trans ?_ (correct m), fun correct => le_trans ?_ correct, fun hides m m' => ?_⟩⟩
  · simp only [gen_eq n]
    exact (unif _).ex_mono fun ρ => error n ρ m
  · simp only [gen_eq n]
    exact (unif _).pr_mono fun ρ ⟨m, ne⟩ => ⟨m, fun eq => ne (le_antisymm ((error n ρ m).trans eq.le) (Law.pr_nonneg _ _))⟩
  · rw [view, view]
    exact (hides m m').map_proj (((P.isProj n).comp IsProj.id.fst).prodMk ((W.isProj n).comp IsProj.id.snd))

/-- An efficient, correct and secure scheme on any types made of bits shows that encryption exists. -/
theorem EncryptionExists.of_scheme {L : Level} [L.IsStandard] (efficient : Encryption.IsEfficient E)
    (secure : L fun n S ε => (E n).Correct ε ∧ (E n).Hides S ε) (hPK : PSpace enc PK := by ptime)
    (hC : PSpace enc C := by ptime) (short : Bounded enc PK := by ptime) : EncryptionExists L :=
  let ⟨_, _, _, E', efficient', same⟩ := efficient.on_strings hPK hC short
  ⟨_, _, _, E', efficient', Level.imp secure (by monotonic)
    (.of_forall fun n S ε h => ⟨(same n S ε).1 h.1, (same n S ε).2.2 h.2⟩)⟩

end

/-! ## Key agreement -/

variable {A B M : ℕ → Type} [∀ n, Coded (A n)] [∀ n, Coded (B n)] [∀ n, Bits (M n)] [∀ n, Coded (M n)]
  [∀ n, Coded (Idx (M n))] {P : ∀ n, Protocol (A n) (B n) (M n) F2}

/-- The new secrets are the strings of coins from which the old ones are drawn. -/
theorem Protocol.IsEfficient.on_strings (h : Protocol.IsEfficient P) (hM : PSpace enc M) :
    ∃ (a b m : ℕ → ℕ) (P' : ∀ n, Protocol (Str (a n)) (Str (b n)) (Str (m n)) F2), Protocol.IsEfficient P' ∧ ∀ n,
      (P' n).messages = (P n).messages ∧ (P' n).error = (P n).error ∧ ∀ S ε, (P n).Secure S ε → (P' n).Secure S ε := by
  obtain ⟨W⟩ := exists_writing hM
  obtain ⟨a, gA, ha, hgA, A_eq⟩ := samplable_iff.1 h.secretA
  obtain ⟨b, gB, hb, hgB, B_eq⟩ := samplable_iff.1 h.secretB
  have hW := W.ptime_write
  have hm := W.ptime_length
  have read (r : ℕ → ℕ) : Readable fun n (p : Str (r n) × List (M n)) => (p.1, p.2.map (W.write n)) :=
    (Readable.id (X := fun n => Str (r n))).prod W.readable.list
  obtain ⟨sA, hsA, sA_eq⟩ := Readable.extend (read a) hm (f := fun n p => W.write n ((P n).sayA (gA n p.1) p.2))
    (by efficient [h.sayA.call₂])
  obtain ⟨sB, hsB, sB_eq⟩ := Readable.extend (read b) hm (f := fun n p => W.write n ((P n).sayB (gB n p.1) p.2))
    (by efficient [h.sayB.call₂])
  obtain ⟨kA, hkA, kA_eq⟩ := Readable.extend_bit (read a) (f := fun n p => (P n).keyA (gA n p.1) p.2)
    (by efficient [h.keyA.call₂])
  obtain ⟨kB, hkB, kB_eq⟩ := Readable.extend_bit (read b) (f := fun n p => (P n).keyB (gB n p.1) p.2)
    (by efficient [h.keyB.call₂])
  let P' (n : ℕ) : Protocol (Str (a n)) (Str (b n)) (Str (W.length n)) F2 :=
    ⟨unif _, unif _, (P n).messages, fun x t => sA n (x, t), fun y t => sB n (y, t), fun x t => kA n (x, t),
      fun y t => kB n (y, t)⟩
  have next (n x y t) : (P' n).next x y (t.map (W.write n)) = W.write n ((P n).next (gA n x) (gB n y) t) := by
    simp only [Protocol.next, List.length_map]
    split_ifs
    exacts [sA_eq n (x, t), sB_eq n (y, t)]
  have history (n x y i) : (P' n).history x y i = ((P n).history (gA n x) (gB n y) i).map (W.write n) := by
    induction i with
    | zero => rfl
    | succ i ih => simp only [Protocol.history, ih, next, List.map_append, List.map_singleton]
  have keyA (n x y) : (P' n).keyA x ((P' n).transcript x y) = (P n).keyA (gA n x) ((P n).transcript (gA n x) (gB n y)) :=
    (congrArg _ (history ..)).trans (kA_eq n (x, _))
  have keyB (n x y) : (P' n).keyB y ((P' n).transcript x y) = (P n).keyB (gB n y) ((P n).transcript (gA n x) (gB n y)) :=
    (congrArg _ (history ..)).trans (kB_eq n (y, _))
  obtain ⟨bound, hbound, le⟩ : Bounded enc fun n => Str (W.length n) := by ptime
  obtain ⟨c, hc⟩ := polyBounded_of_pbound hbound
  refine ⟨_, _, _, P', ⟨by simp only [P']; efficient, by simp only [P']; efficient, h.messages,
    ⟨c, fun n m => (codeLength_eq m).trans_le ((le n m).trans (hc n))⟩, hsA, hsB, hkA, hkB⟩, fun n => ⟨rfl, ?_, ?_⟩⟩
  · simp only [Protocol.error, keyA, keyB, A_eq n, B_eq n]
    rfl
  · intro S ε secure
    have session : (P' n).session = (P n).session.map fun v => (fun i => W.write n (v.1 i), v.2) := by
      have view (x y) : (P' n).view x y = fun i => W.write n ((P n).view (gA n x) (gB n y) i) :=
        funext fun i => by simp only [Protocol.view, history, next]
      simp only [Protocol.session, keyA, view, A_eq n, B_eq n]
      rfl
    rw [Protocol.Secure, PseudorandomGiven, session]
    exact Indist.map_proj secure (f := fun v => (fun i => W.write n (v.1 i), v.2))
      ((IsProj.pi fun i => (W.isProj n).comp ((IsProj.apply i).comp IsProj.id.fst)).prodMk IsProj.id.snd)

/-- An efficient, correct and secure protocol with any messages made of bits shows that key agreement exists. -/
theorem KeyAgreementIn.of_protocol {L : Level} [L.IsStandard] {R : ℕ → ℕ} (efficient : Protocol.IsEfficient P)
    (few : ∀ n, (P n).messages ≤ R n) (secure : L fun n S ε => (P n).error ≤ ε ∧ (P n).Secure S ε)
    (hM : PSpace enc M := by ptime) : KeyAgreementIn R L :=
  let ⟨_, _, _, P', efficient', same⟩ := efficient.on_strings hM
  ⟨_, _, _, P', efficient', fun n => (same n).1.trans_le (few n), Level.imp secure (by monotonic)
    (.of_forall fun n S ε h => ⟨(same n).2.1.trans_le h.1, (same n).2.2 S ε h.2⟩)⟩

end Cryptography
