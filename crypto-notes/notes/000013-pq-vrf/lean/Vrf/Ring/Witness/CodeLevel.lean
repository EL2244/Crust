import Vrf.Ring.Proof.Crowd
import Vrf.Ring.Proof.Com
import Vrf.Ring.Proof.ComAny
import Vrf.Ring.Proof.Prf
/-! # Each part of the headline for the 4,428 B proof, read at 2^80 calls and 2^64 proofs -/
noncomputable section
namespace Vrf.Ring.Witness
open Common Classical Vrf.Ideal Code
variable (X M Y : Type) [Fintype X] [Fintype Y] [Nonempty Y] (W₀ : Ideal.World) {a h q n : ℕ}
theorem level {c c' h n : ℕ} (a : c ≤ 8) (b : c' ≤ 16) (e : h ≤ 2 ^ 81) (f : n ≤ 2 ^ 64 + 1) : figure c c' h n ≤ 1 / 2 ^ 41 :=
  (figuresSmall c a c' b h n).2 e f
/-- On the code's calls the proof system's terms are below 2^-41 in each part. -/
theorem called_level (u : setup.Outputs lanes X M) (o) (U v s c : ℕ) (hY : Fintype.card Y = 2 ^ 256) (e : h ≤ 2 ^ 80) (f : n ≤ 2 ^ 64) :
    let C := setup.called lanes X M W₀ u; let R := setup.coded lanes X M W₀; let ε : ℝ := 1 / 2 ^ 41
    (C.Γ.Complete C.ν fun _ => ε) ∧
    (∀ (B : Type) (β : PMF B) (A : C.Owner Y B), A.Fits o a h q s n c → let A' := R.recutOwner _ _ A; let L := anyLabeller R.F
      C.surplus β A ≤ ε + coll R.F (R.collR β A') ∧ C.wrong β L A ≤ ε + com L (R.comR β A') ∧
      ∀ Φ, Φ.Grows → C.reaches β Φ A ≤ trial β Φ (R.player L A') + ε + com L (R.comR β A')) ∧
    (∀ A : C.Attacker U Prop, A.Fits o a h v n → let A' := R.recutAttacker _ _ A
      |C.real A - R.ideal A'| ≤ ε + max (prf R.F (R.prfR A')) (prf R.F (R.prfR (R.flip A'))) + U / 2 ^ 160) ∧
    (∀ A : C.Forger U Y, A.Fits o a h v n q → let A' := R.recutForger _ _ A
      C.real (C.judged A) ≤ ε + coll R.F (R.forgeColl A') + prf R.F (R.forgePrf A') + (q + 2) ^ 2 / 2 ^ 257 + U / 2 ^ 160) ∧
    ∀ (A : C.Crowd U Y) (m), n + m ≤ 2 ^ 64 → A.Fits o a h v n m → let A' := R.recutCrowd _ _ A
      C.real (C.crowded A) ≤ ε + coll R.F (R.crowdColl A') + prf R.F (R.crowdPrf A') + U / 2 ^ 160 := by
  intro C R ε
  obtain ⟨k₀, k₁, k₂⟩ := (codeFigures X M W₀).2.1 u
  have l {c c' n : ℕ} (a : c ≤ 8) (b : c' ≤ 16) (f : n ≤ 2 ^ 64 + 1) : figure c c' (2 * h) n ≤ ε := level a b (by omega) f
  have l₁ := l (c := 3) (c' := 8) (n := n) (by omega) (by omega) (by omega)
  refine ⟨fun G RG E B q c => (k₀ G RG E B q c).trans (one_div_pow_le_one_div_pow_of_le one_le_two (by omega)), fun B β A t => ?_,
    fun A t => ((k₂ U o a h v n (by omega)).1 A t).trans ?_, fun A t => ((k₂ U o a h v n (by omega)).2 Y A q hY t).trans ?_,
    fun A m g t => (calledCrowd X M Y W₀ u U A o a h v n m (by omega) t).trans ?_⟩
  · have k := k₁ Y B β A o a h q s n c t
    exact ⟨k.1.trans (by gcongr), (k.2 _).1.trans (by gcongr), fun Φ g => ((k.2 _).2 Φ g).trans (by gcongr)⟩
  all_goals gcongr; exact l (by omega) (by omega) (by omega)
/-- The same in the six shared games with the code's two long hashes, for lists of 1,024 keys. -/
theorem shared_level (L : (setup.coded lanes X M W₀).Listed) (o) (U : ℕ) (hY : Fintype.card Y = 2 ^ 256)
    (hL : L.ring = (table _ Block 1024).spelled) (e : h ≤ 2 ^ 80) (f : n ≤ 2 ^ 64) :
    let R := setup.coded lanes X M W₀; let P := L.vrf Y; let E := R.hashes Y; let ε : ℝ := 1 / 2 ^ 41
    let forge (B : R.Forger U Y) := ε + coll R.F (R.forgeColl B) + prf R.F (R.forgePrf B) + (q + n + 2) ^ 2 / 2 ^ 257 + U / 2 ^ 160
    (∀ A, L.Owns A o a h q n → let B := L.toOwner A
      (∀ plain, P.wrong E (R.truth Y plain) A ≤ ε + com (anyLabeller R.F) (R.comR (.pure ()) B)) ∧
      P.exceeds E A ≤ ε + coll R.F (R.collR (.pure ()) B)) ∧
    (∀ A, L.Plays A o a h q n → (∀ pk, Leaves (·.2.1.length = 1024) (A pk)) → (P.system U false).chance E P.gaps A ≤ ε) ∧
    (∀ d A, L.Plays A o a h q n → (P.system U false).chance E P.forges A ≤ forge (L.toForger d A)) ∧
    (∀ d A, L.Plays A o a h q n → (P.system U false).chance E P.frames A ≤
      forge (L.toFramer d A) + coll R.F (L.pairR A) + (q + n + 2) ^ 2 / 2 ^ 257 + U ^ 2 / 2 ^ 160) ∧
    ∀ A, L.Plays A o a h q n → let B := L.toValues A
      Core.Ring.Blind.delta E (L.blind Y U) (unif Y) A ≤ ε + max (prf R.F (R.prfR B)) (prf R.F (R.prfR (R.flip B)))
        + U / 2 ^ 160 + (q + n) * U / 2 ^ 320 + n * U / 2 ^ 256 := by
  intro R P E ε forge
  obtain ⟨k₁, k₂⟩ := (codeFigures X M W₀).2.2 Y L o a h q n hY hL
  obtain ⟨k₃, k₄, k₅⟩ := (k₂ U).2 (by omega)
  have l₁ : figure 3 8 h n ≤ ε := level (by omega) (by omega) (by omega) (by omega)
  have l₂ : figure 8 14 h (n + 1) ≤ ε := level (by omega) (by omega) (by omega) (by omega)
  have l₃ : figure 5 6 h n ≤ ε := level (by omega) (by omega) (by omega) (by omega)
  refine ⟨fun A t => ⟨fun p => ((k₁ A t).1 p).trans (by gcongr), (k₁ A t).2.trans (by gcongr)⟩,
    fun A t g => ((k₂ U).1 A t g).trans (one_div_pow_le_one_div_pow_of_le one_le_two (by omega)),
    fun d A t => (k₃ d A t).trans ?_, fun d A t => (k₄ d A t).trans ?_, fun A t => (k₅ A t).trans (by gcongr)⟩ <;>
  simp only [forge] <;> gcongr
/-- The bounds for an ideal permutation, at the maps "in" and "out" of the scheme. -/
theorem mode_level (A : Type) [Fintype A] :
    (∀ (B : ComAdv (ideal W₀ A Block) KeyBits A Block) (c n q : ℕ), B.Calls countedOr c → Leaves (·.length ≤ n) B → c + n ≤ q →
      com (tableLabeller inMap outMap) B ≤ (q : ℝ) ^ 2 / 2 ^ 287 ∧
      com (anyLabeller (mode inMap outMap)) B ≤ (q : ℝ) ^ 2 / 2 ^ 287 + n / 2 ^ 159) ∧
    ∀ (U : ℕ) (D : PrfAdv (ideal W₀ A Block) U A Block) (q : ℕ), D.Calls countedOr q →
      (U ≤ 2 ^ 29 → prf (mode inMap outMap) D ≤ 3 * q / 2 ^ 128) ∧ (U ≤ 2 ^ 30 → prf (mode inMap outMap) D ≤ 4 * q / 2 ^ 128) :=
  have ⟨k, b, i, o, _⟩ := mapsFit
  ⟨fun B c n q x y z => ⟨idealComAscon W₀ A _ _ _ _ b k i o B c n q x y z, idealComAnyAscon W₀ A _ _ _ _ b k i o B c n q x y z⟩,
    idealPrfAscon W₀ A _ _ _ _ b k i o⟩
end Vrf.Ring.Witness
