import Vrf.Transparency.Statement.AsconKeys
import Vrf.Math.Ascon.Degree
import Vrf.Transparency.Main.AsconNets
import Vrf.Transparency.Proof.Keyed
/-! Ascon's constraints are exact. -/
noncomputable section
namespace Vrf.Transparency
open Vrf.Vole Transparency.Lists Vrf.Ascon
theorem label_iff {S F Key : Type} [Field F] (E : Key → Equiv.Perm F) (p : Alternating.Pub S F) (k) (a : F × F) :
    label E ⟨p.odd, k, p.α, p.β⟩ a.1 = a.2 ↔ (asconCall p a).2 = E k (asconCall p a).1 := by
  unfold label asconCall
  cases p.odd
  · simp [eq_comm]
  · simp [Equiv.symm_apply_eq]
open Nets Math.F320
variable {long : Bool}
theorem entry_bits (c : State F2) (k : KeyBit long → F2) : entry long c (word k) (word k 0 * word k 1) = layer sbox (c + keyIn k) := by
  have col : ∀ (long : Bool) (x : Fin 5 → F2) (u v w : F2) i,
      let g (u v w : F2) := sbox (x + if long then ![u, 0, w, 0, v] else ![w, u, v, 0, 0]) i
      g 0 0 0 + (g 1 0 0 + g 0 0 0) * u + (g 0 1 0 + g 0 0 0) * v + (g 1 1 0 + g 1 0 0 + g 0 1 0 + g 0 0 0) * (u * v) +
        (g 0 0 1 + g 0 0 0) * w = g u v w ∨ long = false ∧ w = 1 := by decide +kernel
  funext i j
  rcases col long (column c j) (word k 0 j) (word k 1 j) (word k 2 j) i with h | ⟨rfl, h⟩
  · refine h.trans (congrArg (sbox · i) (funext fun i => ?_))
    cases long
    · have : word k 2 j = 0 := dif_neg (by simp)
      fin_cases i <;> simp [column, keyIn, this]
    · fin_cases i <;> rfl
  · exact absurd (h.symm.trans (dif_neg (by simp))) one_ne_zero
theorem check_bits (h y : Math.F320) (m : State F2) (k : KeyBit long → F2) :
    (∀ b, asconCheck long (lanes h) (lanes y) (word k) (word k 0 * word k 1) m b = 0) ↔ y = E k h ∧ m = fwd 0 6 (lanes h + keyIn k) := by
  have o : keyOut k = put 3 (word k 0, word k 1) := by ext i j; fin_cases i <;> rfl
  have l := last_bits (lanes y) (word k 0, word k 1)
  have f : Ascon.lin (layer sbox (lanes h + const 0 + keyIn k)) = fwd 0 1 (lanes h + keyIn k) := by
    simp only [fwd, Ascon.round, add_zero]; congr 2; abel
  simp only [Bool.forall_bool, asconCheck, Ascon.add_eq_zero_iff, eq_back_iff, entry_bits, f, l, ← lanes.injective.eq_iff, lanes_E, o]
  have e1 : ∀ s : State (ZMod 2), fwd 4 2 (fwd 1 3 (fwd 0 1 s)) = fwd 0 6 s := fun _ => rfl
  have e2 : ∀ s : State (ZMod 2), fwd 11 1 (fwd 9 2 (fwd 6 3 (fwd 0 6 s))) = Ascon.perm s := fun s => (Ascon.perm_eq s).symm
  rw [e1, ← e2]
  constructor
  · rintro ⟨rfl, h⟩; exact ⟨by rw [h, add_assoc, add_self, add_zero], rfl⟩
  · rintro ⟨e, rfl⟩; exact ⟨rfl, by rw [e, add_assoc, add_self, add_zero]⟩
theorem map_check {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (h y k z m b) :
    map φ (asconCheck long h y k z m b) =
      asconCheck long (map φ h) (map φ y) (fun n j => φ (k n j)) (fun j => φ (z j)) (map φ m) b := by
  have e : ∀ c, map φ (entry long c k z) = entry long (map φ c) (fun n j => φ (k n j)) fun j => φ (z j) := fun c => by
    have g : ∀ (j) (u v w : A), (fun i => φ ((column c j + if long then ![u, 0, w, 0, v] else ![w, u, v, 0, 0]) i)) =
        column (map φ c) j + if long then ![φ u, 0, φ w, 0, φ v] else ![φ w, φ u, φ v, 0, 0] := fun j u v w => by
      funext i; cases long <;> fin_cases i <;> simp [column, Ascon.map]
    funext i j; simp only [Ascon.map, entry, _root_.map_add, map_mul, map_sbox, g, _root_.map_zero, map_one]
  cases b <;> simp [asconCheck, e, mapKey]
theorem asconExact : AsconExact := fun K S _ _ long => by
  have two := char2 K
  have wd : ∀ k : KeyBit long → F2, word (inK K k) = fun n j => algebraMap F2 K (word k n j) := fun k => by
    funext n j; unfold word; split <;> simp
  have main : ∀ (x : Bits (KeyBit long ⊕ ZMod 64 ⊕ Bit)) (h y : Math.F320) (m : State F2),
      (∀ j, word (inK K x ∘ .inl) 0 j * word (inK K x ∘ .inl) 1 j + inK K x (.inr (.inl j)) = 0) →
      ((∀ n : Bool × Bit, asconCheck long (map (algebraMap F2 K) (lanes h)) (map (algebraMap F2 K) (lanes y)) (word (inK K x ∘ .inl))
        (fun j => inK K x (.inr (.inl j))) (map (algebraMap F2 K) m) n.1 n.2.1 n.2.2 = 0) ↔
        y = E (x ∘ .inl) h ∧ m = fwd 0 6 (lanes h + keyIn (x ∘ .inl))) := fun x h y m z => by
    have z : (fun j => inK K x (.inr (.inl j))) =
        fun j => algebraMap F2 K ((word (x ∘ .inl) 0 * word (x ∘ .inl) 1 : Lane F2) j) := funext fun j => by
      rw [← CharTwo.add_eq_zero.1 (z j), show inK K x ∘ .inl = inK K (x ∘ .inl) from rfl, wd, ← map_mul]; rfl
    rw [← check_bits, z, show inK K x ∘ .inl = inK K (x ∘ .inl) from rfl, wd]
    simp only [← map_check, Ascon.map, map_eq_zero_iff _ (algebraMap F2 K).injective, Prod.forall, funext_iff, Pi.zero_apply]
  have fz : ∀ (p : Alternating.Pub S Math.F320) k j,
      (asconKeys K S long).keyCheck p (.inl j) (inK K ((asconKeys K S long).fill p k)) = 0 := fun p k j => by
    show word (inK K k) 0 j * word (inK K k) 1 j + algebraMap F2 K (word k 0 j * word k 1 j) = 0
    rw [wd, map_mul, CharTwo.add_self_eq_zero]
  have line : ∀ {ι : Type} (w v : ι → K) i, Math.Sumcheck.IsPoly 1 fun t => (w + t • v) i := fun w v i => by
    simpa [mul_comm] using (Math.Sumcheck.IsPoly.const 1 (w i)).add (Math.Sumcheck.IsPoly.id.smul (v i))
  have dw : ∀ {ι : Type} (w v : ι → K) (f : KeyBit long → ι) n, DegLane 1 fun t => word ((w + t • v) ∘ f) n := fun w v f n j => by
    simp only [word]; split
    exacts [line w v _, .const _ _]
  have dc : ∀ (h y : State K) {k : K → ℕ → Lane K} {z m}, (∀ n, DegLane 1 (k · n)) → DegLane 1 z → Deg 1 m → ∀ b,
      Deg 9 fun t => asconCheck long h y (k t) (z t) (m t) b := fun h y k z m a b c d => by
    have e : Deg 1 fun t => entry long (h + const 0) (k t) (z t) := fun _ j =>
      ((((Math.Sumcheck.IsPoly.const _ _).add ((a 0 j).smul _)).add ((a 1 j).smul _)).add ((b j).smul _)).add ((a 2 j).smul _)
    cases d
    · exact ((e.lin.fwd 1 3).mono (by omega)).add (c.back 4 2)
    · exact ((c.fwd 6 3).mono (by omega)).add ((Deg.last (k := fun t => (k t 0, k t 1)) y (a 0) (a 1) b).back 9 2)
  refine ⟨⟨fun p k h => ⟨fun n => ?_, rfl⟩, fun p x h => ⟨?_, fun j => rfl⟩, fun p k a _ h n => ?_, fun p x a m h g => ?_,
    fun p n w v => ?_, fun j w v => line w v _, fun p a n w v => ?_⟩, lanes.symm (back 0 6 0), fun p k h => ?_⟩
  · rcases n with j | n
    · exact fz p k j
    · exact (main _ p.h p.c _ (fz p k)).2 ⟨Eq.symm h, rfl⟩ n
  · exact ((main x p.h p.c (fun i j => x (.inr (.inr (i, j)))) fun j => h (.inl j)).1 fun n => h (.inr n)).1.symm
  · exact (main _ _ _ _ (fz p k)).2 ⟨(label_iff E p k a).1 h, rfl⟩ n
  · exact (label_iff E p _ a).2 ((main x _ _ (fun i j => m (i, j)) fun j => h (.inl j)).1 g).1
  · rcases n with j | n
    · exact (((dw w v _ 0 j).mul (dw w v _ 1 j)).add ((line w v _).mono one_le_two)).mono (by norm_num)
    · exact dc _ _ (dw w v _) (fun _ => line w v _) (fun _ _ => line w v _) _ _ _
  · exact dc _ _ (dw w v (.inl ∘ .inl)) (fun _ => line w v _) (fun _ _ => line w v _) _ _ _
  · obtain rfl : k = 0 := funext fun i => congrFun h (.inl i)
    have z : keyIn (0 : KeyBit long → F2) = 0 := by
      have : ∀ n, word (0 : KeyBit long → F2) n = 0 := fun n => funext fun j => by unfold word; split <;> rfl
      ext i j; cases long <;> fin_cases i <;> simp [keyIn, this]
    rw [LinearEquiv.eq_symm_apply, eq_back_iff, ← add_zero (lanes p.h)]
    exact (congrArg (fun s => fwd 0 6 (lanes p.h + s)) z).symm.trans <| funext fun i => funext fun j => congrFun h (.inr (.inr (i, j)))
end Vrf.Transparency
