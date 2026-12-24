import EKEM.Machine.Asking
import EKEM.Hashing.Reprogramming

/-! # The cost of hashing -/

noncomputable section
namespace EKEM
open Complexity

variable {X : Type} {Γ : Access X} {S : Set (X → F2)} {O : X → Hash} {f g ct : X → List Bool} {a b t : ℕ}
  {pk : X → PublicKey} {K : X → Message}

theorem Writes.header (h : Writes Γ S f a t) (j : ℕ) : Writes Γ S (fun x => header j (f x)) 1024 t :=
  (((Writes.const _).append h).first (8 * 128)).cast rfl (Nat.zero_add t).le

theorem Writes.slice (h : Writes Γ S f a t) (start length : ℕ) :
    Writes Γ S (fun x => slice start length (f x)) length t :=
  h.first length (start + ·)

theorem Writes.keyId (id : Writes Γ S (fun x => longId (O x) (pk x)) 512 t) :
    Writes Γ S (fun x => keyId (O x) (pk x)) 256 t :=
  id.take (8 * 32)

namespace Asks

/-! ## The functions of the scheme -/

theorem stream (h : Asks Γ S O) (hf : Writes Γ S f a 0) (j length : ℕ) :
    Computes Γ S (fun x (i : Fin length) => stream (O x) j (f x) i) ((length / 1088 + 1) * 2 ^ 26) := by
  have block (i : Fin (length / 1088 + 1)) := h S le_rfl _ 1024 (by omega) 1088 (by omega)
    ((hf.append (.const (binary 64 i))).header j)
  exact ((Computes.vector block).free fun v (i : Fin length) => v ⟨i / 1088, by omega⟩ ⟨i % 1088, by omega⟩).mono
    (by omega)

theorem tree (h : Asks Γ S O) (hf : Writes Γ S f a 0) (hg : Writes Γ S g b 0) (hb : b ≤ 2 ^ 28) (j : ℕ) :
    Writes Γ S (fun x => tree (O x) j (f x) (g x)) (64 * 2176) (9 * 2 ^ 36) := by
  obtain ⟨size, eq⟩ : ∃ size, (b + 512 - 1) / 512 * 512 / 64 = size := ⟨_, rfl⟩
  have leaf (i : ℕ) := h.first (((hf.append (.const (binary 8 i))).header j).append
      (hg.first size (size * i + ·))) (8 * 272)
  refine ((Writes.flatMap (List.range 64) leaf).congr fun x => ?_).cast (by simp) (by rw [List.length_range]; omega)
  simp only [EKEM.tree, padTo, Nat.ceilDiv_eq_add_pred_div, length_first, hg.length, eq]

theorem longId (h : Asks Γ S O) (key : Writes Γ S (fun x => (pk x).encode) b 0) (hb : b ≤ 2 ^ 28) :
    Writes Γ S (fun x => longId (O x) (pk x)) 512 (10 * 2 ^ 36) :=
  (h.first (((Writes.const []).header 7).append (h.tree (.const []) key hb 8)) (8 * 64)).cast rfl (by omega)

theorem tagOf (h : Asks Γ S O) (id : Writes Γ S (fun x => EKEM.longId (O x) (pk x)) 512 0)
    (hK : Writes Γ S (fun x => encodeMessage (K x)) a t) :
    Writes Γ S (fun x => tagOf (O x) (pk x) (K x)) 2176 (t + 2 ^ 26) :=
  (h.first ((id.keyId.append hK).header 12) (8 * 272)).cast rfl (by omega)

theorem sharedKey (h : Asks Γ S O) (id : Writes Γ S (fun x => EKEM.longId (O x) (pk x)) 512 0)
    (hK : Writes Γ S (fun x => encodeMessage (K x)) a t) (hct : Writes Γ S ct b 0) (hb : b ≤ 2 ^ 28) :
    Writes Γ S (fun x => sharedKey (O x) (pk x) (K x) (ct x)) 512 (t + 2 ^ 40) := by
  have digest := h.first ((id.header 11).append (h.tree id.keyId hct hb 16)) (8 * 272)
  exact (h.first (((id.keyId.append hK).header 4).append digest) (8 * 64)).cast rfl (by omega)

/-- The bits from which Bob's two halves are read. -/
theorem coinBits (h : Asks Γ S O) (id : Writes Γ S (fun x => EKEM.longId (O x) (pk x)) 512 0)
    (hK : Writes Γ S (fun x => encodeMessage (K x)) a 0) :
    Computes Γ S (fun x (i : Fin (8 * 46 * n + 8 * 46 * n)) =>
      EKEM.stream (O x) 3 (keyId (O x) (pk x) ++ encodeMessage (K x)) i) (2 ^ 40) :=
  (h.stream (id.keyId.append hK) 3 _).mono (by simp only [n, half_def]; omega)

/-! ## The changes that the reduction makes -/

theorem update (h : Asks Γ S O 1000 (2 ^ 21)) (point : List Bool) (length : point.length = 1024) {value : X → ℕ → Bool}
    (hv : Computes Γ S (fun x (j : Fin maxQuery) => value x j) 0) :
    Asks Γ S (fun x => Function.update (O x) point (value x)) 1015 (2 ^ 22) := by
  intro S' sub q a ha b hb hq
  have le : b ≤ maxQuery := maxQuery_def ▸ hb
  refine (((hq.eq (.const point)).cond ((hv.weaken sub).free fun v (j : Fin b) => v (j.castLE le))
    (h S' sub q a ha b hb hq)).congr fun x => ?_).mono (by simp only [len_fun, len_bool, Fintype.card_fin]; omega)
  by_cases eq : q x = point <;> simp [eq]

theorem revealingTags {f : X → Hash} (h : Asks Γ S O 1015 (2 ^ 22)) (hf : Asks Γ S f 1000 (2 ^ 21)) :
    Asks Γ S fun x => revealingTags (f x) (O x) := by
  intro S₁ sub₁ q a ha b hb hq
  refine ((h S₁ sub₁ q a ha b hb hq).share (t := 1015 * a + 15 * b + 2 ^ 24) fun S₂ sub₂ old => ?_).mono (by omega)
  replace hq := hq.weaken sub₂
  have χ := (h.weaken (sub₁.trans sub₂)).first hq 1648
  have masked := (hq.slice 392 528).xor ((hf.weaken (sub₁.trans sub₂)).first ((hq.slice 136 256).append χ) 528) 528
  have new := (old.pair (masked.read fun j : Fin b => j - 1648)).free
    fun p (j : Fin b) => if 1648 ≤ j.val ∧ j.val < 2176 then p.2 j else p.1 j
  refine (((hq.eq ((hq.slice 136 784).header 12)).cond new old).congr fun x => funext fun j => ?_).mono
    (by simp only [len_fun, len_bool, Fintype.card_fin]; omega)
  simp only [EKEM.revealingTags, decide_eq_true_eq, ite_apply]
  by_cases tag : q x = header 12 (slice 136 784 (q x))
  · by_cases inside : 1648 ≤ j.val ∧ j.val < 2176
    · rw [ite_eq_left tag, ite_eq_left inside, ite_eq_left (c := _ = header 12 (pairIn _) ∧ _) ⟨tag, inside⟩]
      simp [slice, padded_first, show j.val - 1648 < 528 by omega]
    · rw [ite_eq_left tag, ite_eq_right inside, ite_eq_right (c := _ ∧ _) fun both => inside both.2]
  · rw [ite_eq_right tag, ite_eq_right (c := _ = header 12 (pairIn _) ∧ _) fun both => tag both.1]

theorem extract (h : Asks Γ S O) (id : Writes Γ S f 256 t) (hct : Writes Γ S ct b 0) :
    Writes Γ S (fun x => extract (O x) (f x) (ct x)) 528 (t + 2 ^ 26) :=
  (((hct.first 528 fun k => bodyLength + (1648 + k)).xor
    (h.first (id.append (hct.slice bodyLength 1648)) 528) 528).congr
    fun x => first_eq_first.2 fun k lt => by simp [padded_first, lt]).cast rfl (by omega)

end Asks
end EKEM
