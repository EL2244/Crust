import PermutablePRP.Cipher.Efficiency

/-! # The five algorithms are efficient, and the permuted keys have room -/

noncomputable section
namespace PermutablePRP
open Complexity Cryptography Equiv Finset

/-! ## The input of Permute -/

/-- The security parameter, the size of the domain, the key, `Γ` and `c`. -/
abbrev Request : Type := Σ (lam : ℕ) (N : Binary ℕ), Str lam × Listing N.val × Bool

namespace Request
variable (p : Request)

abbrev lam : ℕ := p.1
abbrev N : ℕ := p.2.1.val
abbrev key : Str p.lam := p.2.2.1
abbrev Γ : Perm (Fin p.N) := p.2.2.2.1.perm
abbrev c : Bool := p.2.2.2.2

/-- `λ + n + q + 2`. -/
abbrev scale : ℕ := p.lam + width p.N + #p.Γ.support + 2

theorem read_lam : PTime enc lam := PTree.self.fst
theorem read_N : BTime enc N := PTree.self.snd.fst
theorem read_key : PTime enc key := PTree.self.snd.snd.fst
theorem read_Γ : PTime enc fun p : Request => Listing.mk p.Γ := PTree.self.snd.snd.snd.fst
theorem read_c : PTime enc c := PTree.self.snd.snd.snd.snd

theorem card_pairs {N : ℕ} (Γ : Perm (Fin N)) : #(Listing.pairs ⟨Γ⟩) = #Γ.support :=
  card_image_of_injective _ fun _ _ h => congrArg (·.1.val) h

theorem ptime_scale : PTime enc scale := by
  have moved : PTime enc fun p : Request => #p.Γ.support :=
    (PTime.card (s := fun p : Request => Listing.pairs ⟨p.Γ⟩) read_Γ).congr fun p => (card_pairs p.Γ).symm
  exact ((read_lam.addNat ((BTime.const 2).clog read_N)).addNat moved).addNat (.const 2)

/-- A polynomial in the length of the input is a polynomial in `λ`, `n` and `q`. -/
theorem exists_le_scale_pow {f : Request → ℕ} (h : PBound enc f) : ∃ e, ∀ p, f p ≤ p.scale ^ e := by
  let code (p : Request) := enc (p.lam, p.scale)
  have hlam : PTime code lam := PTree.self.fst
  have hs : PTime code scale := PTree.self.snd
  have short (p : Request) : p.N < 2 ^ p.scale :=
    (Nat.le_pow_clog one_lt_two _).trans_lt (Nat.pow_lt_pow_right one_lt_two (by unfold scale width; omega))
  obtain ⟨digits, hd, number⟩ := SmallIf.lt_two_pow hs.pbound
  have point : Bounded code fun p => Binary (Fin p.N) := ⟨digits, hd, fun p x => number p ⟨x.val⟩ (x.val.2.trans (short p))⟩
  obtain ⟨pairs, hp, listing⟩ := SmallIf.length_le hs.pbound (point.prod point)
  have hN : PSize code fun p => Binary.mk p.N := hd.of_le fun p => number p _ (short p)
  have hk : PSize code key := Bounded.psize (β := fun p : Request => Str p.lam) (PSpace.cube hlam).bounded _
  have hΓ : PSize code fun p => Listing.mk p.Γ :=
    hp.of_le fun p => listing p (sorted (Listing.pairs ⟨p.Γ⟩)) (by simp only [length_sorted, card_pairs, scale]; omega)
  have input : PBound code fun p => (enc p).size := hlam.size.pair (hN.pair (hk.pair (hΓ.pair ((Bounded.const Bool).psize c))))
  have self : PBound (fun p : Request => enc p.scale) scale := PTime.pbound PTree.self
  exact ((h.pull_of_size id input).pull_of_size id ((self.of_le (m := lam) fun p => by unfold scale; omega).size_enc_nat.pair
    self.size_enc_nat)).exists_le_pow fun p => Nat.le_add_left ..

end Request

/-! ## The algorithms -/

theorem ptime_write {α : Type} {e : α → Tree} {lam m : α → ℕ} {key : ∀ a, PermutedKey (lam a)}
    (hm : PTime e m) (hkey : PTime e key) : PTime e fun a => (key a).write (m a) := by
  unfold PermutedKey.write
  ptime

namespace Sampler
open Request
variable (sampler : Sampler) {G : ∀ lam, Str lam → Str lam × Str lam} (hG : Efficient G)
include hG

theorem ptime_permute (side : Side) : PTime enc fun p : Request => sampler.permute (ggm (G p.lam) p.key) side p.Γ p.c :=
  ptime_of_key hG read_lam read_key (sampler.otime_permute read_lam read_N side read_Γ read_c)

theorem efficient_perm : (EfficientOnPoints fun lam N k => sampler.perm N (values (ggm (G lam) k))) ∧
    EfficientOnPoints fun lam N k => (sampler.perm N (values (ggm (G lam) k))).symm := by
  let Input := Σ (lam : ℕ) (N : Binary ℕ), Str lam × Binary (Fin N.val)
  have hlam : PTime enc fun p : Input => p.1 := PTree.self.fst
  have hN : BTime enc fun p : Input => p.2.1.val := PTree.self.snd.fst
  have key : PTime enc fun p : Input => p.2.2.1 := PTree.self.snd.snd.fst
  have hx : BTime enc fun p : Input => p.2.2.2.val.val := PTree.self.snd.snd.snd
  exact ⟨(ptime_of_key hG hlam key (sampler.otime_perm hlam hN hx)).polyTime,
    (ptime_of_key hG hlam key (sampler.otime_perm_symm hlam hN hx)).polyTime⟩

theorem efficient_eval : (EfficientOnPoints fun lam N s => sampler.eval (G lam) N (.read lam s)) ∧
    EfficientOnPoints fun lam N s => (sampler.eval (G lam) N (.read lam s)).symm := by
  let Input := Σ (_ : ℕ) (N : Binary ℕ), List F2 × Binary (Fin N.val)
  have hlam : PTime enc fun p : Input => p.1 := PTree.self.fst
  have hN : BTime enc fun p : Input => p.2.1.val := PTree.self.snd.fst
  have key : PTime enc fun p : Input => PermutedKey.read p.1 p.2.2.1 := by unfold PermutedKey.read Input; ptime
  have hx : BTime enc fun p : Input => p.2.2.2.val.val := PTree.self.snd.snd.snd
  have rule := (sampler.computed_rule (tree := fun p : Input => regrow (G p.1) (PermutedKey.read p.1 p.2.2.1).2) hlam hN).patched
    key.fst
  exact ⟨(ptime_of_punctured hG hlam key.snd (rule.perm hN hx)).polyTime,
    (ptime_of_punctured hG hlam key.snd (rule.perm_symm hN hx)).polyTime⟩

theorem efficient_cipher (e : ℕ) : Cipher.IsEfficient fun lam => sampler.cipher (G lam) e where
  perm := (sampler.efficient_perm hG).1
  permInv := (sampler.efficient_perm hG).2
  permute side :=
    ((ptime_scale.powConst e).ofFn (ptime_write (ptime_scale.powConst e) (sampler.ptime_permute hG side)).unlam).polyTime
  eval := (sampler.efficient_eval hG).1
  evalInv := (sampler.efficient_eval hG).2

/-- Permute takes polynomial time, so some polynomial bounds the length of its output. -/
theorem exists_correct_cipher : ∃ e, ∀ lam N, (sampler.cipher (G lam) e N).Correct := by
  obtain ⟨e, le⟩ := exists_le_scale_pow
    ((sampler.ptime_permute hG .inputs).codeLength.pbound.add (sampler.ptime_permute hG .outputs).codeLength.pbound)
  refine ⟨e, fun lam N => sampler.correct_cipher _ fun side k Γ c => le_trans ?_ (le ⟨lam, ⟨N⟩, k, ⟨Γ⟩, c⟩)⟩
  cases side
  exacts [Nat.le_add_right .., Nat.le_add_left ..]

end Sampler
end PermutablePRP
