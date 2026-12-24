import Vrf.Transparency.Cipher.Statement.More
import Vrf.Transparency.Quantum.Proof.HashedMore
import Vrf.Vole.QuantumHide.Cipher
import Vrf.Transparency.Main.AesSystem
/-! Layouts for AES-128, and the numbers. -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Common.Subgaussian Fintype Vrf.Nizk Vrf.Vole Transparency.Lists Nets Alternating
namespace Ctr
theorem exists_cut {A Com Rest : Type} [Fintype A] [Fintype Com] [Fintype Rest] [Nonempty A] [Nonempty Com] [Nonempty Rest] (e : Com ≃ A × A) (b : ℕ)
    {k} (h : card (Fin b → A) = card Rest * (k + 1)) :
    ∃ f : (Fin (b + 2) → A) → Com × Rest, (unif _).map f = unif _ ∧ ∀ y, e (f y).1 = (y 0, y 1) := by
  obtain ⟨g, hg⟩ := CipherWitness.exists_even h
  let s : (Fin (b + 2) → A) ≃ Com × (Fin b → A) :=
    ⟨fun y => (e.symm (y 0, y 1), fun n => y n.succ.succ), fun x => Fin.cons (e x.1).1 (Fin.cons (e x.1).2 x.2),
      fun y => funext (Fin.cases (by simp) (Fin.cases (by simp) fun _ => by simp)), fun x => by simp⟩
  refine ⟨fun y => ((s y).1, g (s y).2), ext_mean fun φ => ?_, fun y => by simp [s]⟩
  rw [mean_map, mean_unif_congr s fun x => φ (x.1, g x.2), mean_unif_prod, mean_unif_prod]
  simp only [← hg, mean_map]
theorem even_any {A B : Type} {i i' j j' n n' m m'} {f : A → B} (h : (@unif A i n).map f = @unif B j m) : (@unif A i' n').map f = @unif B j' m' := by
  convert h
theorem pads_le (z : Size) (g : ℕ) (h : ∀ d, z.lg d ≤ g) : card z.Pad ≤ z.top * (2 * z.ν + 2 * g + 3) := by
  rw [z.count.2.1]
  exact (Finset.sum_le_card_nsmul _ _ (2 * z.ν + 2 * g + 3) fun d _ => by have := h d; omega).trans (by simp)
theorem bits (n : ℕ) : card (Bits (Fin n)) = 2 ^ n := by simp [ZMod.card]
theorem room {K Key Pub U Y S} {C : Keys K Key Pub U Y} {rel : S → _} (j : Job C rel) {a b k n p dm} (ha : card C.X ≤ a) (hb : card C.M = b)
    (h1 : card j.κ = k) (h2 : card j.N = n) (h3 : card j.z.Pad ≤ p) (h : 256 + (k * a + n * b) + 11 * (dm + 4 + p) ≤ 128 * 256) :
    256 + card (Task.Tail C j.κ j.N) + 11 * (dm + 4 + card j.z.Pad) ≤ 128 * 256 := by
  refine le_trans ?_ h
  rw [card_sum, card_prod, card_prod, hb, h1, h2]; gcongr
end Ctr
open Ctr
theorem layouts : Layouts := fun dm g cap c t w b Key Pub U Y S C rel j hc fin ne hb h => by
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
  have : Finite ((j.live (numbered dm g cap c t w)).lists C).St := inferInstanceAs (Finite {_s : j.A.St // _})
  let _ := Fintype.ofFinite ((j.live (numbered dm g cap c t w)).lists C).St
  have : Nonempty ((j.live (numbered dm g cap c t w)).lists C).St := ne
  have d (i : Fin 11) : (numbered dm g cap c t w).G.n i + 1 = 11 := (by decide : ∀ i : Fin 11, Crt.depth 11 121 i - 1 + 1 = 11) i
  have cut (i : Fin 11) := exists_cut (Rest := Bits (Task.Tail C j.κ j.N) × (((Fin dm ⊕ Fin 4) ⊕ j.z.Pad) → Idx ((numbered dm g cap c t w).G.n i)))
    (Fin.appendEquiv (α := F2) 128 128).symm b (k := 2 ^ (128 * b - (card (Task.Tail C j.κ j.N) + 11 * (dm + 4 + card j.z.Pad))) - 1) (by
      simp only [card_prod, card_fun, card_sum, ZMod.card, card_fin, d, ← pow_mul, ← pow_add]
      rw [Nat.sub_add_cancel Nat.one_le_two_pow, ← pow_add]; congr 1
      simp only [card_sum, card_prod] at h; omega)
  have l : card (numbered dm g cap c t w).Leaf = 22528 := CipherWitness.card_leaf
  have n := (padded dm g cap c t).formed.nodes_le
  refine ⟨{ counter := ⟨0, hc⟩, Y := ⟨b, (Function.Embedding.nonempty_of_card_le (β := Bits (Fin 32)) ?_).some, fun i => (cut i).choose,
    fun i => even_any (cut i).choose_spec.1, fun i => (cut i).choose_spec.2⟩ }, rfl⟩
  have : card (Bits (Fin 32)) = 2 ^ 32 := bits _
  simp only [card_sum, card_prod, card_fin, card_bool, l, this]
  have : card (Σ i, Idx ((padded dm g cap c t).G.n i)) = 22528 := CipherWitness.card_leaf
  simp only [List.length_append]; omega
section
variable (K S : Type) [Field K] [Algebra F2 K] [Fintype S] [Nonempty S] (long : Bool) {X : Type} (P : Block.Padding X Block) {ν ν' D : ℕ}
  (o : (Fin ν → Bool) ≃ Fin (2 ^ ν)) (o' : (Fin ν' → Bool) ≃ Fin (2 ^ ν')) (hν : ν ≤ 22) (hν' : ν' ≤ 22) (hD : D ≤ 64)
omit [Fintype S] [Nonempty S] in
theorem Ctr.asconX : card (asconKeys K S long).X ≤ 520 := by
  show @card (KeyBit long ⊕ ZMod 64 ⊕ Bit) _ ≤ _
  cases long <;> simp [card_sum, card_prod, ZMod.card]
omit [Fintype S] [Nonempty S] in
theorem Ctr.asconM : card (asconKeys K S long).M = 320 := by
  show @card Bit _ = _
  simp [card_prod, ZMod.card]
omit [Fintype S] [Nonempty S] in
theorem Ctr.aesX : card (Aes.keys K S P).X ≤ 1088 := by
  show @card Aes.Str _ ≤ _
  simp [card_prod, card_sum]
omit [Fintype S] [Nonempty S] in
theorem Ctr.aesM : card (Aes.keys K S P).M = 320 := by
  show @card Aes.Mid _ = _
  simp [card_prod, card_sum]
include hν hD
theorem Ctr.room_ascon (i) : let j := (asconRotation K S long).jobs (ν := ν) o D i
    256 + card (Task.Tail (asconKeys K S long) j.κ j.N) + 11 * (8 + 4 + card j.z.Pad) ≤ 128 * 256 := by
  rcases i with _ | n
  · exact room _ (asconX ..) (asconM ..) card_bool card_empty (pads_le _ 9 fun d => lg_le (by decide) _)
      (show 256 + (2 * 520 + 0 * 320) + 11 * (8 + 4 + 24 * (2 * ν + 2 * 9 + 3)) ≤ _ by omega)
  · exact room _ (asconX ..) (asconM ..) card_unit (card_fin _) (pads_le _ 0 nofun)
      (show 256 + (1 * 520 + n.val * 320) + 11 * (8 + 4 + 0 * (2 * 0 + 2 * 0 + 3)) ≤ _ by omega)
theorem Ctr.room_aes (i) : let j := (aesRotate K S P).jobs (ν := ν) o D i
    256 + card (Task.Tail (Aes.keys K S P) j.κ j.N) + 11 * (14 + 4 + card j.z.Pad) ≤ 128 * 256 := by
  rcases i with _ | n
  · exact room _ (aesX ..) (aesM ..) card_bool card_empty (pads_le _ 10 fun d => lg_le (by decide) _)
      (show 256 + (2 * 1088 + 0 * 320) + 11 * (14 + 4 + 40 * (2 * ν + 2 * 10 + 3)) ≤ _ by omega)
  · exact room _ (aesX ..) (aesM ..) card_unit (card_fin _) (pads_le _ 0 nofun)
      (show 256 + (1 * 1088 + n.val * 320) + 11 * (14 + 4 + 0 * (2 * 0 + 2 * 0 + 3)) ≤ _ by omega)
include hν'
theorem Ctr.room_anchored (i) : let j := anchoredJobs K S long (ν := ν) (ν' := ν') o o' D i
    256 + card (Task.Tail (asconKeys K S long) j.κ j.N) + 11 * (8 + 4 + card j.z.Pad) ≤ 128 * 256 := by
  rcases i with n | _ | _
  · exact room _ (asconX ..) (asconM ..) card_unit (card_fin _) (pads_le _ 0 nofun)
      (show 256 + (1 * 520 + n.val * 320) + 11 * (8 + 4 + 0 * (2 * 0 + 2 * 0 + 3)) ≤ _ by omega)
  · exact room _ (asconX ..) (asconM ..) card_unit card_empty (pads_le _ 10 fun d => lg_le (by cases long <;> decide) _)
      (show 256 + (1 * 520 + 0 * 320) + 11 * (8 + 4 + 36 * (2 * ν + 2 * 10 + 3)) ≤ _ by omega)
  · exact room _ (asconX ..) (asconM ..) card_bool card_empty (pads_le _ 11 fun d => lg_le (by cases long <;> decide) _)
      (show 256 + (2 * 520 + 0 * 320) + 11 * (8 + 4 + 38 * (2 * ν' + 2 * 11 + 3)) ≤ _ by omega)
end
theorem laidOut : LaidOut := fun S X _ _ long P c t w ν ν' D o o' hc hν hν' hD => by
  let s₀ := Classical.arbitrary S
  obtain ⟨h, e⟩ := (asconExact (padded 8 9 106 c t).G.K S long).2
  let p (b : Bool) : Pub S Math.F320 := ⟨b, s₀, 0, h + 1, 1, 0⟩
  have live : ∀ b k', (asconKeys (padded 8 9 106 c t).G.K S long).fill (p b) k' ≠ 0 := fun b k' z => by simpa [p] using e _ _ z
  obtain ⟨f1, -, f3⟩ := jobsFinite (padded 8 9 106 c t).G.K S X long P ν ν' D o o'
  obtain ⟨-, f2, -⟩ := jobsFinite (padded 14 10 109 c t).G.K S X long P ν ν' D o o'
  refine ⟨fun _ _ _ => ⟨bits _, rfl, rfl⟩,
    fun i => layouts 8 9 106 c t w 256 _ _ _ _ _ _ _ _ hc (f1 i) ?_ (by decide) (room_ascon _ S long o hν hD i),
    fun i => layouts 14 10 109 c t w 256 _ _ _ _ _ _ _ _ hc (f2 i) ?_ (by decide) (room_aes _ S P o hν hD i),
    fun i => layouts 8 9 106 c t w 256 _ _ _ _ _ _ _ _ hc (f3 i) ?_ (by decide) (room_anchored _ S long o o' hν hν' hD i)⟩
  · rcases i with _ | n
    exacts [⟨⟨⟨((p false, p true), fun _ => 0), 0, rfl, rfl⟩, fun b => by cases b <;> exact live _⟩⟩, ⟨⟨(p false, fun _ => 0), fun _ => live _⟩⟩]
  · let p : Block.Pub S Block := ⟨s₀, aesPerm 0 (P.r₀ + 0), aesPerm 0 (P.r₁ + 0), 0⟩
    rcases i with _ | n
    exacts [⟨⟨⟨((p, p), fun _ => 0), 0, trivial, trivial⟩, fun _ => Aes.live _ _ _ P _⟩⟩, ⟨⟨(p, fun _ => 0), fun _ => Aes.live _ _ _ P _⟩⟩]
  · rcases i with n | _ | _
    exacts [⟨⟨(p false, fun _ => 0), fun _ => live _⟩⟩, ⟨⟨(p false, fun _ => ⟨0, 0, 0, 0, 0, 0⟩), fun _ => live _⟩⟩,
      ⟨⟨((p false, p false), 0, fun _ => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, true, true, true⟩), fun b => by cases b <;> exact live _⟩⟩]
theorem cipherFigures : CipherFigures := by
  have root (W c : ℝ) (hc : 0 ≤ c) (h : 4.001 * W / 2 ^ 128 ≤ c ^ 2) : √(4.001 * W / 2 ^ 128) ≤ c := Real.sqrt_le_iff.2 ⟨hc, h⟩
  have low (W n c k : ℝ) (hn : 0 ≤ n) (h : c ^ 2 < 4.001 * W / 2 ^ 128) (hk : 0 < k) (e : 1 / 2 ≤ k * c) : 1 / 2 < k * cipherErr 0 W n := by
    have : c < cipherErr 0 W n := (Real.lt_sqrt_of_sq_lt h).trans_le (by
      unfold cipherErr; simp only [add_assoc]; exact le_add_of_nonneg_right (by positivity))
    nlinarith
  refine ⟨fun dm g cap c t w r hw h => by rw [((coveredAt c t w hw).2.2 dm g cap r).1]; omega, fun s W n W0 W1 n0 s1 => ⟨fun n1 => ?_, fun n1 h => ?_⟩,
    fun h h0 => by simp [Core.work, Real.sq_sqrt h0], low _ _ 0.06 _ le_rfl (by norm_num) (by norm_num) (by norm_num),
    low _ _ 0.044 _ le_rfl (by norm_num) (by norm_num) (by norm_num), by unfold cipherErr; norm_num⟩
  swap
  · have w : √W ≤ 2 ^ 60 := Real.sqrt_le_iff.2 ⟨by norm_num, W1.trans (by norm_num)⟩
    have n3 : n ^ 3 ≤ (2 ^ 63) ^ 3 := by gcongr
    have : n * s ≤ 2 ^ 63 * (1 / 2 ^ 160) := (mul_le_mul_of_nonneg_left s1 n0).trans (by gcongr)
    have := root W 0.001 (by norm_num) (by norm_num at h ⊢; linarith)
    unfold cipherErr; norm_num at *; linarith
  have a : cipherErr s W n ≤ √(4.001 * W / 2 ^ 128) + 1 / 2 ^ 59 := by
    have w : √W ≤ 2 ^ 60 := Real.sqrt_le_iff.2 ⟨by norm_num, W1.trans (by norm_num)⟩
    have n3 : n ^ 3 ≤ (2 ^ 40) ^ 3 := by gcongr
    have : n * s ≤ 2 ^ 40 * (1 / 2 ^ 160) := (mul_le_mul_of_nonneg_left s1 n0).trans (by gcongr)
    unfold cipherErr; norm_num at *; linarith
  refine ⟨a, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := root W 0.045 (by norm_num) (by norm_num at h ⊢; linarith); norm_num at *; linarith
  · have := root W 0.032 (by norm_num) (by norm_num at h ⊢; linarith); norm_num at *; linarith
  · have := root W (1.001 / 2 ^ 30) (by norm_num) (by norm_num at h ⊢; linarith); norm_num at *; linarith
end Vrf.Transparency.Post
