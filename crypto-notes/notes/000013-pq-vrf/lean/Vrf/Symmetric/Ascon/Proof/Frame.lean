import Vrf.Symmetric.Ascon.Proof.Bits
import Vrf.Vole.Proof.Val
import Vrf.Vole.Gadget.Main
/-! # The frame's premises, the offset and the parameter sets -/
noncomputable section
namespace Vrf.Symmetric
open Classical Common Vrf.Core Vole Fintype
open scoped ENNReal

section Stages
variable {Z' G : Type} {V' : Z' → Type} {T : Keys.Stages} (X : Keys.Expand T V') (RG : G → Type)
/-- On tables, the public key of k is opened by k. -/
theorem opens_commit (g) (s : T.S) (k : T.K) :
    T.Opens (val g (X.read RG (val g (X.commit RG s k)))) (val g (X.commit RG s k)) k := by
  generalize e : val g (X.commit RG s k) = pk
  simp only [Keys.Expand.commit, val_bind, val_pure] at e
  subst e; simp only [Keys.Expand.read, val_bind, val_pure]; exact ⟨rfl, rfl⟩
theorem plain_commit (h₁ : ∀ d, NoDraw (X.x₁ d)) (h₂ : ∀ d, NoDraw (X.x₂ d)) (s : T.S) (k : T.K) : NoDraw (X.commit RG s k) :=
  Hop.noDraw_bind (Hop.noDraw_call _) fun _ =>
    Hop.noDraw_bind (Hop.noDraw_bind (Hop.noDraw_call _) fun _ => Hop.noDraw_via (h₁ _) fun _ => Hop.noDraw_call _) fun _ =>
    Hop.noDraw_bind (Hop.noDraw_bind (Hop.noDraw_call _) fun _ => Hop.noDraw_via (h₂ _) fun _ => Hop.noDraw_call _) fun _ =>
    Hop.noDraw_pure _
end Stages
/-- The uniform law gives a set its number of points over the number of all points. -/
theorem mass_unif_eq {α : Type} [Fintype α] [Nonempty α] (S : Set α) : mass (unif α) S = Nat.card S / card α := by
  rw [mass, unif, PMF.toOuterMeasure_uniformOfFintype_apply, Nat.card_eq_fintype_card]; simp

namespace AsconVrf
open Keys (Key lift)
variable {In : Type}
theorem constraints : Constraints := fun _ _ _ _ =>
  ⟨flat_plain _ _, graded, boolean, fun s a w => (holds_bits s a w).trans (exact_bits w s)⟩
theorem holds_witness {K : Type} [Field K] [Algebra F2 K] {s : St In} {k a} (h : Valid s k) : (rel In K).Holds (s, a) (witness s k) :=
  ((constraints In K).2.2.2 s a _).2 (by rw [keyOf_witness]; exact ⟨h, rfl⟩)
theorem head_witness (s : St In) (k) : witness s k ∘ .inl = offset k := funext fun i => by
  have := i.2
  exact dif_pos (show i.val < 192 by omega)
theorem offset_iff (k k' : Key) : offset k = offset k' ↔ (k.1, k.2.1) = (k'.1, k'.2.1) := by
  constructor
  · intro h
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;> have hj := ZMod.val_lt j
    · simpa [offset, lift, hj] using congrFun h ⟨j.val, by omega⟩
    · have := congrFun h ⟨64 + j.val, by omega⟩
      simp only [offset, lift, Fin.castLE_mk, show ¬ (64 + j.val < 64) by omega, show 64 + j.val < 128 by omega, if_true, if_false] at this
      rwa [Nat.cast_add, ZMod.natCast_zmod_val, show ((64 : ℕ) : ZMod 64) = 0 by decide, zero_add] at this
  · intro h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    ext i; have := i.2
    simp only [offset, lift, Fin.val_castLE, h1, h2, this, if_true]
theorem offset_onto (δ : Bits (Fin 128)) : ∃ k, offset k = δ :=
  ⟨keyOf (Sum.elim δ 0), funext fun i => by
    have := i.2
    simp only [offset, lift, keyOf, Fin.val_castLE, this, if_true, ZMod.val_natCast]
    split_ifs with h
    · rw [Nat.mod_eq_of_lt h]; exact wire_num _ (.inl i)
    · rw [show 64 + i.val % 64 = i.val by omega]; exact wire_num _ (.inl i)⟩
theorem card_key : card Key = 2 ^ 136 := by simp [Key]
theorem mass_offset (δ) : mass (unif Key) {k | offset k = δ} = 1 / 2 ^ 128 := by
  obtain ⟨k, rfl⟩ := offset_onto δ
  have e : {k' | offset k' = offset k} ≃ Math.Bits 8 :=
    ⟨fun x => x.1.2.2, fun y => ⟨(k.1, k.2.1, y), (offset_iff _ _).2 rfl⟩, fun x => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj ((offset_iff _ _).1 x.2); exact Subtype.ext (Prod.ext h1.symm (Prod.ext h2.symm rfl)),
      fun _ => rfl⟩
  rw [mass_unif_eq, Nat.card_congr e, card_key]; simp; norm_num
theorem offsets : Offsets := ⟨fun _ s k => ⟨keyOf_witness s k, head_witness s k⟩, offset_iff, mass_offset⟩

section
variable {Z Z' P : Type} {V : Z → Type} {V' : Z' → Type} (X : Keys.Expand T V') (e : (z : Z') → Prog Z V (V' z))
  (he : ∀ z, NoDraw (e z)) (h₁ : ∀ d, NoDraw (X.x₁ d)) (h₂ : ∀ d, NoDraw (X.x₂ d))
include he in
theorem plain_run {α : Type} {p : X.Run (fun _ : PK × In => Block) α} (h : NoDraw p) : NoDraw (run (V := V) e p) :=
  Hop.noDraw_via h fun | .inl _ => fun _ => trivial | .inr z => Hop.noDraw_via (he z) fun _ => Hop.noDraw_call _
theorem honest {r : St In → Bits Wit → Prop} (Γ : Nizk.System r V P (Bits (Fin 128))) (good : Key → Prop)
    (hr : ∀ s k, good k → Valid s k → r s (witness s k)) (hs : ∀ w, Γ.secret w = w ∘ .inl) :
    (frame X In e he h₁ h₂).Honest Γ good := fun g => by
  refine ⟨fun y hy => ?_, fun s k hk ho hy _ => ⟨hr s k hk ⟨ho, hy⟩, (hs _).trans (head_witness s k)⟩⟩
  obtain ⟨s, -, hy⟩ := (mem_fixed_bind g).1 hy
  obtain ⟨k, -, hy⟩ := (mem_fixed_bind g).1 hy
  obtain rfl := (mem_fixed_val g (Hop.noDraw_map _ (plain_run X e he (plain_commit X _ h₁ h₂ s k)))).1 hy
  simp only [val_map, run, val_via]
  exact opens_commit X _ _ s k
end
theorem framed : Framed := fun In _ _ _ _ X e he h₁ h₂ G _ _ _ a =>
  have f := fun s w h => (((constraints In G.K).2.2.2 s a w).1 h).1
  ⟨fun s w h => ⟨_, f s w h⟩, fun s w h => ⟨_, f s w h.1⟩, fun _ _ _ _ =>
    ⟨honest X e he h₁ h₂ _ _ (fun _ _ _ h => holds_witness h) fun _ => rfl,
      honest X e he h₁ h₂ _ _ (fun s k hk h => ⟨holds_witness h, fun y hy _ => by
        obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
        exact fun z => hk ((head_witness s k).symm.trans z)⟩) fun _ => rfl⟩⟩

theorem forge_le (b : ℕ) (hb : 64 ≤ b) : (9 : ℝ) / (2 ^ b : ℕ) * ((2 ^ (b - 64) / 9 : ℕ) / 2 ^ 64) ≤ 1 / 2 ^ 128 := by
  have h9 : ((2 ^ (b - 64) / 9 : ℕ) : ℝ) ≤ 2 ^ (b - 64) / 9 := by exact_mod_cast Nat.cast_div_le
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [Nat.add_sub_cancel_left] at h9 ⊢
  calc _ ≤ (9 : ℝ) / (2 ^ (64 + m) : ℕ) * (2 ^ m / 9 / 2 ^ 64) := by gcongr
    _ = _ := by push_cast; rw [pow_add]; field_simp
theorem crate_facts : ∀ s ∈ [(9, 112, 136), (14, 117, 152), (7, 109, 136)], (s.1, s.2.1) ∈ Crt.sets ∧ s.1 ≤ 20 ∧
    (∀ i, Crt.depth s.1 s.2.1 i - 1 < 22) ∧ s.2.2 ≤ 256 ∧ 0 < 2 ^ (s.2.1 - 64) / 9 ∧ 2 ^ (s.2.1 - 64) / 9 ≤ 2 ^ 64 ∧ 64 ≤ s.2.1 := by
  decide +kernel
theorem even_facts (τ b : ℕ) (G : Gadget) (h : G = Crt.even τ b) (h₁ : (τ, b) ∈ Crt.sets) (h₂ : τ ≤ 20)
    (h₃ : ∀ i, Crt.depth τ b i - 1 < 22) :
    G.τ ≤ 20 ∧ (∀ i, G.n i < 22) ∧ (∀ i, G.lead i) ∧ G.Exact ∧ Nat.card G.K = 2 ^ 128 ∧ Nat.card G.Chal = 2 ^ b :=
  h ▸ ⟨h₂, h₃, fun _ => trivial, (Crt.exact_sets _ h₁).1, Nat.card_eq_fintype_card.trans Math.Gf.card, (Crt.exact_sets _ h₁).2.2.1⟩
theorem sets : Sets := fun In u ⟨s, hs, hG, hb, hc⟩ hw => by
  obtain ⟨a, b, c, d, e, f, g⟩ := crate_facts s hs
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := even_facts _ _ _ hG a b c
  rw [← hb] at e f g h6; rw [← hc] at d
  rw [Nat.card_eq_fintype_card] at h5 h6
  exact ⟨⟨h1, h2, h3, (by norm_num : 8 + 4 ≤ 128), d, hw.eno, hw.few, hw.sno, hw.lane,
    (by norm_num : 4 * (128 + 712 + 8 + 4 + 904) + 1280 ≤ 2 ^ 20)⟩, h4, h5, h6, e, f, h6 ▸ forge_le _ g⟩
theorem rounds : Rounds := fun G c b z n hK hC h0 hn hz => by
  have e1 : n ^ 3 / 6 / ((2 : ℝ) ^ 128) ^ 4 ≤ 1 / 2 ^ 128 := by
    calc _ ≤ ((2 : ℝ) ^ 128) ^ 3 / 6 / ((2 : ℝ) ^ 128) ^ 4 := by gcongr
      _ ≤ _ := by norm_num
  have e2 : max (2 : ℝ) (8 + 1) / 2 ^ b * (z.num / z.den) ≤ 1 / 2 ^ 128 := by
    rw [max_eq_right (by norm_num)]
    calc _ ≤ (8 + 1 : ℝ) / 2 ^ b * (2 ^ b / 2 ^ 128 / 9) := by gcongr
      _ = _ := by field_simp; norm_num
  have : roundErr (G.lean (Fin 128) (Fin 712) Empty (Bits (Fin c)) 8 4) z n 0 =
      max (max (n ^ 3 / 6 / (card G.K : ℝ) ^ 4) 0) (max (1 / card G.K : ℝ) (max 2 ((8 : ℕ) + 1 : ℝ) / card G.Chal * (z.num / z.den : ℝ))) := by
    unfold roundErr; push_cast; norm_num
  rw [this, hK, hC]; simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [max_eq_left e2, max_eq_right (max_le e1 (by positivity))]
end AsconVrf
end Vrf.Symmetric
