import ThreeXors.Background.Translation.CircuitsSchemesAndMachines
import ThreeXors.GeneralTheorem.ExplicitTree.JoiningTwoScales

/-! # Settings that grow with the security parameter

Theorem 29.11 holds uniformly in the setting, so the depth W and the ratio ω may grow (Section 29.2). Here they grow as
small powers of log t. The hypothesis at quasi-polynomial sizes then gives a polynomial-time scheme with
quasi-polynomial security. The paper does not state this form, which serves other papers. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
namespace Pke.GeneralProof
open Filter Pke.Keys Pke.IndependentFactors Unif Pke.WeakPrfs.Lin Pke.Schemes

/-- Taking d-th roots. Exponents such as b/d are expressed by inequalities between d-th powers. -/
theorem quasi_root {x y d : ℕ} (pos : 0 < d) (h : x ^ d ≤ y ^ d) : x ≤ y := (Nat.pow_le_pow_iff_left pos.ne').1 h

/-- If N ≤ X^(θ + η) and m ≥ X^θ with θ large, then m is so close to N that X^d N^b is below every higher power m^g. -/
theorem pow_log_le_pow_scale {X N m θ η d b g : ℕ} (pos : 0 < X) (hN : N ≤ X ^ (θ + η)) (hm : X ^ θ ≤ m) (lt : b < g)
    (hθ : d + η * b ≤ θ) : X ^ d * N ^ b ≤ m ^ g := by
  refine (Nat.mul_le_mul_left _ (pow_le_pow_mul hN b)).trans (le_trans ?_ (Nat.pow_le_pow_left hm g))
  rw [← pow_add, ← pow_mul]
  have := Nat.mul_le_mul_left θ (Nat.succ_le_of_lt lt)
  rw [Nat.mul_succ] at this
  exact Nat.pow_le_pow_right pos (by rw [add_mul]; omega)

/-- For security at a level L ≤ N^(b/d), where N = log t, the construction needs its hypothesis at a level of at most X
· max(N^(b/d), N). -/
theorem needed_level_pow_le {A c X N L T d b : ℕ} (pos : 0 < N) (hX : A * (c + 2) + 1 ≤ X) (hL : L ^ d ≤ N ^ b)
    (hT : T ≤ N) : (A * (L + c * N + T) + N) ^ d ≤ X ^ d * N ^ max b d := by
  have a : max L N ^ d ≤ N ^ max b d := by
    rcases le_total L N with h | h
    · rw [max_eq_right h]; exact Nat.pow_le_pow_right pos (le_max_right ..)
    · rw [max_eq_left h]; exact hL.trans (Nat.pow_le_pow_right pos (le_max_left ..))
  refine le_trans ?_ (Nat.mul_le_mul_left _ a)
  rw [← mul_pow]
  refine Nat.pow_le_pow_left (le_trans ?_ (Nat.mul_le_mul_right _ hX)) d
  have l := le_max_left L N
  have r := le_max_right L N
  have := Nat.mul_le_mul_left c r
  rw [add_mul, one_mul, mul_assoc, add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) r

/-- The index (W, j, m) for a security parameter with logarithm N. The depth W = 2^s is about N^(1/(θ + 8E)), the ratio
is ω = W⁴, and m is the largest scale with U² m ≤ N, so that tables have polynomial length. -/
def along (θ N : ℕ) : ℕ × ℕ × ℕ :=
  let s := N.log2 / (θ + 8 * Generic.E Sig.ka)
  (2 ^ s, 4 * s, N / U (4 * s) ^ 2)

/-- For large N, the number s is large, m ≥ W^θ and N ≤ W^(θ + 8E + 1). -/
theorem along_facts {θ N s₀ s : ℕ} (pos : 0 < θ) (hN : 2 ^ (s₀ * (θ + 8 * Generic.E Sig.ka)) ≤ N)
    (hs : s = N.log2 / (θ + 8 * Generic.E Sig.ka)) :
    s₀ ≤ s ∧ (2 ^ s) ^ θ ≤ N / U (4 * s) ^ 2 ∧
    (θ + 8 * Generic.E Sig.ka ≤ s → N ≤ (2 ^ s) ^ (θ + (8 * Generic.E Sig.ka + 1))) := by
  have ne : N ≠ 0 := ((Nat.two_pow_pos _).trans_le hN).ne'
  unfold U Generic.U
  generalize Generic.E Sig.ka = E at *
  have ρ : 0 < θ + 8 * E := by omega
  have lo := Nat.div_mul_le_self N.log2 (θ + 8 * E)
  have hi := Nat.lt_div_mul_add (a := N.log2) ρ
  rw [← hs] at lo hi
  refine ⟨hs ▸ (Nat.le_div_iff_mul_le ρ).2 ((Nat.le_log2 ne).2 hN), (Nat.le_div_iff_mul_le (by positivity)).2 ?_,
    fun big => ?_⟩
  · rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
    exact (Nat.le_log2 ne).1 (le_trans (le_of_eq (by ring)) lo)
  · rw [← pow_mul, ← add_assoc, Nat.mul_succ]
    exact Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right two_pos (by omega))

/-- For large s, the depth W = 2^s and the ratio ω = W⁴ form a setting. -/
theorem along_ok (c₀ : ℕ) : ∃ s₀, c₀ ≤ s₀ ∧ ∀ s ≥ s₀, Generic.Setting c₀ (2 ^ s) (4 * s) := by
  have ev : ∀ᶠ s : ℕ in atTop, c₀ ^ 2 * (4 * s + 2) + 16 * c₀ ^ 2 + 12 ≤ 2 ^ s := by growth
  obtain ⟨s₀, ev⟩ := eventually_atTop.1 ev
  refine ⟨s₀ + c₀ + 1, by omega, fun s hs => ?_⟩
  have ev := ev s (by omega)
  have a : 2 ^ s ≤ 2 ^ (4 * s) := Nat.pow_le_pow_right two_pos (by omega)
  refine ⟨by omega, by omega, by omega, ?_⟩
  rw [mul_comm 4 s, pow_mul]
  generalize 2 ^ s = X at *
  calc _ ≤ 4 * c₀ ^ 2 * (2 * X) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
    _ = 16 * c₀ ^ 2 * X ^ 2 := by ring
    _ ≤ X * X ^ 2 := Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := (pow_succ' ..).ge.trans (Nat.pow_le_pow_right (by omega) (by omega))

/-- The code of the index is computable in time polynomial in the security parameter. -/
theorem along_time (θ N₀ : ℕ) :
    PTime (Coded.enc : ℕ → Unif.Tree) fun t => (args (along θ (max t.log2 N₀)), 2 ^ top (along θ (max t.log2 N₀))) := by
  have ht : PTime (Coded.enc : ℕ → Unif.Tree) fun t => t := .self
  have hN : PTime (Coded.enc : ℕ → Unif.Tree) fun t => max t.log2 N₀ := ht.log2.maxNat (.const _)
  have bd : PBound (Coded.enc : ℕ → Unif.Tree) fun t => 2 ^ max t.log2 N₀ :=
    ((ht.pbound.two_pow_of_le_log 1 fun t => (one_mul _).ge).mul (.const (2 ^ N₀))).of_le fun t => by
      rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (max_le (by omega) (by omega))
  have hs := hN.log2.divNat (.const (θ + 8 * Generic.E Sig.ka))
  have hW := PTime.powNat (.const 2) hs (bd.two_pow_of_le fun t => (Nat.div_le_self ..).trans (Nat.log2_le_self _))
  have hU := ((hW.two_pow_mul 4).powConst (Generic.E Sig.ka)).powConst 2
  have hm := hN.divNat hU
  exact (hW.cons (((PTime.const 4).mulNat hs).cons (hm.cons .nil))).pair
    (.powNat (.const 2) (hU.mulNat hm) (bd.two_pow_of_le fun t => Nat.mul_div_le ..))

/-- The statement of `Generic.ForGrowingSettings`, with its hypotheses in the form that the proofs use. Choose θ so
large that the scale m is nearly log t. The hypotheses then give H at both scales, at the level that Theorem 29.11
needs. -/
theorem quasiI (Al : OneSchemeAlongIndices) {c₀ A : ℕ} (H : GeneralSchemes c₀ A) {a b g e d : ℕ} (ad : a < d)
    (dg : d < g) (de : d < e) (bg : b < g) (be : b < e) :
    ∃ S : ℕ → ThreeXors.Scheme, ThreeXors.PolyTime _ _ (fun t => (S t).key) ∧
    ThreeXors.PolyTime _ _ (fun t => (S t).enc) ∧ ThreeXors.PolyTime _ _ (fun t => (S t).dec) ∧
    ((∃ N, ∀ y ≥ N, ∀ L, L ^ d ≤ y ^ g → HintHardAt y L) →
      (∀ q, 0 < q → ∃ N, ∀ n ≥ N, ∀ L, L ^ d ≤ n ^ e →
        (∀ W j z, Generic.Setting c₀ W j → c₀ ≤ z → U j * z = n → n ≤ (2 ^ j) ^ q → n ^ a ≤ z ^ d →
          PadsI Sig.ka (2 ^ j) z (U j * z) (2 ^ (L - n)) (lv (L - n))) ∧
        ∃ w D, w ^ d ≤ n ^ a ∧ D ^ q ≤ n ∧ HasWeakPrf n w D L) →
      ∃ N, ∀ t ≥ N, ∀ L, L ^ d ≤ t.log2 ^ b → (S t).CCA (2 ^ L)) := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  -- Choose θ, and follow the indices `along θ (log t)`.
  obtain ⟨η, hη⟩ : ∃ η, η = 8 * Generic.E Sig.ka + 1 := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = d + η * max b d := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = θ + 8 * Generic.E Sig.ka := ⟨_, rfl⟩
  have θp : 0 < θ := by omega
  obtain ⟨s₀, cs, set⟩ := along_ok c₀
  have ok (N) (hN : 2 ^ (s₀ * ρ) ≤ N) : Ok c₀ (along θ N) :=
    have f := along_facts θp (hρ ▸ hN) rfl
    ⟨set _ f.1, ((cs.trans f.1).trans Nat.lt_two_pow_self.le).trans ((Nat.le_self_pow θp.ne' _).trans f.2.1)⟩
  obtain ⟨S, c, N, key, enc, dec, sec⟩ := Al {i // Ok c₀ i} _ _ _
    (fun t => ⟨along θ (max t.log2 (2 ^ (s₀ * ρ))), ok _ (le_max_right t.log2 _)⟩) H.2.1 (along_time θ (2 ^ (s₀ * ρ)))
  -- Fix a large security parameter t and a level L.
  refine ⟨S, key, enc, dec, fun ⟨N₁, hint⟩ rest => ?_⟩
  obtain ⟨N₂, rest⟩ := rest (θ + η) (by omega)
  have ev : ∀ᶠ s : ℕ in atTop, s * (θ + η) * b + (A * (c + 2) + 1) + N₁ + N₂ ≤ 2 ^ s := by growth
  obtain ⟨s₁, ev⟩ := eventually_atTop.1 ev
  refine ⟨N + 2 ^ 2 ^ ((s₀ + s₁ + ρ) * ρ), fun t ht L hL => ?_⟩
  have big : 2 ^ ((s₀ + s₁ + ρ) * ρ) ≤ t.log2 :=
    (Nat.le_log2 ((Nat.two_pow_pos _).trans_le ((Nat.le_add_left ..).trans ht)).ne').2 ((Nat.le_add_left ..).trans ht)
  have low := (pow (Nat.mul_le_mul_right ρ (show s₀ ≤ _ by omega))).trans big
  replace sec := sec t ((Nat.le_add_right ..).trans ht) L
  replace ok := ok _ low
  have Np := (Nat.two_pow_pos _).trans_le big
  -- Now M = log t, the depth is X = 2^s, and the scale m satisfies X^θ ≤ m ≤ M ≤ X^(θ + η).
  obtain ⟨s, hs⟩ : ∃ s, s = t.log2.log2 / (θ + 8 * Generic.E Sig.ka) := ⟨_, rfl⟩
  obtain ⟨f₁, f₂, f₃⟩ := along_facts (s₀ := s₀ + s₁ + ρ) θp (hρ ▸ big) hs
  replace f₃ := f₃ (by omega)
  replace ev := ev s (by omega)
  have tp := Nat.mul_div_le t.log2 (U (4 * s) ^ 2)
  simp only [max_eq_left low, Both, top, Ok, along, ← hs, ← hη] at sec ok f₃
  clear big low ht hs
  generalize t.log2 / U (4 * s) ^ 2 = m at *
  generalize t.log2 = M at *
  obtain ⟨y₁, y₂, -⟩ := larger_scale_bounds H.1 ok.1 ok.2
  have Xp := Nat.two_pow_pos s
  have Xm : 2 ^ s ≤ m := (Nat.le_self_pow θp.ne' _).trans f₂
  -- So the level Lv that the construction needs is below both levels that are assumed,
  have lev := needed_level_pow_le (A := A) (c := c) (X := 2 ^ s) Np (by omega) hL tp
  rw [sq, mul_assoc] at tp
  generalize A * (L + c * M + U (4 * s) ^ 2 * m) = Lv at *
  have l₁ := lev.trans (pow_log_le_pow_scale Xp f₃ f₂ (max_lt bg dg) hθ.ge)
  have l₂ := lev.trans (pow_log_le_pow_scale Xp f₃ f₂ (max_lt be de) hθ.ge)
  have l₃ := pow_log_le_pow_scale (d := 0) Xp f₃ f₂ ad
      (by have := Nat.mul_le_mul_left η (ad.le.trans (le_max_right b d)); omega)
  rw [pow_zero, one_mul] at l₃
  -- and the hypothesis holds at every scale z ≥ m that has at most M coordinates.
  have one (z) (lo : m ≤ z) (mid : z ≤ U (4 * s) * z) (hi : U (4 * s) * z ≤ M) : HypI Sig.ka (2 ^ s) (4 * s) z Lv := by
    have az := ((Nat.pow_le_pow_left hi a).trans l₃).trans (Nat.pow_le_pow_left lo d)
    have zy : z ≤ 2 ^ s * z := Nat.le_mul_of_pos_left _ Xp
    obtain ⟨pads, w, D, hw, hD, sh⟩ := rest (U (4 * s) * z) (by omega) (Lv + U (4 * s) * z)
      (((Nat.pow_le_pow_left (by omega) d).trans l₂).trans (Nat.pow_le_pow_left (by omega) e))
    replace pads := pads _ _ z ok.1 (ok.2.trans lo) rfl
      ((hi.trans f₃).trans (Nat.pow_le_pow_left (pow (by omega)) _)) az
    rw [Nat.add_sub_cancel] at pads
    refine ⟨pads, ((sh.mono (Nat.le_add_right ..)).wide ((quasi_root (by omega) (hw.trans az)).trans zy)).deep
        (quasi_root (by omega) (hD.trans (hi.trans f₃))), fun solved => ?_⟩
    rw [add_mul, one_mul] at solved
    exact hint _ (by omega) Lv
      (((Nat.pow_le_pow_left (by omega) d).trans l₁).trans (Nat.pow_le_pow_left (by omega) g)) solved
  -- Apply this to the scales m and U m. Finally L ≤ 2^m.
  refine sec ?_ ⟨one _ le_rfl (by omega) (by omega), one _ (by omega) y₂ tp⟩
  rw [← pow_mul] at f₃
  exact (Nat.le_self_pow (by omega) L).trans (hL.trans ((pow_le_pow_mul f₃ b).trans (pow (by omega))))

/-- Translate the hypotheses, and apply `quasiI`. -/
theorem encryption_for_growing_settings (Al : OneSchemeAlongIndices) (Pa : PadsIff) (Sh : ShallowWeakPrfTranslates)
    (c₀ A : ℕ) (H : GeneralSchemes c₀ A) : Generic.ForGrowingSettings Sig.ka c₀ := by
  intro a b g e d ad dg de bg be
  obtain ⟨S, key, enc, dec, sec⟩ := quasiI Al H ad dg de bg be
  refine ⟨S, key, enc, dec,
    fun ⟨N, hint⟩ rest => sec ⟨N, fun y hy L hL s => hint y hy L hL (ThreeXors.Bridge.hintSolved s)⟩ fun q hq => ?_⟩
  obtain ⟨N, rest⟩ := rest q hq
  refine ⟨N, fun n hn L hL => ⟨fun W j z s hz eq up low => ?_, ?_⟩⟩
  · have := H.1.2.1
    exact ((Pa _ _ _ _ _ _ (Nat.two_pow_pos _) (by omega)).1 ((rest n hn L hL).1 W j z s hz eq up low)).mono le_rfl
      (le_of_eq (by unfold Generic.inv lv; push_cast; rfl))
  · obtain ⟨w, D, hw, hD, sh⟩ := (rest n hn L hL).2
    exact ⟨w, D, hw, hD, Sh _ _ _ _ sh⟩

end Pke.GeneralProof
