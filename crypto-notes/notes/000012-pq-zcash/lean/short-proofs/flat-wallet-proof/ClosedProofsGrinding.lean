import LayeredFrontLabels

/-! Wrap (data `WrapData`) and Compress (table compressTab), closed: raw pin coins, queries, grinding, state restoration.  t' is the tree with any
coin readers Wid (refusals, forced bits; Wid.refl, rd_sub, rd_bal). -/
open Polynomial Finset Module
namespace SampledLists.BuiltInstances
open Pt MaskedFront Fold PinProtocolCounts
variable {F K G Wr Tm I X U ι J Ω : Type} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra Z2 K]
  [Fintype G] [DecidableEq G] [Fintype Wr] [DecidableEq Wr] [Fintype Tm] [DecidableEq Tm] [Fintype I] [Fintype U]
  [DecidableEq U] [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] [Fintype Ω] {l N d0 : ℕ}
lemma lab_front {S} (C : Circ K G Wr Tm I l N) (hd : max C.g (l + C.f + 1) = d0)
    (h : ∀ ε ∈ [(1 : ℚ), 2, 3, d0], ε / Fintype.card K ∈ S) : LabS S (front C.p C.top C.lay (N + 1)) :=
  .round (h _ (by simp [← hd, Circ.top])) fun _ _ => lab_runsF (fun i ε e => h ε (by
    simp only [Circ.lay] at e; split_ifs at e <;> simp at e ⊢ <;> tauto)) _ _

section Wrap
variable [Algebra Z2 F] [Algebra F K] [IsScalarTower Z2 F K] {r lr m : ℕ}
variable (F K G Wr Tm I X U) in
/-- data of Wrap: k = 16 (m+1), r rows, n points pt 0..n-1 -/
structure WrapData (l N r lr m n d0 : ℕ) where
  hF : finrank Z2 F = 32
  hK : finrank F K = 4
  e : Basis U Z2 F
  ka : Basis (Fin 4) F K
  hr : r ≤ 2 ^ lr
  C : X → Circ K G Wr Tm I l N
  hd : ∀ st, max (C st).g (l + (C st).f + 1) = d0
  cell : Cube l → G → Option (Fin r × Fin (2 ^ 4) × Fin (m + 1) × U)
  τ : K →+ Z2
  hτ : (Zk τ).Nonempty
  pt : ℕ → F
  hpt : Set.InjOn pt {c | c < n}
variable {n : ℕ} (A : WrapData F K G Wr Tm I X U l N r lr m n d0)
variable (ι) in
open Classical in
/-- q fields of h bits; a field ≥ n asks for ALL abscissas, which no n < |F| points meet -/
noncomputable def WrapData.tree (ξ a : Ω → J → K) (η a0 s0 q h : ℕ) (εp εg : ℚ) : Pt Prop :=
  let D := kd A.hF A.e A.hr A.C A.cell ξ (fun ω j i => a ω j ^ (i.1 / 4) * A.ka ⟨i.1 % 4, by omega⟩) (Zk A.τ)
    (Fin.elim0 : Fin 0 → _) fun Q : Fin q → Fin (2 ^ h) =>
      if ∀ s, (Q s).1 < n then univ.image fun s => A.pt (Q s) else univ
  D.form.xtree ι η (16 * (m + 1) - 1) a0 εp (((m + s0 : ℕ) : ℚ) / (2 ^ 127 : ℕ)) εg
    ((((a0 - 1 : ℕ) : ℚ) / (2 ^ h : ℕ)) ^ q) fun st acc π => acc → ∃ x,
      π = (1, fun i => asmX D.P0.T D.P0.Xc (D.comp x i)) ∧ (∀ i, (π.2 i).natDegree ≤ 16 * (m + 1) - 1) ∧
      (A.C st).Rel (rowb A.C A.cell st (D.bits x))
/-- (label, ground bits) -/
def wrapTab (m s0 a0 q h d0 g1 g2 gq gz : ℕ) (εp εg : ℚ) : List (ℚ × ℕ) :=
  [(εp, g1), (εg, g2), ((((a0 - 1 : ℕ) : ℚ) / (2 ^ h : ℕ)) ^ q, gq), (((m + s0 : ℕ) : ℚ) / (2 ^ 127 : ℕ), gz), (0, 0),
   (1 / (2 ^ 128 : ℕ), 4), (2 / (2 ^ 128 : ℕ), 5), (3 / (2 ^ 128 : ℕ), 6), (d0 / (2 ^ 128 : ℕ), 9)]

theorem WrapData.top {ξ a : Ω → J → K} {η a0 s0 q h g1 g2 gq gz : ℕ} {εp εg : ℚ} (ha : a0 ≤ 2 ^ 32) (hd : d0 ≤ 32)
    (hpin : ∀ (x : ι → F) v, SampledLists.PinOK (Fin η → F) ξ (fun ω j (i : Fin r) => a ω j ^ (i.1 / 4) *
      A.ka ⟨i.1 % 4, by omega⟩) x v (16 * (m + 1) - 1) a0 4 s0 εp εg)
    (ht : ∀ z ∈ wrapTab m s0 a0 q h 32 g1 g2 gq gz εp εg, 0 ≤ z.1 ∧ z.1 / 2 ^ z.2 ≤ 1 / 2 ^ 132)
    {g : ℚ → ℕ} (hg : ∀ z ∈ wrapTab m s0 a0 q h d0 g1 g2 gq gz εp εg, z.2 ≤ g z.1) (Nn : Type) {t' t v}
    (w : Wid True (A.tree ι ξ a η a0 s0 q h εp εg) t') (hv : SRVal id [grindL Nn True g t'] t v) :
    v ≤ t * (1 / 2 ^ 132) := by
  classical
  have := w.ok (P := id) trivial (S := (wrapTab m s0 a0 q h d0 g1 g2 gq gz εp εg).map (·.1)) ⟨?_, ?_⟩
  · refine sr_sound (by positivity) hv fun _ e => List.mem_singleton.1 e ▸
      ⟨this.1.grindL Nn trivial g, this.2.grindL Nn _ (List.forall_mem_map.2 fun z e => ?_)⟩
    have k : 0 ≤ z.1 ∧ z.1 / 2 ^ z.2 ≤ 1 / 2 ^ 132 := by
      revert z
      simp only [wrapTab, List.forall_mem_cons] at ht ⊢
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := ht
      exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, ⟨by positivity, le_trans (by gcongr) a9.2⟩, a10⟩
    exact le_trans (div_le_div_of_nonneg_left k.1 (by positivity) (pow_le_pow_right₀ one_le_two (hg z e))) k.2
  · refine layered_front_inst A.hF A.e A.hr A.C A.cell ξ _ _ _ A.hK A.τ A.hτ (by omega) hpin (fun T hT => ?_) (by positivity)
    refine (UniformProbability.Pr_mono fun Q e => ?_).trans ((query_fields (S := Fin q) (fun c : Fin (2 ^ h) => c.1 < n)
      (fun c => A.pt c) (fun a x b y z => Fin.ext (A.hpt x y z)) T hT).trans (by simp))
    split_ifs at e with c
    · exact fun s => ⟨c s, e (mem_image_of_mem _ (mem_univ s))⟩
    · have := card_le_card e
      rw [card_univ, cardF A.hF] at this; omega
  · rw [wrapTab, ← cardK A.hF A.hK]
    exact .round (by simp) fun _ _ => .round (by simp) fun _ _ => LabS.bind (LabS.bind
      ((lab_front _ (A.hd _) (by simp)).bind fun _ => .ret) fun _ => (lab_iter (ε := 1 / _) (by simp) _ _ _).bind fun _ =>
        (lab_iter (ε := 2 / _) (by simp) _ _ _).bind fun _ => (lab_iter (ε := 2 / _) (by simp) _ _ _).bind fun _ => .ret)
      fun _ => .round (by simp) fun _ _ => .round (by simp) fun _ _ => .round (by simp) fun _ _ => .ret

variable {η a0 s0 w l0 l1 p : ℕ} (hr : r ≤ 4 * w) (hι : Fintype.card ι = n) (bs : F ≃+ (Fin 32 → Z2)) {u1 : K}
  (hu : Algebra.trace F K u1 = 1)
include hr hι hu
theorem WrapData.pin_cls {b} (H : RawCoins n (16 * (m + 1)) a0 32 2 η w l0 l1 4 s0 p b) (x : ι → F) (v) :
    SampledLists.PinOK (Fin η → F) (fun (ω : Fin p → K × K) j => (ω j).1 - (low bs (wj p b (j + 1))
      (Algebra.trace F K (ω j).1) - omj bs (j + 1)) • u1) (fun ω j (i : Fin r) => (ω j).2 ^ (i.1 / 4) *
      A.ka ⟨i.1 % 4, by omega⟩) x v (16 * (m + 1) - 1) a0 4 s0 (1 / 2 ^ l0) (1 / 2 ^ l1) :=
  have := ch2 F
  H F ι _ K bs u1 _ _ A.hK hu hι (fun i => by omega) (pack_ind A.ka) x v
/-- iid pins with one trace bit set -/
theorem WrapData.pin_iid (H : CertI n (16 * (m + 1)) a0 32 4 η w l0 l1 4 s0 p (2 ^ 127)) (x : ι → F) (v) :
    SampledLists.PinOK (Fin η → F) (fun (ω : Fin p → K × K) j => (ω j).1 - (low bs 1
      (Algebra.trace F K (ω j).1) - omj bs 1) • u1) (fun ω j (i : Fin r) => (ω j).2 ^ (i.1 / 4) *
      A.ka ⟨i.1 % 4, by omega⟩) x v (16 * (m + 1) - 1) a0 4 s0 (1 / 2 ^ l0) (1 / 2 ^ l1) := by
  have := ch2 F
  have : Module.Finite F K := Module.Finite.of_finite
  obtain ⟨-, a2, -, a4⟩ := classes_ok (p := 1) (b := 1) (c := 2) bs (by norm_num) (by norm_num) A.hK
  have w1 : wj 1 1 (((0 : Fin 1) : ℕ) + 1) = 1 := rfl
  have a5 := (sep_places (D := 2 ^ 2) A.hK (by norm_num) _ (fun j => by rw [a4]; positivity) a2).1 0
  have a4 := a4 0
  simp only [w1] at a4 a5
  have B := Bal.pi fun _ : Fin p => (pinMap_bal _ (low_low bs 1) hu
    (low_om bs (j := ((0 : Fin 1) : ℕ) + 1) (by norm_num))).prod (α := K)
  have H := H F ι (Fin r) K (fun i => i.1 / 4) (fun i => A.ka ⟨i.1 % 4, by omega⟩) _ (cardF A.hF) A.hK hι
    (fun i => by omega) (pack_ind A.ka) a5 (by rw [a4]; norm_num) x v
  have := H.bal B
  exact this
end Wrap

section Compress
variable {Kp K0 R W : Type} [Field Kp] [Fintype Kp] [Algebra F Kp] [Algebra Z2 Kp] [Fintype R] [DecidableEq R]
  [Field K0] [Algebra F K0] [Fintype K0] [AddCommGroup W] [Module K W] {b D : ℕ} (S : TS F Kp J U b D)
/-- (label, threshold out of 2^64); z = number of ζ of degree D -/
def compressTab (n a q kap dz z d0 tp tg tq : ℕ) (εp εg : ℚ) : List (ℚ × ℕ) :=
  [(εp, tp), (εg, tg), (((a - 1).choose q : ℚ) / n.choose q, tq), (0, 2 ^ 64), (1 / (2 ^ kap : ℕ), 15 * 2 ^ (kap - 72)),
   (1 / (2 ^ 128 : ℕ), 15 * 2 ^ 56), (2 / (2 ^ 128 : ℕ), 15 * 2 ^ 56 / 2), (3 / (2 ^ 128 : ℕ), 15 * 2 ^ 56 / 3),
   (d0 / (2 ^ 128 : ℕ), 15 * 2 ^ 56 / 32), (dz / z, 15 * 2 ^ (kap - 72) / dz)]

theorem compress_top {fr : X → Pt (St K W Wr Tm l)} {cst emb} {ξ : Ω → Unit → K0} {φ : Ω → Unit → R → K0} {Rel}
    {L η a q s0 tp tg tq : ℕ} {εp εg : ℚ} (Dom : Finset F) (hF : Fintype.card F = 2 ^ L)
    (hK : Fintype.card K = 2 ^ 128) (hd : d0 ≤ 32) (hz : 0 < xiB (2 ^ L) D)
    (H : Holds id (S.tree ι fr cst emb (fun Q : powersetCard q Dom => Q.1) ξ φ Rel η a s0 εp εg
      (((a - 1).choose q : ℚ) / Dom.card.choose q)))
    (hl : ∀ S, (∀ ε ∈ [(1 : ℚ), 2, 3, d0], ε / Fintype.card K ∈ S) → ∀ st, LabS S (fr st))
    (ht : ∀ z ∈ compressTab Dom.card a q (L * D) (2 * (D * Fintype.card J - 1) + s0) (xiB (2 ^ L) D) 32 tp tg tq εp εg,
      0 ≤ z.1 ∧ z.1 * z.2 / 2 ^ 64 ≤ 1 / 2 ^ 132) {thr : ℚ → ℕ}
    (hg : ∀ z ∈ compressTab Dom.card a q (L * D) (2 * (D * Fintype.card J - 1) + s0) (Xi F Kp D).card d0 tp tg tq εp εg,
      thr z.1 ≤ z.2) (Nn : Type) {t' t v}
    (w : Wid True (S.tree ι fr cst emb (fun Q : powersetCard q Dom => Q.1) ξ φ Rel η a s0 εp εg
      (((a - 1).choose q : ℚ) / Dom.card.choose q)) t') (hv : SRVal id [grindT Nn True thr t'] t v) :
    v ≤ t * (1 / 2 ^ 132) := by
  have : Module.Finite F Kp := Module.Finite.of_finite
  have cp : 2 ^ (L * D) = Fintype.card Kp := by rw [Module.card_eq_pow_finrank (K := F), S.hK, hF, pow_mul]
  have c := xi_card S.hK
  rw [hF] at c
  refine sr_grindT Nn (P := id) trivial (by positivity) (List.forall_mem_map.2 fun z e => ?_) (w.ok trivial
    (S := (compressTab Dom.card a q (L * D) (2 * (D * Fintype.card J - 1) + s0) (Xi F Kp D).card d0 tp tg tq εp εg).map
      (·.1)) ⟨H, S.lab _ _ _ _ (hl _ (by rw [compressTab, ← hK]; simp)) (by rw [compressTab, cp]; simp)⟩) hv
  have k : 0 ≤ z.1 ∧ z.1 * z.2 / 2 ^ 64 ≤ 1 / 2 ^ 132 := by
    revert z
    simp only [compressTab, List.forall_mem_cons] at ht ⊢
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := ht
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, ⟨by positivity, le_trans (by gcongr) a9.2⟩,
      ⟨by positivity, le_trans (by gcongr) a10.2⟩, a11⟩
  exact le_trans (by have := k.1; have := hg z e; gcongr) k.2
/-- a shape TS exists (T = X^b, monomials) -/
theorem TS.ex {n : ℕ} (hb : 1 ≤ b) (hD : 2 ≤ D) (hK : finrank F Kp = D) (h7 : finrank Z2 Kp ≤ 2 ^ 7)
    (hn : D * n < xiB (Fintype.card F) D) : Nonempty (TS F Kp (Fin n) (Fin (finrank Z2 Kp)) b D) := by
  have : Module.Finite Z2 Kp := Module.Finite.of_finite
  have c := hn.trans_le (xi_card hK)
  obtain ⟨a, ha⟩ := card_pos.1 (Nat.zero_lt_of_lt c)
  obtain ⟨z, -, h⟩ := dummy hK (fun _ h => (mem_filter.1 h).2) c 0 (fun _ => a) fun _ => ha
  obtain ⟨h1, h2⟩ := sep_places hK hD (fun j => {z j}) (by simp) fun ξ e => by
    rwa [show ξ = z from funext fun j => mem_singleton.1 (e j)]
  exact ⟨⟨finBasis _ _, h7, hK, Polynomial.X ^ b, ⟨monic_X_pow _, natDegree_X_pow _, hb⟩,
    fun c => Polynomial.X ^ (c : ℕ), fun _ => degree_X_pow _, z, fun j => h1 j _ (by simp),
    fun i j e => by_contra fun n => h2 i j n _ (by simp) _ (by simp) e⟩⟩
end Compress
end SampledLists.BuiltInstances
#print axioms SampledLists.BuiltInstances.WrapData.top
#print axioms SampledLists.BuiltInstances.WrapData.pin_iid
#print axioms SampledLists.BuiltInstances.compress_top
#print axioms SampledLists.BuiltInstances.TS.ex
