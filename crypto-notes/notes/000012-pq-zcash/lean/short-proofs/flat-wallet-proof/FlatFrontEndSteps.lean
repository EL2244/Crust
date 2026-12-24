import FlatWalletFrontEnd

/-! The flat proof's front end: the coin steps and the whole theorem. -/
open Finset Polynomial
namespace SampledLists.FlatSoundness
open Pt Module MaskedFront
open UniformProbability (Pr Pr_mono Pr_false)
variable {K W Row Z Pp : Type} [Field K] [Fintype K] [AddCommGroup W] [Module K W]
  [Fintype Row] [DecidableEq Row] [Fintype Z] [DecidableEq Z] [Fintype Pp] [DecidableEq Pp] {l hc : ℕ}
local notation "q" => (Fintype.card K : ℚ)

/-- the global vector: values e(cell), pads, one -/
abbrev Hd (K Row Pp : Type) (hc : ℕ) := (Cube hc × Row → K) × (Pp → K) × K

/-- the public data of the front end (a function of circuit and statement) -/
structure Fr (K W Row Z Pp : Type) [Field K] [AddCommGroup W] [Module K W] (l hc : ℕ) where
  (f g ns dq dS N hu : ℕ)
  /-- where the coins r, kap, c', zz stand among ns steps of g coins -/
  nm : Nm l f → Fin ns × Fin g
  (ε0 ε1 : ℚ)
  m : K[X]
  /-- Jn h = Σ_i X^i (bit position 64 h + i) (0 for h ≥ 62), Jg j = sum of the positions of glue row j -/
  (Jn Jg : Cube f → Dual K W)
  pQ : Fin dq → Pp
  Ls : K → ℕ → Lay K W (Hd K Row Pp hc) l
  emb : (Cube hu → Z → K) →ₗ[K] W
  u0 : Cube hu
  th : Z → K
  kap : Cube l → Cube hu → Z → K
  rf : Cube l → Cube hu → Cube hc × Row → K
  pa : Fin hu → Pp × Pp
  pb : Fin hc → Pp × Pp

/-- output: claimed value, weights on bits and pads -/
structure Out (K Row Z Pp : Type) (hc : ℕ) where
  v : K
  Wt : Cube hc × Row → Z → K
  pw : Pp → K
  ok : Prop

variable (P : Fr K W Row Z Pp l hc)
noncomputable def padw {h : ℕ} (p : Fin h → Pp × Pp) (x : Fin h → K) : Pp → K :=
  ∑ b, (Pi.single (p b).1 (x b)⁻¹ + Pi.single (p b).2 (x b))
def padF (p : Pp) : Dual K (Hd K Row Pp hc) := .proj p ∘ₗ .fst _ _ _ ∘ₗ .snd _ _ _

noncomputable def Fr.init (c : Nm l P.f → K) (Q : Fin P.dq → K) (η : K) : St K W (Hd K Row Pp hc) l where
  v := P.m.eval η * ∑ j : Fin P.dq, η ^ (j : ℕ) * Q j
  τ b := c (.inl (.inl b))
  U := tfold tw (fun j => c (.inl (.inr j))) (c (.inr true) • P.Jn + c (.inr false) • P.Jg)
  Γ := ∑ j : Fin P.dq, (P.m.eval η * η ^ (j : ℕ)) • padF (P.pQ j)
  ok := True

noncomputable def Fr.ee (s : St K W (Hd K Row Pp hc) l) (x : Fin P.hu → K) : Z → K :=
  tfold twi x fun u => if u = P.u0 then P.th else fun z => s.U (P.emb (Pi.single u (Pi.single z 1)))
noncomputable def Fr.B2 (s : St K W (Hd K Row Pp hc) l) (x : Fin P.hu → K) (col : Cube hc) (row : Row) : K :=
  ten tw x P.u0 * s.Γ (Pi.single (col, row) 1, 0, 0) + ∑ I, ∑ u, ten eqw s.τ I * ten tw x u * P.rf I u (col, row)
noncomputable def Fr.step3 (s : St K W (Hd K Row Pp hc) l) : Pt (Out K Row Z Pp hc) :=
  (Hr K P.hu (s.v - s.Γ (0, 0, 1))).bind fun o =>
  (Hr K hc (o.2 - ∑ I, ∑ u, ten eqw s.τ I * ten tw o.1 u * (P.kap I u ⬝ᵥ P.ee s o.1))).bind fun o' =>
  ret { v := o'.2
        Wt := fun c z => P.ee s o.1 z * tfold twi o'.1 (P.B2 s o.1) c.2 * ten tw o'.1 c.1
        pw := (fun p => s.Γ (0, Pi.single p 1, 0)) + padw P.pa o.1 + padw P.pb o'.1
        ok := s.ok ∧ (∀ b, o.1 b ≠ 0) ∧ ∀ b, o'.1 b ≠ 0 }

/-- the front end run -/
noncomputable def Fr.run : Pt (Out K Row Z Pp hc) :=
  (draws K P.ε0 P.g P.ns).bind fun c => round P.ε1 (Fin P.dq → K) K inferInstance fun Q η =>
    (runs (P.Ls η) P.N (P.init (fun i => c (P.nm i).1 (P.nm i).2) Q η)).bind P.step3

variable (bit : Cube hc × Row → Z → K) (pad : Pp → K) (del : K)
def Fr.om : Hd K Row Pp hc := (fun c => bit c ⬝ᵥ P.th, pad, 1)
/-- W(I,u) = kap(I,u) + XOR of cells -/
def Fr.wd (I : Cube l) (u : Cube P.hu) : Z → K := P.kap I u + ∑ c, P.rf I u c • bit c
def Out.tv (o : Out K Row Z Pp hc) : K := ∑ c, ∑ z, o.Wt c z * bit c z + ∑ p, o.pw p * pad p + del

lemma lin_pi {A : Type} [Fintype A] [DecidableEq A] (G : (A → K) →ₗ[K] K) (y : A → K) :
    G y = ∑ a, y a * G (Pi.single a 1) := by
  conv_lhs => rw [← univ_sum_single y, map_sum]
  exact sum_congr rfl fun a _ => by rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
lemma padw_dot {h : ℕ} (p : Fin h → Pp × Pp) (x : Fin h → K) :
    padw p x ⬝ᵥ pad = ∑ b, ((x b)⁻¹ * pad (p b).1 + x b * pad (p b).2) := by
  simp [padw, sum_dotProduct]

theorem step3 (k0 : ∀ I, P.kap I P.u0 = 0) (r0 : ∀ I, P.rf I P.u0 = 0) (s : St K W (Hd K Row Pp hc) l) :
    ((s.ok → s.v ≠ TV (P.om bit pad) del (fun I => P.emb (P.wd bit I)) s) →
      Holds (fun o => o.ok → o.v ≠ o.tv bit pad del) (P.step3 s)) ∧
    ((s.ok → s.v = TV (P.om bit pad) del (fun I => P.emb (P.wd bit I)) s) →
      Wins (fun o => o.ok → o.v = o.tv bit pad del) (P.step3 s)) := by
  let G : Cube hc × Row → K := fun c => s.Γ (Pi.single c 1, 0, 0)
  let pw : Pp → K := fun p => s.Γ (0, Pi.single p 1, 0)
  let A : Cube P.hu → Z → K := fun u => (if u = P.u0 then ∑ c, G c • bit c else 0) +
    ∑ I, ten eqw s.τ I • P.wd bit I u
  have ra := H_rounds (dotProductBilin K K) (le_refl (2 / q)) A (fun u => if u = P.u0 then P.th else
    fun z => s.U (P.emb (Pi.single u (Pi.single z 1)))) (pw ⬝ᵥ pad + del) fun b => (pad (P.pa b).1, pad (P.pa b).2)
  have rb := fun x => H_rounds (dotProductBilin K K) (le_refl (2 / q))
    (fun col row => bit (col, row) ⬝ᵥ P.ee s x) (P.B2 s x) (pw ⬝ᵥ pad + del + padw P.pa x ⬝ᵥ pad)
    fun b => (pad (P.pb b).1, pad (P.pb b).2)
  simp only [dotProductBilin_apply_apply, ← padw_dot] at ra rb
  have w0 : ∀ I, P.wd bit I P.u0 = 0 := fun I => by simp [Fr.wd, k0, r0]
  rw [show ∑ u, A u ⬝ᵥ _ + _ = TV (P.om bit pad) del (fun I => P.emb (P.wd bit I)) s - s.Γ (0, 0, 1) by
    have e1 : s.Γ (P.om bit pad) = ∑ c, G c * (bit c ⬝ᵥ P.th) + pw ⬝ᵥ pad + s.Γ (0, 0, 1) := by
      rw [show P.om bit pad = (fun c => bit c ⬝ᵥ P.th, 0, 0) + (0, pad, 0) + (0, 0, 1) by simp [Fr.om],
        map_add, map_add]
      congr 2
      · exact (lin_pi (s.Γ ∘ₗ .inl _ _ _) _).trans (sum_congr rfl fun _ _ => mul_comm _ _)
      · exact (lin_pi (s.Γ ∘ₗ .inr _ _ _ ∘ₗ .inl _ _ _) _).trans (sum_congr rfl fun _ _ => mul_comm _ _)
    have e2 : ∀ I, s.U (P.emb (P.wd bit I)) = ∑ u, P.wd bit I u ⬝ᵥ (if u = P.u0 then P.th else
        fun z => s.U (P.emb (Pi.single u (Pi.single z 1)))) := fun I => by
      conv_lhs => rw [← univ_sum_single (P.wd bit I), map_sum, map_sum]
      refine sum_congr rfl fun u _ => ?_
      split_ifs with c
      · simp [c, w0]
      · exact lin_pi (s.U ∘ₗ P.emb ∘ₗ .single K (fun _ => Z → K) u) _
    have e3 : ∀ (u) (a b : Z → K), (if u = P.u0 then a else 0) ⬝ᵥ (if u = P.u0 then P.th else b) =
        if u = P.u0 then a ⬝ᵥ P.th else 0 := fun u a b => by split_ifs <;> simp
    simp only [TV, e1, e2, A, add_dotProduct, e3, sum_add_distrib, sum_ite_eq', mem_univ, ite_true,
      sum_dotProduct, smul_dotProduct, smul_eq_mul, mul_sum]
    rw [sum_comm]
    ring] at ra
  have mid : ∀ x, tfold tw x A ⬝ᵥ P.ee s x - ∑ I, ∑ u, ten eqw s.τ I * ten tw x u * (P.kap I u ⬝ᵥ P.ee s x) =
      ∑ col, (fun row => bit (col, row) ⬝ᵥ P.ee s x) ⬝ᵥ P.B2 s x col := fun x => by
    generalize P.ee s x = ee
    have : ∑ col, (fun row => bit (col, row) ⬝ᵥ ee) ⬝ᵥ P.B2 s x col = ∑ c, bit c ⬝ᵥ ee *
      (ten tw x P.u0 * G c + ∑ I, ∑ u, ten eqw s.τ I * ten tw x u * P.rf I u c) :=
      by rw [Fintype.sum_prod_type]; rfl
    rw [this, sub_eq_iff_eq_add]
    show (∑ u, ten tw x u • A u) ⬝ᵥ ee = _
    simp only [A, Fr.wd, smul_add, sum_add_distrib, smul_ite, smul_zero, sum_ite_eq', mem_univ, ite_true,
      add_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul, mul_add, mul_sum, add_assoc]
    congr 1
    · exact sum_congr rfl fun _ _ => by ring
    rw [add_comm]
    congr 1
    · rw [sum_comm]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun _ _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    · rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have post : ∀ x x' v ok, Out.tv bit pad del ⟨v, fun c z => P.ee s x z * tfold twi x' (P.B2 s x) c.2 *
      ten tw x' c.1, pw + padw P.pa x + padw P.pb x', ok⟩ =
      tfold tw x' (fun col row => bit (col, row) ⬝ᵥ P.ee s x) ⬝ᵥ tfold twi x' (P.B2 s x) +
        (pw ⬝ᵥ pad + del + padw P.pa x ⬝ᵥ pad + padw P.pb x' ⬝ᵥ pad) := fun x x' v ok => by
    generalize tfold twi x' (P.B2 s x) = A'
    show _ + (pw + _ + _) ⬝ᵥ pad + _ = _
    rw [add_assoc, add_dotProduct, add_dotProduct]
    congr 1
    · rw [tfold, sum_dotProduct, Fintype.sum_prod_type]
      refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, mul_sum, sum_mul, ten]
      exact sum_congr rfl fun _ _ => by ring
    · ring
  constructor <;> intro h <;> by_cases k : s.ok
  · refine (ra.sound _ fun e => h k (sub_left_injective e)).bind fun o a => ?_
    by_cases k' : ∀ b, o.1 b ≠ 0
    · refine ((rb o.1).sound _ fun e => a k' ?_).bind fun o' b => .ret fun z e => b z.2.2 (e.trans (post ..))
      show _ = _ ⬝ᵥ P.ee s o.1 + _
      linear_combination e - mid o.1
    · exact (iter_triv (by positivity) _ _ _).bind fun _ _ => .ret fun z => absurd z.2.1 k'
  · exact (iter_triv (by positivity) _ _ _).bind fun _ _ => (iter_triv (by positivity) _ _ _).bind
      fun _ _ => .ret fun z => absurd z.1 k
  · unfold Fr.step3
    rw [h k]
    refine ra.compl.bind fun o a => ?_
    by_cases k' : ∀ b, o.1 b ≠ 0
    · have a : o.2 = _ ⬝ᵥ P.ee s o.1 + _ := a k'
      rw [a, add_sub_right_comm, mid]
      exact (rb o.1).compl.bind fun o' b => .ret fun z => (b z.2.2).trans (post ..).symm
    · exact (iter_triv' _ _ _).bind fun _ _ => .ret fun z => absurd z.2.1 k'
  · exact (iter_triv' _ _ _).bind fun _ _ => (iter_triv' _ _ _).bind fun _ _ => .ret fun z => absurd z.1 k

/-- conditions on the public data -/
structure Fr.OK : Prop where
  nm : Function.Injective P.nm
  e0 : P.g / q ≤ P.ε0
  e1 : P.dS / q ≤ P.ε1
  et : ∀ η, ∀ i < P.N, ((P.Ls η i).f + 1) / q ≤ (P.Ls η i).εt
  mon : P.m.Monic
  pos : 0 < P.m.natDegree
  deg : P.m.natDegree + P.dq = P.dS + 1
  k0 : ∀ I, P.kap I P.u0 = 0
  r0 : ∀ I, P.rf I P.u0 = 0

/-- The hidden wires x η i (layer i; only glue entries depend on η), E = T_3 packed by X^i,
Gl = the glue rows as unreduced polynomials in Y. -/
structure Fr.Wires (x : K → ℕ → Cube l → W) (E : Cube l → Cube P.f → K) (Gl : Cube l → Cube P.f → K[X]) :
    Prop where
  gate : ∀ η, ∀ i < P.N, (P.Ls η i).Gate (P.om bit pad) (x η (i + 1)) (x η i)
  bot : ∀ η, x η 0 = fun I => P.emb (P.wd bit I)
  hE : ∀ η I h, P.Jn h (x η P.N I) = E I h
  hG : ∀ η I j, P.Jg j (x η P.N I) = (Gl I j).eval η
  dG : ∀ I j, (Gl I j).natDegree ≤ P.dS

variable {P bit pad}
/-- **Flat front end.**  Chk = all check rows and public forms hold (free of η). -/
theorem front_steps_sound (O : P.OK) {x E Gl} (H : P.Wires bit pad x E Gl) {Chk : Prop}
    (hC : ∀ η, Chk ↔ ∀ i < P.N, (P.Ls η i).Good (P.om bit pad) (x η i)) :
    Holds (fun o => ¬ ((E = 0 ∧ ∀ I j, P.m ∣ Gl I j) ∧ Chk) → o.ok → o.v ≠ o.tv bit pad del) P.run ∧
    ((E = 0 ∧ ∀ I j, P.m ∣ Gl I j) ∧ Chk → del = 0 → Wins (fun o => o.ok → o.v = o.tv bit pad del) P.run) := by
  have e0 : 0 ≤ P.ε0 := le_trans (by positivity) O.e0
  have e1 : 0 ≤ P.ε1 := le_trans (by positivity) O.e1
  have L := fun η s => layers (del := del) P.N s fun i h => ⟨H.gate η i h, O.et η i h⟩
  simp only [H.bot, ← hC] at L
  have S3 := step3 P bit pad del O.k0 O.r0
  let S : (Nm l P.f → K) → K[X] := phi (fun I h => C (E I h)) Gl (C del)
  have dS : ∀ c, (S c).natDegree ≤ P.dS := fun c => by
    simp only [S, phi, tfold, natDegree_add_C, Finset.sum_apply, Pi.smul_apply, Pi.add_apply]
    iterate 2 refine natDegree_sum_le_of_forall_le _ _ fun _ _ => (natDegree_smul_le _ _).trans ?_
    exact (natDegree_add_le _ _).trans (max_le ((natDegree_smul_le _ _).trans (by simp))
      ((natDegree_smul_le _ _).trans (H.dG _ _)))
  let pl : (Fin P.dq → K) → K[X] := fun Q => ∑ j : Fin P.dq, monomial j (Q j - pad (P.pQ j))
  have key : ∀ c Q η, (P.init c Q η).v = TV (P.om bit pad) del (x η P.N) (P.init c Q η) ↔
      (S c - P.m * pl Q).eval η = 0 := fun c Q η => by
    have a : (S c).eval η = ∑ I, ten eqw (P.init c Q η).τ I * (P.init c Q η).U (x η P.N I) + del := by
      simp only [S, phi, tfold, Fr.init, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, eval_add, eval_C,
        eval_finsetSum, eval_smul, smul_eq_mul, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.add_apply, H.hE, H.hG, mul_sum, ten]
      rw [sum_comm]
      congr 1
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    have b : (P.m * pl Q).eval η = (P.init c Q η).v - (P.init c Q η).Γ (P.om bit pad) := by
      simp only [pl, Fr.init, eval_mul, eval_finsetSum, eval_monomial, mul_sum, LinearMap.sum_apply,
        LinearMap.smul_apply, ← sum_sub_distrib, smul_eq_mul]
      refine sum_congr rfl fun j _ => ?_
      show _ = _ - _ * pad (P.pQ j)
      ring
    rw [eval_sub, a, b, TV]
    constructor <;> intro z <;> linear_combination -z
  have md : ∀ p : K[X], modByMonicHom P.m p = 0 ↔ P.m ∣ p := fun p => modByMonic_eq_zero_iff_dvd O.mon
  refine ⟨?_, ?_⟩
  · by_cases h1 : E = 0 ∧ ∀ I j, P.m ∣ Gl I j
    · refine (draws_triv e0 _ _).1.bind fun c _ => .round (fun _ _ => False)
        (fun _ => by rwa [Pr_false (by simp)]) fun Q η _ => ?_
      by_cases h2 : Chk
      · exact (L η _).2.2.bind fun s _ => (iter_triv (by positivity) _ _ _).bind fun _ _ =>
          (iter_triv (by positivity) _ _ _).bind fun _ _ => .ret fun z => absurd ⟨h1, h2⟩ z
      · exact ((L η _).1 (.inr h2)).bind fun s a => ((S3 s).1 a).mono fun _ b _ => b
    refine (draws_named O.e0 O.nm _ (phi_MA (fun I h => modByMonicHom P.m (C (E I h)))
      (fun I h => modByMonicHom P.m (Gl I h)) (modByMonicHom P.m (C del))) fun z => h1 ?_).bind fun c hc => ?_
    · obtain ⟨a, b⟩ := phi_zero z
      refine ⟨funext₂ fun I h => by_contra fun n => ?_, fun I j => (md _).1 (congrFun (congrFun b I) j)⟩
      have := natDegree_le_of_dvd ((md _).1 (congrFun (congrFun a I) h)) (C_ne_zero.2 n)
      have := O.pos
      rw [natDegree_C] at *; omega
    rw [← phi_map] at hc
    refine .round _ (fun Q => (Pr_poly (g := S _ - P.m * pl Q) (fun z => hc ((md _).2 ⟨_, sub_eq_zero.1 z⟩))
      ?_).trans O.e1) fun Q η n => ((L η _).1 (.inl fun _ e => n ((key ..).1 e))).bind fun s a =>
        ((S3 s).1 a).mono fun _ b _ => b
    refine (natDegree_sub_le _ _).trans (max_le (dS _) ?_)
    simp only [pl, mul_sum]
    refine natDegree_sum_le_of_forall_le _ _ fun j _ => natDegree_mul_le.trans ?_
    have := natDegree_monomial_le (m := j) (Q j - pad (P.pQ j))
    have := j.2
    have := O.deg
    omega
  · rintro ⟨⟨rfl, h1⟩, h2⟩ rfl
    refine (draws_triv e0 _ _).2.bind fun c _ => ?_
    obtain ⟨R, hR⟩ : P.m ∣ S fun i => c (P.nm i).1 (P.nm i).2 := (md _).1 (by
      simp only [S]
      rw [phi_map]
      simp only [fun I j => (md _).2 (h1 I j)]
      simp [phi, tfold])
    refine .round (fun j => R.coeff j + pad (P.pQ j)) fun η => ((L η _).2.1 (fun _ => (key ..).2 ?_) h2).bind
      fun s a => (S3 s).2 a
    have : pl (fun j => R.coeff j + pad (P.pQ j)) = R := by
      simp only [pl, add_sub_cancel_right]
      by_cases r0 : R = 0
      · simp [r0]
      have d := dS fun i => c (P.nm i).1 (P.nm i).2
      rw [hR, natDegree_mul O.mon.ne_zero r0] at d
      have := O.deg
      rw [← Finset.sum_range fun j => monomial j (R.coeff j), ← as_sum_range' R _ (by omega)]
    rw [this, hR, sub_self, eval_zero]

/-- bits under an F0-independent family: E I h = 0 iff its bits are 0 -/
lemma packed_zero {F0 I : Type} [Field F0] [Algebra F0 K] [Fintype I] {b : I → K} (h : LinearIndependent F0 b)
    (t : I → F0) : ∑ i, b i * algebraMap F0 K (t i) = 0 ↔ t = 0 :=
  ⟨fun e => funext (Fintype.linearIndependent_iff.1 h t (by simpa [Algebra.smul_def, mul_comm] using e)),
    fun e => by simp [e]⟩
end SampledLists.FlatSoundness
#print axioms SampledLists.FlatSoundness.front_steps_sound
