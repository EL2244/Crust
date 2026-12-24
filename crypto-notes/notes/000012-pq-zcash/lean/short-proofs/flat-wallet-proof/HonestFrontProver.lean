import PaddedTranscripts

/-! The honest prover of the proof system for the front steps. -/
open Finset Polynomial
namespace SampledLists.FlatSoundness.HonestLayersModel
open Pt Module MaskedFront BuiltInstances FlatHiding PinProtocolCounts Fold
open UniformProbability (Pr)
variable {K G Row Z Pp I : Type} [Field K] [Fintype K] [Algebra Z2 K] [Fintype G] [DecidableEq G]
  [Fintype Row] [DecidableEq Row] [Fintype Z] [DecidableEq Z] [Fintype Pp] [DecidableEq Pp] [Fintype I] {l hc f : ℕ}

def Hon.imp {C Ix S α : Type} {A : Sg K C Ix S α} {pl : Ix → Pp} {p1 p2 p1' p2'} (a : Hon A pl p1 p2)
    (h1 : ∀ pad s, p1' pad s → p1 pad s) (h2 : ∀ pad s, p2 pad s → p2' pad s) : Hon A pl p1' p2' :=
  ⟨a.hm, a.plays, fun pad s c g h => h2 _ _ (a.val pad s c g (h1 _ _ h)), a.inj⟩
/-- how a gate table reads pads; a0 = the tail position of slice i, B = 0 there -/
structure TPads (t : TL K G (Hd K Row Pp hc) l f) (pl : LI l t.h t.n → Pp) : Prop where
  E : ∀ b j ω, t.pE b j ω = ω.2.1 (pl (.inl (b, j)))
  H1 : ∀ b ω, (t.pH b).1 ω = ω.2.1 (pl (.inr (.inl (.inl b))))
  H2 : ∀ b ω, (t.pH b).2 ω = ω.2.1 (pl (.inr (.inl (.inr b))))
  A : ∀ i, ∃ a0, t.bp a0 i = false ∧ (∀ c, t.gb c a0 i = 0) ∧
    ∀ c a s pd, t.ga c a i s (0, pd, 0) = if a = a0 ∧ s = 0 then pd (pl (.inr (.inr i))) else 0
  B : ∀ c a i s pd, t.gb c a i s (0, pd, 0) = 0
  C : ∀ c j s pd, t.gc c j s (0, pd, 0) = 0
  F : ∀ j pd, t.Fm j (0, pd, 0) = 0
lemma TPads.lay {t : TL K G (Hd K Row Pp hc) l f} {pl} (h : TPads t pl) (η : K) : Pads (t.lay η) pl := by
  refine ⟨h.E, h.H1, h.H2, fun (i : Fin t.n) => (h.A i).imp fun (a0 : Cube t.h) k c (a : Cube t.h) pd => ?_,
    fun c (a : Cube t.h) (i : Fin t.n) pd => ?_, fun c pd => ?_, h.F⟩
  · show (if t.bp a i then 0 else at3 η (t.ga c a i)) _ = if a = a0 then _ else _
    by_cases e : a = a0
    · simp [e, k.1, at3, k.2.2]; rfl
    · rw [ite_eq_right e]; split_ifs <;> simp [at3, k.2.2, e]
  · show (if t.bp a i then 0 else at3 η (t.gb c a i)) _ = _
    split_ifs <;> simp [at3, h.B]
  · ext <;> simp [TL.lay, at3, h.C]
lemma spl (cv pad) : ((cv, pad, 1) : Hd K Row Pp hc) = (cv, 0, 1) + (0, pad, 0) := by simp
lemma TPads.gl {t : TL K G (Hd K Row Pp hc) l f} {pl} (h : TPads t pl) (cv pad) :
    t.gl (cv, pad, 1) = t.gl (cv, 0, 1) := by
  funext c b j
  rw [spl]
  simp only [TL.gl, pv, map_add, h.B, h.C, add_zero]
  congr 2
  refine sum_congr rfl fun a _ => sum_congr rfl fun i _ => ?_
  obtain ⟨a0, -, k, k'⟩ := h.A i
  by_cases e : a = a0 <;> simp [e, k, k']

variable (τ : Tab K G Row Z Pp I l hc)
abbrev L4 (T : ℕ → Type) (E : Type) := T 3 ⊕ T 2 ⊕ T 1 ⊕ T 0 ⊕ E
/-- one index per padded element: Q, four layers (E, H, A*), and the two further stages -/
abbrev FI := Empty ⊕ Fin 2 ⊕ L4 (fun i => LI l (τ.T i).h (τ.T i).n) Empty ⊕ (Fin τ.hu ⊕ Fin τ.hu) ⊕ Fin hc ⊕ Fin hc
abbrev C1 (i : ℕ) := LC K l (τ.T i).h (τ.T i).n 2
abbrev FC := (Fin τ.ns → Fin 8 → K) × K × (C1 τ 3 × C1 τ 2 × C1 τ 1 × C1 τ 0 × Unit) × (Fin τ.hu → K) × (Fin hc → K)
noncomputable def frSg : Sg K (FC τ) (FI τ) Unit (Out K Row Z Pp hc) :=
  (drSg τ.fr).seq ((qSg τ.fr).seq (.dep fun η => ((laySg ((τ.T 3).lay η)).seq ((laySg ((τ.T 2).lay η)).seq
    ((laySg ((τ.T 1).lay η)).seq ((laySg ((τ.T 0).lay η)).seq .nil)))).seq (sSimSg τ.fr)))
variable (pl : ∀ i, LI l (τ.T i).h (τ.T i).n → Pp)
def frPl : FI τ → Pp := Sum.elim Empty.elim (Sum.elim τ.pQ (Sum.elim (Sum.elim (pl 3) (Sum.elim (pl 2)
  (Sum.elim (pl 1) (Sum.elim (pl 0) Empty.elim)))) (Sum.elim (un2 τ.pa) (un2 τ.pb))))
variable {τ pl} (tp : ∀ i < 4, TPads (τ.T i) (pl i))
include tp
lemma fr_inv {Pd : Pp → Prop} (h : ∀ i, Pd (frPl τ pl i)) : Inv (frSg τ) (fun _ => True) fun o => o.ok ∧ ∀ p, ¬ Pd p → o.pw p = 0 :=
  .seq (fun _ _ _ _ _ => trivial) (.seq (q_inv _ fun i => h (.inr (.inl i))) fun s c m g => Inv.seq
    (.seq (lay_inv ((tp 3 (by omega)).lay _) fun i => h (.inr (.inr (.inl (.inl i)))))
    (.seq (lay_inv ((tp 2 (by omega)).lay _) fun i => h (.inr (.inr (.inl (.inr (.inl i))))))
    (.seq (lay_inv ((tp 1 (by omega)).lay _) fun i => h (.inr (.inr (.inl (.inr (.inr (.inl i)))))))
    (.seq (lay_inv ((tp 0 (by omega)).lay _) fun i => h (.inr (.inr (.inl (.inr (.inr (.inr (.inl i))))))))
      fun _ _ _ _ => id)))) (sSim_inv τ.fr fun i => h (.inr (.inr (.inr i)))) s.2 c m (g s.1))
lemma Gl_pad (b pad) : ∀ i ≤ 4, τ.Gl b pad i = τ.Gl b 0 i
  | 0, _ => rfl
  | i + 1, e => by simp only [Tab.Gl, Gl_pad b pad i (by omega), Tab.om, (tp i e).gl _ pad]
noncomputable def frHon {b pad0} (r : τ.Rel b pad0) : Hon (frSg τ) (frPl τ pl) (fun _ _ => True)
    fun pad o => o.v = o.tv (fun c => upb K (b c)) pad 0 := by
  let x := fun (η : K) i c => ((upb K (τ.bw b i c), fun j => (τ.Gl b 0 i c j).eval η) : WW K G τ.f)
  have w : ∀ pad, τ.fr.Wires (fun c => upb K (b c)) pad x _ _ := fun pad =>
    ⟨fun η i e => by
      have := (τ.wires b pad).gate η i e
      rwa [Gl_pad tp b pad _ e, Gl_pad tp b pad _ e.le] at this, (τ.wires b 0).bot, (τ.wires b 0).hE,
      (τ.wires b 0).hG, (τ.wires b 0).dG⟩
  have ly := fun η i (e : i < 4) => layHon ((tp i e).lay η) _ (fun pad => (w pad).gate η i e) fun pad =>
    ⟨fun c (a : Cube (τ.T i).h) => (lft_up ..).trans (by rw [(r.2 i e).1, map_zero]), fun (j : Cube 2) => Eq.trans (by
      show (τ.T i).Fm j _ = (τ.T i).Fm j (_, pad0, 1)
      rw [spl, spl _ pad0, map_add, map_add, (tp i e).F, (tp i e).F]; rfl) ((r.2 i e).2 j)⟩
  exact (drHon _).seq ((qHon τ.ok w (funext₂ fun c (h : Cube τ.f) => by simp [r.1.1]; rfl) (Gl_pad tp b pad0 4 le_rfl ▸ r.1.2)).seq
    (.dep (p1 := fun η pad s => s.v = TV (τ.fr.om _ pad) 0 (x η 4) s) fun η => ((ly η 3 (by omega)).seq ((ly η 2 (by omega)).seq
      ((ly η 1 (by omega)).seq ((ly η 0 (by omega)).seq .nil)))).seq
      ((sSimHon τ.fr _ τ.ok.k0 τ.ok.r0).imp (fun _ _ h => (w 0).bot η ▸ h) fun _ _ => id)))
omit tp

variable {F R J Ω X Qs U ι S0 : Type} [Field F] [Fintype F] [Algebra F K] [Fintype R] [DecidableEq R] [Fintype J]
  [DecidableEq J] [Fintype Ω] [Fintype Qs] [Fintype U] [DecidableEq U] [Fintype ι] [DecidableEq ι] {m n q lh : ℕ}
section
variable {b : ℕ} (D : FD Z2 F R J K Ω X S0 Qs U b n l)
def wF (β : Fin l) (x y : K) : K := x * y - (D.B.fr ^ 2 ^ (β.rev : ℕ)) y
noncomputable def fbSg : Sg K (Fin l → K) (Fin l) S0 D.St :=
  ⟨fun s => (D.B.rounds D.ε1 (D.val s)).bind fun o => ret (s, o), fun _ x y => evs x y ++ [],
    fun s x y => (s, x, D.val s + ∑ β, wF D β (x β) (y β)), fun _ => True⟩
noncomputable def fbHon (h : 1 / (Fintype.card K : ℚ) ≤ D.ε1) (om : R × Fin b × Fin n → K) : Hon (fbSg D) D.yi
    (fun pad s => D.val s = ∑ p, ∑ u, D.W s p u * algebraMap Z2 K (D.B.e.repr (om p) u) + ∑ p, D.pw s p * pad p)
    fun pad s => s.2.2 = ∑ p, D.B.wt s.2.1 (D.W s.1 p) * om p + ∑ p, D.pw s.1 p * pad p +
      ∑ β, wF D β (s.2.1 β) (pad (D.yi β)) :=
  have ex := fun s => iter_str _ _ (wF D) (fun _ _ _ _ => by unfold wF; ring) _ _ (D.B.rd h (D.W s) om 0 0).compl
  { hm pad s x := (ex s).choose x + pad ∘ D.yi
    plays pad s := ((ex s).choose_spec.2 _ _).bind (by
      rintro _ ⟨x, _⟩ ⟨rfl, e⟩; dsimp only at e; subst e; exact .ret ⟨x, rfl, rfl⟩)
    val pad s x _ k := by
      have := (ex s).choose_spec.1 x trivial
      generalize (ex s).choose x = σ at this ⊢
      simp only [fbSg, wF, Pi.add_apply, Pi.zero_apply, map_zero, map_add, mul_add, mul_zero, sum_const_zero, add_zero,
        sum_sub_distrib, sum_add_distrib, Algebra.algebraMap_self, RingHom.id_apply, Function.comp] at this ⊢
      linear_combination k + this
    inj _ _ _ _ _ e i := add_left_cancel (congrFun e i) }
/-- f_ic without its tail -/
noncomputable def cpt (om : R × Fin b × Fin n → K) (i : R) (c : Fin b) : F[X] :=
  ∑ j, (D.br (om (i, c, j))).comp D.sg * D.Xj j
lemma la_cpt (s om i c) (h : D.be i c = 0) :
    D.la0 (aeval D.t0 (D.BF s i c * cpt D om i c)) = ∑ j, D.Bw s (i, c, j) * om (i, c, j) := by
  have := fun j => congrFun (D.sym_honest om (m0 := 0) (by simp) 0) (i, c, j)
  simp only [FD.sym, zero_comp, zero_mul, add_zero] at this
  rw [map_mul, cpt]
  generalize aeval D.t0 (∑ j, (D.br (om (i, c, j))).comp D.sg * D.Xj j) = w at this ⊢
  simp only [← this]
  simp only [FD.BF, h, add_zero, map_sum, map_mul, aeval_cmp, D.hbr, sum_mul, smul_mul_assoc, ← Algebra.smul_def,
    map_smul, smul_eq_mul]
end

end SampledLists.FlatSoundness.HonestLayersModel
#print axioms SampledLists.FlatSoundness.HonestLayersModel.frHon
#print axioms SampledLists.FlatSoundness.HonestLayersModel.fbHon
