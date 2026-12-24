import Join.SpongeCircuits
/-! A shape fits a grid by counts; shapes padded to one frame share co and U. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger
open TapeTheorems TapeTheorems.NodeRounds
variable {B K Rt Cp : Type} [Field B] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [IsScalarTower F2 B K]
  [Fintype Rt] [Fintype Cp] {J I A1 A2 T2 E σ Q : Type} [Fintype B] [Fintype K] [Fintype J] [Fintype I] [Fintype A1]
  [Fintype A2] [Fintype T2] [Fintype E] {S : Sys F2 B K J I A1 A2 T2 E σ Q}
section fit
variable {Jc Pk Nd JK Rr : Type} [Fintype Jc] [Fintype Nd] [Fintype JK] [Fintype Rr] (β : Module.Basis JK F2 K) {k : ℕ}
  (a2 : Jc → A2) (t2 : Jc × Pk ↪ T2) (nd : Nd → Fin k) (pos : Nd ↪ Pk × JK)
/-- The word packs the entries nd of the cells in the columns a2. -/
noncomputable def packs (b : A2) (n : Fin k) (t : T2) : K :=
  ∑ z : Jc × Nd, if b = a2 z.1 ∧ n = nd z.2 ∧ t = t2 (z.1, (pos z.2).1) then β (pos z.2).2 else 0
theorem unpack (j : Jc) (r : A2 → Fin k → K) (w : Fin k → F2) (e : r (a2 j) = up w) (x : Nd) :
    β.repr (∑ b, ∑ n, packs β a2 t2 nd pos b n (t2 (j, (pos x).1)) * r b n) (pos x).2 = w (nd x) := by
  have : ∑ b, ∑ n, packs β a2 t2 nd pos b n (t2 (j, (pos x).1)) * r b n =
      ∑ y, if (pos x).1 = (pos y).1 then w (nd y) • β (pos y).2 else 0 := by
    simp only [packs, sum_mul]
    rw [sum_congr rfl fun _ _ => sum_comm, sum_comm, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun y _ => ?_
    simp [ite_and, e, up, Algebra.smul_def, mul_comm]
  rw [this, map_sum, Finsupp.finset_sum_apply, sum_eq_single x (fun y _ n => ?_) (by simp)]
  · simp
  · split_ifs with c
    · simp [Finsupp.single_apply, show (pos y).2 ≠ (pos x).2 from fun d => n (pos.injective (Prod.ext c.symm d))]
    · simp
variable {H Ep Ca Bf Ve Cn Sp Xc : Type} [Fintype H] [Fintype Ep] {p : NodeRounds.St B K Rt Cp → NodeRounds.St B K Rt Cp} {hw : H → Rt → K}
/-- Calls stand in |A1| rows of Jc groups of columns, vectors and unused rows in the columns Xc. -/
noncomputable def fits (h : Holds S p hw Rr Ep) (c : Fin S.cb) (a2 : (Jc × Rr) ⊕ Xc ↪ A2) (nd : Nd ↪ Fin S.k)
    (hn : ∀ w w', (∀ x, w (nd x) = w' (nd x)) → h.inp w = h.inp w') (hp : S.pk c = packs β (fun j => a2 (.inl (j, h.r0))) t2 nd pos)
    (ca : Ca ↪ A1 × Jc) (ve : Ve ⊕ Sp ↪ A1 × Xc) (pr : (Ca × Rr) ⊕ (Ve × JK) ⊕ Sp ↪ I × J)
    (sp : (Bf × Fin (Module.finrank F2 B)) × JK ↪ Sp × Fin S.k)
    (pe : (Ca × Ep) ⊕ (Ca × Cp) ⊕ (Bf × Fin (Module.finrank F2 B)) ⊕ (Ve × Fin S.k) ⊕ Cn ↪ E) :
    Fits Ca Bf Ve Cn h c JK Sp where
  βK := β
  pc := ⟨Sum.elim (fun x => ((ca x.1).1, a2 (.inl ((ca x.1).2, x.2)))) fun x => ((ve x).1, a2 (.inr (ve x).2)), by
    rintro (x | x) (y | y) e <;> simp at e
    exacts [congrArg _ (Prod.ext (ca.injective (Prod.ext e.1 e.2.1)) e.2.2), congrArg _ (ve.injective (Prod.ext e.1 e.2))]⟩
  pr := pr
  sp := sp
  pe := pe
  rd x o := h.inp (Function.extend nd (fun y => β.repr (o (t2 ((ca x).2, (pos y).1))) (pos y).2) 0)
  rd_eq x r w e := hn _ _ fun y => by rw [nd.injective.extend_apply, hp]; exact unpack β _ t2 nd pos _ r w e y
theorem extend_sub {α α' β γ : Type} [Zero γ] (f : α' ↪ β) (g : α ↪ α') {u : α → γ} {u' : α' → γ} (h : ∀ a, u' (g a) = u a)
    (z : ∀ a, a ∉ Set.range g → u' a = 0) : Function.extend (g.trans f) u 0 = Function.extend f u' 0 := funext fun b => by
  by_cases c : ∃ a, g.trans f a = b
  · obtain ⟨a, rfl⟩ := c
    rw [(g.trans f).injective.extend_apply, ← h]; exact (f.injective.extend_apply _ _ _).symm
  rw [Function.extend_apply' _ _ _ c]
  by_cases d : ∃ a, f a = b
  · obtain ⟨a, rfl⟩ := d
    rw [f.injective.extend_apply, z a fun ⟨x, e⟩ => c ⟨x, congrArg f e⟩]; rfl
  · rw [Function.extend_apply' _ _ _ d]
variable {h : Holds S p hw Rr Ep} {c : Fin S.cb} {Ca' Bf' Ve' Cn' : Type} (L : Fits Ca' Bf' Ve' Cn' h c JK Sp) (a : Ca ≃ Ca')
  (b : Bf ≃ Bf') (v : Ve ≃ Ve') (n : Cn ↪ Cn')
/-- A shape with as many calls, forms and vectors as the frame L, and no more conditions. -/
noncomputable def pull : Fits Ca Bf Ve Cn h c JK Sp where
  βK := L.βK
  pc := ((a.prodCongr (.refl _)).sumCongr (v.sumCongr (.refl _))).toEmbedding.trans L.pc
  pr := ((a.prodCongr (.refl _)).sumCongr ((v.prodCongr (.refl _)).sumCongr (.refl _))).toEmbedding.trans L.pr
  sp := ((b.prodCongr (.refl _)).prodCongr (.refl _)).toEmbedding.trans L.sp
  pe := ((a.prodCongr (.refl _)).toEmbedding.sumMap ((a.prodCongr (.refl _)).toEmbedding.sumMap
    ((b.prodCongr (.refl _)).toEmbedding.sumMap ((v.prodCongr (.refl _)).toEmbedding.sumMap n)))).trans L.pe
  rd x := L.rd (a x)
  rd_eq x := L.rd_eq (a x)
theorem pull_co : L.co = (pull L a b v n).co := funext fun _ => funext fun _ => congrFun (extend_sub L.pc
  ((a.prodCongr (.refl _)).sumCongr (v.sumCongr (.refl _))).toEmbedding (by rintro (_ | _ | _) <;> rfl)
  fun x m => absurd (((a.prodCongr (.refl _)).sumCongr (v.sumCongr (.refl _))).surjective x) m).symm _
/-- One U for all shapes whose conditions on bits stand at the frame's places. -/
theorem pull_U [Fintype Bf] [Fintype Bf'] (sh : Shape S Ca Bf Ve Cn) (sh' : Shape S Ca' Bf' Ve' Cn') (v0 : sh.vb = 0) (v0' : sh'.vb = 0)
    (u : ∀ e φ, sh'.ub (n e) (b φ) = sh.ub e φ) (z : ∀ e, e ∉ Set.range n → sh'.ub e = 0) :
    L.U sh' = (pull L a b v n).U sh := by
  funext e x y
  refine congrFun (congrFun (extend_sub L.pe _ ?_ ?_).symm e) _
  · rintro (_ | _ | _ | _ | e)
    exacts [rfl, rfl, rfl, by simp only [Fits.uB, v0, v0', Pi.zero_apply, zero_smul, sum_const_zero]; rfl,
      (Fintype.sum_equiv b _ _ fun φ => by rw [← u]; rfl).symm]
  · rintro (x | x | x | x | e) m
    exacts [absurd ⟨.inl (a.symm x.1, x.2), by simp⟩ m, rfl, absurd ⟨.inr (.inr (.inl (b.symm x.1, x.2))), by simp⟩ m,
      absurd ⟨.inr (.inr (.inr (.inl (v.symm x.1, x.2)))), by simp⟩ m,
      by simp [Fits.uB, z e fun ⟨w, q⟩ => m ⟨.inr (.inr (.inr (.inr w))), by simp [q]⟩]]
end fit
end LoggedLedger
