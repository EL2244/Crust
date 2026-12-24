import StatelessSigner.DescentEvents
/-! The swapped collection, and the hit step of the forgery reduction (the leaf step is in LeafStep). -/
set_option linter.unusedSectionVars false
open Finset BigOperators Classical
namespace HashSigs.MarkingChances
open RandomFunctionGame (Ty)
theorem valid_map {ι Tw X Msg : Type} (l : List ι) (hn : l.Nodup) (f : ι → Option (SQ Tw X Msg)) (g : ι → Tw)
    (h1 : ∀ i τ x, f i = some (.chal τ x) → τ = g i ∧ ∀ j, f j ≠ none → g i = g j → i = j)
    (h2 : ∀ i τ M, f i = some (.coll τ M) → τ = g i) : valid l.length (l.filterMap f) := by
  have key : ∀ i τ, (f i).bind SQ.ctw = some τ → ∃ x, f i = some (.chal τ x) := by
    intro i τ h
    cases hf : f i with
    | none => simp [hf] at h
    | some q => cases q <;> simp_all [SQ.ctw]
  refine ⟨?_, ?_, List.length_filterMap_le _ _⟩
  · rw [List.filterMap_filterMap]
    apply List.Nodup.filterMap _ hn
    intro i j τ hi hj
    obtain ⟨x, hx⟩ := key i τ hi; obtain ⟨y, hy⟩ := key j τ hj
    exact (h1 _ _ _ hx).2 j (by simp [hy]) ((h1 _ _ _ hx).1.symm.trans (h1 _ _ _ hy).1)
  · intro τ M h h'
    rw [List.filterMap_filterMap] at h'
    obtain ⟨i, -, hi⟩ := List.mem_filterMap.1 h
    obtain ⟨j, -, hj⟩ := List.mem_filterMap.1 h'
    obtain ⟨y, hy⟩ := key j τ hj
    have := (h1 _ _ _ hy).2 i (by simp [hi]) ((h1 _ _ _ hy).1.symm.trans (h2 _ _ _ hi))
    subst this; simp [hi] at hy

namespace Setup
variable {t : Ty} {Tw Γ Sig C : Type} (Z : Setup t Tw Γ Sig C) (u : t.U)
/-- The swap of 0 and the counter found by the search on the message M. -/
noncomputable def tau (p : t.P) (τ : Tw) (M : List t.Val) : Equiv.Perm Γ :=
  match Z.X.star fun γ => Z.Th p τ (M, γ) with
  | some g => Equiv.swap Z.X.zero g
  | none => Equiv.refl _
theorem tau_tau (p τ M γ) : Z.tau p τ M (Z.tau p τ M γ) = γ := by
  unfold tau; split <;> simp
/-- The swapped collection. -/
noncomputable def ThS (p : t.P) (τ : Tw) (M : List t.Val × Γ) : t.Val :=
  if Z.X.is4 τ then Z.Th p τ (M.1, Z.tau p τ M.1 M.2) else Z.Th p τ M
theorem msg_adr (W S τ γ γ') : Z.msg W S (Z.X.adr τ γ) = Z.msg W S (Z.X.adr τ γ') := by
  simp only [msg, Graph.msg, Z.X.kids_adr τ γ γ']
theorem msg_len (W S T) : (Z.msg W S T).length = (Z.A.kids T).length := by simp [msg, Graph.msg]
theorem msg_congr' {W W' S T} (h : ∀ T', .inl T' ∈ Z.A.kids T → W T' = W' T') :
    Z.msg W S T = Z.msg W' S T := by
  apply Graph.msg_congr; rintro (c | c) hc
  · rw [cell_V, cell_V, h c hc]
  · rfl

variable [Fintype t.U] [Fintype t.Seed] [Fintype t.K] [Fintype t.P] [Fintype t.O] [Fintype t.M]
  [Fintype t.R] [Fintype t.Ad] [Fintype t.Sec] [Fintype t.Val] [Fintype Tw] [Fintype C] [Inhabited t.Val]
def stHit (S : t.Sec → t.Val) (W : Tw → t.Val) (τ : Tw) :
    SQ Tw (List t.Val × Γ) (List t.Val × Γ) ⊕ t.Val :=
  .inl (.chal τ (Z.msg (fun T => W (Z.X.tw T)) S (Z.X.adr τ Z.X.zero), Z.X.zero))
/-- First stage of Hit: ask every address bottom up, with counter 0 at type 4. -/
noncomputable def askAll (S : t.Sec → t.Val) :=
  fill (Z.stHit S) (ord fun τ => Z.X.rk (Z.X.adr τ Z.X.zero)) fun _ => default
noncomputable def hitOut (c : Co t C) (κ : Mat t) : Tw × List t.Val × Γ :=
  match pick (Z.tr u c κ) fun e => e ∈ Z.tr u c κ ∧ Z.isHit κ e with
  | some e => (Z.X.tw e.1, e.2,
      if Z.X.is4 (Z.X.tw e.1) then Z.tau κ.p (Z.X.tw e.1) e.2 (Z.X.ctr e.1) else Z.X.zero)
  | none => (Z.X.tw Z.A.top, [], Z.X.zero)
noncomputable def redHit : Two (Co t C × t.K × t.K) t.P Tw (List t.Val × Γ) (List t.Val × Γ) t.Val
    (Tw → t.Val) (Tw × List t.Val × Γ) where
  b1 c := Z.askAll (Z.B9 c.2.1)
  b2 c p _ := Z.hitOut u c.1 (Z.mat1 (c.2.1, c.2.2, p))

theorem askAll_spec (S o) :
    (∀ τ, (Z.askAll S).eval o τ = (Z.stHit S ((Z.askAll S).eval o) τ).elim o id) ∧
    (Z.askAll S).qs o = (ord fun τ => Z.X.rk (Z.X.adr τ Z.X.zero)).filterMap
      fun τ => (Z.stHit S ((Z.askAll S).eval o) τ).getLeft? := by
  have := fill_spec (Z.stHit S) o (fun τ => Z.X.rk (Z.X.adr τ Z.X.zero)) (by
    intro W W' τ h; unfold stHit
    rw [Z.msg_congr' (W' := fun T => W' (Z.X.tw T))]
    intro T' hT; apply h
    simp only [Z.adr_zero (Z.X.kid_not4 _ _ hT)]; exact Z.X.rk_kids _ _ hT)
    _ (ord_nodup _) (ord_sorted _) fun _ => default
  exact ⟨fun τ => this.2.1 τ (ord_mem _ _), this.2.2⟩
theorem askAll_valid (S o) : valid (Fintype.card Tw) ((Z.askAll S).qs o) := by
  rw [(Z.askAll_spec S o).2, ← ord_length fun τ => Z.X.rk (Z.X.adr τ Z.X.zero)]
  apply valid_map _ (ord_nodup _) _ id <;> simp [stHit]
theorem redHit_valid : (Z.redHit u).Valid (Fintype.card Tw) := fun _ o => Z.askAll_valid _ o
theorem askAll_mem (p S τ co) : .chal τ (Z.msg (Z.tb p S) S (Z.X.adr τ Z.X.zero), Z.X.zero) ∈
    (Z.askAll S).qs (orc (Z.ThS p) co) := by
  obtain ⟨a, b⟩ := Z.askAll_spec S (orc (Z.ThS p) co)
  set W := (Z.askAll S).eval (orc (Z.ThS p) co)
  have e : ∀ T, Z.msg (fun T => Z.th p T (Z.msg (fun T => W (Z.X.tw T)) S T)) S T =
      Z.msg (fun T => W (Z.X.tw T)) S T := by
    intro T; apply Z.msg_congr'; intro T' hT
    have := Z.X.kid_not4 _ _ hT
    rw [a]; simp [stHit, orc, ThS, this, Th, Z.adr_zero this]
  have : Z.tb p S = _ := Z.tb_unique fun T => by rw [e]
  rw [b, this, e, List.mem_filterMap]
  exact ⟨τ, ord_mem _ _, rfl⟩
omit [Fintype t.U] [Fintype t.Seed] [Fintype t.K] [Fintype t.P] [Fintype t.O] [Fintype t.M]
  [Fintype t.R] [Fintype t.Ad] [Fintype t.Sec] [Fintype t.Val] [Fintype Tw] [Fintype C] [Inhabited t.Val] in
/-- On Hit the output collides under the swapped collection with the target asked. -/
theorem hitOut_wins (c p S R) (h : Z.Hit u c (Z.mat p S R)) :
    let r := Z.hitOut u c (Z.mat p S R)
    let M := (Z.msg (Z.tb p S) S (Z.X.adr r.1 Z.X.zero), Z.X.zero)
    Z.fits r.1 M ∧ Z.fits r.1 r.2 ∧ r.2 ≠ M ∧ Z.ThS p r.1 r.2 = Z.ThS p r.1 M := by
  obtain ⟨⟨T, M⟩, he⟩ := pick_some (h.imp fun _ g => ⟨g.1, g⟩)
  obtain ⟨-, h1, h2, h3⟩ := pick_spec he
  simp only [hitOut, he]
  have k : ∀ γ, Z.A.kids (Z.X.adr (Z.X.tw T) γ) = Z.A.kids T := fun γ => by
    rw [Z.X.kids_adr _ γ (Z.X.ctr T), Z.X.adr_tw]
  have k2 : ∀ γ, Z.msg (Z.tb p S) S (Z.X.adr (Z.X.tw T) γ) = Z.msg (Z.tb p S) S T := fun γ => by
    rw [Z.msg_adr _ _ _ γ (Z.X.ctr T), Z.X.adr_tw]
  refine ⟨⟨Z.msg_len _ _ _, fun _ => rfl⟩, ⟨by rw [k]; exact h2, fun h => by simp [h]⟩, ?_, ?_⟩
  · rw [k2]; exact fun h => h3 (congrArg Prod.fst h)
  · rw [k2]
    by_cases h4 : Z.X.is4 (Z.X.tw T)
    · obtain ⟨g, g1, g2⟩ := Z.X.hit_4 _ _ _ h4 h1
      simp only [V, Z.X.tr_lift, mat] at g1 g2
      have k3 : ∀ γ, Z.tb p S (Z.X.adr (Z.X.tw T) γ) = Z.Th p (Z.X.tw T) (Z.msg (Z.tb p S) S T, γ) :=
        fun γ => by rw [tb_eq, k2]; rfl
      simp only [k3] at g1 g2
      simp only [ThS, h4, if_true, mat, tau_tau, Th_adr, g2]
      simp [tau, g1]
    · have := Z.X.hit_not4 _ _ _ h4 h1
      simp only [V, Z.X.tr_lift, mat] at this
      simp only [ThS, h4, if_false, Th, Z.adr_zero h4, this]; exact Z.tb_eq _ _ _
/-- The hit step. -/
theorem hit_le : pr (fun ω : Co t C × t.K × t.K × t.P => Z.Hit u ω.1 (Z.mat1 ω.2)) ≤
    tcr Z.ThS Z.fits (Z.redHit u) := by
  rw [← pr_equiv (⟨fun ω => (ω.2.1, ω.2.2.1, ω.2.2.2, ω.1), fun ω => (ω.2.2.2, ω.1, ω.2.1, ω.2.2.1),
    fun _ => rfl, fun _ => rfl⟩ : t.P × Co t C × t.K × t.K ≃ _)]
  refine pr_mono fun ω h => ⟨_, Z.askAll_mem _ _ _ _, Z.hitOut_wins u _ _ _ _ h⟩
end Setup
end HashSigs.MarkingChances
