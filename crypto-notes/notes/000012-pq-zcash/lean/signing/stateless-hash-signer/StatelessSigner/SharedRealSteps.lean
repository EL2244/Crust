import StatelessSigner.PreimageCounting
/-! Steps of win_bound in the real game. -/
set_option linter.unusedSectionVars false
open Finset BigOperators Classical
namespace HashSigs.MarkingChances
open RandomFunctionGame (Ty)
namespace Setup
variable {t : Ty} {Tw Γ Sig C : Type} (Z : Setup t Tw Γ Sig C) (u : t.U)
noncomputable def tg (c : Co t C) : t.U := (Z.out c.1 (Z.hist c)).1
/-- Hit on the key attacked, in the real game. -/
def HitT (c : Co t C) : Prop :=
  ¬ asked (Z.hist c) (.corrupt (Z.tg c)) ∧ Z.Hit (Z.tg c) c (Z.key c (Z.tg c))
def base (c : Co t C) (κ : Mat t) : Prop :=
  (Z.out c.1 (Z.hU u c κ)).1 = u ∧ ¬ asked (Z.hU u c κ) (.corrupt u)
theorem hU_key' (c : Co t C) (h : ¬ asked (Z.hU u c (Z.key c u)) (.corrupt u)) :
    Z.hist c = Z.hU u c (Z.key c u) := by
  apply run_congr
  rintro (v | ⟨v, o, m⟩ | v) hq <;> simp only [ansU] <;> split_ifs with g <;> try rfl
  · subst g; rfl
  · subst g; rfl
  · subst g; exact absurd hq h
/-- As play, but the trace counts only if u is attacked and never corrupted. -/
noncomputable def playG : Z.Play (Co t C × t.K) where
  tf d p W S := if Z.base u d.1 ⟨p, W, S, Z.B12 d.2⟩ then Z.tr u d.1 ⟨p, W, S, Z.B12 d.2⟩ else []
  op d p W S := Z.opened u d.1 ⟨p, W, S, Z.B12 d.2⟩
  op_F d := (Z.play u).op_F (d.1, Z.B12 d.2)
  inv d p W W' S S' hW hS := by
    obtain ⟨a, b⟩ := (Z.play u).inv (d.1, Z.B12 d.2) p W W' S S' hW hS
    refine ⟨?_, b⟩
    unfold base; rw [Z.hU_pub u d.1 p _ hW hS]; congr 1
theorem ne_hit (c) (h : Z.ENe (Z.playG u) (c, (Z.B11 (c.2 u)).2.1) (Z.key c u).p (Z.key c u).S) :
    Z.HitT c ∧ Z.tg c = u := by
  obtain ⟨x, h, n⟩ := h
  obtain ⟨-, a, b, d⟩ := pick_spec h
  simp only [playG] at b
  split_ifs at b with g; swap; · simp at b
  have e := Z.hU_key' u c g.2
  have f : Z.tg c = u := by rw [tg, e]; exact g.1
  obtain ⟨k, k1, k2⟩ := (Z.eadr_pub a).2
  refine ⟨?_, f⟩
  rw [HitT, f, e]
  refine ⟨g.2, _, b, (Z.A.hit_edge _ _ k _ k1 k2).2 ?_, by simp [Z.A.hid_single _ _ _ k1 k2], n⟩
  simp only [V, Z.X.tr_lift]; exact d
theorem base_win {c} (h : Z.Win c) : Z.base (Z.tg c) c (Z.key c (Z.tg c)) := by
  unfold base; rw [Z.hU_key (Z.tg c) c h.2.1]; exact ⟨rfl, h.2.1⟩

variable [Fintype t.U] [Fintype t.Seed] [Fintype t.K] [Fintype t.P] [Fintype t.O] [Fintype t.M]
  [Fintype t.R] [Fintype t.Ad] [Fintype t.Sec] [Fintype t.Val] [Fintype Tw] [Fintype C] [Inhabited t.Val]
  [Inhabited t.R] [Nonempty t.Seed] [Nonempty t.K]
theorem edge_of {l op p W} {S : t.Sec → t.Val} (hop : ∀ s, op s → Z.A.isF s)
    (h : (∃ x, Z.pickL l op p W = some x ∧ x.2 = S x.1) ∨ ∃ x, Z.chainAt l p W x) :
    ∃ x, Z.edgeAt l op p W x := by
  rcases h with ⟨x, h, -⟩ | ⟨x, a, b, c⟩
  · obtain ⟨a, b, c⟩ := pick_spec h
    exact ⟨x, b, Z.A.hid_F _ _ a, by simpa only [eadr, if_pos a] using c⟩
  · obtain ⟨k, e, g⟩ := Z.edge_pos c
    obtain ⟨f, -, e⟩ := (Z.X.ch_iff _ _ _).1 e
    exact ⟨(k, x.2), fun h => f (hop _ h), (Z.X.hid_inr _ _).2 (.inr g), by
      simpa only [eadr, if_neg f, ← e] using And.intro a b⟩
/-- Widths: inputs of Vf and honest messages are well formed for their tweak. -/
def Wf (wf : Tw → List t.Val → Prop) : Prop :=
  (∀ vk m σ, ∀ e ∈ Z.trc vk m σ, wf (Z.X.tw e.1) e.2) ∧
    ∀ k T, wf (Z.X.tw T) (Z.msg (Z.mat1 k).W (Z.mat1 k).S T)
/-- The distinguishers of the two hops to G2 for Cover. -/
def C1 (c : Co t C) (k : t.K × t.K × t.P) : Prop := Z.Cover u c (Z.mat1 k)
def C2 (c : t.P × Co t C × t.K) (R : t.O × t.M → t.R) : Prop := Z.Cover u c.2.1 (Z.mat c.1 (Z.B9 c.2.2) R)
theorem cover_real : pr (fun c => Z.Cover u c (Z.key c u)) ≤
    prf Z.B11 (Z.C1 u) + prf Z.B12 (Z.C2 u) + itsr Z.G (Z.redItsr u) := by
  have h0 := seed_out u (fun c s => Z.C1 u c (Z.B11 s)) fun c sd s => funext fun _ => by
    unfold C1 Cover opened fm fs; rw [hU_update]
  have h3 := pr_equiv (⟨fun ω => (ω.1.2.1, ω.1.2.2, ω.2, ω.1.1), fun ω => ((ω.2.2.2, ω.1, ω.2.1), ω.2.2.1),
    fun _ => rfl, fun _ => rfl⟩ : (t.P × Co t C × t.K) × t.K ≃ _) fun ω => Z.C1 u ω.1 ω.2
  have a := h0.trans_le (prf_hop Z.B11 (Z.C1 u))
  have b := h3.symm.trans_le ((prf_hop Z.B12 (Z.C2 u)).trans (add_le_add_right (Z.cover_le u) _))
  exact a.trans (by linarith)
variable {Raw : Type} [Fintype Raw] [Nonempty Raw] (ms : t.Sec → Raw → t.Val) (B9r : t.K → t.Sec → Raw)
/-- The two PRF terms between the real game and G' for an event of key u. -/
noncomputable def hops (E : Co t C × t.K → t.P → (t.Sec → t.Val) → Prop) : ℝ :=
  prf Z.B11 (fun (c : Co t C) k => E (c, k.2.1) k.2.2 (Z.B9 k.1)) +
    prf B9r fun (c : t.P × Co t C × t.K) r => E c.2 c.1 (sec ms r)
theorem two_hops (hB : ∀ k, Z.B9 k = sec ms (B9r k)) (E : Co t C × t.K → t.P → (t.Sec → t.Val) → Prop)
    (hE : ∀ c sd s k, E ((c, Function.update sd u s), k) = E ((c, sd), k)) :
    |pr (fun c : Co t C => E (c, (Z.B11 (c.2 u)).2.1) (Z.key c u).p (Z.key c u).S) -
      pr fun ω : (t.P × Co t C × t.K) × (t.Sec → Raw) => E ω.1.2 ω.1.1 (sec ms ω.2)| ≤ Z.hops ms B9r E := by
  have h0 := seed_out u (fun c s => E (c, (Z.B11 s).2.1) (Z.B11 s).2.2 (Z.B9 (Z.B11 s).1))
    fun c sd s => funext fun _ => by simp only [hE]
  have h3 := pr_equiv (⟨fun ω => (ω.1.2.1, ω.2, ω.1.2.2, ω.1.1), fun ω => ((ω.2.2.2, ω.1, ω.2.2.1), ω.2.1),
    fun _ => rfl, fun _ => rfl⟩ : (t.P × Co t C × t.K) × t.K ≃ _)
    fun ω : Co t C × t.K × t.K × t.P => E (ω.1, ω.2.2.1) ω.2.2.2 (Z.B9 ω.2.1)
  refine le_trans (abs_sub_le _ _ _) (add_le_add (le_of_eq (congrArg (fun x => |x - _|) h0)) (le_of_eq ?_))
  rw [← h3]; simp only [hB]; rfl
theorem playG_update (c : C) (sd s k) :
    (Z.playG u).tf ((c, Function.update sd u s), k) = (Z.playG u).tf ((c, sd), k) ∧
    (Z.playG u).op ((c, Function.update sd u s), k) = (Z.playG u).op ((c, sd), k) := by
  constructor <;> funext p W S <;> simp only [playG]
  · unfold base tr fm fs; rw [hU_update]
  · unfold opened; rw [hU_update]
end Setup
end HashSigs.MarkingChances
