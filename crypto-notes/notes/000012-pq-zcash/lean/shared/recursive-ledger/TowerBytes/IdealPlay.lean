import TowerBytes.ByteLadderEnds
/-! Steps G and H in plain words: a uniform function G, a uniform cipher C; an attacker that asks them; the checks on bytes RUN under them. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
namespace TowerProofs
open Rows (In Out D)
attribute [-instance] Rows.instDecidableEqD Rows.instDecidableEqIn Rows.instDecidableEqOut
/-- probability over a uniform element -/
noncomputable def PrU {C : Type} [Fintype C] (E : C → Prop) : ℝ := (#{c | E c} : ℝ) / Fintype.card C
theorem PrU_le {Q X C : Type} (I : Ideal Q X) [Fintype C] [Nonempty C] [Nonempty I.Ω] {π : I.Ω → C} (h : IOP.Bal 1 π) (E : C → Prop) : PrU E ≤ I.Pr fun ω => E (π ω) := by
  have a := h {c | ¬ E c}
  have b := congrArg (Nat.cast (R := ℝ)) (card_filter_add_card_filter_not (s := univ) E); have c := congrArg (Nat.cast (R := ℝ)) (card_filter_add_card_filter_not (s := univ) fun ω => E (π ω))
  simp only [mf, mem_univ, true_and, one_mul, Nat.cast_add, card_univ] at a b c
  rw [PrU, Ideal.Pr, div_le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos) (Nat.cast_pos.2 Fintype.card_pos)]
  rw [eq_sub_of_add_eq' b, eq_sub_of_add_eq' c] at a; linarith
namespace GSeal
variable {β : Type}
def up : OP In Out β → OP In (In × Cell) β
  | .ret a => .ret a
  | .ask z k => .ask z fun e => up (k (val z e.2))
theorem up_ok (ω) (A : OP In Out β) : ((up A).calls (ideal.ans ω)).length = (A.calls (gv ω)).length ∧ ∀ D, ∀ g ∈ A.calls (gv ω), prim (· ∈ ideal.log ω (up A) D) g := by
  induction A with
  | ret => exact ⟨rfl, nofun⟩
  | ask z k ih => exact ⟨congrArg (· + 1) (ih _).1, fun D => List.forall_mem_cons.2 ⟨⟨_, ideal.calls_log ω (up (.ask z k)) D _ (.head _), rfl⟩, (ih _).2 _⟩⟩
end GSeal
namespace BlakeCipher
abbrev Cph := D × D → Equiv.Perm Out
abbrev Qc := In ⊕ (D × D) × Out
def fwd (C : Cph) (z : In) : Out := C (z.m0, z.m1) ⟨z.cv, z.ct⟩
/-- the call and its answer, for a forward or a backward query -/
def pair (C : Cph) : Qc → In × Out | .inl z => (z, fwd C z) | .inr q => (eI.symm (q.1, (C q.1)⁻¹ q.2), q.2)
variable (π : Par) (hJ) {β : Type}
def Ans (q : Qc) (g : In × Out) : Prop := q = .inl g.1 ∨ q = .inr ((g.1.m0, g.1.m1), g.2)
noncomputable def up : OP Qc (In × Out) β → OP Qc (In × Cell π) β
  | .ret a => .ret a
  | .ask q k => .ask q fun e => up (k (@epsilon _ ⟨(e.1, default)⟩ fun g => Shows π e g ∧ Ans q g))
def cph (ω : (ideal π hJ).Ω) : Cph := fun k => ω (.inl k)
theorem up_ok (ω) (A : OP Qc (In × Out) β) : ((up π A).calls ((ideal π hJ).ans ω)).length = (A.calls (pair (cph π hJ ω))).length ∧ ∀ D, ∀ c ∈ A.calls (pair (cph π hJ ω)), prim π (· ∈ (ideal π hJ).log ω (up π A) D) c.2 := by
  induction A with
  | ret => exact ⟨rfl, nofun⟩
  | ask q k ih =>
    have s : Shows π ((ideal π hJ).ans ω q) (pair (cph π hJ ω) q) ∧ Ans q (pair (cph π hJ ω) q) := by
      cases q; exacts [⟨shows_fwd π hJ ω _, .inl rfl⟩, ⟨⟨rfl, (cell_own π hJ ω _).trans (congrArg _ (Equiv.apply_symm_apply ..))⟩, .inr rfl⟩]
    have e : ∀ n, (@epsilon _ n fun g => Shows π ((ideal π hJ).ans ω q) g ∧ Ans q g) = pair (cph π hJ ω) q := fun n => by
      have := epsilon_spec_aux n (fun g => Shows π ((ideal π hJ).ans ω q) g ∧ Ans q g) ⟨_, s⟩
      generalize @epsilon (In × Out) _ _ = g at this
      have y : g.2 = enc π hJ ω g.1 := (outp g.1.cv).injective (by rw [← this.1.2, ← cell_own, ← this.1.1]; rfl)
      obtain rfl | rfl := this.2; exacts [Prod.ext rfl y, Prod.ext (eI.eq_symm_apply.2 (Prod.ext rfl ((Equiv.eq_symm_apply _).2 y.symm))) rfl]
    refine ⟨by simp only [up, OP.calls, e, List.length_cons, (ih _).1], fun D => List.forall_mem_cons.2 ⟨⟨_, (ideal π hJ).calls_log ω (up π (.ask q k)) D _ (.head _), s.1⟩, ?_⟩⟩
    simp only [up, Ideal.log, e]; exact (ih _).2 _
theorem cph_unif : IOP.Bal 1 (cph π hJ) := (bal_restrict (V := Equiv.Perm Out) Sum.inl Sum.inl_injective).equiv (.refl _) (.refl _)
/-- a program over the cipher's forward direction -/
def fw : OP In Out β → OP Qc (In × Out) β
  | .ret a => .ret a
  | .ask z k => .ask (.inl z) fun g => fw (k g.2)
theorem fw_calls (C) (p : OP In Out β) : ((fw p).calls (pair C)).map (·.2) = p.calls (fwd C) := by
  induction p with
  | ret => rfl
  | ask z k ih => exact congrArg (_ :: ·) (ih _)
end BlakeCipher
theorem OP.calls_bind {A C α β : Type} (f : A → C) (p : OP A C α) (k : α → OP A C β) : (p.bind k).calls f = p.calls f ++ (k (p.run f)).calls f := by
  induction p with
  | ret => rfl
  | ask z k ih => exact congrArg (_ :: ·) (ih _)
namespace ByteImages.FOneLane.Im
open TowerProofs.BlakeCipher SliceQuantum Bt Nt TShort
open Leaf (Dg)
variable {I : Im} {t : TShort} (h : t.Ok) (s : I.Sound t) {β : Type} {Q : ℕ}
include h s
/-- STEP G. A outputs a play x.1 of the game g with the evidence of its blocks; Q counts the calls of A and of the check. But for Q 2^-132 + Q^2 2^-257, if the check accepts and g is won on the listed items,
it is won on the same bare leaves and on leaf tables and batches decoded from the calls. -/
theorem playG (ptr pa) (g : β → Game) (A : OP In Out (β × List ByteArray × List (ℕ × List Dg × ByteArray))) : let V := fun x : β × _ => I.block (I.pre ptr pa) x.2.1 x.2.2
    (∀ G, ((A.bind V).calls G).length ≤ Q) → PrU (fun G : In → Out => let x := A.run G; (V x).run G = true ∧ (g x.1).1 (· ∈ x.2.1.map itemB ++ x.2.2.flatMap (·.2.1)) ∧
      ¬ ∃ ω L W, GSeal.gv ω = G ∧ I.Got t (GSeal.ideal.log ω (GSeal.up (A.bind V)) ∅) x.2.2 L W ∧ (g x.1).1 fun y => (I.Bare RealK x.2.1 y ∨ t.EvBase RealK L y) ∨ I.EvB RealB W y) ≤ Q * (1 / 2 ^ 132) + Q ^ 2 / 2 ^ 257 := by
  intro V hQ
  refine (PrU_le GSeal.ideal GSeal.gv_unif _).trans ((Ideal.Pr_mono _ fun ω ⟨a, b, n⟩ k => n ⟨ω, ?_⟩).trans (stepG h (GSeal.up (A.bind V)) fun ω => (GSeal.up_ok ω _).1 ▸ hQ _))
  obtain ⟨L, W, x, z⟩ := s.downG k _ _ _ _ (a ▸ OP.runs_of_calls _ _ fun c m => (GSeal.up_ok ω (A.bind V)).2 ∅ c (OP.calls_bind .. ▸ List.mem_append_right _ m))
  exact ⟨L, W, rfl, x, z _ b⟩
/-- STEP H on bytes. A asks C both ways and outputs a list and a batch; Q ≤ 2^129 counts the calls of A and of the check. But for NF.b1 (1/2^132) (5/6) Q, if the check accepts under C, every member has a decoded leaf that passes on true Keccak calls. -/
theorem playH (q0 : Q ≤ 2 ^ 129) (A : OP Qc (In × Out) (List Dg × ByteArray)) : let P := A.bind fun x => fw (I.batch x.1 x.2)
    (∀ C, (P.calls (pair C)).length ≤ Q) → PrU (fun C : Cph => let x := A.run (pair C); (I.batch x.1 x.2).run (fwd C) = true ∧
      ¬ ∃ ω f, cph t.π (hJ h.1) ω = C ∧ t.Dec ((ideal t.π (hJ h.1)).log ω (up t.π P) ∅) 0 f ∧ ∀ J y, x.1[J]? = some y → t.Row RealK y (f J)) ≤ NF.b1 (1 / 2 ^ 132) (5 / 6) Q := by
  intro P hQ
  refine (PrU_le _ (cph_unif t.π (hJ h.1)) _).trans ((Ideal.Pr_mono _ fun ω ⟨a, n⟩ k => n ⟨ω, ?_⟩).trans ((s.ladder h q0).2.1 (up t.π P) fun ω => (up_ok _ _ ω _).1 ▸ hQ _))
  refine (k.2 _ _ (a ▸ OP.runs_of_calls _ _ fun c m => ?_)).imp fun _ x => ⟨rfl, x⟩
  obtain ⟨c, u, rfl⟩ := List.mem_map.1 (fw_calls .. ▸ m)
  exact (up_ok _ _ ω P).2 ∅ c (OP.calls_bind .. ▸ List.mem_append_right _ u)
#print axioms playG
#print axioms playH
end ByteImages.FOneLane.Im
end TowerProofs
