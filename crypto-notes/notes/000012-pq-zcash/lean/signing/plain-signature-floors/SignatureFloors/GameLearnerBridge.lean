-- Part of the proof of the length bounds (definitions in ExperimentDefinitions).
import SignatureFloors.ReadersAndLearner
import SignatureFloors.InvariantBounds
/-! Bridge from the game to the abstract finite space of the learner; the chain of Lam sets is readable. -/
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
open CellLearner
variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
variable {tok : Finset ℕ}

abbrev CellLearner.Dat (X Y M S : Type) (k : ℕ) := M × S × List (X × Y) × Fin 3 × (X → Option (Fin k))
abbrev CellLearner.Info (X Y M PK S : Type) (pa : Par) := PK × (pa.Idx → Option (CellLearner.Dat X Y M S pa.k))

namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S) {pa : Par}

def datR (r : R0) (f : X → Y) {k : ℕ} (c : Cell X M R k) : Dat X Y M S k :=
  (c.1.1, (sc.Sign (sc.sk r f) c.1.1 c.1.2).run f,
    ((sc.verT r f c.1 f).calls f).map (fun x => (x, f x)), c.2)
/-- what the forger holds after signing and verifying all slots -/
def infoR (ω : (Om X Y M R0 R pa)) : Info X Y M PK S pa := (sc.pkO ω, fun a => some (sc.datR ω.1 ω.f (ω.cell a)))
def msgsR (ω : (Om X Y M R0 R pa)) : List M := (((univ : Finset pa.Idx).toList.map fun a => (ω.cell a).1.1)).reverse
lemma msgsR_len (ω : (Om X Y M R0 R pa)) : (msgsR ω).length = pa.t + pa.nw := by
  rw [msgsR, List.length_reverse, List.length_map, length_toList, card_univ, card_Idx]

lemma win_qL {α : Type} (pk : PK) (ms : List M) (k : α → Late X Y M S) (f : X → Y) :
    ∀ t : Q X Y α, sc.winLate pk ms (qL t k) f = sc.winLate pk ms (k (t.run f)) f
  | .ret _ => rfl
  | .ask x k' => win_qL pk ms k f (k' (f x))

def phR (pk : PK) (fn : (pa.Idx → Option (Dat X Y M S pa.k)) → Late X Y M S) :
    List pa.Idx → (pa.Idx → Option (Dat X Y M S pa.k)) → Early X Y M S
  | [], acc => .late (fn acc)
  | a :: as, acc => .coin M (Law.unif M) fun m => .sign m fun s => qE (sc.Ver pk m s) fun tr =>
      .coin _ ((Law.unif (Fin 3)).prod (labs X pa.k pa.v)) fun co =>
        phR pk fn as (Function.update acc a (some (m, s, tr, co)))

lemma phR_ok (h : sc.Hyp pa) (pk : PK) (fn) (T : ℕ) (hf : ∀ b, (fn b).Plain ∧ (fn b).Calls T) :
    ∀ (as : List pa.Idx) acc, (sc.phR pk fn as acc).Plain ∧
      (sc.phR pk fn as acc).Calls as.length (as.length * pa.v + T)
  | [], acc => by simpa [phR, Early.Calls, Early.Plain] using hf acc
  | a :: as, acc => ⟨fun m s => qE_plain _ fun _ _ => (phR_ok h pk fn T hf as _).1,
      fun m => ⟨by simp, fun s => by
        rw [List.length_cons, show (as.length + 1) * pa.v + T = pa.v + (as.length * pa.v + T) by ring]
        exact qE_calls (h.bd.ver _ _ _) fun _ _ => (phR_ok h pk fn T hf as _).2⟩⟩

lemma win_phR (r : R0) (f : X → Y) (fn) : ∀ (as : List pa.Idx) acc ms, as.Nodup →
    sc.winEarly (sc.sk r f) (sc.pk r f) f (sc.phR (sc.pk r f) fn as acc) ms =
      (Law.pi fun _ : pa.Idx => sc.cellLaw pa.k pa.v).E fun c =>
        sc.winLate (sc.pk r f) ((as.map fun a => (c a).1.1).reverse ++ ms)
          (fn fun a => if a ∈ as then some (sc.datR r f (c a)) else acc a) f
  | [], acc, ms, _ => by simp [phR, winEarly]
  | a :: as, acc, ms, hn => by
      obtain ⟨ha, hn⟩ := List.nodup_cons.1 hn
      rw [pi_update _ a]
      simp only [phR, winEarly, win_qE, win_phR r f fn as _ _ hn]
      conv_rhs => rw [cellLaw, Law.E_prod, rho, Law.E_prod]
      congr 1; funext m; congr 1; funext r'; congr 1; funext co; congr 1; funext c
      congr 1
      · have : (as.map fun b => (Function.update c a ((m, r'), co) b).1.1) = as.map fun b => (c b).1.1 :=
          List.map_congr_left fun b hb => by
            rw [Function.update_of_ne (fun e : b = a => ha (e ▸ hb))]
        simp [this]
      · congr 1; funext b
        by_cases hb : b = a
        · subst hb; simp [ha, datR, verT]
        · simp [hb]

theorem bridgeR (h : sc.Hyp pa) (fn : Info X Y M PK S pa → Late X Y M S) (T : ℕ)
    (hf : ∀ b, (fn b).Plain ∧ (fn b).Calls T) : ∃ A : PK → Early X Y M S,
    (∀ k, (A k).Plain ∧ (A k).Calls (pa.t + pa.nw) ((pa.t + pa.nw) * pa.v + T)) ∧
    sc.adv A = (sc.PO pa).E fun ω => sc.winLate (sc.pkO ω) (msgsR ω) (fn (sc.infoR ω)) ω.f := by
  refine ⟨fun k => sc.phR k (fun b => fn (k, b)) univ.toList fun _ => none, fun k => ?_, ?_⟩
  · have := sc.phR_ok h k (fun b => fn (k, b)) T (fun b => hf _) univ.toList fun _ => none
    rwa [length_toList, card_univ, card_Idx] at this
  · rw [PO_E, adv, EW]
    congr 1; funext r; congr 1; funext f
    rw [sc.win_phR r f _ _ _ _ (nodup_toList _)]
    simp only [mem_toList, mem_univ, if_true, List.append_nil]
    rfl

lemma infoR_eq {ω ω' : (Om X Y M R0 R pa)} (h : sc.infoR ω' = sc.infoR ω) : sc.pkO ω' = sc.pkO ω ∧ ∀ a,
    (sc.TT ω' (ω'.cell a).1 = sc.TT ω (ω.cell a).1 ∧ (ω'.cell a).2.1 = (ω.cell a).2.1) ∧
      sc.Vr ω' (ω'.cell a).1 = sc.Vr ω (ω.cell a).1 := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  refine ⟨h1, fun a => ?_⟩
  have h3 := Option.some.inj (congrFun h2 a)
  simp only [datR, Prod.mk.injEq] at h3
  obtain ⟨e1, e2, e3, e4⟩ := h3
  have e5 := congrArg (List.map Prod.fst) e3
  simp only [List.map_map, Function.comp_def, List.map_id'] at e5
  have hV : sc.Vr ω' (ω'.cell a).1 = sc.Vr ω (ω.cell a).1 := by simp only [Vr, V, e5]
  refine ⟨⟨?_, by rw [e4]⟩, hV⟩
  simp only [TT, Prod.mk.injEq]
  refine ⟨e1, e2, Om.tab_eq.2 ⟨hV, fun x hx => ?_⟩⟩
  rw [e5] at e3
  exact (Prod.mk.inj (List.map_inj_left.1 e3 x (List.mem_toFinset.1 hx))).2

lemma infoR_setf (ω : (Om X Y M R0 R pa)) (g : X → Y) (h : ∀ x ∈ sc.dom ω fun _ => True, g x = ω.f x) :
    sc.infoR (ω.setf g) = sc.infoR ω ∧ (sc.dom (ω.setf g) fun _ => True) = sc.dom ω fun _ => True := by
  obtain ⟨a1, a2, a3, a4, -⟩ := sc.dom_congr (ω := ω) (ω' := ω.setf g) (fun _ => True) rfl
    (fun _ _ => rfl) h
  refine ⟨Prod.ext a1 (funext fun a => ?_), a3⟩
  obtain ⟨b1, -, -⟩ := a4 a trivial
  simp only [TT, Prod.mk.injEq] at b1
  have hT : sc.verT ω.1 g (ω.cell a).1 g = sc.verT ω.1 ω.f (ω.cell a).1 ω.f := by
    have e1 : sc.pk ω.1 g = sc.pk ω.1 ω.f := a1
    have e2 := b1.2.1
    simp only [Om.setf_fst, Om.setf_f] at e2
    simp only [verT, e1, e2]
  have hv : ∀ x ∈ (sc.verT ω.1 ω.f (ω.cell a).1 ω.f).calls ω.f, g x = ω.f x := fun x hx =>
    (Om.tab_eq.1 b1.2.2).2 x (List.mem_toFinset.2 hx)
  simp only [infoR, datR, Om.setf_fst, Om.setf_f, Om.setf_cell, hT, (Q.congr _ hv).2,
    Option.some.injEq, Prod.mk.injEq, true_and, and_true]
  exact ⟨b1.2.1, List.map_congr_left fun x hx => by rw [hv x hx]⟩

def LLR (n : ℕ) (ω : (Om X Y M R0 R pa)) : Finset X := univ.biUnion fun a => sc.Lhat (sc.St pa tok n) ω (ω.cell a).1

lemma Lam_LLR (n : ℕ) (ω : (Om X Y M R0 R pa)) (a) {U} (h : U ∈ small pa.k (sc.Vr ω (ω.cell a).1)) :
    (sc.St pa tok n).Lam ω U ⊆ sc.LLR (tok := tok) n ω :=
  (subset_biUnion_of_mem _ h).trans
    (subset_biUnion_of_mem (fun a => sc.Lhat (sc.St pa tok n) ω (ω.cell a).1) (mem_univ a))

lemma Lam0_LLR (h : sc.Hyp pa) (n : ℕ) (ω : (Om X Y M R0 R pa)) : (sc.St pa tok n).Lam ω ∅ ⊆ sc.LLR (tok := tok) n ω :=
  sc.Lam_LLR n ω (.inr (⟨0, h.hS⟩, .inr ⟨0, h.hN⟩)) (by simp [small])

lemma O_LLR (h : sc.Hyp pa) (s : Fin pa.S) (ω : (Om X Y M R0 R pa)) :
    (sc.St pa tok s).O ω (sc.Cl (sc.St pa tok s) s ω) ⊆ sc.LLR (tok := tok) s ω := by
  refine biUnion_subset.2 fun U hU => ?_
  rcases mem_insert.1 hU with rfl | hU
  · exact sc.Lam0_LLR h s ω
  · obtain ⟨j, -, hj⟩ := mem_biUnion.1 hU
    exact sc.Lam_LLR s ω _ ((sc.inv h tok s s.2.le).leak_mem hj).2.2.2

lemma LLR_card (h : sc.Hyp pa) {n : ℕ} (hn : n ≤ pa.S) (ω : (Om X Y M R0 R pa)) :
    ((sc.LLR (tok := tok) n ω).card : ℝ) ≤ pa.sz0 + (pa.t + pa.nw) * (pa.v + 1) ^ pa.k * pa.sz1 := by
  have hi := sc.inv h tok n hn
  have he := h.eL
  have hn' : (n : ℝ) ≤ pa.S := by exact_mod_cast hn
  have hz : 0 ≤ pa.sz1 := by unfold Par.sz1; positivity
  set st := sc.St pa tok n
  have h1 : sc.LLR (tok := tok) n ω ⊆ st.Lam ω ∅ ∪ univ.biUnion fun a =>
      (small pa.k (sc.Vr ω (ω.cell a).1)).biUnion fun U => st.Lam ω U \ st.Lam ω ∅ := by
    intro x hx
    simp only [LLR, Lhat, mem_biUnion, mem_union, mem_sdiff] at hx ⊢
    obtain ⟨a, ha, U, hU, hx⟩ := hx
    by_cases h0 : x ∈ st.Lam ω ∅
    · exact Or.inl h0
    · exact Or.inr ⟨a, ha, U, hU, hx, h0⟩
  have h2 := (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    (card_biUnion_le.trans (sum_le_sum fun a _ => card_biUnion_le)) _))
  refine le_trans (Nat.cast_le.2 h2) ?_
  push_cast
  refine add_le_add ((hi.size0 ω).trans (by unfold Par.sz0; gcongr)) ?_
  refine (sum_le_card_nsmul _ _ ((pa.v + 1) ^ pa.k * pa.sz1) fun a _ => ?_).trans
    (by rw [card_univ, card_Idx, nsmul_eq_mul]; push_cast; exact le_of_eq (by ring))
  refine (sum_le_card_nsmul _ _ pa.sz1 fun U hU =>
    (hi.size1 ω U (mem_filter.1 hU).2).trans (by unfold Par.sz1; gcongr)).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hz
  exact_mod_cast (card_small _ _).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right (sc.Vr_card h _ _) 1) _)

theorem LLR_read (h : sc.Hyp pa) {n T0 : ℕ} (hn : n ≤ pa.S)
    (hT : pa.sz0 + (pa.t + pa.nw) * (pa.v + 1) ^ pa.k * pa.sz1 ≤ T0) :
    Stop Om.f sc.infoR (sc.LLR (tok := tok) (pa := pa) n) ∧ Readable Om.f sc.infoR (sc.LLR (tok := tok) (pa := pa) n) T0 := by
  refine chain_read (sc.LLR (tok := tok)) n T0 (fun ω ω' e => ?_) (fun j hj ω ω' e hv => ?_) (fun j hj ω => ?_)
    fun ω => by exact_mod_cast (sc.LLR_card (tok := tok) h hn ω).trans hT
  · have e2 := fun a => ((sc.infoR_eq e).2 a).2
    simp only [LLR, Lhat, St, Seen0, e2]
  · obtain ⟨e1, e2⟩ := sc.infoR_eq e
    let s : Fin pa.S := ⟨j, by omega⟩
    have hi : sc.Inv (sc.St pa tok s) s := sc.inv h tok j (by omega)
    have p1 := hi.hist ω ω' e1 (fun a _ => (e2 a).1) fun x hx => hv x (sc.Lam0_LLR h j ω hx)
    have p2 := hi.PubN_of (x := sc.pick (sc.St pa tok s) s) p1 (fun a _ => (e2 a).1) fun y hy => hv y (by
      rcases mem_union.1 hy with hy | hy <;> obtain ⟨i, -, hi⟩ := mem_biUnion.1 hy <;>
        exact mem_biUnion.2 ⟨_, mem_univ _, hi⟩)
    refine biUnion_congr rfl fun a _ => ?_
    refine biUnion_congr (by rw [(e2 a).2]) fun U hU => ?_
    rw [(e2 a).2] at hU
    have := hi.next_Lam U p2 fun y hy => hv y (sc.Lam_LLR j ω a hU hy)
    have e3 : sc.St pa tok (j + 1) = _ := sc.St_succ tok s
    rw [e3]; exact this
  · exact biUnion_mono fun a _ => biUnion_mono fun U _ => sc.Lam_le hj ω U

lemma sig_setf (h : sc.Hyp pa) (s : Fin pa.S) (ω : (Om X Y M R0 R pa)) (g : X → Y)
    (hg : ∀ x ∈ (sc.dom ω fun _ => True) ∪ (sc.St pa tok s).O ω (sc.Cl (sc.St pa tok s) s ω), g x = ω.f x) :
    sc.sig (sc.St pa tok s) s (ω.setf g) = sc.sig (sc.St pa tok s) s ω := by
  have hi := sc.inv h tok s s.2.le
  set st := sc.St pa tok s
  have hO : ∀ x ∈ st.O ω (sc.Cl st s ω), g x = ω.f x := fun x hx => hg x (mem_union_right _ hx)
  obtain ⟨-, -, -, -, a5⟩ := sc.dom_congr (ω := ω) (ω' := ω.setf g) (fun _ => True) rfl
    (fun _ _ => rfl) fun x hx => hg x (mem_union_left _ hx)
  obtain ⟨-, -, a6⟩ := a5 fun _ => trivial
  have hC : sc.CC st s (ω.setf g) = sc.CC st s ω := hi.CC_hist rfl (fun _ _ => rfl) fun x hx => by
    rcases mem_union.1 hx with hx | hx
    · exact hg x (mem_union_left _ (sc.dom_mono ω (fun _ _ => trivial) hx))
    · exact hO x (mem_biUnion.2 ⟨∅, mem_insert_self _ _, hx⟩)
  have hCl : sc.Cl st s (ω.setf g) = sc.Cl st s ω := by
    refine biUnion_congr rfl fun j hj => ?_
    obtain ⟨b1, b2⟩ := a6 (.inr (s, .inl j)) trivial
    have hs : sc.leak st ω (ω.pool s j) ⊆ sc.Cl st s ω :=
      subset_biUnion_of_mem (fun j => sc.leak st ω (ω.pool s j)) hj
    change sc.leak st (ω.setf g) (ω.cell (.inr (s, .inl j))) = sc.leak st ω (ω.cell (.inr (s, .inl j)))
    rw [Om.pool_eq] at hs
    generalize ω.cell (.inr (s, .inl j)) = c at b1 b2 hs
    unfold leak at hs ⊢
    by_cases g1 : sc.good ω c.1
    · rw [if_pos g1] at hs
      rw [if_pos g1, if_pos (b2.2 g1), b1]
      by_cases g2 : c.2.1 = 1
      · rw [if_pos g2] at hs
        rw [if_pos g2, if_pos g2]
        exact hi.pistop ω (ω.setf g) _ hC (by
          rw [(sc.hist_eq (sc.hist_congr (ω := ω) (ω' := ω.setf g) (A := fun _ => True) rfl (fun _ _ => rfl)
            (fun x hx => hg x (mem_union_left _ hx)) fun _ => trivial)).1]) fun x hx => hO x (O_mono st ω hs hx)
      · rw [if_neg g2, if_neg g2]
    · rw [if_neg g1, if_neg fun e => g1 (b2.1 e)]
  rw [sig, hCl]
  exact hi.view_eq _ hC hO
end Scheme
end PlainSigFloors
