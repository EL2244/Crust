import ServiceChild.HonestDecode
/-! The child's closed instance: on the log of the honest provers' real calls (the one log of the recursive design's instance, in the child's bundles) the good event AllSK holds. -/
set_option linter.deprecated false
namespace CompiledCircuits.ServiceLog
open TowerField TowerProofs TowerProofs.CellExtract CompiledCircuits.IndexedVerifierText RecursiveGate RecursiveGate.HonestCodewords LedgerRules.ChainCircuits List
open CompiledCircuits.ServiceTables hiding In
open CompiledCircuits.HiddenVerifierText (Bd On)
local notation "ψ" => RecursiveVerifier.ProductDecider.φ
variable {σ s : ℕ → K}
theorem look_eq : ∀ {b : Bd} {c}, On σ b → (b.lookup c).isSome = true → σ c = look b c
  | y :: b, c, o, h => by
    unfold look at *; rw [lookup_cons] at h ⊢; split at h
    exacts [(beq_iff_eq.1 ‹_›).symm ▸ o _ (.head _), look_eq (fun e m => o e (.tail _ m)) h]
def Ag (σ s : ℕ → K) (r : List ServiceOpening.Ro) : Prop := ∀ x ∈ r, ∀ c ∈ x.1 ++ range' (256 * x.2.b + 180) 4, σ c = s c
theorem cvX_eq {r} (h : Ag σ s r) : ServiceOpening.cvs σ r = (cvX s r).map ψ := by
  rw [cvX, map_map]; exact map_congr_left fun x m => by rw [IndexedVerifierText.cw, map_congr_left fun c u => h x m c (mem_append_right _ u)]; rfl
theorem rcX_eq : ∀ l C r, Ag σ s r → ServiceOpening.rcd σ (C.map (·.map ψ)) l r = ((rcX s C l r).1.map (·.map ψ), (rcX s C l r).2)
  | f :: l, C, _ :: _ :: r, h => by
    have h : Ag σ s r := fun x m => h x (.tail _ (.tail _ m))
    rw [ServiceOpening.rcd, rcX, ← rcX_eq l _ _ fun x m => h x (mem_of_mem_drop m), cvX_eq fun x m => h x (mem_of_mem_take m), map_append]; rfl
  | _, _, [], _ => by simp only [ServiceOpening.rcd, rcX]; rfl
  | [], _, x :: _, h | _ :: _, _, [x], h => congrArg (Prod.mk _) (map_congr_left fun c u => h x (.head _) c (mem_append_left _ u))
variable {E : Array Cx} {find : UInt64 → ℕ} {pk : W4} {P : List Pf}
theorem one_ok {t p a D cl} (H : Lst E find D cl) (h : oneB E find pk t p = true) (b : bndX t.sp p.c.reverse ⊆ a) (o : On σ a) : let x := (pc t).map σ
    ∃ f, DecU [AgreeCount.u1, AgreeCount.s2] AgreeCount.u0 64 6 54 ((rts (hf t) (p.c.map zc)).mapIdx ((hf t).fmt.tab D ())) (x, ServiceOpening.recOf σ (rounds t.sp [])) f ∧ (ChildRows.tabOf 12 pk x ((RH pk).W f)).Holds := by
  simp only [oneB, Bool.and_eq_true, decide_eq_true_eq, all_eq_true, forall_mem_append] at h
  obtain ⟨⟨⟨⟨-, u, v⟩, m⟩, d⟩, k⟩ := h; replace o : On σ _ := fun e m => o e (b m)
  have g : Ag σ _ ((rounds t.sp []).drop 345) := fun x m c n => look_eq o (v c (mem_flatMap.2 ⟨x, m, n⟩))
  rw [map_congr_left fun c n => look_eq o (u c n), ServiceOpening.recOf, cvX_eq (r := ServiceTables.sl ..) fun x m => g x (mem_of_mem_drop (mem_of_mem_take m))]
  erw [rcX_eq _ [_] _ fun x m => g x (mem_of_mem_drop m)]
  exact ⟨_, decB_ok H d m, tab_eq pk _ ▸ hold_ok k⟩
attribute [local irreducible] text zs IndexedVerifierText.go okS checkAsk IndexedVerifierText.check ServiceOpening.okH ServiceOmPolys.omOk ServiceOpening.recOf DecU in
/-- The instance -/
theorem allSK (k : okAll (ServiceTables.chid pk) = true) (o : ServiceOmPolys.omOk (ServiceTables.SP pk) = true) (h : allB E find pk P = true) {F G} (s : Same (Calls F E find) G) : Cfg.AllSK pk G := fun h3 => ⟨fun z y y' ⟨c, a, b⟩ ⟨c', a', b'⟩ => by cases s.2.1 _ _ _ a a'; exact b.symm.trans b', fun w x => by
  obtain ⟨l, h⟩ := Bool.and_eq_true_iff.1 h; obtain ⟨cl, H⟩ := lst_of s l
  have c := checkAsk_sound h3; have e := c.2.2 w x.1 x.2.2
  obtain ⟨a, y, z⟩ := IndexedVerifierText.rows_ex (fun _ _ _ _ _ _ y z => (if_pos ⟨rfl, by omega⟩).mp y) c.1 x.1 x.2.1 x.2.2 fun _ => e.1
  obtain ⟨tr, n⟩ := z.acc (fn H) [] default rfl rfl fun _ => .start
  simp only [allT, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true_iff_forall_mem, all_eq_true, any_eq_true] at h
  obtain ⟨p, m, r, b⟩ := run_listed H h.1.1 h.1.2 (fun p m => by have := h.2 p m; simp only [oneB, Bool.and_eq_true] at this; exact this.1.1.1.1) n
  obtain ⟨f, d, u⟩ := one_ok H (h.2 p m) b y.1
  exact ⟨e.2, (fol k o e.1).1, f, ⟨tr, a, n, y.1, by rwa [DecW, Fmt.tabs, r]⟩, fun _ => u⟩⟩
#print axioms allSK
end CompiledCircuits.ServiceLog
