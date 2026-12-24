import Authority.AuthorityProofs.JoinInterface
import Authority.AuthorityProofs.Tree
import Authority.AuthorityProofs.ApprovalPlaces
import Authority.ApprovalTables.Validator
import Authority.AuthorityProofs.KeyPairWires
import Authority.AuthorityProofs.DeviceTop
/-! Modes 4 and 5 are equal (from Z1). -/
open Classical
set_option linter.deprecated false
namespace ByteValidator
open TapeTheorems
/-- A bijection of tapes turns the prover into expand. -/
def Device.Z (D : Device) (hm : Str) : Prop := ∀ (z k : Wd 32) c0 c1 c2, ∃ e : Wd 24426 ≃ Wd 24426, ∀ s, let x := D.core z k s.1
  D.expand (lk hm k (vk z)) c0 c1 c2 (e s).1 = (x.2.1 c0, x.2.2 c0 c1, (D.places c2).map x.1)
theorem look {f : ℕ → Str} {p} : ∀ {l : List ℕ}, p ∈ l → ((l.zip (l.map f)).lookup p).getD [] = f p
  | a :: l, h => by
    rw [List.map_cons, List.zip_cons_cons, List.lookup_cons]
    split
    · rw [eq_of_beq ‹(p == a) = true›]; rfl
    · exact look ((List.mem_cons.1 h).resolve_left (ne_of_beq_false ‹_›))
theorem press45 {α : Type} {U} {D : Device} {hm z tn Y} (L : Luck) (q : Req U) (s : Wd 24426) (h : let x := D.core z q.k L.sy
    let co := fun i : Fin 3 => (L.ans i).out [416, 816, 222][i] 1
    D.expand (lk hm q.k Y) (co 0) (co 1) (co 2) s = (x.2.1 (co 0), x.2.2 (co 0) (co 1), (D.places (co 2)).map x.1)) (e : List Str → Q α) :
    press D 5 hm z tn Y {L with sy := s} q e = press D 4 hm z tn Y L q e := by
  have a : ∀ (l o : List ℕ) (f t : ℕ → Str), ((l.filter (· ∈ o)).map fun p => t p ++ ((o.zip (o.map f)).lookup p).getD []) =
      (l.filter (· ∈ o)).map fun p => t p ++ f p := fun l o f t => List.map_congr_left fun p m => by rw [look (of_decide_eq_true (List.mem_filter.1 m).2)]
  have b : ∀ (o : List ℕ) (f : ℕ → Str) p (t u : Str), (if p ∈ o then H (frame 28 0 (t ++ ((o.zip (o.map f)).lookup p).getD [])) else u) =
      if p ∈ o then H (frame 28 0 (t ++ f p)) else u := fun o f p t u => if_ctx_congr .rfl (fun m => by rw [look m]) fun _ => rfl
  dsimp only at h
  simp only [press, Nat.reduceLT, Nat.reduceEqDiff, if_true, if_false, false_or, Nat.lt_irrefl, h, a, b]
theorem hop45_of {W : Warden} (d : ∀ h, (W.dev h).Z h) : Hop45 W := fun U X => by
  rw [World.thf, World.thf, X.pr_eq, X.pr_eq]
  refine congrArg _ (funext fun r => congrArg _ (funext fun k => (Law.E_comm _ _ _).trans (Eq.trans (Law.E_congr _ fun ω => ?_) (Law.E_comm _ _ _))))
  have p := fun n σ => Q.part_eq (fun z => World.rest r (World.Yn n k) z (World.dv n W k σ z.1)) X.first (fun _ => none) [] (.ofFn ω)
  simp only [Play.thf_iff, Play.fin, World.play, World.all_eq, Q.init]
  rcases e : X.first.part (fun _ => none) [] (.ofFn ω) with _ | ⟨z, g, ms, l⟩ <;> simp only [e, Option.elim] at p <;> simp only [p]
  · simp [Play.ThfS]
  choose e he using d z.1
  let co := fun (L : Luck) (i : Fin 3) => (L.ans i).out [416, 816, 222][i] 1
  let φ : Req U → Luck ≃ Luck := fun q =>
    ⟨fun L => {L with sy := e (k q.u).1 q.k (co L 0) (co L 1) (co L 2) L.sy}, fun L => {L with sy := (e (k q.u).1 q.k (co L 0) (co L 1) (co L 2)).symm L.sy},
      fun L => congrArg (fun s => {L with sy := s}) (Equiv.symm_apply_apply _ _), fun L => congrArg (fun s => {L with sy := s}) (Equiv.apply_symm_apply _ _)⟩
  have t : ∀ σ, World.dv (α := Out W.1) 4 W k σ z.1 = World.dv 5 W k (Equiv.piCongrRight φ σ) z.1 := fun σ =>
    funext₂ fun q f => (press45 _ q _ (he _ _ _ _ _ _) f).symm
  simp only [t]
  exact Core.E_equiv (Equiv.piCongrRight φ) fun σ => let s := l.foldl Ms.raw ⟨World.rest r (World.Yn 5 k) z (World.dv 5 W k σ z.1), g, ms⟩
    ind (Play.ThfS r (World.Yn 5 k) s.t.out s.g (s.ms.map fun z => (z.2.u, z.2.m)))
theorem dev_Z {T : ApTab} {hm} (t : T.test hm) : T.dev.Z hm := fun x k c0 c1 c2 =>
  have w := ApprovalWords.wires_holds t x.2 k.2; have pl := ApprovalWords.places_ok c2
  (ApprovalWords.z1' _ _ _ c0 c1 _ (ApprovalWords.test_ok t).1 (by rw [Array.length_toList, w.1]; decide) w.2 pl.2.1 pl.1 pl.2.2).imp fun _ h s => (h s).symm
attribute [local irreducible] ApTab.test ApTab.can in
theorem devOf_Z (hm) : (devOf hm).Z hm := by
  unfold devOf; dsimp only; split
  exacts [dev_Z ‹_›, fun _ _ _ _ _ => ⟨.refl _, fun _ => rfl⟩]
end ByteValidator
#print axioms ByteValidator.hop45_of
