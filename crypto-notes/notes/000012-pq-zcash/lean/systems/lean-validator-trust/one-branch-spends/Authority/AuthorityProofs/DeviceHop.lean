import Authority.AuthorityProofs.ValidatorParts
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
theorem hop45_of {W : Warden} (z : ∀ c fl r g bs, W.run c fl r g bs ≠ none → (W.dev fl).Z (W.hm fl)) : Hop45 W := fun U X => by
  rw [World.thf, World.thf, X.pr_eq, X.pr_eq]
  refine congrArg _ (funext fun r => congrArg _ (funext fun k => ?_))
  by_cases d : (W.dev X.files).Z (W.hm X.files)
  · choose e he using d
    let co := fun (L : Luck) (i : Fin 3) => (L.ans i).out [416, 816, 222][i] 1
    let φ : Req U → Luck ≃ Luck := fun q =>
      ⟨fun L => {L with sy := e (k q.u).1 q.k (co L 0) (co L 1) (co L 2) L.sy}, fun L => {L with sy := (e (k q.u).1 q.k (co L 0) (co L 1) (co L 2)).symm L.sy},
        fun L => congrArg (fun s => {L with sy := s}) (Equiv.symm_apply_apply _ _), fun L => congrArg (fun s => {L with sy := s}) (Equiv.apply_symm_apply _ _)⟩
    have p : ∀ σ, X.play 4 r k σ = X.play 5 r k (Equiv.piCongrRight φ σ) := fun σ =>
      congrArg (fun t => Play.mk _ _ _ _ (.ask [] none fun _ => Pg.play t _)) (funext₂ fun q f => (press45 _ q _ (he _ _ _ _ _ _) f).symm)
    simp only [p]
    exact Core.E_equiv (Equiv.piCongrRight φ) fun σ => (Core.U (Tape X.T)).P fun ω => (X.play 5 r k σ).Thf ((X.play 5 r k σ).eff ω)
  · have n : ∀ n σ (ω : Tape X.T), (X.play n r k σ).Thf ω ↔ False := fun n σ ω => iff_false_intro fun x => d (z _ _ _ _ _ x.1)
    simp only [n]
theorem dev_Z {T : ApTab} {hm} (t : T.test hm) : T.dev.Z hm := fun x k c0 c1 c2 =>
  have w := ApprovalWords.wires_holds t x.2 k.2; have pl := ApprovalWords.places_ok c2
  (ApprovalWords.z1' _ _ _ c0 c1 _ (ApprovalWords.test_ok t).1 (by rw [Array.length_toList, w.1]; decide) w.2 pl.2.1 pl.1 pl.2.2).imp fun _ h s => (h s).symm
theorem hop45 : Hop45 theW := hop45_of fun _ _ _ _ _ e => dev_Z (Bool.and_eq_true_iff.1 (okN (okW e)).2.1).2
end ByteValidator
#print axioms ByteValidator.hop45
