import TowerBytes.EndTheorem
/-! A leaf in long form (its table of lanes) has a check that runs: Row is exactly 'long accepts'. So the evidence EvBase of the middle games is tested by a program. -/
namespace TowerProofs.KeccakPrograms
open SlotProgramsModel
variable (P : Prog) (ln pub : ℕ → TowerField.K)
def vs : ℕ → Array Q
  | 0 => #[]
  | n + 1 => let a := vs n; a.push (wv P ln pub (a.getD · 0) (P.w.getD n (.pub 0)))
def asks : List ℕ → OP KeccakPerm.S KeccakPerm.S Bool
  | [] => .ret true
  | c :: l => .ask (gate ln c).1 fun y => if y = (gate ln c).2 then asks l else .ret false
/-- wires in order, zero tests, fixed rows, then one call of the permutation a slot -/
def long : OP KeccakPerm.S KeccakPerm.S Bool := let v := vs P ln pub P.w.size
  if (∀ i ∈ P.az, v.getD i 0 = 0) ∧ ∀ r ∈ P.fx, SlotProgramsModel.q2 (xs ln r.1) (xs ln r.2.1) = r.2.2 then asks ln (List.range P.ncall) else .ret false
def Topo : Prop := (∀ (i : ℕ) c l p, P.w[i]? = some (Wire.sum c l p) → (∀ t ∈ l, t.2 < i) ∧ ∀ t ∈ p, t.1 < i ∧ t.2 < i) ∧ ∀ i ∈ P.az, i < P.w.size
variable {P ln pub}
theorem vs_get : ∀ n, (vs P ln pub n).size = n ∧ ∀ i < n, (vs P ln pub n).getD i 0 = wv P ln pub ((vs P ln pub i).getD · 0) (P.w.getD i (.pub 0))
  | 0 => ⟨rfl, nofun⟩
  | n + 1 => have ⟨a, b⟩ := vs_get n; ⟨by rw [vs, Array.size_push, a], fun i l => by rw [vs, ByteImages.gpush, a]; split; exacts [‹i = n› ▸ rfl, b i (by omega)]⟩
theorem wv_congr (h : Topo P) {i : ℕ} {x} (e : P.w[i]? = some x) {u v : ℕ → Q} (a : ∀ j < i, u j = v j) : wv P ln pub u x = wv P ln pub v x := by
  cases x with
  | sum c l p => have := h.1 i c l p e; rw [wv, wv, List.map_congr_left fun t m => congrArg (t.1, ·) (a _ (this.1 t m)), List.map_congr_left (g := Prod.map v v) fun t m => Prod.ext (a _ (this.2 t m).1) (a _ (this.2 t m).2)]
  | _ => rfl
theorem asks_iff {B} : ∀ l, (asks ln l).Runs B true ↔ ∀ c ∈ l, B (gate ln c)
  | [] => ⟨fun _ => nofun, fun _ => .ret⟩
  | c :: l => ⟨fun r => by cases r with | ask m r => dsimp only at r; split at r; exacts [List.forall_mem_cons.2 ⟨by subst_vars; exact m, (asks_iff l).1 r⟩, by cases r],
    fun h => .ask (y := (gate ln c).2) (h _ (.head _)) (by rw [if_pos rfl]; exact (asks_iff l).2 fun c m => h c (.tail _ m))⟩
theorem long_iff (h : Topo P) {B} : (long P ln pub).Runs B true ↔ (∃ val, P.Sat ln pub val) ∧ ∀ c < P.ncall, B (gate ln c) := by
  have g : ∀ (i : ℕ) x, P.w[i]? = some x → (vs P ln pub P.w.size).getD i 0 = wv P ln pub ((vs P ln pub P.w.size).getD · 0) x := fun i x e => by
    have l := (Array.getElem?_eq_some_iff.1 e).1
    rw [(vs_get _).2 i l, Array.getD_eq_getD_getElem?, e]; exact wv_congr h e fun j k => ((vs_get _).2 j k).trans ((vs_get _).2 j (k.trans l)).symm
  unfold long; dsimp only; split
  · next u => rw [asks_iff]; exact ⟨fun k => ⟨⟨_, g, u⟩, fun c l => k c (List.mem_range.2 l)⟩, fun k c m => k.2 c (List.mem_range.1 m)⟩
  · next u =>
    refine ⟨fun r => (by cases r), fun ⟨⟨v, s⟩, _⟩ => (u ⟨fun i m => .trans ?_ (s.2.1 i m), s.2.2⟩).elim⟩
    have := h.2 i m; clear m
    induction i using Nat.strong_induction_on with
    | _ i ih => have e := Array.getElem?_eq_getElem this; rw [g _ _ e, s.1 _ _ e]; exact wv_congr h e fun j k => ih j k (k.trans this)
end TowerProofs.KeccakPrograms
namespace TowerProofs.ByteImages
theorem rngK_topo {b v K} (h : rngK b v K = true) : KeccakPrograms.Topo K.P := by
  simp only [rngK, Bool.and_eq_true] at h
  refine ⟨fun i c l p e => ?_, fun i m => of_decide_eq_true (List.all_eq_true.1 h.1.1.2 i m)⟩
  simpa using Array.all_eq_true_iff_forall_mem.1 h.1.1.1.1.1.1.2 (_, i) (Array.mem_zipIdx_iff_getElem?.2 e)
attribute [local irreducible] rngK SliceQuantum.tasks in
/-- on an image that passes, a lane table is evidence iff the long check of its lane accepts it -/
theorem FTwoLanes.row_long {σ τ ρ : Type} {I : FTwoLanes.Im} {a : ListProofImage.Ad σ} {f} {aL : ℕ → SliceQuantum.AdL τ ρ} {row pin} (o : I.okDisj a f aL row pin = true) {j} (l : j < 2) (B y ln) :
    ((I.tLanes a f).lf j).Row B y ln ↔ (KeccakPrograms.long (I.kp j).P ln (y.l.getD · 0)).Runs B true := by
  have h := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 o).1).2
  simp only [hdLanes, Bool.and_eq_true, List.all_cons] at h
  rw [KeccakPrograms.long_iff (show KeccakPrograms.Topo (I.kp j).P from match j, l with | 0, _ => rngK_topo h.1.1.1.2.2.1.2 | 1, _ => rngK_topo h.1.1.1.2.2.2.1.2), SliceQuantum.Lf.Row, (FTwoLanes.kp_eq I j l).2]
#print axioms FTwoLanes.row_long
end TowerProofs.ByteImages
