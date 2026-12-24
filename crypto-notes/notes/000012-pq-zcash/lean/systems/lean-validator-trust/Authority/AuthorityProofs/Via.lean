import Authority.ApprovalTables.Plain
import Authority.AuthorityProofs.JoinInterface
import Authority.AuthorityProofs.Tree
import Validator.ValidatorProofs.Same
/-! All clauses pass through a reader of files. -/
namespace ByteValidator
variable {W : Warden} {Y : Type} (f : Y → W.Files)
theorem read_via : Seal.Read (W.via f).1 = Seal.Read W.1 := read_same rfl rfl rfl
def PartsZ.via (R : PartsZ W) : PartsZ (W.via f) := {R with
  L := {R.L with know := R.L.know}
  Sound := fun c x => R.Sound c (f x)
  few := fun c x => R.few c (f x)
  glue := fun c x => by rw [read_via]; exact R.glue c (f x)}
theorem Few.via (h : Few W.1) : Few (W.via f).1 := .same (V' := W.1) rfl rfl rfl rfl h
theorem Reals.via (h : Reals W.1) : Reals (W.via f).1 := fun c x => h c (f x)
theorem Always.via (h : Always W.1) : Always (W.via f).1 := fun c x => h c (f x)
theorem Q.bind_bind {α β γ : Type} (a : α → Q β) (b : β → Q γ) : ∀ t : Q α, (t.bind a).bind b = t.bind fun x => (a x).bind b
  | .done _ => rfl
  | .ask p n k => congrArg (Q.ask p n) (funext fun y => bind_bind a b (k y))
theorem Q.go_map {α β : Type} (h : α → β) : ∀ l (t : Q α) g, (t.bind fun o => .done (h o)).go l g = (t.go l g).bind fun o => .done (h o)
  | [], .done _, _ | [], .ask .., _ | _ :: _, .done _, _ => rfl
  | _ :: l, .ask _ _ k, _ => go_map h l (k _) _
section
variable {f} {U T : ℕ} {P : Play W.1 U} {P' : Play (W.via f).1 U} (e : P.t = P'.t.bind fun o => .done ⟨o.c, f o.files, o.bs, o.N⟩) (ω : Tape T)
include e
theorem next_via : P.next = P'.next := funext fun l => by
  rw [Play.next, Play.next, e, Q.go_map]; cases P'.t.go l _ <;> rfl
theorem G_via : ∀ n, P.G ω n = P'.G ω n
  | 0 => rfl
  | n + 1 => funext fun p => by rw [Play.G, Play.G, G_via n, Play.pt, Play.pt, next_via e]
theorem ends_via (r : P.r = P'.r) {α : Type} (A : α → Prop) (E : List Str → Report → α → Prop) :
    (∃ o R x, A x ∧ P'.Ends ω o R ∧ E o.bs R x) ↔ ∃ o R x, A x ∧ P.Ends ω o R ∧ E o.bs R x := by
  simp only [Play.Ends, e, Q.go_map, G_via e, r]
  cases P'.t.go (.ofFn ω) _
  · constructor <;> rintro ⟨_, R, x, a, ⟨⟨⟩, y⟩, z⟩ <;> exact ⟨_, R, x, a, ⟨rfl, y⟩, z⟩
  · constructor <;> rintro ⟨_, _, _, _, ⟨⟨⟩, -⟩, -⟩
end
theorem Takes.via (h : Takes W) : Takes (W.via f) := fun c x w z tn L g0 a b d k => (h c (f x) w z tn L g0 a b d k).imp fun cl => le_of_eq_of_le (by
  refine congrArg Pr (funext fun r => ?_)
  extract_lets t' P' p t P
  have e : P.t = P'.t.bind fun o => .done ⟨o.c, f o.files, o.bs, o.N⟩ := by
    dsimp only [P, P']
    clear p P P' d k
    induction g0 with
    | nil =>
      rw [List.foldr_nil, List.foldr_nil, Q.bind_bind _ _ t']
      refine congrArg t.bind (funext fun y => ?_)
      rw [Pg.play_bind (P' := (·.u.elim0)) fun q => q.u.elim0]; rfl
    | cons _ _ ih => exact congrArg (Q.ask _ none) (funext fun _ => ih)
  clear_value p
  refine congrArg₂ And rfl (congrArg₂ And rfl (congrArg₂ (p · < 1 / 2 - p ·) (funext fun ω => ?_) (funext fun ω => ?_)))
  · dsimp only
    rw [G_via e, read_via]
    exact propext (ends_via e ω rfl _ fun bs R y => w.Paid c bs ∧ parse c bs = parse c (W.wrap y []) ∧ ∀ s ∈ R.seals, ∀ a, s.Read W.1 _ a → a ∈ W.calls y)
  · simp only [Play.Stall, Play.Marks, next_via e])
end ByteValidator
#print axioms ByteValidator.Takes.via
