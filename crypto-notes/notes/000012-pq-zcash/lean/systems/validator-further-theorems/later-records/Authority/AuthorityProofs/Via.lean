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
end ByteValidator
