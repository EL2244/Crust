import Proofs.ProofBase
import HostPrograms.RealDemo
/-! A run of empty blocks inside one epoch, in closed form. -/
namespace PrimeDesign.KernelDemo
variable {c : Cfg} {Hi : Hist} {I : Hi.St → Nat → Nat → Hi.St} {acc : W → W → Str → Bool} {α β : Type} {E : Env}
/-- I s y n is the state after n empty blocks of epoch y, none of them its last. -/
def Idle (c : Cfg) (Hi : Hist) (I : Hi.St → Nat → Nat → Hi.St) : Prop := (∀ s y, I s y 0 = s) ∧
  ∀ s n t, c.ep (t + 1) = c.ep t → Hi.tick (I s (c.ep t) n) t [] = pure (I s (c.ep t) (n + 1))
theorem ep_mono {a b : Nat} (h : a ≤ b) : c.ep a ≤ c.ep b := Nat.div_le_div_right h
theorem blank (v : View Hi) (h : fits c v 1) : block c Hi acc v [0] = (do pure ⟨← Hi.tick v.st v.ch.len [], ⟨v.ch.len + 1, v.ch.all⟩, v.owed, v.arch ++ [[]]⟩) := by
  have p : parse [0] = some [] := rfl
  obtain ⟨_, h1, h2, h3, h4, h5⟩ := h
  simp only [block, p, get]
  change (Pg.done _).bind _ = _
  simp only [Pg.bind, List.mapM_nil, pure_bind, List.map_nil, List.append_nil, List.zip_nil_left, List.filter_nil, List.filterMap_nil, List.flatMap_nil]
  rw [need, if_pos ⟨h2, by omega, .nil, .nil, .nil, by simp, h3, h4, by simpa using h5, by simp⟩]
  rfl
theorem blanks (hI : Idle c Hi I) (v : View Hi) : ∀ n, fits c v n → (List.replicate n [0]).foldlM (block c Hi acc) v = pure (after c I v n)
  | 0, _ => by simp [after, hI.1]
  | n + 1, h => by
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
    have e : c.ep (v.ch.len + n) = c.ep v.ch.len := Nat.le_antisymm (h0 ▸ ep_mono (by omega)) (ep_mono (by omega))
    rw [List.replicate_succ', List.foldlM_append, blanks hI v n ⟨e, by omega, h2, h3, h4, h5⟩, pure_bind, List.foldlM_cons,
      blank (after c I v n) ⟨h0.trans e.symm, h1, h2, h3, e ▸ h4, h5⟩]
    have t := hI.2 v.st n (v.ch.len + n) (h0.trans e.symm)
    rw [e] at t
    simp only [after, t, pure_bind, List.foldlM_nil, List.replicate_succ', List.append_assoc, Nat.add_assoc]
/-- Where p returns, q returns the same with the same log. -/
def Like (E : Env) (p q : Pg α) : Prop := ∀ a, p.run E = some a → q.run E = some a ∧ q.log E = p.log E
theorem Like.bind {p q : Pg α} {f g : α → Pg β} (h1 : Like E p q) (h2 : ∀ a, Like E (f a) (g a)) : Like E (p >>= f) (q >>= g) := fun b hb => by
  obtain ⟨a, ha, hb⟩ := Option.bind_eq_some_iff.mp ((run_bind _ _).symm.trans hb)
  refine ⟨(run_bind _ _).trans (by rw [(h1 a ha).1]; exact (h2 a b hb).1), (log_bind _ _).trans (.trans ?_ (log_bind _ _).symm)⟩
  rw [(h1 a ha).1, (h1 a ha).2, ha]; exact congrArg _ (h2 a b hb).2
theorem Like.rfl {p : Pg α} : Like E p p := fun _ h => ⟨h, by rfl⟩
theorem like_fold (hI : Idle c Hi I) : ∀ (l : List (Str × Nat)) v,
    Like E (l.foldlM (fun v x => do skip c I (← block c Hi acc v x.1) x.2) v) ((expand l).foldlM (block c Hi acc) v)
  | [], _ => .rfl
  | x :: l, v => by
    simp only [expand, List.flatMap_cons, List.cons_append, List.foldlM_cons, List.foldlM_append, bind_assoc]
    refine .bind .rfl fun u => .bind ?_ (like_fold hI l)
    by_cases f : fits c u x.2
    · rw [blanks hI u _ f, skip, need, if_pos f]; exact .rfl
    · rw [skip, need, if_neg f]; exact fun _ h => by cases h
theorem like_fast (hI : Idle c Hi I) (l) : Like E (fast c I acc l) (validate c Hi acc (expand l)) := .bind .rfl fun _ => like_fold hI l _
theorem like_world (hI : Idle c Hi I) (l D N) : Like E (fast c I acc l >>= rest c D N) (world c Hi acc (expand l) D N) := .bind (like_fast hI l) fun _ => .rfl
end PrimeDesign.KernelDemo
