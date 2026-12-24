import PrunedLedger.DropNotesFlags
namespace PrunedLedger.Split
open Hide
variable {P : Rows} {S : Scheme Nat} {U : Nat} {α β γ : Type} {ok : T → Prop}
/-- every node that the code decodes is in ok -/
def Pm.Decodes (ok : T → Prop) : Pm α → Prop
  | .ret _ => True | .shw _ k => k.Decodes ok | .dec x k => ok x ∧ ∀ v, (k v).Decodes ok
  | .test _ _ k => ∀ r, (k r).Decodes ok
def Ts (ok : T → Prop) (f : Bool → Pm γ) (m : M α) : Prop :=
  ∀ k, (∀ a, (graft (k a) f).Decodes ok) → (graft (m k) f).Decodes ok
variable {f : Bool → Pm γ}
theorem Ts.pure {a : α} : Ts ok f (pure a) := fun _ h => h a
theorem Ts.bind {m : M α} {g : α → M β} (a : Ts ok f m) (b : ∀ x, Ts ok f (g x)) : Ts ok f (m >>= g) :=
  fun k h => a (fun x => g x k) fun x => b x k h
theorem Ts.each {g : α → M β} (b : ∀ x, Ts ok f (g x)) : ∀ l, Ts ok f (each g l)
  | [] => .pure | x :: l => (b x).bind fun _ => (Ts.each b l).bind fun _ => .pure
theorem Ts.eq {x y} : Ts ok f (eqT x y) := fun _ h => h
theorem Ts.mem {x l} : Ts ok f (memT x l) := (Ts.each (fun _ => .eq) _).bind fun _ => .pure
theorem Ts.nodup : ∀ l, Ts ok f (nodupT l)
  | [] => .pure | _ :: l => Ts.mem.bind fun _ => (Ts.nodup l).bind fun _ => .pure
theorem Ts.accept {K ch k N} : Ts ok f (acceptT P K ch k N) :=
  Ts.eq.bind fun _ => Ts.mem.bind fun _ => (Ts.each (fun _ => .eq) _).bind fun _ => .pure
theorem Ts.evid {ch N} : Ts ok f (evidT P ch N) :=
  (Ts.each (fun _ => .mem) _).bind fun _ => (Ts.each (fun _ => .mem) _).bind fun _ => .pure
theorem Ts.okT {K q} : Ts ok f (okT P K q) :=
  (Ts.nodup _).bind fun _ => (Ts.each (fun _ => .eq) _).bind fun _ => .pure
theorem Ts.prove {E : Env U T} {e ch ℓ fee} : Ts ok f (proveT P E e ch ℓ fee) :=
  (Ts.each (fun _ => .accept) _).bind fun _ => (Ts.each (fun _ => .each (fun _ => .evid) _) _).bind fun _ => .pure
theorem shows_dec (a : α) : ∀ l, (shows l a).Decodes ok | [] => trivial | _ :: l => shows_dec a l
theorem decs_dec : ∀ (l : List T) (k : List Nat → Pm α), (∀ x ∈ l, ok x) → (∀ v, (k v).Decodes ok) →
    (decs l k).Decodes ok
  | [], _, _, h => h _
  | x :: l, _, a, h => ⟨a x (.head _), fun _ => decs_dec l _ (fun y m => a y (.tail _ m)) fun _ => h _⟩
theorem move_dec (E μ) (h : Hon U T) (m) : (moveL P E μ h m).Decodes fun x =>
    ∃ K q z, x = coin .h K q z 7 0 ∨ ∃ i, x = coin .h K q z 0 i := by
  cases m with
  | credit => exact Ts.accept _ fun _ => trivial
  | plan =>
    refine Ts.okT _ fun b => ?_
    simp only [graft]; split
    · exact ⟨⟨_, _, _, .inl rfl⟩, fun _ => decs_dec _ _
        (List.forall_mem_map.2 fun i _ => ⟨_, _, _, .inr ⟨i, rfl⟩⟩) fun _ => shows_dec _ _⟩
    · trivial
  | release =>
    simp only [moveL]; split
    · trivial
    refine Ts.prove _ fun b => ?_
    simp only [graft]; split; exacts [shows_dec _ _, trivial]
  | _ => simp only [moveL]; split <;> first | trivial | exact shows_dec _ _
end PrunedLedger.Split
