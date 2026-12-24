import LiftLemma
/- The two circuit edits of section 11, for an account with several signers. One device call H_b(m, w) gives a signature bound to an anchor (w an anchor) or one over a root (w a root), and each member of a quorum may sign the plain message or the bound one. -/
namespace Lift
variable {A : Type}
inductive Msg (A : Type) where
  | plain (m : Nat) | anc (m : Nat) (a : A) | root (m : Nat) (n : Nat) (a : A)

/-- places are numbers; acct m lists the keys (places) of the account that item message m opens to; kap n is the key under group n's kap -/
def mk (lift : A → A → Prop) (own owe : Nat → A → Prop) (msg : Nat → Nat) (Sig : Nat → Msg A → Prop)
    (acct : Nat → Nat → Prop) (t : Nat) (kap : Nat → Nat) : Env A where
  lift := lift
  rel := fun _ _ => False
  own := own
  owe := owe
  tok := fun n a => ∃ m, Sig (kap n) (.root m n a)
  sig := fun m b => ∃ U : List Nat, U.Nodup ∧ t ≤ U.length ∧ ∀ p ∈ U, acct m p ∧ (Sig p (.plain m) ∨ ∃ a, b = some a ∧ Sig p (.anc m a))
  msg := msg

theorem pigeon : ∀ (O U : List Nat), U.Nodup → O.length < U.length → ∃ p ∈ U, p ∉ O := by
  intro O
  induction O with
  | nil => intro U _ h; cases U with
    | nil => cases h
    | cons p r => exact ⟨p, List.mem_cons_self, List.not_mem_nil⟩
  | cons o O ih =>
    intro U nd h
    have h2 : O.length < (U.erase o).length := by
      have := List.length_erase (a := o) (l := U); simp at h; split at this <;> omega
    obtain ⟨p, hp, hn⟩ := ih (U.erase o) (nd.erase o) h2
    have hp' := (List.Nodup.mem_erase_iff nd).1 hp
    exact ⟨p, hp'.2, by simp [hp'.1, hn]⟩

/-- With quorums: under t open places; shut places signed no plain message and bound ones on tested anchors only.
    Signatures over roots, by any key, are free. -/
theorem bound_quorum_anchor {lift own owe msg Sig acct t kap} {C Tested : A → Prop} (O : List Nat) (hO : O.length < t)
    (hlift : ∀ a b, lift a b → C b → C a) {y a n}
    (d : Der (mk lift own owe msg Sig acct t kap) y (some a)) (c : C a) (u : Under (.s n) y)
    (shut : ∀ p, acct (msg n) p → p ∉ O → ¬ Sig p (.plain (msg n)) ∧ ∀ b, Sig p (.anc (msg n) b) → Tested b) :
    ∃ b, Tested b ∧ C b ∧ Reach (mk lift own owe msg Sig acct t kap) b a := by
  refine bound_sig_anchor (E := mk lift own owe msg Sig acct t kap) (fun _ _ h => h) hlift d c u ?_ ?_
  · rintro ⟨U, nd, hl, h⟩
    obtain ⟨p, hp, hn⟩ := pigeon O U nd (by omega)
    rcases h p hp with ⟨ha, s | ⟨_, e, _⟩⟩
    · exact (shut p ha hn).1 s
    · cases e
  · rintro b ⟨U, nd, hl, h⟩
    obtain ⟨p, hp, hn⟩ := pigeon O U nd (by omega)
    rcases h p hp with ⟨ha, s | ⟨a', e, s⟩⟩
    · exact ((shut p ha hn).1 s).elim
    · cases e; exact (shut p ha hn).2 _ s

end Lift
