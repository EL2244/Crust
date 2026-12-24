import Pins.Textbook
import Games.N000007.Scheme
/-! The textbook game of note 000007 is `value`. `Games/N000007/Layer.lean` joins it to the standard game. -/
namespace Games.N000007
open Games.Rational MlDsa MlDsa.Signer Classical
open Problems (Y bytesOf unifT)

/-- A list of numbers as a string of bytes; the empty string if it is none. -/
def octets (σ : Bytes) : Octets := if ∀ b ∈ σ, b < 256 then σ.map (Fin.ofNat 256) else []

/-- A forger of the standard game as an adversary of the textbook game: it draws rnd from `D` itself. -/
def draws (D : Dist Seed) : Prog (XQ ⊕ Octets) (Y ⊕ Bytes) (Octets × Bytes) → Prog (XQ ⊕ Octets × Seed) (Y ⊕ Bytes) (Octets × Octets)
  | .ret o => .ret (o.1, octets o.2)
  | .ask (.inl p) k => .ask (.inl p) fun a => draws D (k a)
  | .ask (.inr M) k => .coin D fun rnd => .ask (.inr (M, rnd)) fun a => draws D (k a)
  | .coin d k => .coin d fun b => draws D (k b)

theorem nat_inj {a b : Octets} (h : a.nat = b.nat) : a = b := (List.map_inj_right fun _ _ => Fin.ext).1 h
theorem nat_octets {σ : Bytes} (h : ∀ b ∈ σ, b < 256) : (octets σ).nat = σ := by
  rw [octets, if_pos h, Octets.nat, List.map_map]
  exact (List.map_congr_left fun b m => Nat.mod_eq_of_lt (h b m)).trans (List.map_id _)
theorem verify_key (M σ) : Fips.verify [] M σ = .ret (some false) := by
  unfold Fips.verify OnLists.verify; rw [if_pos (Or.inl (by decide))]; first | exact ite_self _ | rfl
theorem verify_sig (pk M) : Fips.verify pk M [] = .ret (some false) := by
  unfold Fips.verify OnLists.verify; rw [if_pos (Or.inr (by decide))]; first | exact ite_self _ | rfl

theorem fresh_iff (strong : Bool) (l : List (Octets × Bytes)) (o) :
    fresh strong l o = true ↔ ∀ e ∈ l.map fun e => (e.1.nat, e.2), e.1 = o.1.nat → strong ∧ e.2 ≠ o.2 := by
  rw [List.forall_mem_map]
  cases strong <;> simp only [fresh, List.mem_map, decide_eq_true_eq, Bool.false_eq_true, if_true, if_false]
  · exact ⟨fun h e m x => (h ⟨e, m, nat_inj x⟩).elim, fun h ⟨e, m, x⟩ => (h e m (congrArg _ x)).1⟩
  · exact ⟨fun h e m x => ⟨trivial, fun y => h (Prod.ext (nat_inj x) y ▸ m)⟩, fun h m => (h _ m rfl).2 rfl⟩

attribute [local irreducible] Fips.verify Fips.sign Fips.keyGen

/-- Every forger of the standard game wins the textbook game as often, for any law `D` of rnd. -/
theorem textbook_eq (D : Dist Seed) (strong : Bool) (A : Forger XQ Y Octets Bytes Bytes) :
    Textbook.succ strong (fun pk => draws D (A pk)) = value D strong A := by
  simp only [Textbook.succ, Textbook.game, value, chance, Scheme.forge, scheme, Skel.Dist.Pr, Skel.Prog.bind, run, E_bind, E_run_bind,
    E_run_map, Bind.bind]
  refine E_congr _ fun ξ => E_congr _ fun ⟨k, τ⟩ => ?_
  rcases k with _ | ⟨pk, sk⟩
  · simp only [Option.getD_none, verify_key, Pure.pure, run, E_pure]
    refine (E_congr _ fun r => ?_).trans (Skel.Dist.E_zero _) |>.symm
    split <;> simp [Skel.Prog.map, Skel.Prog.bind, run]
  simp only [Option.getD_some, E_run_bind, E_pure]
  rw [show ([] : List (Bytes × Bytes)) = ([] : List (Octets × Bytes)).map fun e => (e.1.nat, e.2) from rfl]
  generalize A pk = T, ([] : List (Octets × Bytes)) = l
  induction T generalizing l τ with
  | ret o =>
    simp only [draws, via, run, E_pure, Pure.pure]
    split
    · rename_i h
      rw [E_run_map, nat_octets h]
      exact E_congr _ fun r => congrArg ind (by rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq, fresh_iff]; exact And.comm)
    · rename_i h
      simp [octets, if_neg h, Octets.nat, verify_sig, run]
  | ask q k ih =>
    rcases q with p | M <;>
      simp only [draws, via, Scheme.signer, Textbook.answer, E_run_bind, E_run_map, Skel.Prog.bind, run, E_bind, E_pure]
    · exact E_congr _ fun r => ih _ _ l
    · exact E_congr _ fun _ => E_congr _ fun r => ih _ _ ((M, r.1.getD []) :: l)
  | coin d k ih => simp only [draws, via, run, E_bind]; exact E_congr _ fun b => ih _ _ _

/-- It keeps every budget that does not depend on rnd. -/
theorem draws_budget (D : Dist Seed) (c : XQ ⊕ Octets → Nat) (T n) (h : Budget c T n) :
    Budget (fun q => c (q.map id Prod.fst)) (draws D T) n := by
  induction T generalizing n with
  | ret o => trivial
  | ask q k ih =>
    rcases q with p | M
    · exact ⟨h.1, fun a => ih a _ (h.2 a)⟩
    · exact fun _ _ => ⟨h.1, fun a => ih a _ (h.2 a)⟩
  | coin d k ih => exact fun b hb => ih b _ (h b hb)

end Games.N000007
