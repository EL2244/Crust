import Vrf.Ring.Statement.Point
import Vrf.Ring.Statement.Beside
import Vrf.Ring.Witness.AnyKey
/-! # Pins for the members, the judges and the goals of Theorem 1, read off the definitions -/
noncomputable section
namespace Vrf.Ring.Witness
open Common Classical Function Vrf.Ideal Vrf.Nizk Scheme
section
variable {W : Ideal.World} {K X M V : Type} (S : Scheme W K X M V) {U : ℕ} (pk : Fin U → V) (i : Fin U) (root p) (x : X) (m : M)
/-- Pins: every member answers with its value at the input, and serves a request exactly if the path shows its key. So does the
simulated world, from the table of values and the statement alone. -/
theorem member_pin (k : Fin U → K) (v : V) (b : Prop) (c) (hv : (S.F (k i) (some x)).prog = pure v)
    (hb : (S.T.opens root p (pk i)).prog = pure b) (hc : ∀ s, (S.inst s).prog = pure c) :
    let ask := S.further (RE := Vals U X V) (i, some x)
    S.member k pk (.value i x) = pure v ∧ S.shadow pk (.value i x) = ask ∧
    S.member k pk (.prove i root p x m) =
      (if b then (fun π => some (v, π)) <$> S.prove ⟨root, x, m, v⟩ (k i) p else pure none) ∧
    S.shadow pk (.prove i root p x m) = if b then ask >>= fun v : V => (fun π => some (v, π)) <$>
      call (R := Try.Reply (Two W.R (Vals U X V)) S.RZ S.Wit S.G) (.simulate (⟨root, x, m, v⟩, c)) else pure none := by
  refine ⟨?_, rfl, ?_, ?_⟩ <;> simp only [member, shadow, hv, hb, hc] <;> rfl
/-- Pin: a served request is a gap if the proof is missing or refused, and a refused request is none. -/
theorem gap_pin (b : Bool) (h : ∀ s π, S.verify s π = pure b) :
    S.gapped (fun _ => pure (i, root, p, x, m)) pk =
      (fun r : Option (V × Option S.Pf) => r.elim False fun r => r.2.elim True fun _ => b = false) <$>
        call (R := Ask.Reply S) (.prove i root p x m) := by
  simp only [gapped, h]
  refine congrArg (Prog.ask _) (funext fun r => ?_)
  rcases r with _ | ⟨_, _ | _⟩ <;> rfl
/-- One request for a proof, and then the result `a`. -/
def after {Y α : Type} (a : α) : (Fin U → V) → S.Forges U Y α := fun _ => .ask (.inl (.prove i root p x m)) fun _ => .ret a
variable {Y : Type} [Fintype Y] [Nonempty Y]
/-- Pin: after one request, a proof for a ring counts exactly if its statement is not the one served and all its keys, however
many, are honest. -/
theorem ring_pin (g x' m' v' π root') (h : (S.T.root g).prog = pure root') :
    (·.2.2.2) <$> S.claimed (Y := Y) (after S i root p x m (.ring g x' m' v' π)) pk =
      (fun r : Option (V × Option S.Pf) => (∀ t ∈ r, (⟨root', x', m', v'⟩ : S.St) ≠ ⟨root, x, m, t.1⟩) ∧
        ∀ a ∈ S.T.keys g, ∃ j, a = pk j) <$> call (R := Ask.Reply S) (.prove i root p x m) := by
  simp only [claimed, after, Prog.serve, noting]
  refine congrArg (Prog.ask _) (funext fun r => ?_)
  rcases r with _ | ⟨t, _⟩ <;> simp [h, bind, Prog.bind, Prog.serve, up, base, Prog.via, pure]
/-- Pin: where all outputs are equal, a frame counts for any member and input, if its statement differs from the one served
in root, input or message. -/
theorem frame_pin (s : S.St) (π j x') (h : s.root ≠ root ∨ s.x ≠ x ∨ s.m ≠ m) :
    Leaves (·.2.2.2) (S.claimed (Y := Unit) (after S i root p x m (.frame s π j x')) pk) := by
  have n (v) : s ≠ ⟨root, x, m, v⟩ := by rintro rfl; simp at h
  intro r v y
  rcases r with _ | t <;>
    simp [bind, Prog.bind, Functor.map, Prog.serve, pure, call, keeps, n] <;> split <;> first | trivial | exact fun _ => trivial
/-- Pin: beside honest members, a proof is dropped only if its very statement was served. -/
theorem fresher_pin (u : S.Sub) (root') (h : (S.T.root u.ring).prog = pure root') :
    S.fresher (Y := Y) (after S i root p x m [u]) pk =
      (fun r : Option (V × Option S.Pf) => let s : S.St := ⟨root', u.x, u.m, u.v⟩
        if ∃ t ∈ r, s = ⟨root, x, m, t.1⟩ then [] else [(u, s)]) <$> call (R := Ask.Reply S) (.prove i root p x m) := by
  simp only [fresher, after, Prog.serve, noting]
  refine congrArg (Prog.ask _) (funext fun r => ?_)
  rcases r with _ | ⟨t, _⟩ <;> simp [h, forEach, bind, Prog.bind, Functor.map, Prog.serve, up, base, Prog.via, pure, List.filter_cons]
  exact if_congr ⟨fun ⟨a, b, c, d⟩ => ⟨d.symm, a, b, c⟩, fun ⟨d, a, b, c⟩ => ⟨a, b, c, d.symm⟩⟩ rfl rfl
end
/-- Pins: one key may hit two inputs by two outputs, two keys do not count as one, each coin counts once, a goal may be met by a
later output after a later coin, and a wrong value counts for a ring with two entries. -/
theorem goal_pins : let hits := hitsAll (V := Bool) (B := Unit) (j := 2) ![false, true] fun _ => {true}
    hits [] [⟨[true], false, true⟩, ⟨[true], true, true⟩] ∧ ¬ hits [] [⟨[true], false, true⟩, ⟨[false], true, true⟩] ∧
    steers 1 1 (fun _ : Unit => ()) (fun _ _ => {true}) [.coin (), .shown true, .coin ()] [⟨[true], (), false⟩, ⟨[true], (), true⟩] ∧
    (toy plain False True).wrong coin (pick ..) (.ret [sub [true, true] false true] : Toy plain False True) = 1 := by
  refine ⟨⟨true, by simp⟩, by simp [hitsAll, Fin.forall_fin_two], ⟨[], (), _, rfl, rfl, by simp, by simp, by simp, by simp⟩, ?_⟩
  simp [wrong, owned_eq, ownRun, accepted, announce, forEach, act, call, bind_eq, Law.map_eq, Prog.pure_eq, Prog.bind, toy_accept,
    mean_ask, mean_ret, ownerLaw, look, mean_bit, Labeller.present, pick_plain, Calc.pure, ind]
  simp [two_real]
/-- Pin: this budget marks the calls of the first oracle and the requests, and leaves further oracles free. -/
theorem firstOr_pin {A B C : Type} (a : A) (b : B) (c : C) :
    firstOr (B := B) (C := C) (.inl (.inl a)) ∧ ¬ firstOr (A := A) (C := C) (.inl (.inr b)) ∧ firstOr (A := A) (B := B) (.inr c) :=
  ⟨rfl, nofun, rfl⟩
end Vrf.Ring.Witness
